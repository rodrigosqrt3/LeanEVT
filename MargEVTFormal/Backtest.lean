/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import Mathlib.Probability.CDF
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Nat.Choose.Basic

/-!
# Backtest: PIT and the exact binomial test

The backtest of the dissertation, Chapter 3.

If the annual maximum `M` has continuous distribution function `G`, then `G(M)` is
uniform on `(0, 1)` (`pit_uniform`). The diagnostic uses only years with an exceedance
of the threshold `u`; conditionally on `M > u`, `G(M)` is uniform on `(G(u), 1)`
(`pit_cond_mass`, `pit_cond_below`), so for `G(u) > 0` its distribution function lies
below that of `U(0, 1)` (`pit_cond_lt_uniform`). Serial dependence between years is not
considered.

Under `H₀` the number of years with an exceedance is binomial. With a rational rate
`p = a/b` the probabilities have natural-number numerators, and the rejection regions
and powers of the two-sided exact test (the convention of R's `binom.test`) are checked
by `decide`.
-/

open MeasureTheory Filter Topology Set

namespace MargEVT
namespace Backtest

/-! ## Probability integral transform -/

section PIT

variable {G : ℝ → ℝ} {s : ℝ}

/-- For `0 < s < 1` there is `x` with `G(x) = s` and `G(y) ≤ s ↔ y ≤ x`. -/
lemma level_point (hGc : Continuous G) (hGm : Monotone G)
    (hG0 : Tendsto G atBot (𝓝 0)) (hG1 : Tendsto G atTop (𝓝 1))
    (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ x, G x = s ∧ ∀ y, G y ≤ s ↔ y ≤ x := by
  set A : Set ℝ := {x | G x ≤ s}
  obtain ⟨a, ha⟩ := eventually_atTop.1 (hG1.eventually (lt_mem_nhds hs1))
  obtain ⟨b, hb⟩ := eventually_atBot.1 (hG0.eventually (gt_mem_nhds hs0))
  have hbdd : BddAbove A := ⟨a, fun x hx => by
    by_contra h
    exact absurd (ha x (not_le.1 h).le) (not_lt.2 hx)⟩
  have hne : A.Nonempty := ⟨b, (hb b le_rfl).le⟩
  have hclosed : IsClosed A := isClosed_le hGc continuous_const
  have hmem : sSup A ∈ A := hclosed.csSup_mem hne hbdd
  refine ⟨sSup A, le_antisymm hmem ?_, fun y => ⟨fun hy => le_csSup hbdd hy,
    fun hy => (hGm hy).trans hmem⟩⟩
  -- `s ≤ G` to the right of `sSup A`; pass to the limit.
  have hright : ∀ x ∈ Ioi (sSup A), s ≤ G x := fun x hx => by
    by_contra h
    exact absurd (le_csSup hbdd (not_le.1 h).le) (not_le.2 hx)
  have ht : Tendsto G (𝓝[>] (sSup A)) (𝓝 (G (sSup A))) :=
    hGc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall hright)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {M : Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- If `P(M ≤ x) = G(x)` with `G` continuous, then `P(G(M) ≤ s) = s`. -/
theorem pit_uniform (hGc : Continuous G) (hGm : Monotone G)
    (hG0 : Tendsto G atBot (𝓝 0)) (hG1 : Tendsto G atTop (𝓝 1))
    (hlaw : ∀ x, P.real {ω | M ω ≤ x} = G x) (hs0 : 0 < s) (hs1 : s < 1) :
    P.real {ω | G (M ω) ≤ s} = s := by
  obtain ⟨x, hx, hiff⟩ := level_point hGc hGm hG0 hG1 hs0 hs1
  have : {ω | G (M ω) ≤ s} = {ω | M ω ≤ x} := by
    ext ω; exact hiff (M ω)
  rw [this, hlaw, hx]

/-- For `G(u) ≤ s < 1`, `P(G(M) ≤ s, M > u) = s - G(u)`. -/
theorem pit_cond_mass (hGc : Continuous G) (hGm : Monotone G)
    (hG0 : Tendsto G atBot (𝓝 0)) (hG1 : Tendsto G atTop (𝓝 1))
    (hM : Measurable M) (hlaw : ∀ x, P.real {ω | M ω ≤ x} = G x)
    {u : ℝ} (hs0 : 0 < s) (hus : G u ≤ s) (hs1 : s < 1) :
    P.real {ω | G (M ω) ≤ s ∧ u < M ω} = s - G u := by
  obtain ⟨x, hx, hiff⟩ := level_point hGc hGm hG0 hG1 hs0 hs1
  have hux : u ≤ x := (hiff u).1 hus
  have hset : {ω | G (M ω) ≤ s ∧ u < M ω} = {ω | M ω ≤ x} \ {ω | M ω ≤ u} := by
    ext ω
    simp only [mem_ofPred_eq, Set.mem_sdiff, not_le]
    rw [hiff (M ω)]
  have hsub : {ω | M ω ≤ u} ⊆ {ω | M ω ≤ x} := fun ω hω => le_trans hω hux
  have hmeas : MeasurableSet {ω | M ω ≤ u} := measurableSet_le hM measurable_const
  rw [hset, measureReal_sdiff hsub hmeas, hlaw, hlaw, hx]

omit [IsProbabilityMeasure P] in
/-- For `s < G(u)`, `P(G(M) ≤ s, M > u) = 0`. -/
theorem pit_cond_below (hGm : Monotone G) {u : ℝ} (hsu : s < G u) :
    P.real {ω | G (M ω) ≤ s ∧ u < M ω} = 0 := by
  have : {ω | G (M ω) ≤ s ∧ u < M ω} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
    intro h
    by_contra hlt
    exact absurd (hGm (le_of_lt (not_le.1 hlt))) (not_le.2 (lt_of_le_of_lt h hsu))
  rw [this, measureReal_empty]

/-- For `0 < g < s < 1`, `(s - g)/(1 - g) < s`. -/
theorem pit_cond_lt_uniform {g : ℝ} (hg0 : 0 < g) (hgs : g < s) (hs1 : s < 1) :
    (s - g) / (1 - g) < s := by
  have h1g : 0 < 1 - g := by linarith
  rw [div_lt_iff₀ h1g]
  nlinarith

end PIT

/-! ## Exact binomial test

Under `H₀` the number of years with an exceedance among `n` validation years is
`N ~ B(n, p)`. The two-sided p-value of R's `binom.test` sums the probabilities of all
outcomes at most as likely as the observed one. With `p = a/b`,
`P(N = j) = C(n,j) aʲ (b-a)ⁿ⁻ʲ / bⁿ`, so the numerical claims reduce to computations
in `ℕ`.
-/

section Binomial

open Finset

/-- `P(N = j)` for `N ~ B(n, p)`. -/
noncomputable def binPmf (n : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)

/-- Two-sided exact p-value, as in R's `binom.test`. -/
noncomputable def pValue (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ (range (n + 1)).filter (fun j => binPmf n p j ≤ binPmf n p k), binPmf n p j

/-- Numerator of `P(N = j)` for `p = a/b`. -/
def wN (n a b j : ℕ) : ℕ := n.choose j * a ^ j * (b - a) ^ (n - j)

/-- Numerator of the p-value. -/
def pvN (n a b k : ℕ) : ℕ :=
  ∑ j ∈ (range (n + 1)).filter (fun j => wN n a b j ≤ wN n a b k), wN n a b j

/-- Numerator of `P(N ∉ {lo, …, hi})` for `p = a/b`. -/
def outN (n a b lo hi : ℕ) : ℕ :=
  ∑ j ∈ (range (n + 1)).filter (fun j => ¬ (lo ≤ j ∧ j ≤ hi)), wN n a b j

lemma binPmf_eq {n a b j : ℕ} (hab : a ≤ b) (hb : 0 < b) (hj : j ≤ n) :
    binPmf n ((a : ℝ) / b) j = (wN n a b j : ℝ) / (b : ℝ) ^ n := by
  have hb' : (b : ℝ) ≠ 0 := by positivity
  unfold binPmf wN
  have h1 : 1 - (a : ℝ) / b = ((b - a : ℕ) : ℝ) / b := by
    rw [Nat.cast_sub hab]; field_simp
  rw [h1, div_pow, div_pow]
  have hn : (b : ℝ) ^ n = (b : ℝ) ^ j * (b : ℝ) ^ (n - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hj]
  rw [hn]
  push_cast
  field_simp

lemma pValue_eq {n a b k : ℕ} (hab : a ≤ b) (hb : 0 < b) (hk : k ≤ n) :
    pValue n ((a : ℝ) / b) k = (pvN n a b k : ℝ) / (b : ℝ) ^ n := by
  have hbn : (0 : ℝ) < (b : ℝ) ^ n := by positivity
  unfold pValue pvN
  rw [Nat.cast_sum, Finset.sum_div]
  have hfilter : (range (n + 1)).filter
        (fun j => binPmf n ((a : ℝ) / b) j ≤ binPmf n ((a : ℝ) / b) k)
      = (range (n + 1)).filter (fun j => wN n a b j ≤ wN n a b k) := by
    apply Finset.filter_congr
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [binPmf_eq hab hb hjn, binPmf_eq hab hb hk, div_le_div_iff_of_pos_right hbn,
      Nat.cast_le]
  rw [hfilter]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 hj).1)
  exact binPmf_eq hab hb hjn

/-- `1/20 < pValue ↔ bⁿ < 20 · pvN`. -/
lemma pValue_gt_iff {n a b k : ℕ} (hab : a ≤ b) (hb : 0 < b) (hk : k ≤ n) :
    1 / 20 < pValue n ((a : ℝ) / b) k ↔ b ^ n < 20 * pvN n a b k := by
  have hbn : (0 : ℝ) < (b : ℝ) ^ n := by positivity
  rw [pValue_eq hab hb hk, lt_div_iff₀ hbn, ← Nat.cast_lt (α := ℝ)]
  push_cast
  constructor <;> intro h <;> linarith

/-- `T = 10` (`n = 35`, `p = 1/10`): the 5% test does not reject exactly for
counts `1, …, 7`. -/
theorem region_T10 : ∀ k ≤ 35, (1 / 20 < pValue 35 ((1 : ℕ) / (10 : ℕ) : ℝ) k ↔ 1 ≤ k ∧ k ≤ 7) := by
  intro k hk
  rw [pValue_gt_iff (by norm_num) (by norm_num) hk]
  have key : ∀ k < 36, (10 ^ 35 < 20 * pvN 35 1 10 k ↔ 1 ≤ k ∧ k ≤ 7) := by decide
  exact key k (by omega)

/-- `T = 5` (`p = 1/5`): non-rejection region `{3, …, 12}`. -/
theorem region_T5 : ∀ k ≤ 35, (1 / 20 < pValue 35 ((1 : ℕ) / (5 : ℕ) : ℝ) k ↔ 3 ≤ k ∧ k ≤ 12) := by
  intro k hk
  rw [pValue_gt_iff (by norm_num) (by norm_num) hk]
  have key : ∀ k < 36, (5 ^ 35 < 20 * pvN 35 1 5 k ↔ 3 ≤ k ∧ k ≤ 12) := by decide
  exact key k (by omega)

/-- `T = 2` (`p = 1/2`): non-rejection region `{12, …, 23}`. -/
theorem region_T2 : ∀ k ≤ 35, (1 / 20 < pValue 35 ((1 : ℕ) / (2 : ℕ) : ℝ) k ↔ 12 ≤ k ∧ k ≤ 23) := by
  intro k hk
  rw [pValue_gt_iff (by norm_num) (by norm_num) hk]
  have key : ∀ k < 36, (2 ^ 35 < 20 * pvN 35 1 2 k ↔ 12 ≤ k ∧ k ≤ 23) := by decide
  exact key k (by omega)

/-- Power of the `T = 10` test when the true rate is `a/b`: `P(N ∉ {1, …, 7})`. -/
noncomputable def power (a b : ℕ) : ℝ := (outN 35 a b 1 7 : ℝ) / (b : ℝ) ^ 35

/-- True rate `0.2` (5-year level): power between `0.40` and `0.41`. -/
theorem power_02 : 0.40 < power 1 5 ∧ power 1 5 < 0.41 := by
  unfold power
  push_cast
  have h1 : 40 * 5 ^ 35 < 100 * outN 35 1 5 1 7 := by decide
  have h2 : 100 * outN 35 1 5 1 7 < 41 * 5 ^ 35 := by decide
  have hb : (0 : ℝ) < (5 : ℝ) ^ 35 := by positivity
  have h1' : (40 : ℝ) * 5 ^ 35 < 100 * (outN 35 1 5 1 7 : ℝ) := by exact_mod_cast h1
  have h2' : (100 : ℝ) * (outN 35 1 5 1 7 : ℝ) < 41 * 5 ^ 35 := by exact_mod_cast h2
  constructor
  · rw [lt_div_iff₀ hb]; linarith
  · rw [div_lt_iff₀ hb]; linarith

/-- True rate `0.3`: power between `0.86` and `0.87`. -/
theorem power_03 : 0.86 < power 3 10 ∧ power 3 10 < 0.87 := by
  unfold power
  push_cast
  have h1 : 86 * 10 ^ 35 < 100 * outN 35 3 10 1 7 := by decide
  have h2 : 100 * outN 35 3 10 1 7 < 87 * 10 ^ 35 := by decide
  have hb : (0 : ℝ) < (10 : ℝ) ^ 35 := by positivity
  have h1' : (86 : ℝ) * 10 ^ 35 < 100 * (outN 35 3 10 1 7 : ℝ) := by exact_mod_cast h1
  have h2' : (100 : ℝ) * (outN 35 3 10 1 7 : ℝ) < 87 * 10 ^ 35 := by exact_mod_cast h2
  constructor
  · rw [lt_div_iff₀ hb]; linarith
  · rw [div_lt_iff₀ hb]; linarith

/-- True rate `0.05` (20-year level): power between `0.16` and `0.17`. -/
theorem power_005 : 0.16 < power 1 20 ∧ power 1 20 < 0.17 := by
  unfold power
  push_cast
  have h1 : 16 * 20 ^ 35 < 100 * outN 35 1 20 1 7 := by decide
  have h2 : 100 * outN 35 1 20 1 7 < 17 * 20 ^ 35 := by decide
  have hb : (0 : ℝ) < (20 : ℝ) ^ 35 := by positivity
  have h1' : (16 : ℝ) * 20 ^ 35 < 100 * (outN 35 1 20 1 7 : ℝ) := by exact_mod_cast h1
  have h2' : (100 : ℝ) * (outN 35 1 20 1 7 : ℝ) < 17 * 20 ^ 35 := by exact_mod_cast h2
  constructor
  · rw [lt_div_iff₀ hb]; linarith
  · rw [div_lt_iff₀ hb]; linarith

end Binomial

end Backtest
end MargEVT
