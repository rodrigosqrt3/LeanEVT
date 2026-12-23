/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import MargEVTFormal.FTGTypes
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Limits of normalized maxima are max-stable

`IsMaxLimit G` says that G is nondegenerate and F(a_n·x + b_n)^n → G(x) at the continuity
points of G, for some distribution function F and constants a_n > 0, b_n.

If `IsMaxLimit G`, there are α(t) > 0 and β(t) with G(x)^t = G(α(t)·x + β(t)) for all
t > 0 and all x, and t ↦ α(eᵗ), t ↦ β(eᵗ) are measurable (`maxLimit_realT`). This is the
hypothesis used in `FTGFunctional`.

Proof: with m_n = ⌊n·t⌋ + 1, F(a_n·x + b_n)^{m_n} = (F(a_n·x + b_n)^n)^{m_n/n} → G(x)^t,
while along the subsequence F(a_{m_n}·x + b_{m_n})^{m_n} → G(x). Convergence of types
(`FTGTypes`) gives G^t(x) = G(A·x + B), with A and B limits of measurable functions of t.

## References

* de Haan & Ferreira (2006), Theorem 1.1.3
* Resnick (1987), Proposition 0.3
-/

open Filter Topology Set Real

namespace MargEVTFormal.FTG

/-- `G` is a nondegenerate limit of normalized maxima. -/
def IsMaxLimit (G : ℝ → ℝ) : Prop :=
  IsCDF G ∧ Nondegenerate G ∧ ∃ (F : ℝ → ℝ) (a b : ℕ → ℝ), IsCDF F ∧ (∀ n, 0 < a n) ∧
    ∀ x, ContinuousAt G x → Tendsto (fun n => F (a n * x + b n) ^ n) atTop (𝓝 (G x))

variable {F G : ℝ → ℝ}

lemma IsCDF.pow (hF : IsCDF F) {k : ℕ} (hk : k ≠ 0) : IsCDF (fun x => F x ^ k) where
  mono := fun _ _ h => pow_le_pow_left₀ (hF.nonneg _) (hF.mono h) k
  rcont := fun x => (hF.rcont x).pow k
  bot := by simpa [zero_pow hk] using hF.bot.pow k
  top := by simpa using hF.top.pow k

lemma IsCDF.rpow (hG : IsCDF G) {r : ℝ} (hr : 0 < r) : IsCDF (fun x => G x ^ r) where
  mono := fun _ _ h => rpow_le_rpow (hG.nonneg _) (hG.mono h) hr.le
  rcont := fun x => (hG.rcont x).rpow_const (Or.inr hr.le)
  bot := by simpa [zero_rpow hr.ne'] using hG.bot.rpow_const (Or.inr hr.le)
  top := by simpa using hG.top.rpow_const (Or.inr hr.le)

lemma Nondegenerate.rpow (h : Nondegenerate G) {r : ℝ} (hr : 0 < r) :
    Nondegenerate (fun x => G x ^ r) := by
  obtain ⟨x, h0, h1⟩ := h
  exact ⟨x, rpow_pos_of_pos h0 r, rpow_lt_one h0.le h1 hr⟩

lemma continuousAt_of_rpow (hG : IsCDF G) {r : ℝ} (hr : 0 < r) {x : ℝ}
    (h : ContinuousAt (fun x => G x ^ r) x) : ContinuousAt G x := by
  have h' : ContinuousAt (fun x => (G x ^ r) ^ r⁻¹) x := h.rpow_const (Or.inr (inv_pos.2 hr).le)
  refine h'.congr (Eventually.of_forall fun y => ?_)
  simp only
  rw [← rpow_mul (hG.nonneg y), mul_inv_cancel₀ hr.ne', rpow_one]

/-- The indices m_n = ⌊n·t⌋ + 1. -/
noncomputable def mIdx (t : ℝ) (n : ℕ) : ℕ := ⌊(n : ℝ) * t⌋₊ + 1

lemma mIdx_ne_zero (t : ℝ) (n : ℕ) : mIdx t n ≠ 0 := Nat.succ_ne_zero _

lemma mIdx_ge {t : ℝ} (_ht : 0 < t) (n : ℕ) : (n : ℝ) * t < mIdx t n := by
  unfold mIdx; push_cast; exact Nat.lt_floor_add_one _

lemma mIdx_le {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : (mIdx t n : ℝ) ≤ n * t + 1 := by
  unfold mIdx; push_cast
  have := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) ht)
  linarith

lemma mIdx_tendsto {t : ℝ} (ht : 0 < t) : Tendsto (mIdx t) atTop atTop := by
  refine tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono (fun n => (mIdx_ge ht n).le) ?_)
  exact tendsto_natCast_atTop_atTop.atTop_mul_const ht

lemma mIdx_ratio {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => (mIdx t n : ℝ) / n) atTop (𝓝 t) := by
  have hup : Tendsto (fun n : ℕ => t + 1 / (n : ℝ)) atTop (𝓝 t) := by
    have h0 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    simpa using (tendsto_const_nhds (x := t)).add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ hn']; linarith [mIdx_ge ht n]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hn', add_mul, one_div, inv_mul_cancel₀ hn'.ne']
    linarith [mIdx_le ht.le n]

/-- Max-stability for a fixed t > 0, with the normalizing constants as limits. -/
theorem realT_fixed (hG : IsCDF G) (hnd : Nondegenerate G) (hF : IsCDF F) {a b : ℕ → ℝ}
    (ha : ∀ n, 0 < a n)
    (hlim : ∀ x, ContinuousAt G x → Tendsto (fun n => F (a n * x + b n) ^ n) atTop (𝓝 (G x)))
    {t : ℝ} (ht : 0 < t) :
    ∃ A B : ℝ, 0 < A ∧ Tendsto (fun n => a n / a (mIdx t n)) atTop (𝓝 A) ∧
      Tendsto (fun n => (b n - b (mIdx t n)) / a (mIdx t n)) atTop (𝓝 B) ∧
      ∀ x, G x ^ t = G (A * x + B) := by
  have hFn : ∀ n, IsCDF (fun y => F y ^ mIdx t n) := fun n => hF.pow (mIdx_ne_zero t n)
  -- G along the subsequence m_n
  have h1 : ∀ x, ContinuousAt G x →
      Tendsto (fun n => F (a (mIdx t n) * x + b (mIdx t n)) ^ mIdx t n) atTop (𝓝 (G x)) :=
    fun x hx => (hlim x hx).comp (mIdx_tendsto ht)
  -- G^t with the original normalization
  have h2 : ∀ x, ContinuousAt (fun x => G x ^ t) x →
      Tendsto (fun n => F (a n * x + b n) ^ mIdx t n) atTop (𝓝 (G x ^ t)) := by
    intro x hx
    have hxG := continuousAt_of_rpow hG ht hx
    have hr := (hlim x hxG).rpow (mIdx_ratio ht) (Or.inr ht)
    refine hr.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hy := hF.nonneg (a n * x + b n)
    rw [← rpow_natCast, ← rpow_mul hy, mul_div_cancel₀ _ hn', rpow_natCast]
  obtain ⟨A, B, hA0, hA, hB, heq⟩ :=
    convergence_of_types hFn hG (hG.rpow ht) hnd (hnd.rpow ht)
      (fun n => ha (mIdx t n)) ha h1 h2
  exact ⟨A, B, hA0, hA, hB, heq⟩

/-- A limit of normalized maxima is max-stable for every real t > 0, with
normalizations that are measurable in log scale. -/
theorem maxLimit_realT {G : ℝ → ℝ} (h : IsMaxLimit G) :
    ∃ α β : ℝ → ℝ, (∀ t, 0 < t → 0 < α t) ∧
      (∀ t, 0 < t → ∀ x, G x ^ t = G (α t * x + β t)) ∧
      Measurable (fun u => α (exp u)) ∧ Measurable (fun u => β (exp u)) := by
  obtain ⟨hG, hnd, F, a, b, hF, ha, hlim⟩ := h
  have hfix := fun u : ℝ => realT_fixed hG hnd hF ha hlim (exp_pos u)
  choose A B hA0 hA hB heq using hfix
  refine ⟨fun t => A (log t), fun t => B (log t), fun t _ => hA0 _, ?_, ?_, ?_⟩
  · intro t ht x
    have := heq (log t) x
    rwa [exp_log ht] at this
  · -- A(u) = lim a_n / a_{m_n(eᵘ)}
    have hm : ∀ n : ℕ, Measurable (fun u : ℝ => a n / a (mIdx (exp u) n)) := by
      intro n
      have hfl : Measurable (fun u : ℝ => ⌊(n : ℝ) * exp u⌋₊) :=
        Nat.measurable_floor.comp (measurable_const.mul measurable_exp)
      have hg : Measurable (fun k : ℕ => a (k + 1)) := measurable_from_nat
      exact measurable_const.div (hg.comp hfl)
    have := measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 fun u => hA u)
    simpa [log_exp] using this
  · have hm : ∀ n : ℕ, Measurable
        (fun u : ℝ => (b n - b (mIdx (exp u) n)) / a (mIdx (exp u) n)) := by
      intro n
      have hfl : Measurable (fun u : ℝ => ⌊(n : ℝ) * exp u⌋₊) :=
        Nat.measurable_floor.comp (measurable_const.mul measurable_exp)
      have hga : Measurable (fun k : ℕ => a (k + 1)) := measurable_from_nat
      have hgb : Measurable (fun k : ℕ => b n - b (k + 1)) := measurable_from_nat
      exact (hgb.comp hfl).div (hga.comp hfl)
    have := measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 fun u => hB u)
    simpa [log_exp] using this

end MargEVTFormal.FTG
