/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import Mathlib

/-!
# First-order validity of a bootstrap-t interval with an inflated standard error

For an estimate `ẑ` with total standard error `s`, the interval is
`[ẑ exp(−q_hi s/ẑ), ẑ exp(−q_lo s/ẑ)]`, where `q_lo, q_hi` are bootstrap quantiles of the
studentized statistic and `s² = se² + se_cov²` adds the variance due to the covariates.

We show that it contains `z` exactly when the statistic `X = (log ẑ − log z)/(s/ẑ)` lies in
`[q_lo, q_hi]` (`mem_interval_iff`), and that if `P(X ≤ x) → F(x)` for a continuous `F` and the
random quantiles converge in probability to `a` and `b`, then the coverage tends to
`F(b) − F(a)` (`coverage_tendsto`).

The convergence of the quantiles follows from that of the conditional distribution functions
`H_n` (`quantile_tendsto`), which gives `coverage_bootstrap_t`.

The steps of Slutsky type used to obtain the limit of a studentized statistic are
`tendsto_prob_le_random` and its corollaries `tendsto_div` and `tendsto_add`, stated for a fixed
data set.

## Not formalized

Passing from a fixed data set to convergence in probability over the data. The two hypotheses of
`coverage_bootstrap_t`: the limit of the statistic (which requires a
consistent `s`) and `H_n(x) → Φ(x)` in probability for the bootstrap. Nothing is said on the
accuracy of higher order.
-/

open MeasureTheory Filter Topology Set Real

namespace MargEVT
namespace BootstrapT

/-- The interval contains `z` if and only if the statistic lies between the two quantiles. -/
theorem mem_interval_iff {zhat z s qlo qhi : ℝ} (hzhat : 0 < zhat) (hz : 0 < z) (hs : 0 < s) :
    (zhat * exp (-qhi * s / zhat) ≤ z ∧ z ≤ zhat * exp (-qlo * s / zhat)) ↔
      qlo ≤ (log zhat - log z) / (s / zhat) ∧ (log zhat - log z) / (s / zhat) ≤ qhi := by
  have hr : 0 < s / zhat := div_pos hs hzhat
  have h : ∀ q : ℝ, log (zhat * exp (-q * s / zhat)) = log zhat - q * (s / zhat) := by
    intro q
    rw [log_mul hzhat.ne' (exp_pos _).ne', log_exp]
    ring
  rw [← log_le_log_iff (mul_pos hzhat (exp_pos _)) hz,
    ← log_le_log_iff hz (mul_pos hzhat (exp_pos _)), h, h, le_div_iff₀ hr, div_le_iff₀ hr]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X lo hi : ℕ → Ω → ℝ} {F : ℝ → ℝ} {a b : ℝ}

/-- `P(X_n < x) → F(x)` when `P(X_n ≤ x) → F(x)` for every `x` and `F` is continuous. -/
lemma tendsto_prob_lt (_hX : ∀ n, Measurable (X n))
    (hF : ∀ x, Tendsto (fun n => P.real {ω | X n ω ≤ x}) atTop (𝓝 (F x)))
    (hc : Continuous F) (x : ℝ) :
    Tendsto (fun n => P.real {ω | X n ω < x}) atTop (𝓝 (F x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδF⟩ := Metric.continuous_iff.1 hc x (ε / 2) (by positivity)
  have hy : dist (x - δ / 2) x < δ := by
    rw [Real.dist_eq, show x - δ / 2 - x = -(δ / 2) by ring, abs_neg,
      abs_of_pos (by positivity)]
    linarith
  have h1 := hδF _ hy
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 (hF (x - δ / 2)) (ε / 2) (by positivity)
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.1 (hF x) ε hε
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h2 := hN1 n (le_trans (le_max_left _ _) hn)
  have h3 := hN2 n (le_trans (le_max_right _ _) hn)
  have hlow : P.real {ω | X n ω ≤ x - δ / 2} ≤ P.real {ω | X n ω < x} :=
    measureReal_mono fun ω (h : X n ω ≤ x - δ / 2) => show X n ω < x by linarith
  have hup : P.real {ω | X n ω < x} ≤ P.real {ω | X n ω ≤ x} :=
    measureReal_mono fun ω (h : X n ω < x) => h.le
  rw [Real.dist_eq, abs_lt] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.1, h2.1, h3.2]

/-- The probability of a fixed closed interval. -/
lemma tendsto_prob_Icc (hX : ∀ n, Measurable (X n))
    (hF : ∀ x, Tendsto (fun n => P.real {ω | X n ω ≤ x}) atTop (𝓝 (F x)))
    (hc : Continuous F) {c d : ℝ} (hcd : c ≤ d) :
    Tendsto (fun n => P.real {ω | c ≤ X n ω ∧ X n ω ≤ d}) atTop (𝓝 (F d - F c)) := by
  have h : ∀ n, P.real {ω | c ≤ X n ω ∧ X n ω ≤ d} =
      P.real {ω | X n ω ≤ d} - P.real {ω | X n ω < c} := by
    intro n
    have hsub : {ω | X n ω < c} ⊆ {ω | X n ω ≤ d} :=
      fun ω (h : X n ω < c) => show X n ω ≤ d by linarith
    rw [← measureReal_sdiff hsub (measurableSet_lt (hX n) measurable_const)]
    congr 1
    ext ω
    simp only [Set.mem_sdiff, mem_ofPred_eq, not_lt]
    exact and_comm
  simp_rw [h]
  exact (hF d).sub (tendsto_prob_lt hX hF hc c)

/-- **Coverage with random quantiles.** If `P(X_n ≤ x) → F(x)` with `F` continuous and
`lo_n → a`, `hi_n → b` in probability, `a < b`, then `P(lo_n ≤ X_n ≤ hi_n) → F(b) − F(a)`. -/
theorem coverage_tendsto (hX : ∀ n, Measurable (X n))
    (hF : ∀ x, Tendsto (fun n => P.real {ω | X n ω ≤ x}) atTop (𝓝 (F x)))
    (hc : Continuous F) (hab : a < b)
    (hlo : ∀ ε > 0, Tendsto (fun n => P.real {ω | ε ≤ |lo n ω - a|}) atTop (𝓝 0))
    (hhi : ∀ ε > 0, Tendsto (fun n => P.real {ω | ε ≤ |hi n ω - b|}) atTop (𝓝 0)) :
    Tendsto (fun n => P.real {ω | lo n ω ≤ X n ω ∧ X n ω ≤ hi n ω}) atTop
      (𝓝 (F b - F a)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- a margin `δ` on each side
  obtain ⟨δa, hδa, hFa⟩ := Metric.continuous_iff.1 hc a (ε / 4) (by positivity)
  obtain ⟨δb, hδb, hFb⟩ := Metric.continuous_iff.1 hc b (ε / 4) (by positivity)
  set δ := min (min (δa / 2) (δb / 2)) ((b - a) / 4) with hδdef
  have hδ : 0 < δ :=
    lt_min (lt_min (by positivity) (by positivity)) (by linarith)
  have hδ1 : δ ≤ δa / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ δb / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ (b - a) / 4 := min_le_right _ _
  have near : ∀ y x δ' : ℝ, |y - x| = δ → δ ≤ δ' / 2 → 0 < δ' → dist y x < δ' := by
    intro y x δ' h1 h2 h3
    rw [Real.dist_eq, h1]
    linarith
  have habs : ∀ x : ℝ, |x + δ - x| = δ ∧ |x - δ - x| = δ := by
    intro x
    constructor
    · rw [add_sub_cancel_left, abs_of_pos hδ]
    · rw [show x - δ - x = -δ by ring, abs_neg, abs_of_pos hδ]
  have a1 := hFa _ (near _ _ _ (habs a).1 hδ1 hδa)
  have a2 := hFa _ (near _ _ _ (habs a).2 hδ1 hδa)
  have b1 := hFb _ (near _ _ _ (habs b).1 hδ2 hδb)
  have b2 := hFb _ (near _ _ _ (habs b).2 hδ2 hδb)
  -- limits of the fixed intervals and of the bad events
  have hin := tendsto_prob_Icc hX hF hc (c := a + δ) (d := b - δ) (by linarith)
  have hout := tendsto_prob_Icc hX hF hc (c := a - δ) (d := b + δ) (by linarith)
  have hbad := (hlo δ hδ).add (hhi δ hδ)
  rw [add_zero] at hbad
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 hin (ε / 4) (by positivity)
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.1 hout (ε / 4) (by positivity)
  obtain ⟨N3, hN3⟩ := Metric.tendsto_atTop.1 hbad (ε / 4) (by positivity)
  refine ⟨max N1 (max N2 N3), fun n hn => ?_⟩
  have h1 := hN1 n (le_trans (le_max_left _ _) hn)
  have h2 := hN2 n (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hn)
  have h3 := hN3 n (le_trans ((le_max_right _ _).trans (le_max_right _ _)) hn)
  set B := {ω | δ ≤ |lo n ω - a|} ∪ {ω | δ ≤ |hi n ω - b|} with hB
  set T := {ω | lo n ω ≤ X n ω ∧ X n ω ≤ hi n ω} with hT
  have hBle : P.real B ≤
      P.real {ω | δ ≤ |lo n ω - a|} + P.real {ω | δ ≤ |hi n ω - b|} :=
    measureReal_union_le _ _
  have good : ∀ ω, ω ∉ B → (a - δ < lo n ω ∧ lo n ω < a + δ) ∧
      (b - δ < hi n ω ∧ hi n ω < b + δ) := by
    intro ω hω
    simp only [hB, mem_union, mem_ofPred_eq, not_or, not_le, abs_lt] at hω
    obtain ⟨⟨p1, p2⟩, p3, p4⟩ := hω
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have low : P.real {ω | a + δ ≤ X n ω ∧ X n ω ≤ b - δ} ≤ P.real T + P.real B := by
    refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le T B)
    by_cases h : ω ∈ B
    · exact Or.inr h
    obtain ⟨g1, g2⟩ := good ω h
    obtain ⟨x1, x2⟩ := hω
    exact Or.inl ⟨by linarith [g1.2], by linarith [g2.1]⟩
  have up : P.real T ≤ P.real {ω | a - δ ≤ X n ω ∧ X n ω ≤ b + δ} + P.real B := by
    refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ B)
    by_cases h : ω ∈ B
    · exact Or.inr h
    obtain ⟨g1, g2⟩ := good ω h
    obtain ⟨x1, x2⟩ := hω
    exact Or.inl ⟨by linarith [g1.1], by linarith [g2.2]⟩
  rw [Real.dist_eq, abs_lt] at h1 h2 h3 a1 a2 b1 b2 ⊢
  constructor <;> linarith [h1.1, h2.2, h3.2, a1.2, a2.1, b1.1, b2.2]

/-! ### Convergence of the bootstrap quantiles -/

/-- The quantile of order `α` of a distribution function `H`. -/
noncomputable def quantile (H : ℝ → ℝ) (α : ℝ) : ℝ := sInf {x | α ≤ H x}

/-- If `H(l) < α ≤ H(r)` for a non-decreasing `H`, the quantile lies in `[l, r]`. -/
lemma quantile_mem_Icc {H : ℝ → ℝ} (hH : Monotone H) {α l r : ℝ} (hl : H l < α) (hr : α ≤ H r) :
    quantile H α ∈ Icc l r := by
  have hlow : ∀ x ∈ {x | α ≤ H x}, l ≤ x := by
    intro x (hx : α ≤ H x)
    by_contra h
    exact absurd (hx.trans (hH (le_of_not_ge h))) (not_le.2 hl)
  exact ⟨le_csInf ⟨r, hr⟩ hlow, csInf_le ⟨l, hlow⟩ hr⟩

/-- **Consistency of the quantiles.** Let `H_n(ω, ·)` be random non-decreasing functions with
`H_n(x) → F(x)` in probability for every `x`, where `F` is strictly increasing. Then the quantile
of order `F(c)` of `H_n` converges to `c` in probability. -/
theorem quantile_tendsto {H : ℕ → Ω → ℝ → ℝ} (hmono : ∀ n ω, Monotone (H n ω))
    (hF : StrictMono F)
    (hH : ∀ x, ∀ ε > 0, Tendsto (fun n => P.real {ω | ε ≤ |H n ω x - F x|}) atTop (𝓝 0))
    (c : ℝ) :
    ∀ ε > 0, Tendsto (fun n => P.real {ω | ε ≤ |quantile (H n ω) (F c) - c|}) atTop (𝓝 0) := by
  intro ε hε
  have h1 : F (c - ε / 2) < F c := hF (by linarith)
  have h2 : F c < F (c + ε / 2) := hF (by linarith)
  set η := min (F c - F (c - ε / 2)) (F (c + ε / 2) - F c) with hηdef
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have hbad := (hH (c - ε / 2) η hη).add (hH (c + ε / 2) η hη)
  rw [add_zero] at hbad
  refine squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_) hbad
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra h
  simp only [mem_union, mem_ofPred_eq, not_or, not_le, abs_lt] at h
  obtain ⟨⟨_, p2⟩, p3, _⟩ := h
  have hl : H n ω (c - ε / 2) < F c := by
    have := min_le_left (F c - F (c - ε / 2)) (F (c + ε / 2) - F c)
    rw [← hηdef] at this
    linarith
  have hr : F c ≤ H n ω (c + ε / 2) := by
    have := min_le_right (F c - F (c - ε / 2)) (F (c + ε / 2) - F c)
    rw [← hηdef] at this
    linarith
  obtain ⟨q1, q2⟩ := quantile_mem_Icc (hmono n ω) hl hr
  have : |quantile (H n ω) (F c) - c| ≤ ε / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have hω' : ε ≤ |quantile (H n ω) (F c) - c| := hω
  linarith

/-- **Coverage of the bootstrap-t interval.** If `P(X_n ≤ x) → F(x)` and the bootstrap
distribution functions satisfy `H_n(x) → F(x)` in probability, with `F` continuous and strictly
increasing, then the coverage with the quantiles of orders `F(a)` and `F(b)` tends to
`F(b) − F(a)`. -/
theorem coverage_bootstrap_t {H : ℕ → Ω → ℝ → ℝ} (hX : ∀ n, Measurable (X n))
    (hXF : ∀ x, Tendsto (fun n => P.real {ω | X n ω ≤ x}) atTop (𝓝 (F x)))
    (hc : Continuous F) (hF : StrictMono F) (hmono : ∀ n ω, Monotone (H n ω))
    (hH : ∀ x, ∀ ε > 0, Tendsto (fun n => P.real {ω | ε ≤ |H n ω x - F x|}) atTop (𝓝 0))
    (hab : a < b) :
    Tendsto (fun n => P.real {ω | quantile (H n ω) (F a) ≤ X n ω ∧
      X n ω ≤ quantile (H n ω) (F b)}) atTop (𝓝 (F b - F a)) :=
  coverage_tendsto (lo := fun n ω => quantile (H n ω) (F a))
    (hi := fun n ω => quantile (H n ω) (F b)) hX hXF hc hab
    (quantile_tendsto hmono hF hH a) (quantile_tendsto hmono hF hH b)

/-! ### Slutsky-type steps -/

/-- If `P(X_n ≤ x) → F(x)` with `F` continuous and `A_n → c` in probability, then
`P(X_n ≤ A_n) → F(c)`. -/
theorem tendsto_prob_le_random {A : ℕ → Ω → ℝ} {c : ℝ}
    (hF : ∀ x, Tendsto (fun n => P.real {ω | X n ω ≤ x}) atTop (𝓝 (F x))) (hc : Continuous F)
    (hA : ∀ ε > 0, Tendsto (fun n => P.real {ω | ε ≤ |A n ω - c|}) atTop (𝓝 0)) :
    Tendsto (fun n => P.real {ω | X n ω ≤ A n ω}) atTop (𝓝 (F c)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ0, hδ0, hFδ⟩ := Metric.continuous_iff.1 hc c (ε / 4) (by positivity)
  set δ := δ0 / 2 with hδdef
  have hδ : 0 < δ := by positivity
  have h1 := hFδ (c + δ) (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]; linarith)
  have h2 := hFδ (c - δ) (by
    rw [Real.dist_eq, show c - δ - c = -δ by ring, abs_neg, abs_of_pos hδ]; linarith)
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 (hF (c + δ)) (ε / 4) (by positivity)
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.1 (hF (c - δ)) (ε / 4) (by positivity)
  obtain ⟨N3, hN3⟩ := Metric.tendsto_atTop.1 (hA δ hδ) (ε / 4) (by positivity)
  refine ⟨max N1 (max N2 N3), fun n hn => ?_⟩
  have g1 := hN1 n (le_trans (le_max_left _ _) hn)
  have g2 := hN2 n (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hn)
  have g3 := hN3 n (le_trans ((le_max_right _ _).trans (le_max_right _ _)) hn)
  set B := {ω | δ ≤ |A n ω - c|} with hB
  have good : ∀ ω, ω ∉ B → c - δ < A n ω ∧ A n ω < c + δ := by
    intro ω hω
    simp only [hB, mem_ofPred_eq, not_le, abs_lt] at hω
    exact ⟨by linarith [hω.1], by linarith [hω.2]⟩
  have up : P.real {ω | X n ω ≤ A n ω} ≤ P.real {ω | X n ω ≤ c + δ} + P.real B := by
    have hs : {ω | X n ω ≤ A n ω} ⊆ {ω | X n ω ≤ c + δ} ∪ B := by
      intro ω (hω : X n ω ≤ A n ω)
      by_cases h : ω ∈ B
      · exact Or.inr h
      exact Or.inl (show X n ω ≤ c + δ by linarith [(good ω h).2])
    exact (measureReal_mono hs).trans (measureReal_union_le _ _)
  have low : P.real {ω | X n ω ≤ c - δ} ≤ P.real {ω | X n ω ≤ A n ω} + P.real B := by
    have hs : {ω | X n ω ≤ c - δ} ⊆ {ω | X n ω ≤ A n ω} ∪ B := by
      intro ω (hω : X n ω ≤ c - δ)
      by_cases h : ω ∈ B
      · exact Or.inr h
      exact Or.inl (show X n ω ≤ A n ω by linarith [(good ω h).1])
    exact (measureReal_mono hs).trans (measureReal_union_le _ _)
  rw [Real.dist_eq, abs_lt] at g1 g2 g3 h1 h2 ⊢
  constructor <;> linarith [g1.2, g2.1, g3.2, h1.2, h2.1]

/-- Division by a consistent scale: `Y_n > 0` and `Y_n → 1` in probability. -/
theorem tendsto_div {Y : ℕ → Ω → ℝ} (hY : ∀ n ω, 0 < Y n ω)
    (hF : ∀ x, Tendsto (fun n => P.real {ω | X n ω ≤ x}) atTop (𝓝 (F x))) (hc : Continuous F)
    (hY1 : ∀ ε > 0, Tendsto (fun n => P.real {ω | ε ≤ |Y n ω - 1|}) atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun n => P.real {ω | X n ω / Y n ω ≤ x}) atTop (𝓝 (F x)) := by
  have hA : ∀ ε > 0, Tendsto (fun n => P.real {ω | ε ≤ |x * Y n ω - x|}) atTop (𝓝 0) := by
    intro ε hε
    have hx : 0 < |x| + 1 := by positivity
    refine squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_)
      (hY1 (ε / (|x| + 1)) (div_pos hε hx))
    refine measureReal_mono fun ω (hω : ε ≤ |x * Y n ω - x|) => ?_
    change ε / (|x| + 1) ≤ |Y n ω - 1|
    rw [div_le_iff₀ hx]
    rw [show x * Y n ω - x = x * (Y n ω - 1) by ring, abs_mul] at hω
    nlinarith [abs_nonneg (Y n ω - 1)]
  have h := tendsto_prob_le_random hF hc hA
  have heq : ∀ n, {ω | X n ω / Y n ω ≤ x} = {ω | X n ω ≤ x * Y n ω} := by
    intro n
    ext ω
    exact div_le_iff₀ (hY n ω)
  simpa only [heq] using h

/-- A negligible remainder: `R_n → 0` in probability. -/
theorem tendsto_add {R : ℕ → Ω → ℝ}
    (hF : ∀ x, Tendsto (fun n => P.real {ω | X n ω ≤ x}) atTop (𝓝 (F x))) (hc : Continuous F)
    (hR : ∀ ε > 0, Tendsto (fun n => P.real {ω | ε ≤ |R n ω|}) atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun n => P.real {ω | X n ω + R n ω ≤ x}) atTop (𝓝 (F x)) := by
  have hA : ∀ ε > 0, Tendsto (fun n => P.real {ω | ε ≤ |x - R n ω - x|}) atTop (𝓝 0) := by
    intro ε hε
    have : ∀ n ω, x - R n ω - x = -R n ω := fun n ω => by ring
    simpa only [this, abs_neg] using hR ε hε
  have h := tendsto_prob_le_random hF hc hA
  have heq : ∀ n, {ω | X n ω + R n ω ≤ x} = {ω | X n ω ≤ x - R n ω} := by
    intro n
    ext ω
    change X n ω + R n ω ≤ x ↔ X n ω ≤ x - R n ω
    constructor <;> intro h <;> linarith
  simpa only [heq] using h

end BootstrapT
end MargEVT
