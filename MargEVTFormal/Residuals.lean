/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import Mathlib

/-!
# Residuals of a point process

Part of the proposition on the residuals `Z_k = Λ_g(t_k) - Λ_g(t_{k-1})` in the
dissertation, Chapter 3. We prove that the compensator `Λ_g(t) = ∫_0^t r` is continuous
and monotone and that the residuals are nonnegative and telescope. For a single
inter-event interval, if `P(τ > t) = exp(-(Λ(t) - Λ(s)))` for `t ≥ s` with `Λ`
continuous, monotone and unbounded, then `Λ(τ) - Λ(s)` has law `Exp(1)`
(`timeChange_law`). We also compute the mean and variance of `Exp(1)`.

Mathlib has no Poisson processes, so the survival formula is a hypothesis. Independence
of the `Z_k` and their joint law are proved in `ResidualsIndep`, and the Poisson counts
in `PoissonCount`.

## Not formalized

The edge effect in a finite window, which the dissertation also leaves aside.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal

namespace MargEVT
namespace Residuals

/-! ## The compensator and the residuals -/

/-- The compensator `Λ_g(t) = ∫_0^t r(s) ds`. -/
noncomputable def compensator (r : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, r s

/-- The residual `Z_k = Λ_g(t_k) - Λ_g(t_{k-1})`, where `tk` are the event times and
`k ≥ 1`. -/
noncomputable def residual (r : ℝ → ℝ) (tk : ℕ → ℝ) (k : ℕ) : ℝ :=
  compensator r (tk k) - compensator r (tk (k - 1))

variable {r : ℝ → ℝ}

theorem compensator_continuous (hr : ∀ a b, IntervalIntegrable r volume a b) : Continuous (compensator r) :=
  intervalIntegral.continuous_primitive hr 0

/-- `Z_k = ∫_{t_{k-1}}^{t_k} r(s) ds`. -/
theorem residual_eq_integral (hr : ∀ a b, IntervalIntegrable r volume a b) (tk : ℕ → ℝ) (k : ℕ) :
    residual r tk k = ∫ s in tk (k - 1)..tk k, r s := by
  unfold residual compensator
  rw [intervalIntegral.integral_interval_sub_left (hr _ _) (hr _ _)]

theorem compensator_monotone (hr : ∀ a b, IntervalIntegrable r volume a b) (hpos : ∀ s, 0 ≤ r s) :
    Monotone (compensator r) := by
  intro a b hab
  have h : compensator r b - compensator r a = ∫ s in a..b, r s := by
    unfold compensator
    rw [intervalIntegral.integral_interval_sub_left (hr _ _) (hr _ _)]
  have : 0 ≤ ∫ s in a..b, r s := intervalIntegral.integral_nonneg hab fun s _ => hpos s
  linarith

/-- For ordered event times, `Z_k ≥ 0`. -/
theorem residual_nonneg (hr : ∀ a b, IntervalIntegrable r volume a b) (hpos : ∀ s, 0 ≤ r s) {tk : ℕ → ℝ}
    (hmono : Monotone tk) (k : ℕ) : 0 ≤ residual r tk k := by
  unfold residual
  have := compensator_monotone hr hpos (hmono (Nat.sub_le k 1))
  linarith

/-- `Σ_{k=1}^n Z_k = Λ_g(t_n) - Λ_g(t_0)`. -/
theorem sum_residuals (tk : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, residual r tk (k + 1) = compensator r (tk n) - compensator r (tk 0) := by
  unfold residual
  simp only [Nat.add_sub_cancel]
  exact Finset.sum_range_sub (fun k => compensator r (tk k)) n

/-! ## Time change for one inter-event interval -/

section TimeChange

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Λ : ℝ → ℝ} {s : ℝ} {τ : Ω → ℝ}

/-- The last `t ≥ s` with `Λ(t) - Λ(s) ≤ x`. -/
lemma exists_cut (hc : Continuous Λ) (hm : Monotone Λ) (hlim : Tendsto Λ atTop atTop)
    {x : ℝ} (hx : 0 ≤ x) :
    ∃ c, s ≤ c ∧ Λ c - Λ s = x ∧ ∀ t, c < t → x < Λ t - Λ s := by
  set S := {t | s ≤ t ∧ Λ t - Λ s ≤ x} with hS
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually_gt_atTop (Λ s + x))
  have hTs : s ≤ max T s := le_max_right _ _
  have hne : S.Nonempty := ⟨s, le_rfl, by simp [hx]⟩
  have hbdd : BddAbove S := by
    refine ⟨max T s, fun t ht => ?_⟩
    by_contra hlt
    push Not at hlt
    have := hT t (le_trans (le_max_left _ _) hlt.le)
    linarith [ht.2]
  have hclosed : IsClosed S :=
    isClosed_Ici.inter (isClosed_le (hc.sub continuous_const) continuous_const)
  set c := sSup S with hcdef
  have hcS : c ∈ S := hclosed.csSup_mem hne hbdd
  -- intermediate value: some point attains exactly Λ s + x
  have hTx : x < Λ (max T s) - Λ s := by
    have := hT (max T s) (le_max_left _ _)
    linarith
  obtain ⟨d, hd, hdx⟩ := intermediate_value_Icc hTs (hc.sub continuous_const).continuousOn
    ⟨by simp [hx], hTx.le⟩
  have hdS : d ∈ S := ⟨hd.1, hdx.le⟩
  have hdc : d ≤ c := le_csSup hbdd hdS
  refine ⟨c, hcS.1, le_antisymm hcS.2 ?_, fun t ht => ?_⟩
  · have := hm hdc
    have hdx' : Λ d - Λ s = x := hdx
    linarith
  · by_contra hle
    push Not at hle
    have htS : t ∈ S := ⟨le_trans hcS.1 ht.le, hle⟩
    exact absurd (le_csSup hbdd htS) (not_le.2 ht)

/-- If `P(τ > t) = exp(-(Λ(t) - Λ(s)))` for `t ≥ s`, with `Λ` continuous, monotone
and unbounded, then `P(Λ(τ) - Λ(s) > x) = e^{-x}` for `x ≥ 0`. -/
theorem timeChange_tail (hc : Continuous Λ) (hm : Monotone Λ) (hlim : Tendsto Λ atTop atTop)
    (hsurv : ∀ t, s ≤ t → P {ω | t < τ ω} = ENNReal.ofReal (exp (-(Λ t - Λ s))))
    {x : ℝ} (hx : 0 ≤ x) :
    P {ω | x < Λ (τ ω) - Λ s} = ENNReal.ofReal (exp (-x)) := by
  obtain ⟨c, hsc, hcx, hafter⟩ := exists_cut hc hm hlim (s := s) hx
  have hset : {ω | x < Λ (τ ω) - Λ s} = {ω | c < τ ω} := by
    ext ω
    simp only [mem_setOf_eq]
    constructor
    · intro h
      by_contra hle
      push Not at hle
      have := hm hle
      linarith
    · exact hafter _
  rw [hset, hsurv c hsc, hcx]

/-- Under the same hypotheses, with `τ` measurable, `Λ(τ) - Λ(s)` has law
`expMeasure 1`. -/
theorem timeChange_law (hc : Continuous Λ) (hm : Monotone Λ) (hlim : Tendsto Λ atTop atTop)
    (hτ : Measurable τ)
    (hsurv : ∀ t, s ≤ t → P {ω | t < τ ω} = ENNReal.ofReal (exp (-(Λ t - Λ s)))) :
    P.map (fun ω => Λ (τ ω) - Λ s) = expMeasure 1 := by
  have hZ : Measurable (fun ω => Λ (τ ω) - Λ s) :=
    (hc.measurable.comp hτ).sub measurable_const
  haveI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [Measure.map_apply hZ measurableSet_Iic, ← ofReal_cdf, cdf_expMeasure_eq one_pos]
  split_ifs with hx
  · -- P(Z ≤ x) = 1 - P(Z > x) = 1 - e^{-x}
    have hcompl : (fun ω => Λ (τ ω) - Λ s) ⁻¹' Iic x = {ω | x < Λ (τ ω) - Λ s}ᶜ := by
      ext ω
      simp
    rw [hcompl, prob_compl_eq_one_sub (measurableSet_lt measurable_const hZ),
      timeChange_tail hc hm hlim hsurv hx, one_mul, ← ENNReal.ofReal_one,
      ENNReal.ofReal_sub _ (exp_nonneg _)]
  · -- x < 0: Z ≤ x < 0 forces τ < s, which has probability zero
    push Not at hx
    rw [ENNReal.ofReal_zero]
    have hnull : P {ω | τ ω ≤ s} = 0 := by
      have h1 := hsurv s le_rfl
      simp only [sub_self, neg_zero, exp_zero, ENNReal.ofReal_one] at h1
      have h2 := prob_compl_eq_one_sub (μ := P) (measurableSet_lt (f := fun _ => s) measurable_const hτ)
      rw [h1, tsub_self] at h2
      have : {ω | τ ω ≤ s} = {ω | s < τ ω}ᶜ := by ext ω; simp
      rw [this, h2]
    refine measure_mono_null (fun ω hω => ?_) hnull
    simp only [mem_preimage, mem_Iic] at hω
    simp only [mem_setOf_eq]
    by_contra hlt
    push Not at hlt
    have := hm hlt.le
    linarith

end TimeChange

/-! ## Mean and variance of `Exp(1)` -/

/-- `∫_0^∞ x e^{-x} dx = Γ(2) = 1`. -/
theorem exp_mean_one : ∫ x in Ioi (0 : ℝ), x * exp (-x) = 1 := by
  have h := Gamma_eq_integral (s := 2) (by norm_num)
  have h2 : Gamma 2 = 1 := by
    have h := Gamma_nat_eq_factorial 1
    rw [show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num] at h
    rw [h]
    norm_num
  rw [← h2, h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  norm_num [mul_comm]

/-- `∫_0^∞ (x - 1)² e^{-x} dx = Γ(3) - 2Γ(2) + Γ(1) = 1`. -/
theorem exp_var_one : ∫ x in Ioi (0 : ℝ), (x - 1) ^ 2 * exp (-x) = 1 := by
  have i1 := GammaIntegral_convergent (s := 1) one_pos
  have i2 := GammaIntegral_convergent (s := 2) (by norm_num)
  have i3 := GammaIntegral_convergent (s := 3) (by norm_num)
  have g1 := Gamma_eq_integral (s := 1) one_pos
  have g2 := Gamma_eq_integral (s := 2) (by norm_num)
  have g3 := Gamma_eq_integral (s := 3) (by norm_num)
  have v2 : Gamma 2 = 1 := by
    have h := Gamma_nat_eq_factorial 1
    rw [show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num] at h
    rw [h]
    norm_num
  have v3 : Gamma 3 = 2 := by
    have h := Gamma_nat_eq_factorial 2
    rw [show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num] at h
    rw [h]
    norm_num [Nat.factorial]
  -- rewrite the real powers as natural powers on (0, ∞)
  have e1 : ∀ x ∈ Ioi (0 : ℝ), exp (-x) * x ^ ((1 : ℝ) - 1) = exp (-x) := by
    intro x _; norm_num
  have e2 : ∀ x ∈ Ioi (0 : ℝ), exp (-x) * x ^ ((2 : ℝ) - 1) = x * exp (-x) := by
    intro x _; norm_num; ring
  have e3 : ∀ x ∈ Ioi (0 : ℝ), exp (-x) * x ^ ((3 : ℝ) - 1) = x ^ 2 * exp (-x) := by
    intro x hx
    have : (3 : ℝ) - 1 = (2 : ℕ) := by norm_num
    rw [this, rpow_natCast]
    ring
  rw [integrableOn_congr_fun e1 measurableSet_Ioi] at i1
  rw [integrableOn_congr_fun e2 measurableSet_Ioi] at i2
  rw [integrableOn_congr_fun e3 measurableSet_Ioi] at i3
  rw [setIntegral_congr_fun measurableSet_Ioi e1, Gamma_one] at g1
  rw [setIntegral_congr_fun measurableSet_Ioi e2, v2] at g2
  rw [setIntegral_congr_fun measurableSet_Ioi e3, v3] at g3
  have hexp : ∀ x : ℝ, (x - 1) ^ 2 * exp (-x) =
      x ^ 2 * exp (-x) - 2 * (x * exp (-x)) + exp (-x) := fun x => by ring
  simp_rw [hexp]
  have hA := integral_add (i3.sub (i2.const_mul 2)) i1
  have hB := integral_sub i3 (i2.const_mul 2)
  simp only [Pi.sub_apply] at hA hB
  rw [hA, hB, integral_const_mul, ← g1, ← g2, ← g3]
  norm_num

end Residuals
end MargEVT

#print axioms MargEVT.Residuals.compensator_continuous
#print axioms MargEVT.Residuals.residual_eq_integral
#print axioms MargEVT.Residuals.residual_nonneg
#print axioms MargEVT.Residuals.sum_residuals
#print axioms MargEVT.Residuals.timeChange_tail
#print axioms MargEVT.Residuals.timeChange_law
#print axioms MargEVT.Residuals.exp_mean_one
#print axioms MargEVT.Residuals.exp_var_one
