/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import Mathlib
import MargEVTFormal.Residuals

/-!
# Independence of the time-change residuals

We build a nonhomogeneous Poisson process (NHPP) by time change: with `E_0, E_1, …` i.i.d.
`Exp(1)`, arrivals `S_k = Σ_{i<k} E_i`, and a continuous nondecreasing compensator `Λ` with
`Λ(0) = 0` and `Λ(t) → ∞`, the event times are `t_k = Λ⁻¹(S_k)` with the generalized inverse
`Λ⁻¹(y) = inf {t ≥ 0 : y ≤ Λ(t)}`. We prove that the residuals
`Z_{k+1} = Λ(t_{k+1}) − Λ(t_k)` are almost surely equal to `E_k`, hence i.i.d. `Exp(1)` with
mean 1 and variance 1. This is the residual property in the dissertation, Chapter 3; there the
residuals start at `k = 2`, here `Z_1 = Λ(t_1)` is included as well.

We also prove `t_k ≤ t ↔ S_k ≤ Λ(t)`, so the NHPP count up to `t` is the homogeneous count up
to `Λ(t)`, and the void probability `P(t_1 > t) = e^{−Λ(t)}`, which is the hypothesis of
`Residuals.timeChange_tail` with `s = 0`.

## Not formalized

Mathlib has no Poisson processes, so the equivalence of this construction with the usual
definition of an NHPP (independent Poisson increments) is not proved. The marginal counts
`Poisson(Λ(t))` are in `PoissonCount.nhpp_count_poisson`; independence of increments is
missing. Edge effects in a finite window and size residuals are not treated.

## References

* E. Çinlar, Probability and Stochastics, Chapter 6.
* J. F. C. Kingman, Poisson Processes, §2.3 and §4.1.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal

namespace MargEVT
namespace ResidualsIndep

/-! ### The compensator and its generalized inverse -/

/-- Assumptions on the compensator `Λ`. -/
structure IsCompensator (Λ : ℝ → ℝ) : Prop where
  cont : Continuous Λ
  mono : Monotone Λ
  zero : Λ 0 = 0
  unbdd : Tendsto Λ atTop atTop

/-- The generalized inverse `Λ⁻¹(y) = inf {t ≥ 0 : y ≤ Λ(t)}`. -/
noncomputable def ginv (Λ : ℝ → ℝ) (y : ℝ) : ℝ := sInf {t | 0 ≤ t ∧ y ≤ Λ t}

variable {Λ : ℝ → ℝ}

lemma ginv_set_nonempty (hΛ : IsCompensator Λ) (y : ℝ) :
    {t | 0 ≤ t ∧ y ≤ Λ t}.Nonempty := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hΛ.unbdd.eventually_ge_atTop y)
  exact ⟨max T 0, le_max_right _ _, hT _ (le_max_left _ _)⟩

lemma ginv_set_bdd (y : ℝ) : BddBelow {t | 0 ≤ t ∧ y ≤ Λ t} :=
  ⟨0, fun _ ht => ht.1⟩

lemma ginv_mem (hΛ : IsCompensator Λ) (y : ℝ) : ginv Λ y ∈ {t | 0 ≤ t ∧ y ≤ Λ t} := by
  have hclosed : IsClosed {t | 0 ≤ t ∧ y ≤ Λ t} :=
    isClosed_Ici.inter (isClosed_le continuous_const hΛ.cont)
  exact hclosed.csInf_mem (ginv_set_nonempty hΛ y) (ginv_set_bdd y)

/-- `Λ⁻¹(y) ≤ t ↔ y ≤ Λ(t)` for `t ≥ 0`. -/
lemma ginv_le_iff (hΛ : IsCompensator Λ) {y t : ℝ} (ht : 0 ≤ t) :
    ginv Λ y ≤ t ↔ y ≤ Λ t := by
  constructor
  · intro h
    exact le_trans (ginv_mem hΛ y).2 (hΛ.mono h)
  · intro h
    exact csInf_le (ginv_set_bdd y) ⟨ht, h⟩

/-- `Λ(Λ⁻¹(y)) = y` for `y ≥ 0`. -/
lemma comp_ginv (hΛ : IsCompensator Λ) {y : ℝ} (hy : 0 ≤ y) : Λ (ginv Λ y) = y := by
  have hm := ginv_mem hΛ y
  refine le_antisymm ?_ hm.2
  by_contra hlt
  push Not at hlt
  obtain ⟨d, hd, hdy⟩ := intermediate_value_Icc hm.1 hΛ.cont.continuousOn
    ⟨by rw [hΛ.zero]; exact hy, hlt.le⟩
  have hcd : ginv Λ y ≤ d := csInf_le (ginv_set_bdd y) ⟨hd.1, hdy.ge⟩
  have hdc : d = ginv Λ y := le_antisymm hd.2 hcd
  rw [hdc] at hdy
  linarith

/-! ### Arrivals, event times and residuals -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Arrivals of the rate-one homogeneous process: `S_k = Σ_{i<k} E_i`. -/
def arrival (E : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ := ∑ i ∈ Finset.range k, E i ω

/-- Event times of the NHPP: `t_k = Λ⁻¹(S_k)`. -/
noncomputable def eventTime (Λ : ℝ → ℝ) (E : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ginv Λ (arrival E k ω)

/-- The residual `Z_{k+1} = Λ(t_{k+1}) - Λ(t_k)`. -/
noncomputable def residualZ (Λ : ℝ → ℝ) (E : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  Λ (eventTime Λ E (k + 1) ω) - Λ (eventTime Λ E k ω)

variable {E : ℕ → Ω → ℝ}

/-- For `t ≥ 0`, `t_k ≤ t ↔ S_k ≤ Λ(t)`. -/
theorem eventTime_le_iff (hΛ : IsCompensator Λ) (k : ℕ) (ω : Ω) {t : ℝ} (ht : 0 ≤ t) :
    eventTime Λ E k ω ≤ t ↔ arrival E k ω ≤ Λ t :=
  ginv_le_iff hΛ ht

/-- `{k ≥ 1 : t_k ≤ t} = {k ≥ 1 : S_k ≤ Λ(t)}`. -/
theorem counting_eq (hΛ : IsCompensator Λ) (ω : Ω) {t : ℝ} (ht : 0 ≤ t) :
    {k : ℕ | 1 ≤ k ∧ eventTime Λ E k ω ≤ t} = {k : ℕ | 1 ≤ k ∧ arrival E k ω ≤ Λ t} := by
  ext k
  simp only [mem_setOf_eq, eventTime_le_iff hΛ k ω ht]

/-- `t_k ≤ t_{k+1}` when `E_k ≥ 0`. -/
theorem eventTime_mono (hΛ : IsCompensator Λ) {ω : Ω} (hE : ∀ i, 0 ≤ E i ω) (k : ℕ) :
    eventTime Λ E k ω ≤ eventTime Λ E (k + 1) ω := by
  refine (eventTime_le_iff hΛ k ω (t := eventTime Λ E (k + 1) ω) (ginv_mem hΛ _).1).2 ?_
  have h1 : arrival E (k + 1) ω ≤ Λ (eventTime Λ E (k + 1) ω) := (ginv_mem hΛ _).2
  have h2 : arrival E k ω ≤ arrival E (k + 1) ω := by
    unfold arrival
    rw [Finset.sum_range_succ]
    linarith [hE k]
  linarith

/-- If all `E_i ≥ 0`, then `Z_{k+1} = E_k`. -/
theorem residualZ_eq (hΛ : IsCompensator Λ) {ω : Ω} (hE : ∀ i, 0 ≤ E i ω) (k : ℕ) :
    residualZ Λ E k ω = E k ω := by
  have hS : ∀ j, 0 ≤ arrival E j ω := fun j => Finset.sum_nonneg fun i _ => hE i
  unfold residualZ eventTime
  rw [comp_ginv hΛ (hS _), comp_ginv hΛ (hS _)]
  unfold arrival
  rw [Finset.sum_range_succ]
  ring

/-! ### Law of the residuals -/

/-- `∫ g dExp(1) = ∫_0^∞ e^{-x} g(x) dx`. -/
lemma integral_expMeasure_one (g : ℝ → ℝ) :
    ∫ x, g x ∂(expMeasure 1) = ∫ x in Ioi (0 : ℝ), exp (-x) * g x := by
  unfold expMeasure gammaMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (f := gammaPDF 1 1)
    (measurable_gammaPDFReal 1 1).ennreal_ofReal
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  have hpt : ∀ x, (gammaPDF 1 1 x).toReal • g x =
      (Ici (0 : ℝ)).indicator (fun x => exp (-x) * g x) x := by
    intro x
    rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg one_pos one_pos x), gammaPDFReal,
      smul_eq_mul]
    by_cases hx : 0 ≤ x
    · simp [hx]
    · simp [hx]
  simp_rw [hpt]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]

/-- The mean of `Exp(1)` is 1. -/
lemma expMeasure_mean : ∫ x, x ∂(expMeasure 1) = 1 := by
  rw [integral_expMeasure_one (fun x => x)]
  calc ∫ x in Ioi (0 : ℝ), exp (-x) * x = ∫ x in Ioi (0 : ℝ), x * exp (-x) :=
        setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
    _ = 1 := Residuals.exp_mean_one

variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- Almost surely all `E_i ≥ 0`. -/
lemma ae_nonneg (hmeas : ∀ i, Measurable (E i)) (hlaw : ∀ i, P.map (E i) = expMeasure 1) :
    ∀ᵐ ω ∂P, ∀ i, 0 ≤ E i ω := by
  rw [ae_all_iff]
  intro i
  haveI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have h0 : expMeasure 1 (Iic 0) = 0 := by
    rw [← ofReal_cdf, cdf_expMeasure_eq one_pos]
    simp
  have hP : P (E i ⁻¹' Iic 0) = 0 := by
    rw [← Measure.map_apply (hmeas i) measurableSet_Iic, hlaw i, h0]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hP] with ω hω
  simp only [mem_preimage, mem_Iic, not_le] at hω
  exact hω.le

/-- `Z_{k+1} = E_k` almost surely. -/
theorem residualZ_ae_eq (hΛ : IsCompensator Λ) (hmeas : ∀ i, Measurable (E i))
    (hlaw : ∀ i, P.map (E i) = expMeasure 1) (k : ℕ) :
    residualZ Λ E k =ᵐ[P] E k := by
  filter_upwards [ae_nonneg hmeas hlaw] with ω hω
  exact residualZ_eq hΛ hω k

/-- The residuals `Z_1, Z_2, …` are independent. -/
theorem residualZ_iIndep (hΛ : IsCompensator Λ) (hmeas : ∀ i, Measurable (E i))
    (hlaw : ∀ i, P.map (E i) = expMeasure 1) (hind : iIndepFun E P) :
    iIndepFun (residualZ Λ E) P :=
  (iIndepFun_congr fun k => residualZ_ae_eq hΛ hmeas hlaw k).2 hind

/-- Each `Z_{k+1}` has law `Exp(1)`. -/
theorem residualZ_law (hΛ : IsCompensator Λ) (hmeas : ∀ i, Measurable (E i))
    (hlaw : ∀ i, P.map (E i) = expMeasure 1) (k : ℕ) :
    P.map (residualZ Λ E k) = expMeasure 1 := by
  rw [Measure.map_congr (residualZ_ae_eq hΛ hmeas hlaw k), hlaw]

/-- `E Z_k = 1`. -/
theorem residualZ_mean (hΛ : IsCompensator Λ) (hmeas : ∀ i, Measurable (E i))
    (hlaw : ∀ i, P.map (E i) = expMeasure 1) (k : ℕ) :
    ∫ ω, residualZ Λ E k ω ∂P = 1 := by
  rw [integral_congr_ae (residualZ_ae_eq hΛ hmeas hlaw k)]
  have h := integral_map (μ := P) (hmeas k).aemeasurable
    (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable
  rw [← h, hlaw k, expMeasure_mean]

/-- `Var Z_k = 1`. -/
theorem residualZ_variance (hΛ : IsCompensator Λ) (hmeas : ∀ i, Measurable (E i))
    (hlaw : ∀ i, P.map (E i) = expMeasure 1) (k : ℕ) :
    Var[residualZ Λ E k; P] = 1 := by
  haveI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [variance_congr (residualZ_ae_eq hΛ hmeas hlaw k), ← variance_id_map (hmeas k).aemeasurable,
    hlaw k, variance_eq_integral measurable_id.aemeasurable]
  have hm : ∫ x, id x ∂(expMeasure 1) = 1 := expMeasure_mean
  rw [hm, integral_expMeasure_one (fun x => (id x - 1) ^ 2)]
  calc ∫ x in Ioi (0 : ℝ), exp (-x) * (id x - 1) ^ 2 = ∫ x in Ioi (0 : ℝ), (x - 1) ^ 2 * exp (-x) :=
        setIntegral_congr_fun measurableSet_Ioi fun x _ => by simp only [id]; ring
    _ = 1 := Residuals.exp_var_one

/-- `P(t_1 > t) = e^{-Λ(t)}` for `t ≥ 0`. This is the hypothesis `hsurv` of
`Residuals.timeChange_tail` with `s = 0`. -/
theorem void_prob (hΛ : IsCompensator Λ) (hmeas : ∀ i, Measurable (E i))
    (hlaw : ∀ i, P.map (E i) = expMeasure 1) {t : ℝ} (ht : 0 ≤ t) :
    P {ω | t < eventTime Λ E 1 ω} = ENNReal.ofReal (exp (-Λ t)) := by
  haveI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hΛt : 0 ≤ Λ t := by have := hΛ.mono ht; rw [hΛ.zero] at this; exact this
  have hset : {ω | t < eventTime Λ E 1 ω} = (E 0 ⁻¹' Iic (Λ t))ᶜ := by
    ext ω
    simp only [mem_setOf_eq, mem_compl_iff, mem_preimage, mem_Iic, not_le]
    rw [← not_le, eventTime_le_iff hΛ 1 ω ht, not_le]
    simp [arrival]
  rw [hset, prob_compl_eq_one_sub ((hmeas 0) measurableSet_Iic),
    ← Measure.map_apply (hmeas 0) measurableSet_Iic, hlaw 0, ← ofReal_cdf,
    cdf_expMeasure_eq one_pos, if_pos hΛt, one_mul, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (q := 1 - exp (-Λ t))
      (by linarith [exp_le_one_iff.2 (neg_nonpos.2 hΛt)])]
  congr 1
  ring

end ResidualsIndep
end MargEVT

#print axioms MargEVT.ResidualsIndep.comp_ginv
#print axioms MargEVT.ResidualsIndep.counting_eq
#print axioms MargEVT.ResidualsIndep.eventTime_mono
#print axioms MargEVT.ResidualsIndep.residualZ_eq
#print axioms MargEVT.ResidualsIndep.residualZ_iIndep
#print axioms MargEVT.ResidualsIndep.residualZ_law
#print axioms MargEVT.ResidualsIndep.residualZ_mean
#print axioms MargEVT.ResidualsIndep.residualZ_variance
#print axioms MargEVT.ResidualsIndep.void_prob
