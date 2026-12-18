/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import MargEVTFormal.PPEquivalence

/-!
# The lower bound ξ ≥ -1/2 on the shape parameter

Computations behind the bound `ξ(t) ≥ -1/2` used in the dissertation, Chapter 3. For `ξ < 0`,
with upper endpoint `e = μ - σ/ξ`, the point process intensity near `e` is
`σ⁻¹ [(|ξ|/σ)(e - y)]^{1/|ξ| - 1}`. It tends to `0` for `-1 < ξ < 0`, is constant for `ξ = -1`
and tends to `+∞` for `ξ < -1`. The squared score in `μ` of an exceedance term, weighted by the
intensity, is integrable near the endpoint iff `ξ > -1/2`, with a logarithmic divergence at
`ξ = -1/2`. Finally, an affine shape `ξ_0 + ξ_1 τ` is bounded below on a finite set of covariate
values iff it is at the smallest and largest value, and the map `(ξ_0, ξ_1) ↦ ζ` to the values at
these two points is invertible.

## Not formalized

The asymptotic theory of the maximum likelihood estimator (Smith 1985; Drees, Ferreira and
de Haan 2004). The score is that of the exceedance term `-log σ - (1/ξ + 1) log z` of the point
process log-likelihood; the full GEV score in `μ` has an extra term `-σ⁻¹ z^{1/|ξ| - 1}`, which is
bounded near the endpoint for `ξ ≥ -1` and does not change the boundary `-1/2`.
-/

open Real MeasureTheory Set Filter Topology

namespace MargEVT
namespace ShapeBound

/-- The upper endpoint `e = μ - σ/ξ` (for `ξ < 0`). -/
noncomputable def upperEnd (μ σ ξ : ℝ) : ℝ := μ - σ / ξ

variable {μ σ ξ : ℝ}

/-! ### Intensity near the upper endpoint -/

/-- `1 + ξ(y - μ)/σ = (|ξ|/σ)(e - y)` for `ξ < 0`. -/
lemma bracket_eq_dist (hσ : 0 < σ) (hξ : ξ < 0) (y : ℝ) :
    ppBracket μ σ ξ y = (|ξ| / σ) * (upperEnd μ σ ξ - y) := by
  have hξ0 : ξ ≠ 0 := hξ.ne
  have hσ0 : σ ≠ 0 := hσ.ne'
  rw [abs_of_neg hξ]
  unfold ppBracket upperEnd
  field_simp
  ring

/-- For `ξ < 0`, the exponent `-1/ξ - 1` equals `1/|ξ| - 1`. -/
lemma exponent_eq (hξ : ξ < 0) : -1 / ξ - 1 = 1 / |ξ| - 1 := by
  rw [abs_of_neg hξ, div_neg, neg_div]

/-- Below the endpoint, `z > 0`. -/
lemma dist_pos (hσ : 0 < σ) (hξ : ξ < 0) {y : ℝ} (hy : y < upperEnd μ σ ξ) :
    0 < (|ξ| / σ) * (upperEnd μ σ ξ - y) :=
  mul_pos (div_pos (abs_pos.2 hξ.ne) hσ) (by linarith)

/-- For `y < e`, the intensity is `σ⁻¹ [(|ξ|/σ)(e - y)]^{1/|ξ| - 1}`. -/
theorem intensity_near_end (hσ : 0 < σ) (hξ : ξ < 0) {y : ℝ} (hy : y < upperEnd μ σ ξ) :
    ppIntensity μ σ ξ y = σ⁻¹ * ((|ξ| / σ) * (upperEnd μ σ ξ - y)) ^ (1 / |ξ| - 1) := by
  have hq : 0 < ppBracket μ σ ξ y := by rw [bracket_eq_dist hσ hξ]; exact dist_pos hσ hξ hy
  unfold ppIntensity
  rw [if_neg hξ.ne, if_pos hq, bracket_eq_dist hσ hξ, exponent_eq hξ]

/-- `z(y) = (|ξ|/σ)(e - y) → 0⁺` as `y → e⁻`. -/
lemma dist_tendsto (hσ : 0 < σ) (hξ : ξ < 0) :
    Tendsto (fun y => (|ξ| / σ) * (upperEnd μ σ ξ - y)) (𝓝[<] (upperEnd μ σ ξ)) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have hc : Continuous (fun y => (|ξ| / σ) * (upperEnd μ σ ξ - y)) := by fun_prop
    have := hc.tendsto (upperEnd μ σ ξ)
    simp only [sub_self, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact dist_pos hσ hξ hy

/-- On a left neighbourhood of the endpoint, the intensity is the above function of `z`. -/
lemma intensity_eventually (hσ : 0 < σ) (hξ : ξ < 0) :
    (fun y => σ⁻¹ * ((|ξ| / σ) * (upperEnd μ σ ξ - y)) ^ (1 / |ξ| - 1))
      =ᶠ[𝓝[<] (upperEnd μ σ ξ)] ppIntensity μ σ ξ := by
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (intensity_near_end hσ hξ hy).symm

/-! ### The three regimes -/

/-- For `-1 < ξ < 0`, the intensity tends to `0` at the upper endpoint. -/
theorem intensity_tendsto_zero (hσ : 0 < σ) (hξ : ξ < 0) (hξ1 : -1 < ξ) :
    Tendsto (ppIntensity μ σ ξ) (𝓝[<] (upperEnd μ σ ξ)) (𝓝 0) := by
  have hp : 0 < 1 / |ξ| - 1 := by
    rw [abs_of_neg hξ, sub_pos, lt_div_iff₀ (by linarith)]; linarith
  have hz : Tendsto (fun z : ℝ => z ^ (1 / |ξ| - 1)) (𝓝[>] 0) (𝓝 0) := by
    have hc := Real.continuousAt_rpow_const 0 (1 / |ξ| - 1) (Or.inr hp.le)
    have := hc.tendsto
    simp only [Real.zero_rpow hp.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have := (hz.comp (dist_tendsto (μ := μ) hσ hξ)).const_mul σ⁻¹
  rw [mul_zero] at this
  exact this.congr' (intensity_eventually hσ hξ)

/-- For `ξ = -1`, the intensity equals `σ⁻¹` below the upper endpoint. -/
theorem intensity_const (hσ : 0 < σ) {y : ℝ} (hy : y < upperEnd μ σ (-1)) :
    ppIntensity μ σ (-1) y = σ⁻¹ := by
  rw [intensity_near_end hσ (by norm_num) hy]
  norm_num

/-- For `ξ < -1`, the intensity tends to `+∞` at the upper endpoint. -/
theorem intensity_tendsto_atTop (hσ : 0 < σ) (hξ1 : ξ < -1) :
    Tendsto (ppIntensity μ σ ξ) (𝓝[<] (upperEnd μ σ ξ)) atTop := by
  have hξ : ξ < 0 := by linarith
  have hp : 1 / |ξ| - 1 < 0 := by
    rw [abs_of_neg hξ, sub_neg, div_lt_iff₀ (by linarith)]; linarith
  have h := ((tendsto_rpow_neg_nhdsGT_zero hp).comp (dist_tendsto (μ := μ) hσ hξ)).const_mul_atTop
    (inv_pos.2 hσ)
  exact h.congr' (intensity_eventually hσ hξ)

/-- For `ξ < 0`, the intensity is bounded on a left neighbourhood of the upper endpoint iff
`ξ ≥ -1`. -/
theorem intensity_bdd_iff (hσ : 0 < σ) (hξ : ξ < 0) :
    (∃ C, ∀ y ∈ Ioo (upperEnd μ σ ξ - 1) (upperEnd μ σ ξ), ppIntensity μ σ ξ y ≤ C) ↔
      -1 ≤ ξ := by
  constructor
  · rintro ⟨C, hC⟩
    by_contra h
    push Not at h
    have ht := intensity_tendsto_atTop (μ := μ) hσ h
    have hev : ∀ᶠ y in 𝓝[<] (upperEnd μ σ ξ), C + 1 ≤ ppIntensity μ σ ξ y :=
      ht.eventually (eventually_ge_atTop (C + 1))
    have hin : ∀ᶠ y in 𝓝[<] (upperEnd μ σ ξ), y ∈ Ioo (upperEnd μ σ ξ - 1) (upperEnd μ σ ξ) :=
      Ioo_mem_nhdsLT (by linarith)
    obtain ⟨y, hy1, hy2⟩ := (hev.and hin).exists
    have := hC y hy2
    linarith
  · intro h1
    have hp : 0 ≤ 1 / |ξ| - 1 := by
      rw [abs_of_neg hξ, sub_nonneg, le_div_iff₀ (by linarith)]; linarith
    refine ⟨σ⁻¹ * (|ξ| / σ) ^ (1 / |ξ| - 1), fun y hy => ?_⟩
    rw [intensity_near_end hσ hξ hy.2]
    have hz0 : 0 ≤ (|ξ| / σ) * (upperEnd μ σ ξ - y) := (dist_pos hσ hξ hy.2).le
    have hz1 : (|ξ| / σ) * (upperEnd μ σ ξ - y) ≤ |ξ| / σ := by
      have : upperEnd μ σ ξ - y ≤ 1 := by linarith [hy.1]
      have hc : 0 ≤ |ξ| / σ := div_nonneg (abs_nonneg _) hσ.le
      nlinarith
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz0 hz1 hp) (inv_nonneg.2 hσ.le)

/-! ### The Fisher information integral -/

/-- The derivative in `μ` of the exceedance term `-log σ - (1/ξ + 1) log z` is
`(1 + ξ)/(σ z)`. -/
theorem score_mu (hσ : 0 < σ) (hξ : ξ ≠ 0) {y : ℝ} (hq : 0 < ppBracket μ σ ξ y) :
    HasDerivAt (fun m => -Real.log σ - (1 / ξ + 1) * Real.log (ppBracket m σ ξ y))
      ((1 + ξ) / (σ * ppBracket μ σ ξ y)) μ := by
  have hb : HasDerivAt (fun m => ppBracket m σ ξ y) (-(ξ / σ)) μ := by
    have h := (((hasDerivAt_id' μ).const_sub y).const_mul ξ).div_const σ |>.const_add 1
    unfold ppBracket
    convert h using 1
    ring
  have hl := (hb.log hq.ne').const_mul (1 / ξ + 1) |>.const_sub (-Real.log σ)
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hq0 : ppBracket μ σ ξ y ≠ 0 := hq.ne'
  convert hl using 1
  field_simp

/-- Squared score times intensity, in the variable `z > 0`:
`((1 + ξ)/(σ z))² · σ⁻¹ z^{1/|ξ| - 1} = (1 + ξ)²/σ³ · z^{1/|ξ| - 3}`. -/
theorem fisher_integrand_eq (hσ : 0 < σ) {z : ℝ} (hz : 0 < z) :
    ((1 + ξ) / (σ * z)) ^ 2 * (σ⁻¹ * z ^ (1 / |ξ| - 1)) =
      (1 + ξ) ^ 2 / σ ^ 3 * z ^ (1 / |ξ| - 3) := by
  have e : z ^ (1 / |ξ| - 3) = z ^ (1 / |ξ| - 1) / z ^ 2 := by
    rw [show 1 / |ξ| - 3 = (1 / |ξ| - 1) - 2 by ring, Real.rpow_sub hz, Real.rpow_two]
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hz0 : z ≠ 0 := hz.ne'
  rw [e]
  field_simp

/-- For `ξ < 0`, `∫_0^1 z^{1/|ξ| - 3} dz < ∞` iff `ξ > -1/2`. -/
theorem fisher_integrable_iff (hξ : ξ < 0) :
    IntegrableOn (fun z : ℝ => z ^ (1 / |ξ| - 3)) (Ioo 0 1) ↔ -1 / 2 < ξ := by
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one, abs_of_neg hξ]
  have hpos : 0 < -ξ := by linarith
  constructor
  · intro h
    have h2 : 2 < 1 / -ξ := by linarith
    rw [lt_div_iff₀ hpos] at h2
    linarith
  · intro h
    have h2 : 2 < 1 / -ξ := by rw [lt_div_iff₀ hpos]; linarith
    linarith

/-- The same equivalence for squared score times intensity, assuming `ξ ≠ -1` so that the
factor `(1 + ξ)²` is nonzero. -/
theorem fisher_mu_integrable_iff (hσ : 0 < σ) (hξ : ξ < 0) (hξ1 : ξ ≠ -1) :
    IntegrableOn (fun z : ℝ => ((1 + ξ) / (σ * z)) ^ 2 * (σ⁻¹ * z ^ (1 / |ξ| - 1)))
      (Ioo 0 1) ↔ -1 / 2 < ξ := by
  rw [← fisher_integrable_iff hξ]
  have hcongr : EqOn (fun z : ℝ => ((1 + ξ) / (σ * z)) ^ 2 * (σ⁻¹ * z ^ (1 / |ξ| - 1)))
      (fun z => (1 + ξ) ^ 2 / σ ^ 3 * z ^ (1 / |ξ| - 3)) (Ioo 0 1) :=
    fun z hz => fisher_integrand_eq hσ hz.1
  rw [integrableOn_congr_fun hcongr measurableSet_Ioo]
  have hc : (1 + ξ) ^ 2 / σ ^ 3 ≠ 0 := by
    have : 1 + ξ ≠ 0 := fun h => hξ1 (by linarith)
    exact div_ne_zero (pow_ne_zero _ this) (pow_ne_zero _ hσ.ne')
  exact integrable_const_mul_iff (IsUnit.mk0 _ hc) _

/-- For `-1/2 < ξ < 0`, `∫_0^1 z^{1/|ξ| - 3} dz = |ξ|/(1 - 2|ξ|)`. -/
theorem fisher_integral_value (hξ : ξ < 0) (h : -1 / 2 < ξ) :
    ∫ z in (0 : ℝ)..1, z ^ (1 / |ξ| - 3) = |ξ| / (1 - 2 * |ξ|) := by
  have hr : -1 < 1 / |ξ| - 3 := by
    rw [abs_of_neg hξ]
    have hpos : 0 < -ξ := by linarith
    have h2 : 2 < 1 / -ξ := by rw [lt_div_iff₀ hpos]; linarith
    linarith
  rw [integral_rpow (Or.inl hr)]
  have hne : 1 / |ξ| - 3 + 1 ≠ 0 := by linarith
  rw [Real.one_rpow, Real.zero_rpow hne]
  have ha : 0 < |ξ| := abs_pos.2 hξ.ne
  have key : 1 / |ξ| - 3 + 1 = (1 - 2 * |ξ|) / |ξ| := by
    field_simp
    ring
  rw [key, sub_zero, one_div_div]

/-- At `ξ = -1/2` the exponent is `-1`, and `∫_ε^1 z^{-1} dz = -log ε → +∞` as `ε → 0⁺`. -/
theorem fisher_log_divergence :
    (∀ ε, 0 < ε → ∫ z in ε..1, z ^ (1 / |(-1 / 2 : ℝ)| - 3) = -Real.log ε) ∧
    Tendsto (fun ε => -Real.log ε) (𝓝[>] 0) atTop := by
  have he : (1 / |(-1 / 2 : ℝ)| - 3) = -1 := by norm_num [abs_of_neg]
  refine ⟨fun ε hε => ?_, ?_⟩
  · rw [he]
    have : ∫ z in ε..1, z ^ (-1 : ℝ) = ∫ z in ε..1, z⁻¹ := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      have hz0 : 0 < z := by
        rcases Set.mem_uIcc.1 hz with h | h <;> linarith [h.1]
      exact Real.rpow_neg_one z
    rw [this, integral_inv_of_pos hε zero_lt_one, Real.log_div one_ne_zero hε.ne',
      Real.log_one, zero_sub]
  · exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

/-! ### The box constraint -/

/-- An affine function is `≥ c` on an interval iff it is `≥ c` at both endpoints. -/
theorem affine_bound_iff_Icc {ξ0 ξ1 a b c : ℝ} :
    (∀ τ ∈ Icc a b, c ≤ ξ0 + ξ1 * τ) ↔
      (a ≤ b → c ≤ ξ0 + ξ1 * a ∧ c ≤ ξ0 + ξ1 * b) := by
  constructor
  · intro h hab
    exact ⟨h a ⟨le_rfl, hab⟩, h b ⟨hab, le_rfl⟩⟩
  · intro h τ hτ
    obtain ⟨ha, hb⟩ := h (hτ.1.trans hτ.2)
    rcases le_total 0 ξ1 with h1 | h1
    · nlinarith [mul_nonneg h1 (sub_nonneg.2 hτ.1)]
    · nlinarith [mul_nonneg (neg_nonneg.2 h1) (sub_nonneg.2 hτ.2)]

/-- `ξ_0 + ξ_1 τ ≥ c` for all `τ` in a finite set iff it holds at the minimum and the
maximum of the set. -/
theorem affine_bound_iff_ends (T : Finset ℝ) (hT : T.Nonempty) {ξ0 ξ1 c : ℝ} :
    (∀ τ ∈ T, c ≤ ξ0 + ξ1 * τ) ↔
      (c ≤ ξ0 + ξ1 * T.min' hT ∧ c ≤ ξ0 + ξ1 * T.max' hT) := by
  constructor
  · intro h
    exact ⟨h _ (T.min'_mem hT), h _ (T.max'_mem hT)⟩
  · intro h τ hτ
    exact (affine_bound_iff_Icc.2 (fun _ => h)) τ ⟨T.min'_le τ hτ, T.le_max' τ hτ⟩

/-- For `τ_min < τ_max`, `ζ_1 = ξ_0 + ξ_1 τ_min` and `ζ_2 = ξ_0 + ξ_1 τ_max` iff
`ξ_1 = (ζ_2 - ζ_1)/(τ_max - τ_min)` and `ξ_0 = ζ_1 - ξ_1 τ_min`. -/
theorem zeta_inverse {τmin τmax ξ0 ξ1 ζ1 ζ2 : ℝ} (h : τmin < τmax) :
    (ζ1 = ξ0 + ξ1 * τmin ∧ ζ2 = ξ0 + ξ1 * τmax) ↔
      (ξ1 = (ζ2 - ζ1) / (τmax - τmin) ∧ ξ0 = ζ1 - ξ1 * τmin) := by
  have hd : τmax - τmin ≠ 0 := sub_ne_zero.2 h.ne'
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, by rw [h1]; ring⟩
    rw [eq_div_iff hd, h1, h2]; ring
  · rintro ⟨h1, h2⟩
    have h1' : ξ1 * (τmax - τmin) = ζ2 - ζ1 := by rw [h1]; field_simp
    constructor
    · rw [h2]; ring
    · rw [h2]; linarith

/-- If `ξ_0 + ξ_1 τ_min = -1/2 < ξ_0 + ξ_1 τ_max`, then `ξ_0 + ξ_1 τ > -1/2` for all
`τ ∈ (τ_min, τ_max]`. -/
theorem active_at_start_only {τmin τmax ξ0 ξ1 : ℝ} (h : τmin < τmax)
    (h1 : ξ0 + ξ1 * τmin = -1 / 2) (h2 : -1 / 2 < ξ0 + ξ1 * τmax) :
    ∀ τ ∈ Ioc τmin τmax, -1 / 2 < ξ0 + ξ1 * τ := by
  intro τ hτ
  have hξ1 : 0 < ξ1 := by
    by_contra hc
    push Not at hc
    nlinarith
  nlinarith [mul_pos hξ1 (sub_pos.2 hτ.1)]

/-- Example: `τ ∈ [0, 1]` and `ζ = (-0.5, -0.3)` give `ξ_0 = -0.5` and `ξ_1 = 0.2`. -/
example : ((-0.3 : ℝ) - (-0.5)) / (1 - 0) = 0.2 ∧ (-0.5 : ℝ) - 0.2 * 0 = -0.5 := by
  norm_num

end ShapeBound
end MargEVT

#print axioms MargEVT.ShapeBound.intensity_near_end
#print axioms MargEVT.ShapeBound.intensity_tendsto_zero
#print axioms MargEVT.ShapeBound.intensity_const
#print axioms MargEVT.ShapeBound.intensity_tendsto_atTop
#print axioms MargEVT.ShapeBound.intensity_bdd_iff
#print axioms MargEVT.ShapeBound.score_mu
#print axioms MargEVT.ShapeBound.fisher_integrand_eq
#print axioms MargEVT.ShapeBound.fisher_integrable_iff
#print axioms MargEVT.ShapeBound.fisher_mu_integrable_iff
#print axioms MargEVT.ShapeBound.fisher_integral_value
#print axioms MargEVT.ShapeBound.fisher_log_divergence
#print axioms MargEVT.ShapeBound.affine_bound_iff_ends
#print axioms MargEVT.ShapeBound.zeta_inverse
#print axioms MargEVT.ShapeBound.active_at_start_only
