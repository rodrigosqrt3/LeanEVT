/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import Mathlib.Probability.CondVar
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Parametric bootstrap: excess simulation and total variance

Two facts used by the parametric bootstrap in the dissertation, Chapter 3.

First, the simulated excess `e = β (U^{-ξ} - 1)/ξ` (or `e = -β log U` for `ξ = 0`), with
`β > 0` and `0 < U < 1`, lies in the support of the GPD and satisfies `S(e) = U` for the GPD
survival function `S(e) = (1 + ξ e/β)^{-1/ξ}` (`gpd_sample_surv`, `gumbel_sample_surv`). The
`ξ ≠ 0` formula converges to the `ξ = 0` one as `ξ → 0` (`gpd_sample_tendsto_gumbel`).

Second, for `Z` with finite second moment and a sub-σ-algebra `𝓜` (the occurrence pattern
`(m, t)` in the dissertation), `Var Z = E[Var(Z | 𝓜)] + Var(E[Z | 𝓜])` (`total_variance`, from
Mathlib's `integral_condVar_add_variance_condExp`). The second term is nonnegative, so
`E[Var(Z | 𝓜)] ≤ Var Z` (`cond_part_le_total`), and it vanishes if and only if `E[Z | 𝓜]` is
almost surely constant (`occurrence_term_eq_zero_iff`).

The endpoints `U = 0, 1` have probability zero and are excluded.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Real

namespace MargEVT
namespace BootstrapVariance

/-! ## Simulating the excess by inversion -/

/-- Simulated excess for `ξ ≠ 0`: `β (U^{-ξ} - 1)/ξ`. -/
noncomputable def gpdSample (β ξ U : ℝ) : ℝ := β * (U ^ (-ξ) - 1) / ξ

/-- Simulated excess for `ξ = 0`: `-β log U`. -/
noncomputable def gumbelSample (β U : ℝ) : ℝ := -β * Real.log U

/-- GPD survival function for `ξ ≠ 0`: `(1 + ξ e/β)^{-1/ξ}`. -/
noncomputable def gpdSurv (β ξ e : ℝ) : ℝ := (1 + ξ * e / β) ^ (-1 / ξ)

variable {β ξ U : ℝ}

/-- At the simulated point, the base of the survival function is `U^{-ξ}`. -/
theorem gpd_sample_base (hβ : 0 < β) (hξ : ξ ≠ 0) :
    1 + ξ * gpdSample β ξ U / β = U ^ (-ξ) := by
  unfold gpdSample
  field_simp
  ring

/-- The simulated point is in the support: `1 + ξ e/β > 0`. -/
theorem gpd_sample_support (hβ : 0 < β) (hξ : ξ ≠ 0) (hU : 0 < U) :
    0 < 1 + ξ * gpdSample β ξ U / β := by
  rw [gpd_sample_base hβ hξ]
  exact rpow_pos_of_pos hU _

/-- Inversion: `S(e) = U`. -/
theorem gpd_sample_surv (hβ : 0 < β) (hξ : ξ ≠ 0) (hU : 0 < U) :
    gpdSurv β ξ (gpdSample β ξ U) = U := by
  unfold gpdSurv
  rw [gpd_sample_base hβ hξ, ← rpow_mul hU.le]
  have : -ξ * (-1 / ξ) = 1 := by field_simp
  rw [this, rpow_one]

/-- The simulated excess is positive. -/
theorem gpd_sample_pos (hβ : 0 < β) (hξ : ξ ≠ 0) (hU0 : 0 < U) (hU1 : U < 1) :
    0 < gpdSample β ξ U := by
  unfold gpdSample
  rcases lt_or_gt_of_ne hξ with hneg | hpos
  · -- `ξ < 0`: `U^{-ξ} < 1`, negative numerator divided by `ξ < 0`
    have h : U ^ (-ξ) < 1 := rpow_lt_one hU0.le hU1 (by linarith)
    apply div_pos_of_neg_of_neg _ hneg
    exact mul_neg_of_pos_of_neg hβ (by linarith)
  · -- `ξ > 0`: `U^{-ξ} > 1`
    have h : 1 < U ^ (-ξ) := one_lt_rpow_of_pos_of_lt_one_of_neg hU0 hU1 (by linarith)
    exact div_pos (mul_pos hβ (by linarith)) hpos

/-- For `ξ < 0` the simulated excess is below the upper endpoint `β/(-ξ)`. -/
theorem gpd_sample_lt_endpoint (hβ : 0 < β) (hξ : ξ < 0) (hU0 : 0 < U) :
    gpdSample β ξ U < β / (-ξ) := by
  unfold gpdSample
  have h : 0 < U ^ (-ξ) := rpow_pos_of_pos hU0 _
  have hξ' : 0 < -ξ := by linarith
  rw [show β * (U ^ (-ξ) - 1) / ξ = β * (1 - U ^ (-ξ)) / (-ξ) by
        field_simp; ring]
  exact div_lt_div_of_pos_right (by nlinarith) hξ'

/-- Case `ξ = 0`: the simulated excess is positive. -/
theorem gumbel_sample_pos (hβ : 0 < β) (hU0 : 0 < U) (hU1 : U < 1) :
    0 < gumbelSample β U := by
  unfold gumbelSample
  have := Real.log_neg hU0 hU1
  nlinarith

/-- Case `ξ = 0`, inversion: `exp(-e/β) = U`. -/
theorem gumbel_sample_surv (hβ : 0 < β) (hU : 0 < U) :
    Real.exp (-gumbelSample β U / β) = U := by
  unfold gumbelSample
  rw [show -(-β * Real.log U) / β = Real.log U by field_simp]
  exact Real.exp_log hU

/-- `β (U^{-ξ} - 1)/ξ → -β log U` as `ξ → 0`. -/
theorem gpd_sample_tendsto_gumbel (hU : 0 < U) :
    Tendsto (fun ξ => gpdSample β ξ U) (𝓝[≠] 0) (𝓝 (gumbelSample β U)) := by
  -- the derivative of `ξ ↦ U^{-ξ} = exp(-ξ log U)` at `0` is `-log U`
  have hd : HasDerivAt (fun ξ : ℝ => Real.exp (-(ξ * Real.log U))) (-Real.log U) 0 := by
    have h1 : HasDerivAt (fun ξ : ℝ => -(ξ * Real.log U)) (-(1 * Real.log U)) 0 :=
      ((hasDerivAt_id 0).mul_const _).neg
    have h2 := h1.exp
    simpa using h2
  have hs := hd.tendsto_slope_zero
  have heq : ∀ ξ : ℝ, ξ ≠ 0 →
      β * (ξ⁻¹ • (Real.exp (-((0 + ξ) * Real.log U)) - Real.exp (-((0 : ℝ) * Real.log U))))
        = gpdSample β ξ U := by
    intro ξ hξ
    unfold gpdSample
    rw [rpow_def_of_pos hU, smul_eq_mul]
    simp only [zero_add, zero_mul, neg_zero, Real.exp_zero]
    rw [show Real.log U * -ξ = -(ξ * Real.log U) by ring]
    field_simp
  have hlim := hs.const_mul β
  unfold gumbelSample
  rw [show -β * Real.log U = β * -Real.log U by ring]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ξ hξ
  exact heq ξ hξ

/-! ## Total variance decomposition -/

section TotalVariance

variable {Ω : Type*} {m₀ 𝓜 : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
  [IsProbabilityMeasure μ] {Z : Ω → ℝ}

/-- A square-integrable variable has zero variance iff it is almost surely constant. -/
lemma variance_eq_zero_iff_ae_const {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    Var[Y; μ] = 0 ↔ ∃ c : ℝ, Y =ᵐ[μ] fun _ => c := by
  constructor
  · intro h
    exact ⟨μ[Y], ae_eq_integral_of_variance_eq_zero hY h⟩
  · rintro ⟨c, hc⟩
    rw [variance_congr hc, variance_eq_integral aemeasurable_const]
    simp

/-- `Var Z = E[Var(Z | 𝓜)] + Var(E[Z | 𝓜])`. -/
theorem total_variance (h𝓜 : 𝓜 ≤ m₀) (hZ : MemLp Z 2 μ) :
    Var[Z; μ] = μ[Var[Z; μ | 𝓜]] + Var[μ[Z | 𝓜]; μ] :=
  (integral_condVar_add_variance_condExp h𝓜 hZ).symm

omit [IsProbabilityMeasure μ] in
/-- The occurrence term is nonnegative. -/
theorem occurrence_term_nonneg : 0 ≤ Var[μ[Z | 𝓜]; μ] := variance_nonneg _ _

/-- The mean conditional variance is at most the total variance. -/
theorem cond_part_le_total (h𝓜 : 𝓜 ≤ m₀) (hZ : MemLp Z 2 μ) :
    μ[Var[Z; μ | 𝓜]] ≤ Var[Z; μ] := by
  rw [total_variance h𝓜 hZ]
  linarith [occurrence_term_nonneg (μ := μ) (Z := Z) (𝓜 := 𝓜)]

/-- The occurrence term vanishes iff the conditional mean is almost surely constant. -/
theorem occurrence_term_eq_zero_iff (hZ : MemLp Z 2 μ) :
    Var[μ[Z | 𝓜]; μ] = 0 ↔ ∃ c : ℝ, μ[Z | 𝓜] =ᵐ[μ] fun _ => c :=
  variance_eq_zero_iff_ae_const (hZ.condExp one_le_two)

/-- If `E[Z | 𝓜] = c` almost surely, the total variance equals the mean conditional
variance. -/
theorem occurrence_term_const (h𝓜 : 𝓜 ≤ m₀) (hZ : MemLp Z 2 μ) {c : ℝ}
    (hc : μ[Z | 𝓜] =ᵐ[μ] fun _ => c) :
    Var[Z; μ] = μ[Var[Z; μ | 𝓜]] := by
  rw [total_variance h𝓜 hZ, (occurrence_term_eq_zero_iff hZ).2 ⟨c, hc⟩, add_zero]

end TotalVariance

end BootstrapVariance
end MargEVT
