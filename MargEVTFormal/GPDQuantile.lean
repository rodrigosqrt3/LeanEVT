/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import MargEVTFormal.BootstrapVariance
import MargEVTFormal.GEVMaxStable

/-!
# GPD tail quantiles and GEV return levels

With `ζ_u = P(Y > u)`, scale `β > 0`, `ξ ≠ 0` and `0 < p < ζ_u`, the point
`z = u + (β/ξ)[(p/ζ_u)^{-ξ} - 1]` solves `ζ_u [1 + ξ (z-u)/β]^{-1/ξ} = p`, lies above `u`, and is
the unique solution in the support (`quantile_solves`, `quantile_gt`, `quantile_unique`). The
excess `z - u` is `gpdSample β ξ (p/ζ_u)` from `BootstrapVariance` (`quantile_eq_formula`). For
`ξ = 0`, `z = u + β log(ζ_u/p)` is the unique solution and the limit of the general formula
(`quantile_gumbel_solves`, `quantile_gumbel_unique`, `quantile_tendsto_gumbel`).

We also show that for `ξ < 0` the upper endpoint `u - β/ξ` equals the GEV endpoint `μ - σ/ξ`
(`endpoint_coherent`), that for `ξ > 0` the GPD survival function is regularly varying with
index `-1/ξ` (`gpd_regular_variation`), and give the GEV return level `z_T` solving
`G(z_T) = 1 - 1/T` (`gev_return_level`, `gev_return_level_gumbel`). See the dissertation,
Chapter 2.

## References

* S. Coles, *An Introduction to Statistical Modeling of Extreme Values*, 2001, §3.1.3.
-/

open Filter Topology Real

namespace MargEVT
namespace GPDQuantile

open BootstrapVariance

variable {u β ξ ζ p : ℝ}

/-! ## Inversion, `ξ ≠ 0` -/

/-- The quantile excess is `gpdSample` with `U = p/ζ`. -/
theorem quantile_eq_formula :
    u + gpdSample β ξ (p / ζ) = u + β / ξ * ((p / ζ) ^ (-ξ) - 1) := by
  unfold gpdSample; ring

/-- The quantile solves `ζ · S(z - u) = p`. -/
theorem quantile_solves (hβ : 0 < β) (hξ : ξ ≠ 0) (hζ : 0 < ζ) (hp : 0 < p) :
    ζ * gpdSurv β ξ ((u + gpdSample β ξ (p / ζ)) - u) = p := by
  rw [add_sub_cancel_left, gpd_sample_surv hβ hξ (div_pos hp hζ)]
  field_simp

/-- The quantile lies above the threshold. -/
theorem quantile_gt (hβ : 0 < β) (hξ : ξ ≠ 0) (hp : 0 < p) (hpζ : p < ζ) :
    u < u + gpdSample β ξ (p / ζ) := by
  have hζ : 0 < ζ := hp.trans hpζ
  have := gpd_sample_pos hβ hξ (div_pos hp hζ) ((div_lt_one hζ).2 hpζ)
  linarith

/-- Uniqueness: any excess `e` in the support with `ζ · S(e) = p` is given by the
formula. -/
theorem quantile_unique (hβ : 0 < β) (hξ : ξ ≠ 0) (hζ : 0 < ζ) {e : ℝ}
    (hsupp : 0 < 1 + ξ * e / β) (h : ζ * gpdSurv β ξ e = p) :
    e = gpdSample β ξ (p / ζ) := by
  have hS : gpdSurv β ξ e = p / ζ := by
    rw [← h]; field_simp
  unfold gpdSurv at hS
  -- raise both sides to the power `-ξ`
  have hbase : 1 + ξ * e / β = (p / ζ) ^ (-ξ) := by
    rw [← hS, ← rpow_mul hsupp.le]
    have : -1 / ξ * -ξ = 1 := by field_simp
    rw [this, rpow_one]
  unfold gpdSample
  rw [← hbase]
  field_simp
  ring

/-! ## The case `ξ = 0` -/

/-- For `ξ = 0`, `z = u + β log(ζ/p)` solves `ζ e^{-(z-u)/β} = p`. -/
theorem quantile_gumbel_solves (hβ : 0 < β) (hζ : 0 < ζ) (hp : 0 < p) :
    ζ * Real.exp (-((u + β * Real.log (ζ / p)) - u) / β) = p := by
  rw [add_sub_cancel_left, show -(β * Real.log (ζ / p)) / β = Real.log (p / ζ) by
    rw [Real.log_div hζ.ne' hp.ne', Real.log_div hp.ne' hζ.ne']; field_simp; ring]
  rw [Real.exp_log (div_pos hp hζ)]
  field_simp

/-- Uniqueness for `ξ = 0`. -/
theorem quantile_gumbel_unique (hβ : 0 < β) (hζ : 0 < ζ) (hp : 0 < p) {e : ℝ}
    (h : ζ * Real.exp (-e / β) = p) : e = β * Real.log (ζ / p) := by
  have h1 : Real.exp (-e / β) = p / ζ := by rw [← h]; field_simp
  have h2 : -e / β = Real.log (p / ζ) := by
    rw [← h1, Real.log_exp]
  rw [Real.log_div hp.ne' hζ.ne'] at h2
  rw [Real.log_div hζ.ne' hp.ne']
  field_simp at h2
  linarith

/-- As `ξ → 0`, the quantile converges to `u + β log(ζ_u/p)`. -/
theorem quantile_tendsto_gumbel (hζ : 0 < ζ) (hp : 0 < p) :
    Tendsto (fun ξ => u + gpdSample β ξ (p / ζ)) (𝓝[≠] 0)
      (𝓝 (u + β * Real.log (ζ / p))) := by
  have h := (gpd_sample_tendsto_gumbel (β := β) (div_pos hp hζ)).const_add u
  have hg : gumbelSample β (p / ζ) = β * Real.log (ζ / p) := by
    unfold gumbelSample
    rw [Real.log_div hp.ne' hζ.ne', Real.log_div hζ.ne' hp.ne']; ring
  rwa [hg] at h

/-! ## Tail classes -/

/-- For `ξ < 0`, the endpoint `u - β/ξ` of the excess model with `β = σ + ξ(u - μ)` is the
GEV endpoint `μ - σ/ξ`, for every `u`. -/
theorem endpoint_coherent {μ σ : ℝ} (hξ : ξ ≠ 0) :
    u - (σ + ξ * (u - μ)) / ξ = μ - σ / ξ := by
  field_simp; ring

/-- For `ξ > 0`, the GPD survival function is regularly varying with index `-1/ξ`:
`S(tx)/S(t) → x^{-1/ξ}` as `t → ∞`. -/
theorem gpd_regular_variation (hβ : 0 < β) (hξ : 0 < ξ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t => gpdSurv β ξ (t * x) / gpdSurv β ξ t) atTop (𝓝 (x ^ (-1 / ξ))) := by
  -- the ratio of the bases tends to `x`
  have hc : 0 < ξ / β := div_pos hξ hβ
  have hinner : Tendsto (fun t : ℝ => (t⁻¹ + ξ / β * x) / (t⁻¹ + ξ / β)) atTop
      (𝓝 ((0 + ξ / β * x) / (0 + ξ / β))) := by
    apply Tendsto.div _ _ (by positivity)
    · exact tendsto_inv_atTop_zero.add tendsto_const_nhds
    · exact tendsto_inv_atTop_zero.add tendsto_const_nhds
  have hlim : (0 + ξ / β * x) / (0 + ξ / β) = x := by field_simp; ring
  rw [hlim] at hinner
  have hcont := (Real.continuousAt_rpow_const x (-1 / ξ) (Or.inl hx.ne')).tendsto.comp hinner
  refine hcont.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hA : 0 < 1 + ξ * (t * x) / β := by positivity
  have hB : 0 < 1 + ξ * t / β := by positivity
  simp only [Function.comp, gpdSurv]
  rw [← Real.div_rpow hA.le hB.le]
  congr 1
  field_simp

/-! ## GEV return level -/

/-- For `ξ ≠ 0`, `z_T = μ + (σ/ξ)[(-log(1 - 1/T))^{-ξ} - 1]` solves `G(z_T) = 1 - 1/T`. -/
theorem gev_return_level {μ σ T : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0) (hT : 1 < T) :
    GEVMaxStable.gevCDF μ σ ξ (μ + σ / ξ * ((-Real.log (1 - 1 / T)) ^ (-ξ) - 1))
      = 1 - 1 / T := by
  have hq0 : 0 < 1 - 1 / T := by
    have : 1 / T < 1 := (div_lt_one (by linarith)).2 hT
    linarith
  have hq1 : 1 - 1 / T < 1 := by
    have : 0 < 1 / T := by positivity
    linarith
  set y := -Real.log (1 - 1 / T) with hy
  have hy0 : 0 < y := by
    have := Real.log_neg hq0 hq1
    linarith
  have hbase : 1 + ξ * ((μ + σ / ξ * (y ^ (-ξ) - 1) - μ) / σ) = y ^ (-ξ) := by
    field_simp; ring
  unfold GEVMaxStable.gevCDF
  have hpos : 0 < y ^ (-ξ) := rpow_pos_of_pos hy0 _
  simp only [hξ, hbase, hpos, ↓reduceIte]
  rw [← rpow_mul hy0.le]
  have : -ξ * (-1 / ξ) = 1 := by field_simp
  rw [this, rpow_one, hy, neg_neg, Real.exp_log hq0]

/-- For `ξ = 0`, `z_T = μ - σ log(-log(1 - 1/T))`. -/
theorem gev_return_level_gumbel {μ σ T : ℝ} (hσ : 0 < σ) (hT : 1 < T) :
    GEVMaxStable.gevCDF μ σ 0 (μ - σ * Real.log (-Real.log (1 - 1 / T))) = 1 - 1 / T := by
  have hq0 : 0 < 1 - 1 / T := by
    have : 1 / T < 1 := (div_lt_one (by linarith)).2 hT
    linarith
  have hq1 : 1 - 1 / T < 1 := by
    have : 0 < 1 / T := by positivity
    linarith
  have hy0 : 0 < -Real.log (1 - 1 / T) := by
    have := Real.log_neg hq0 hq1
    linarith
  unfold GEVMaxStable.gevCDF
  simp only [↓reduceIte]
  have : -((μ - σ * Real.log (-Real.log (1 - 1 / T)) - μ) / σ)
      = Real.log (-Real.log (1 - 1 / T)) := by
    field_simp; ring
  rw [this, Real.exp_log hy0, neg_neg, Real.exp_log hq0]

end GPDQuantile
end MargEVT
