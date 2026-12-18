/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import Mathlib

/-!
# Mean residual life of the GPD

For `β > 0` and `ξ < 1`, the GPD survival integral `∫₀^{x₊} (1 + ξx/β)^{-1/ξ} dx` equals
`β/(1 - ξ)`, for `0 < ξ < 1` (`gpd_mean_pos`), `ξ < 0` (`gpd_mean_neg`) and `ξ = 0`
(`gpd_mean_zero`); the proof uses the fundamental theorem of calculus with the primitive
`-β/(1-ξ) · (1 + ξx/β)^{1 - 1/ξ}`. With `β(u) = σ + ξ(u - μ)`, the mean excess `β(u)/(1 - ξ)` is
affine in `u` (`mrl_affine`). This is the mean residual life plot used for threshold choice in
the dissertation, Chapter 3. The identity `E[X] = ∫ P(X > x) dx` is not restated here, and the
divergent case `ξ ≥ 1` is not treated. The invariance of the modified scale is in
`ModifiedScale` (`beta_star_const`).
-/

open MeasureTheory Filter Topology Set Real intervalIntegral

namespace MargEVT
namespace MRL

variable {β ξ : ℝ}

/-- The GPD base `s(x) = 1 + ξx/β`. -/
noncomputable def sB (β ξ x : ℝ) : ℝ := 1 + ξ * x / β

/-- A primitive of the survival function: `-β/(1-ξ) · s^{1 - 1/ξ}`. -/
noncomputable def prim (β ξ x : ℝ) : ℝ := -β / (1 - ξ) * sB β ξ x ^ (1 - 1 / ξ)

lemma sB_hasDerivAt (β ξ x : ℝ) : HasDerivAt (sB β ξ) (ξ / β) x := by
  have h : HasDerivAt (fun y => 1 + ξ * y / β) (ξ / β) x := by
    simpa using (((hasDerivAt_id x).const_mul ξ).div_const β).const_add 1
  exact h

/-- The derivative of `prim` is the survival function where the base is positive. -/
lemma prim_hasDerivAt (hβ : 0 < β) (hξ0 : ξ ≠ 0) (hξ1 : ξ ≠ 1) {x : ℝ} (hs : 0 < sB β ξ x) :
    HasDerivAt (prim β ξ) (sB β ξ x ^ (-1 / ξ)) x := by
  have h := ((sB_hasDerivAt β ξ x).rpow_const (p := 1 - 1 / ξ) (Or.inl hs.ne')).const_mul
    (-β / (1 - ξ))
  have hexp : 1 - 1 / ξ - 1 = -1 / ξ := by ring
  rw [hexp] at h
  have hp : prim β ξ = fun y => -β / (1 - ξ) * sB β ξ y ^ (1 - 1 / ξ) := rfl
  rw [hp]
  convert h using 1
  have h1ξ : 1 - ξ ≠ 0 := sub_ne_zero.2 (Ne.symm hξ1)
  field_simp
  ring

/-- For `0 < ξ < 1`, `∫₀^∞ (1 + ξx/β)^{-1/ξ} dx = β/(1 - ξ)`. -/
theorem gpd_mean_pos (hβ : 0 < β) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∫ x in Ioi (0 : ℝ), sB β ξ x ^ (-1 / ξ) = β / (1 - ξ) := by
  have hs : ∀ x ∈ Ici (0 : ℝ), 0 < sB β ξ x := fun x hx => by
    have hx0 : (0 : ℝ) ≤ x := hx
    unfold sB; have : 0 ≤ ξ * x / β := by positivity
    linarith
  -- the primitive tends to 0 at infinity
  have hlim : Tendsto (prim β ξ) atTop (𝓝 0) := by
    have hsT : Tendsto (sB β ξ) atTop atTop := by
      unfold sB
      have : Tendsto (fun x : ℝ => ξ / β * x) atTop atTop :=
        tendsto_id.const_mul_atTop (div_pos hξ0 hβ)
      exact tendsto_atTop_add_const_left _ 1 (this.congr (fun x => by ring))
    have hy : 0 < 1 / ξ - 1 := by
      rw [sub_pos, lt_div_iff₀ hξ0]; linarith
    have hp := (tendsto_rpow_neg_atTop hy).comp hsT
    have : Tendsto (fun x => -β / (1 - ξ) * (sB β ξ x) ^ (-(1 / ξ - 1))) atTop
        (𝓝 (-β / (1 - ξ) * 0)) := hp.const_mul _
    rw [mul_zero] at this
    refine this.congr (fun x => ?_)
    unfold prim; congr 2; ring
  rw [integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun x hx => prim_hasDerivAt hβ hξ0.ne' hξ1.ne (hs x hx))
    (fun x hx => (rpow_pos_of_pos (hs x (mem_Ici.2 (le_of_lt hx))) _).le) hlim]
  simp [prim, sB]
  ring

/-- For `ξ < 0`, `∫₀^{-β/ξ} (1 + ξx/β)^{-1/ξ} dx = β/(1 - ξ)`. -/
theorem gpd_mean_neg (hβ : 0 < β) (hξ : ξ < 0) :
    ∫ x in (0 : ℝ)..(-β / ξ), sB β ξ x ^ (-1 / ξ) = β / (1 - ξ) := by
  have hend : 0 ≤ -β / ξ := div_nonneg_of_nonpos (by linarith) hξ.le
  have hsend : sB β ξ (-β / ξ) = 0 := by
    unfold sB; rw [show ξ * (-β / ξ) / β = -1 by field_simp; rw [div_self hξ.ne]]; ring
  have hs_nonneg : ∀ x ∈ Icc (0 : ℝ) (-β / ξ), 0 ≤ sB β ξ x := fun x hx => by
    unfold sB
    have h2 : x ≤ -β / ξ := hx.2
    rw [le_div_iff_of_neg hξ] at h2
    have : ξ * x / β ≥ -1 := by
      rw [ge_iff_le, le_div_iff₀ hβ]; linarith
    linarith
  have hs_pos : ∀ x ∈ Ioo (0 : ℝ) (-β / ξ), 0 < sB β ξ x := fun x hx => by
    unfold sB
    have h2 : x < -β / ξ := hx.2
    rw [lt_div_iff_of_neg hξ] at h2
    have : ξ * x / β > -1 := by
      rw [gt_iff_lt, lt_div_iff₀ hβ]; linarith
    linarith
  have hp1 : 0 < 1 - 1 / ξ := by
    have : 1 / ξ < 0 := one_div_neg.2 hξ
    linarith
  have hp2 : 0 < -1 / ξ := by
    rw [neg_div]; exact neg_pos.2 (one_div_neg.2 hξ)
  have hcontS : Continuous (sB β ξ) := by unfold sB; fun_prop
  have hcont : ContinuousOn (prim β ξ) (Icc 0 (-β / ξ)) := by
    unfold prim
    apply ContinuousOn.mul continuousOn_const
    exact fun x _ => ((Real.continuousAt_rpow_const _ _ (Or.inr hp1.le)).comp
      hcontS.continuousAt).continuousWithinAt
  have hint : IntervalIntegrable (fun x => sB β ξ x ^ (-1 / ξ)) volume 0 (-β / ξ) := by
    apply ContinuousOn.intervalIntegrable
    exact fun x _ => ((Real.continuousAt_rpow_const _ _ (Or.inr hp2.le)).comp
      hcontS.continuousAt).continuousWithinAt
  rw [integral_eq_sub_of_hasDerivAt_of_le hend hcont
    (fun x hx => prim_hasDerivAt hβ hξ.ne (by linarith) (hs_pos x hx)) hint]
  have hE : prim β ξ (-β / ξ) = 0 := by
    unfold prim; rw [hsend, zero_rpow hp1.ne', mul_zero]
  have h0 : prim β ξ 0 = -β / (1 - ξ) := by
    unfold prim sB; simp
  rw [hE, h0]
  ring

/-- For `ξ = 0`, `∫₀^∞ e^{-x/β} dx = β`. -/
theorem gpd_mean_zero (hβ : 0 < β) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-x / β) = β := by
  have hd : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun x => -β * Real.exp (-x / β)) (Real.exp (-x / β)) x := fun x _ => by
    have h1 : HasDerivAt (fun y => -y / β) (-1 / β) x := by
      simpa using (hasDerivAt_id x).neg.div_const β
    have h := (h1.exp).const_mul (-β)
    convert h using 1
    field_simp
  have hlim : Tendsto (fun x => -β * Real.exp (-x / β)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x / β) atTop atTop :=
      tendsto_id.atTop_div_const hβ
    have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    have h3 := h2.const_mul (-β)
    rw [mul_zero] at h3
    refine h3.congr (fun x => ?_)
    simp [Function.comp, neg_div]
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun x _ => (Real.exp_pos _).le) hlim]
  simp

/-! ## The MRL line -/

/-- `β(u)/(1-ξ)` is affine in `u`, with slope `ξ/(1-ξ)`. -/
theorem mrl_affine {μ σ u : ℝ} (hξ : ξ < 1) :
    (σ + ξ * (u - μ)) / (1 - ξ) = (σ - ξ * μ) / (1 - ξ) + ξ / (1 - ξ) * u := by
  have : 1 - ξ ≠ 0 := by linarith
  field_simp
  ring

/-- With `μ = 40`, `σ = 10`, `ξ = 0.2`, the mean excess is `15` at `u = 50` and `17.5` at
`u = 60`. -/
theorem mrl_example :
    ((10 : ℝ) + 0.2 * (50 - 40)) / (1 - 0.2) = 15 ∧
    ((10 : ℝ) + 0.2 * (60 - 40)) / (1 - 0.2) = 17.5 := by
  constructor <;> norm_num

end MRL
end MargEVT
