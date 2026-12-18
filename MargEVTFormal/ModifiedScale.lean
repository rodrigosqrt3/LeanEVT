/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import Mathlib

/-!
# Threshold invariance of the modified scale

With the GPD scale β(u) = σ + ξ(u − μ) induced at threshold u by the point process
parameters (μ, σ, ξ), the modified scale β*(u) = β(u) − ξu equals σ − ξμ and so does not
depend on u (`beta_star_const`; a proposition in the dissertation, Chapter 3). We also
prove threshold stability of the GPD: if the excess over u is GPD(β, ξ), the excess over
u + d is GPD(β + ξd, ξ) (`gpdSurv_threshold_stable`), and in terms of the point process
parameters the new scale is β(v) (`gpdScale_threshold_stable`).

That the point process induces the scale σ + ξ(u − μ) at u is proved in
`PPEquivalence`, which imports this file.
-/

open Real

namespace MargEVT

/-- Survival function of the GPD with shape `ξ` and scale `β`:
`[1 + ξ y / β]₊^(-1/ξ)` if `ξ ≠ 0`, and `exp(-y/β)` if `ξ = 0`.

In Lean `0 ^ r = 0` for `r ≠ 0`. For `ξ < 0` this gives survival zero above the endpoint
`-β/ξ`. For `ξ > 0` the bracket vanishes only for `y < 0`, which is not used below. -/
noncomputable def gpdSurv (ξ β y : ℝ) : ℝ :=
  if ξ = 0 then exp (-(y / β)) else (max (1 + ξ * y / β) 0) ^ (-1 / ξ)

/-- GPD scale at threshold `u` induced by the parameters `(μ, σ, ξ)` of the stationary
point process. -/
def gpdScale (μ σ ξ u : ℝ) : ℝ := σ + ξ * (u - μ)

/-- Modified scale `β*(u) = β(u) - ξ u`. -/
def modScale (μ σ ξ u : ℝ) : ℝ := gpdScale μ σ ξ u - ξ * u

/-- The modified scale does not depend on the threshold: `β*(u) = σ - ξ μ`. -/
theorem beta_star_const (μ σ ξ u : ℝ) : modScale μ σ ξ u = σ - ξ * μ := by
  unfold modScale gpdScale
  ring

/-- `β*(u) = β*(v)` for any two thresholds. -/
theorem beta_star_indep (μ σ ξ u v : ℝ) : modScale μ σ ξ u = modScale μ σ ξ v := by
  rw [beta_star_const, beta_star_const]

/-- `β(v) = β(u) + ξ (v - u)`. -/
theorem gpdScale_shift (μ σ ξ u v : ℝ) :
    gpdScale μ σ ξ v = gpdScale μ σ ξ u + ξ * (v - u) := by
  unfold gpdScale
  ring

/-- The identity behind threshold stability, for any real `d` with `1 + ξ d/β > 0` and
any `y`. This form is used in `PPEquivalence`, where `d = u - μ` may be negative. -/
theorem gpdSurv_ratio {ξ β d y : ℝ} (hβ : 0 < β) (hsupp : 0 < 1 + ξ * d / β) :
    gpdSurv ξ β (d + y) / gpdSurv ξ β d = gpdSurv ξ (β + ξ * d) y := by
  unfold gpdSurv
  have hβ0 : β ≠ 0 := hβ.ne'
  by_cases hξ : ξ = 0
  · rw [if_pos hξ, if_pos hξ, if_pos hξ, hξ, zero_mul, add_zero, ← Real.exp_sub]
    congr 1
    ring
  · rw [if_neg hξ, if_neg hξ, if_neg hξ]
    have hβa : β + ξ * d = β * (1 + ξ * d / β) := by
      field_simp <;> ring
    have hβ' : 0 < β + ξ * d := by
      rw [hβa]; exact mul_pos hβ hsupp
    have hβ'0 : β + ξ * d ≠ 0 := hβ'.ne'
    -- factor 1 + ξ(d+y)/β = (1 + ξ d/β) * (1 + ξ y / (β + ξ d))
    have hfac : 1 + ξ * (d + y) / β = (1 + ξ * d / β) * (1 + ξ * y / (β + ξ * d)) := by
      field_simp <;> ring
    have hmax : max (1 + ξ * (d + y) / β) 0
        = (1 + ξ * d / β) * max (1 + ξ * y / (β + ξ * d)) 0 := by
      rw [hfac]
      rcases le_total (1 + ξ * y / (β + ξ * d)) 0 with h | h
      · rw [max_eq_right h, mul_zero, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hsupp.le h)]
      · rw [max_eq_left h, max_eq_left (mul_nonneg hsupp.le h)]
    rw [hmax, max_eq_left hsupp.le, Real.mul_rpow hsupp.le (le_max_right _ _)]
    have hpos : (1 + ξ * d / β) ^ (-1 / ξ) ≠ 0 := (Real.rpow_pos_of_pos hsupp _).ne'
    rw [mul_div_cancel_left₀ _ hpos]

/-- Threshold stability of the GPD: for `β > 0`, `d ≥ 0` with `1 + ξ d / β > 0` and
`y ≥ 0`, `gpdSurv ξ β (d + y) / gpdSurv ξ β d = gpdSurv ξ (β + ξ d) y`. The hypotheses on
`d` and `y` are not needed for the identity itself (`gpdSurv_ratio`). -/
theorem gpdSurv_threshold_stable {ξ β d y : ℝ} (hβ : 0 < β) (_hd : 0 ≤ d)
    (hsupp : 0 < 1 + ξ * d / β) (_hy : 0 ≤ y) :
    gpdSurv ξ β (d + y) / gpdSurv ξ β d = gpdSurv ξ (β + ξ * d) y :=
  gpdSurv_ratio hβ hsupp

/-- Threshold stability in terms of the point process parameters: if `β(u) > 0`,
`v ≥ u` and `β(v) > 0`, the excess over `v` is GPD(β(v), ξ). -/
theorem gpdScale_threshold_stable {μ σ ξ u v y : ℝ}
    (hβu : 0 < gpdScale μ σ ξ u) (huv : u ≤ v) (hβv : 0 < gpdScale μ σ ξ v)
    (hy : 0 ≤ y) :
    gpdSurv ξ (gpdScale μ σ ξ u) (v - u + y) / gpdSurv ξ (gpdScale μ σ ξ u) (v - u)
      = gpdSurv ξ (gpdScale μ σ ξ v) y := by
  have hsupp : 0 < 1 + ξ * (v - u) / gpdScale μ σ ξ u := by
    have h0 : gpdScale μ σ ξ u ≠ 0 := hβu.ne'
    have : 1 + ξ * (v - u) / gpdScale μ σ ξ u
        = gpdScale μ σ ξ v / gpdScale μ σ ξ u := by
      rw [gpdScale_shift μ σ ξ u v]
      field_simp <;> ring
    rw [this]; exact div_pos hβv hβu
  rw [gpdSurv_threshold_stable hβu (sub_nonneg.2 huv) hsupp hy, gpdScale_shift μ σ ξ u v]

end MargEVT

#print axioms MargEVT.beta_star_const
#print axioms MargEVT.gpdSurv_threshold_stable
#print axioms MargEVT.gpdScale_threshold_stable
