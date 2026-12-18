/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import Mathlib

/-!
# From the GEV tail to the GPD

The algebraic step of the remark on the asymptotic connection between the GEV and the GPD
(the dissertation, Chapter 2). If the tail has exactly the form
`1 - F(x) = c [1 + ξ (x - μ)/σ]^{-1/ξ}` for some constant `c ≠ 0`, then the excess over `u`
is GPD with scale `β(u) = σ + ξ (u - μ)` and the same `ξ` (`excess_gpd`); for `ξ = 0`, an
exponential tail gives exponential excesses with scale `σ` (`excess_gpd_gumbel`). `β(u) > 0`
whenever `u` is inside the support (`beta_pos`).

The hypotheses `1 + ξ (u - μ)/σ > 0` and `1 + ξ (u + y - μ)/σ ≥ 0` keep `u` and `u + y` in
the support, so the positive part `[·]_+` is not needed.

## Not formalized

The approximations `F^n ≈ G` and `log F(x) ≈ -(1 - F(x))` that lead to the tail form; these
are the content of the Pickands–Balkema–de Haan theorem (see `PBdH`).
-/

open Real

namespace MargEVT
namespace GEVtoGPD

variable {μ σ ξ u y c : ℝ}

/-- The GPD scale `β(u) = σ + ξ (u - μ) = σ [1 + ξ (u - μ)/σ]` is positive when the
threshold is inside the support. -/
theorem beta_pos (hσ : 0 < σ) (hu : 0 < 1 + ξ * ((u - μ) / σ)) : 0 < σ + ξ * (u - μ) := by
  have : σ + ξ * (u - μ) = σ * (1 + ξ * ((u - μ) / σ)) := by
    field_simp
  rw [this]
  exact mul_pos hσ hu

/-- If `1 - F(x) = c [1 + ξ(x - μ)/σ]^{-1/ξ}`, then
`(1 - F(u + y))/(1 - F(u)) = [1 + ξ y / β(u)]^{-1/ξ}` with `β(u) = σ + ξ(u - μ)`. -/
theorem excess_gpd (hσ : 0 < σ) (hc : c ≠ 0) (S : ℝ → ℝ)
    (hS : ∀ x, S x = c * (1 + ξ * ((x - μ) / σ)) ^ (-1 / ξ))
    (hu : 0 < 1 + ξ * ((u - μ) / σ)) (huy : 0 ≤ 1 + ξ * ((u + y - μ) / σ)) :
    S (u + y) / S u = (1 + ξ * (y / (σ + ξ * (u - μ)))) ^ (-1 / ξ) := by
  have hβ := beta_pos hσ hu
  rw [hS, hS, mul_div_mul_left _ _ hc, ← div_rpow huy hu.le]
  congr 1
  have hσ' : σ ≠ 0 := hσ.ne'
  have hβ' : σ + ξ * (u - μ) ≠ 0 := hβ.ne'
  have hu' : 1 + ξ * ((u - μ) / σ) ≠ 0 := hu.ne'
  rw [div_eq_iff hu']
  field_simp
  ring

/-- The case `ξ = 0`: if `1 - F(x) = c exp(-(x - μ)/σ)`, the excess is exponential with
scale `σ`. -/
theorem excess_gpd_gumbel (hσ : 0 < σ) (hc : c ≠ 0) (S : ℝ → ℝ)
    (hS : ∀ x, S x = c * exp (-((x - μ) / σ))) :
    S (u + y) / S u = exp (-(y / σ)) := by
  rw [hS, hS, mul_div_mul_left _ _ hc, ← exp_sub]
  congr 1
  field_simp
  ring

end GEVtoGPD
end MargEVT

#print axioms MargEVT.GEVtoGPD.beta_pos
#print axioms MargEVT.GEVtoGPD.excess_gpd
#print axioms MargEVT.GEVtoGPD.excess_gpd_gumbel
