/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import MargEVTFormal.ImplicitSensitivity
import MargEVTFormal.IntegralC1

/-!
# Implicit sensitivity of the marginal return level with integral-form `G_Π`

`implicit_rl_derivative` in `ImplicitSensitivity` assumes that `(θ, z) ↦ G_Π(z; θ)` is C¹.
Here that hypothesis is derived from the integral form `G_Π(z; θ) = ∫ G(z | v; θ) dΠ(v)`
and domination of the derivatives of `G(· | v; ·)`, using `contDiffAt_integral_of_dominated`,
as in the dissertation, Chapter 3.
-/

open Filter Topology Set Metric MeasureTheory

namespace MargEVT

variable {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [CompleteSpace Θ]
  {V : Type*} [MeasurableSpace V] {P : Measure V}

/-- If `G_Π` is an integral over `v` with dominated derivatives, then `θ ↦ z_T^Π(θ)` is C¹
near `θ₀`, with derivative `-∇_θ G_Π(zT; θ₀) / g_z`. -/
theorem implicit_rl_derivative_of_dominated (G : Θ × ℝ → V → ℝ)
    {G' : Θ × ℝ → V → (Θ × ℝ →L[ℝ] ℝ)} {θ₀ : Θ} {u p zT ε : ℝ} (hε : 0 < ε)
    {bound : V → ℝ}
    (hG_meas : ∀ x ∈ ball (θ₀, zT) ε, AEStronglyMeasurable (G x) P)
    (hG_int : ∀ x ∈ ball (θ₀, zT) ε, Integrable (G x) P)
    (hG'_meas : ∀ x ∈ ball (θ₀, zT) ε, AEStronglyMeasurable (G' x) P)
    (h_bound : ∀ᵐ v ∂P, ∀ x ∈ ball (θ₀, zT) ε, ‖G' x v‖ ≤ bound v)
    (bound_integrable : Integrable bound P)
    (h_diff : ∀ᵐ v ∂P, ∀ x ∈ ball (θ₀, zT) ε, HasFDerivAt (G · v) (G' x v) x)
    (h_cont : ∀ᵐ v ∂P, ContinuousOn (G' · v) (ball (θ₀, zT) ε))
    (hmono : ∀ᶠ θ in 𝓝 θ₀, MonotoneOn (fun z => ∫ v, G (θ, z) v ∂P) (Ici u))
    (hzu : u < zT) (hroot : ∫ v, G (θ₀, zT) v ∂P = p)
    {gz : ℝ} (hgz : HasDerivAt (fun z => ∫ v, G (θ₀, z) v ∂P) gz zT) (hgzpos : 0 < gz)
    {Dθ : Θ →L[ℝ] ℝ} (hDθ : HasFDerivAt (fun θ => ∫ v, G (θ, zT) v ∂P) Dθ θ₀) :
    ContDiffAt ℝ 1 (fun θ => genQuantile (fun z => ∫ v, G (θ, z) v ∂P) u p) θ₀ ∧
    HasFDerivAt (fun θ => genQuantile (fun z => ∫ v, G (θ, z) v ∂P) u p)
      (-(gz⁻¹) • Dθ) θ₀ :=
  implicit_rl_derivative (fun θ z => ∫ v, G (θ, z) v ∂P)
    (contDiffAt_integral_of_dominated hε hG_meas hG_int hG'_meas h_bound bound_integrable
      h_diff h_cont)
    hmono hzu hroot hgz hgzpos hDθ

end MargEVT
