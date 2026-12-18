/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# C¹ parametric integrals

Let `F : E → α → ℝ` with `E` a real normed space. If on a ball around `x₀` each `F x` is
measurable and integrable, for almost every `a` the map `x ↦ F x a` has derivative `F' x a`
continuous in `x`, and `‖F' x a‖ ≤ bound a` with `bound` integrable, then
`x ↦ ∫ F x a dμ(a)` is C¹ at `x₀` (`contDiffAt_integral_of_dominated`).

This supplies the C¹ hypothesis `hC1` of `ImplicitSensitivity`; the two are combined in
`ImplicitSensitivityDominated`.
-/

open Filter Topology Set Metric MeasureTheory

namespace MargEVT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Differentiation under the integral sign with dominated derivatives gives a C¹ integral. -/
theorem contDiffAt_integral_of_dominated {F : E → α → ℝ} {F' : E → α → (E →L[ℝ] ℝ)}
    {x₀ : E} {ε : ℝ} (hε : 0 < ε) {bound : α → ℝ}
    (hF_meas : ∀ x ∈ ball x₀ ε, AEStronglyMeasurable (F x) μ)
    (hF_int : ∀ x ∈ ball x₀ ε, Integrable (F x) μ)
    (hF'_meas : ∀ x ∈ ball x₀ ε, AEStronglyMeasurable (F' x) μ)
    (h_bound : ∀ᵐ a ∂μ, ∀ x ∈ ball x₀ ε, ‖F' x a‖ ≤ bound a)
    (bound_integrable : Integrable bound μ)
    (h_diff : ∀ᵐ a ∂μ, ∀ x ∈ ball x₀ ε, HasFDerivAt (F · a) (F' x a) x)
    (h_cont : ∀ᵐ a ∂μ, ContinuousOn (F' · a) (ball x₀ ε)) :
    ContDiffAt ℝ 1 (fun x => ∫ a, F x a ∂μ) x₀ := by
  rw [contDiffAt_one_iff]
  refine ⟨fun x => ∫ a, F' x a ∂μ, ball x₀ ε, ball_mem_nhds x₀ hε, ?_, fun x hx => ?_⟩
  · exact continuousOn_of_dominated hF'_meas
      (fun x hx => h_bound.mono fun a ha => ha x hx) bound_integrable h_cont
  · have hs : ball x₀ ε ∈ 𝓝 x := isOpen_ball.mem_nhds hx
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le hs
      ((eventually_mem_set.2 hs).mono fun y hy => hF_meas y hy) (hF_int x hx) (hF'_meas x hx)
      h_bound bound_integrable h_diff

end MargEVT
