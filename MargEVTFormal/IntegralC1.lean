import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Integrais com parâmetro de classe C¹ (derivação sob o sinal de integral)

**Teorema** (`contDiffAt_integral_of_dominated`). Seja `F : E → α → ℝ`, com `E` um espaço
normado real. Se, numa bola em torno de `x₀`,
* cada `F x` é mensurável e integrável,
* para quase todo `a`, `x ↦ F x a` tem derivada `F' x a`, contínua em `x`,
* `‖F' x a‖ ≤ bound a` com `bound` integrável,

então `x ↦ ∫ F x a dμ(a)` é C¹ em `x₀`, com derivada `∫ F' x a dμ(a)`.

É a etapa "C¹ em quase todo `v` com derivadas dominadas ⟹ `G_Π` é C¹" que a proposição
`prop:implicit_rl_derivative` usa e que `ImplicitSensitivity.lean` tomava como hipótese
(`hC1`). A combinação está em `ImplicitSensitivityDominated.lean`.
-/

open Filter Topology Set Metric MeasureTheory

namespace MargEVT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Derivada da integral em todo ponto da bola, e sua continuidade. -/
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
