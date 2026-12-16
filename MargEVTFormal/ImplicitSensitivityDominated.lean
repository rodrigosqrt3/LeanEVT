import MargEVTFormal.ImplicitSensitivity
import MargEVTFormal.IntegralC1

/-!
# Sensibilidade implícita do nível de retorno marginal, sem a hipótese `hC1`

`implicit_rl_derivative` (`ImplicitSensitivity.lean`) supunha que `(θ, z) ↦ G_Π(z; θ)` é C¹.
Aqui essa hipótese é deduzida da forma integral `G_Π(z; θ) = ∫ G(z | v; θ) dΠ(v)` e da
dominação das derivadas de `G(· | v; ·)` (`contDiffAt_integral_of_dominated`), como no texto
(`prop:implicit_rl_derivative`, 03_methodology.tex, linhas 2983 a 3108).
-/

open Filter Topology Set Metric MeasureTheory

namespace MargEVT

variable {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [CompleteSpace Θ]
  {V : Type*} [MeasurableSpace V] {P : Measure V}

/-- **`prop:implicit_rl_derivative`** com `G_Π` dada como integral em `v` e derivadas
dominadas: `θ ↦ z_T^Π(θ)` é C¹ perto de `θ₀`, com gradiente `-∇_θ G_Π(zT; θ₀) / g_z`. -/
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
