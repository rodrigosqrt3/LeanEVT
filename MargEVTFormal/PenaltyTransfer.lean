/-
Formalização da Proposição "Curvature-mediated transfer of penalization"
(dissertação, cap. 3, `prop:penalty_transfer`, 03_methodology.tex,
linhas 1294 a 1360).

Notação: `S θ = ∇ℓ(θ)` é o escore (gradiente da log-verossimilhança) e
`H θ = ∇²ℓ(θ)` sua derivada (Hessiana). `θt = θ̃` é o ponto estacionário sem
penalidade e `θh = θ̂_η` o ponto estacionário penalizado, com
`∇ℓ(θ̂_η) = ∇P(θ̂_η) = gP`. A matriz média é
`Ī = -∫₀¹ ∇²ℓ(θ̃ + s (θ̂_η - θ̃)) ds` (Equação `average_information_penalty`).

* `penalty_transfer`: `θ̂_η - θ̃ = -Ī⁻¹ ∇P(θ̂_η)` (Equação
  `penalty_transfer_identity`), num espaço de Banach qualquer;
* `penalty_transfer_block`: em coordenadas (`ℝ^d`), se `∇P` se anula fora
  do conjunto `Pset` dos coeficientes penalizados, então cada coordenada
  (em particular as não penalizadas) satisfaz
  `(θ̂_η - θ̃)_i = -∑_{j ∈ Pset} (Ī⁻¹)_{ij} (∇P)_j`
  (Equação `unpenalized_transfer_block`).

A hipótese "ℓ é duas vezes continuamente diferenciável no segmento" entra
como: `S` tem derivada `H` em cada ponto do segmento e `s ↦ H(θ̃ + sΔ)` é
contínua em `[0, 1]`. A hipótese de que o segmento fica no interior do
suporte só serve para que isso faça sentido e não aparece separadamente.
-/
import Mathlib

open Set MeasureTheory

namespace MargEVT

section General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- `Ī = -∫₀¹ H(θ̃ + s(θ̂ - θ̃)) ds`. -/
noncomputable def avgInfo (H : E → E →L[ℝ] F) (θt θh : E) : E →L[ℝ] F :=
  -∫ s in (0 : ℝ)..1, H (θt + s • (θh - θt))

/-- Identidade integral do escore ao longo do segmento:
`S(θ̂) - S(θ̃) = -Ī (θ̂ - θ̃)`. -/
theorem score_increment {S : E → F} {H : E → E →L[ℝ] F} {θt θh : E}
    (hderiv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasFDerivAt S (H (θt + s • (θh - θt))) (θt + s • (θh - θt)))
    (hcont : ContinuousOn (fun s : ℝ => H (θt + s • (θh - θt))) (Icc 0 1)) :
    S θh - S θt = -(avgInfo H θt θh (θh - θt)) := by
  have hγ : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => S (θt + s • (θh - θt)))
        (H (θt + s • (θh - θt)) (θh - θt)) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have hline : HasDerivAt (fun s : ℝ => θt + s • (θh - θt)) (θh - θt) s := by
      simpa using ((hasDerivAt_id s).smul_const (θh - θt)).const_add θt
    exact (hderiv s hs).comp_hasDerivAt s hline
  have hsub : uIcc (0 : ℝ) 1 ⊆ Icc 0 1 := (uIcc_of_le zero_le_one).le
  have hint : IntervalIntegrable (fun s : ℝ => H (θt + s • (θh - θt))) volume 0 1 :=
    (hcont.mono hsub).intervalIntegrable
  have hintΔ : IntervalIntegrable (fun s : ℝ => H (θt + s • (θh - θt)) (θh - θt)) volume 0 1 :=
    ((hcont.clm_apply continuousOn_const).mono hsub).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hγ hintΔ
  have e1 : θt + (1 : ℝ) • (θh - θt) = θh := by rw [one_smul]; abel
  have e0 : θt + (0 : ℝ) • (θh - θt) = θt := by rw [zero_smul, add_zero]
  simp only [e1, e0] at hftc
  unfold avgInfo
  rw [ContinuousLinearMap.neg_apply, neg_neg, ContinuousLinearMap.intervalIntegral_apply hint]
  exact hftc.symm

/-- **Proposição `prop:penalty_transfer`, Equação `penalty_transfer_identity`.**
Se `S(θ̃) = 0`, `S(θ̂) = gP` (= `∇P(θ̂)`), `S` é diferenciável com derivada
`H` contínua ao longo do segmento e `Ī` é invertível, então
`θ̂ - θ̃ = -Ī⁻¹ gP`. -/
theorem penalty_transfer {S : E → F} {H : E → E →L[ℝ] F} {θt θh : E} {gP : F}
    (hderiv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasFDerivAt S (H (θt + s • (θh - θt))) (θt + s • (θh - θt)))
    (hcont : ContinuousOn (fun s : ℝ => H (θt + s • (θh - θt))) (Icc 0 1))
    (hstat : S θt = 0) (hpen : S θh = gP) (hinv : (avgInfo H θt θh).IsInvertible) :
    θh - θt = -((avgInfo H θt θh).inverse gP) := by
  have hinc := score_increment hderiv hcont
  rw [hstat, hpen, sub_zero] at hinc
  obtain ⟨e, he⟩ := hinv
  rw [← he] at hinc
  rw [← he, ContinuousLinearMap.inverse_equiv]
  have : (e : E →L[ℝ] F) (θh - θt) = -gP := by rw [hinc, neg_neg]
  rw [← map_neg, ← this]
  simp

end General

section Block

variable {d : ℕ}

/-- **Equação `unpenalized_transfer_block`.** Em `ℝ^d`, com `Ī⁻¹` lido como
matriz `M i j = (Ī⁻¹ e_j)_i`, se `gP j = 0` para `j ∉ Pset` (o gradiente da
penalidade é nulo nas coordenadas não penalizadas), então para toda
coordenada `i` (em particular `i ∈ 𝒰`)
`(θ̂ - θ̃)_i = -∑_{j ∈ Pset} M i j gP j`. -/
theorem penalty_transfer_block {S : (Fin d → ℝ) → (Fin d → ℝ)}
    {H : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {θt θh gP : Fin d → ℝ}
    (hderiv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasFDerivAt S (H (θt + s • (θh - θt))) (θt + s • (θh - θt)))
    (hcont : ContinuousOn (fun s : ℝ => H (θt + s • (θh - θt))) (Icc 0 1))
    (hstat : S θt = 0) (hpen : S θh = gP) (hinv : (avgInfo H θt θh).IsInvertible)
    (Pset : Finset (Fin d)) (hzero : ∀ j, j ∉ Pset → gP j = 0) (i : Fin d) :
    θh i - θt i = -∑ j ∈ Pset,
      (avgInfo H θt θh).inverse (Pi.single j 1) i * gP j := by
  have h := congrFun (penalty_transfer hderiv hcont hstat hpen hinv) i
  simp only [Pi.sub_apply, Pi.neg_apply] at h
  rw [h]
  congr 1
  -- gP = ∑_j gP j • e_j, e a soma se restringe a Pset
  have hg : gP = ∑ j ∈ Pset, gP j • (Pi.single j 1 : Fin d → ℝ) := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hk : k ∈ Pset
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [hjk.symm]
      · intro h'; exact absurd hk h'
    · rw [hzero k hk]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      have : j ≠ k := fun h' => hk (h' ▸ hj)
      simp [this.symm]
  conv_lhs => rw [hg]
  rw [map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end Block

end MargEVT

#print axioms MargEVT.penalty_transfer
#print axioms MargEVT.penalty_transfer_block
