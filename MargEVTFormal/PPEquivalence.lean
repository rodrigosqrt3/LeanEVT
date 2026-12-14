/-
Formalização das proposições "PP–GEV Equivalence" e "PP–GPD Equivalence"
(dissertação, cap. 2, 02_theoretical_background.tex, linhas 342 a 467).

O que é provado aqui é a parte analítica das demonstrações:
* `tail_integral`: a integral da densidade de intensidade (Equação
  `intensidade_pp`) sobre `(z, ∞)` é `[1 + ξ(z - μ)/σ]₊^(-1/ξ)`
  (Equação `proof_lambda`), nos três casos `ξ > 0`, `ξ = 0`, `ξ < 0`
  (este último inclusive com `z` acima do ponto final superior);
* `pp_gev`: `exp(-Λ(A_z))` é a função de distribuição GEV;
* `pp_gpd`: `Λ(A_{u+y}) / Λ(A_u)` é a sobrevivência da GPD com escala
  `β = σ + ξ(u - μ)`.

O que NÃO é provado (é tomado como definição): a parte de processo de
Poisson. Usamos que `P(M ≤ z) = P(N(A_z) = 0) = exp(-Λ(A_z))` (probabilidade
de vazio de uma variável Poisson) e que a marca de um ponto acima de `u` tem
`P(Y > z | Y > u) = Λ(A_z)/Λ(A_u)` (Kingman, §2.4). Estas duas fórmulas
entram como as definições `ppVoidProb` e `ppMarkSurv`. Como o bloco é
estacionário e tem comprimento 1, a integral em `t` contribui fator 1 e
`Λ(A_z)` é a integral em `y` apenas.
-/
import MargEVTFormal.ModifiedScale

open Real MeasureTheory Set Filter Topology

namespace MargEVT

/-- O colchete `q(y) = 1 + ξ (y - μ)/σ`. -/
noncomputable def ppBracket (μ σ ξ y : ℝ) : ℝ := 1 + ξ * (y - μ) / σ

/-- Densidade de intensidade do processo pontual estacionário (Equação
`intensidade_pp`): `σ⁻¹ q(y)^(-1/ξ - 1)` onde `q(y) > 0` e `0` fora do
suporte; no caso `ξ = 0`, `σ⁻¹ exp(-(y - μ)/σ)`. -/
noncomputable def ppIntensity (μ σ ξ y : ℝ) : ℝ :=
  if ξ = 0 then σ⁻¹ * exp (-((y - μ) / σ))
  else if 0 < ppBracket μ σ ξ y then σ⁻¹ * ppBracket μ σ ξ y ^ (-1 / ξ - 1) else 0

/-- `Λ(A_z)`: medida de intensidade do conjunto `A_z = [0,1] × (z, ∞)`
(Equação `medida_intensidade_pp` com bloco estacionário). -/
noncomputable def ppTailMeasure (μ σ ξ z : ℝ) : ℝ :=
  ∫ y in Ioi z, ppIntensity μ σ ξ y

/-- Função de distribuição GEV (Equação `gev`), com a forma de Gumbel em `ξ = 0`. -/
noncomputable def gevCdf (μ σ ξ z : ℝ) : ℝ :=
  if ξ = 0 then exp (-exp (-((z - μ) / σ)))
  else exp (-(max (1 + ξ * (z - μ) / σ) 0) ^ (-1 / ξ))

/-- `P(M ≤ z) := exp(-Λ(A_z))`: probabilidade de vazio de Poisson, tomada como
definição (ver o cabeçalho). -/
noncomputable def ppVoidProb (μ σ ξ z : ℝ) : ℝ := exp (-ppTailMeasure μ σ ξ z)

/-- `P(Y > z | Y > u) := Λ(A_z)/Λ(A_u)`: lei das marcas de um processo de
Poisson, tomada como definição (ver o cabeçalho). -/
noncomputable def ppMarkSurv (μ σ ξ u z : ℝ) : ℝ :=
  ppTailMeasure μ σ ξ z / ppTailMeasure μ σ ξ u

lemma ppIntensity_nonneg {μ σ ξ : ℝ} (hσ : 0 < σ) (y : ℝ) : 0 ≤ ppIntensity μ σ ξ y := by
  unfold ppIntensity
  split_ifs with h1 h2
  · positivity
  · exact mul_nonneg (inv_nonneg.2 hσ.le) (Real.rpow_nonneg h2.le _)
  · exact le_refl 0

lemma ppBracket_hasDerivAt (μ σ ξ y : ℝ) :
    HasDerivAt (ppBracket μ σ ξ) (ξ / σ) y := by
  have h := ((((hasDerivAt_id' y).sub_const μ).const_mul ξ).div_const σ).const_add 1
  rw [show ξ / σ = ξ * 1 / σ by ring]
  exact h

/-- Derivada da primitiva `-q(y)^(-1/ξ)` onde `q(y) > 0`. -/
lemma neg_bracket_rpow_hasDerivAt {μ σ ξ y : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0)
    (hq : 0 < ppBracket μ σ ξ y) :
    HasDerivAt (fun y => -(ppBracket μ σ ξ y ^ (-1 / ξ))) (ppIntensity μ σ ξ y) y := by
  have h := ((ppBracket_hasDerivAt μ σ ξ y).rpow_const (p := -1 / ξ) (Or.inl hq.ne')).neg
  have hσ0 : σ ≠ 0 := hσ.ne'
  have e1 : ξ / σ * (-1 / ξ) = -σ⁻¹ := by field_simp
  have e : -(ξ / σ * (-1 / ξ) * ppBracket μ σ ξ y ^ (-1 / ξ - 1))
      = ppIntensity μ σ ξ y := by
    rw [e1, ppIntensity, if_neg hξ, if_pos hq]; ring
  rw [e] at h
  exact h

/-- Caso `ξ = 0`: a primitiva é `-exp(-(y - μ)/σ)`. -/
lemma tail_integral_gumbel {μ σ : ℝ} (hσ : 0 < σ) (z : ℝ) :
    ppTailMeasure μ σ 0 z = exp (-((z - μ) / σ)) := by
  have hderiv : ∀ y ∈ Ici z,
      HasDerivAt (fun y => -exp (-((y - μ) / σ))) (ppIntensity μ σ 0 y) y := by
    intro y _
    have h : HasDerivAt (fun y => -exp (-((y - μ) / σ)))
        (-(exp (-((y - μ) / σ)) * -(1 / σ))) y :=
      (((hasDerivAt_id' y).sub_const μ).div_const σ).neg.exp.neg
    have e : -(exp (-((y - μ) / σ)) * -(1 / σ)) = ppIntensity μ σ 0 y := by
      rw [ppIntensity, if_pos rfl]; ring
    rw [e] at h
    exact h
  have hlim : Tendsto (fun y => -exp (-((y - μ) / σ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => (y - μ) / σ) atTop atTop :=
      (tendsto_atTop_add_const_right _ (-μ) tendsto_id).atTop_div_const hσ |>.congr
        (fun y => by simp [sub_eq_add_neg])
    have h2 := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)).neg
    simpa using h2
  have := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun y _ => ppIntensity_nonneg hσ y) hlim
  unfold ppTailMeasure
  rw [this]
  ring

/-- Caso `ξ > 0` (com `q(z) > 0`). -/
lemma tail_integral_pos {μ σ ξ z : ℝ} (hσ : 0 < σ) (hξ : 0 < ξ)
    (hz : 0 < ppBracket μ σ ξ z) :
    ppTailMeasure μ σ ξ z = ppBracket μ σ ξ z ^ (-1 / ξ) := by
  have hq : ∀ y ∈ Ici z, 0 < ppBracket μ σ ξ y := by
    intro y hy
    have : ppBracket μ σ ξ z ≤ ppBracket μ σ ξ y := by
      unfold ppBracket
      have : ξ * (z - μ) ≤ ξ * (y - μ) :=
        mul_le_mul_of_nonneg_left (by linarith [hy.out]) hξ.le
      have := div_le_div_of_nonneg_right this hσ.le
      linarith
    linarith
  have hderiv : ∀ y ∈ Ici z,
      HasDerivAt (fun y => -(ppBracket μ σ ξ y ^ (-1 / ξ))) (ppIntensity μ σ ξ y) y :=
    fun y hy => neg_bracket_rpow_hasDerivAt hσ hξ.ne' (hq y hy)
  have hlim : Tendsto (fun y => -(ppBracket μ σ ξ y ^ (-1 / ξ))) atTop (𝓝 0) := by
    have h1 : Tendsto (ppBracket μ σ ξ) atTop atTop := by
      have : Tendsto (fun y : ℝ => ξ * (y - μ) / σ) atTop atTop :=
        ((tendsto_atTop_add_const_right _ (-μ) tendsto_id).const_mul_atTop hξ).atTop_div_const hσ
          |>.congr (fun y => by simp [sub_eq_add_neg])
      exact tendsto_atTop_add_const_left _ 1 this
    have h2 := ((tendsto_rpow_neg_atTop (one_div_pos.2 hξ)).comp h1).neg
    have he : -1 / ξ = -(1 / ξ) := by ring
    rw [he]
    simpa using h2
  have := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun y _ => ppIntensity_nonneg hσ y) hlim
  unfold ppTailMeasure
  rw [this]
  ring

/-- Caso `ξ < 0`: ponto final superior `y₊ = μ - σ/ξ`. -/
lemma tail_integral_neg {μ σ ξ z : ℝ} (hσ : 0 < σ) (hξ : ξ < 0) :
    ppTailMeasure μ σ ξ z = (max (ppBracket μ σ ξ z) 0) ^ (-1 / ξ) := by
  set yp := μ - σ / ξ with hyp
  have ha : 0 < -1 / ξ := div_pos_of_neg_of_neg (by norm_num) hξ
  -- q(y) > 0 se e somente se y < y₊
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hξ0 : ξ ≠ 0 := hξ.ne
  -- q(y) = (ξ/σ) (y - y₊), com ξ/σ < 0
  have hform : ∀ y, ppBracket μ σ ξ y = (ξ / σ) * (y - yp) := by
    intro y; unfold ppBracket; rw [hyp]; field_simp <;> ring
  have hc : ξ / σ < 0 := div_neg_of_neg_of_pos hξ hσ
  have hq_iff : ∀ y, 0 < ppBracket μ σ ξ y ↔ y < yp := by
    intro y
    rw [hform]
    constructor
    · intro h
      by_contra h'
      push Not at h'
      nlinarith
    · intro h
      exact mul_pos_of_neg_of_neg hc (sub_neg.2 h)
  have hzero : ∀ y, yp ≤ y → ppIntensity μ σ ξ y = 0 := by
    intro y hy
    have : ¬ 0 < ppBracket μ σ ξ y := by rw [hq_iff]; exact not_lt.2 hy
    simp [ppIntensity, hξ.ne, this]
  rcases le_or_gt yp z with hzp | hzp
  · -- z acima do ponto final: tudo é zero
    have hint : ppTailMeasure μ σ ξ z = 0 := by
      unfold ppTailMeasure
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ))
        (fun y hy => hzero y (le_trans hzp (le_of_lt hy)))]
      simp
    have hq : ppBracket μ σ ξ z ≤ 0 := by
      by_contra hc; push Not at hc; exact absurd ((hq_iff z).1 hc) (not_lt.2 hzp)
    rw [hint, max_eq_right hq, Real.zero_rpow ha.ne']
  · -- z abaixo do ponto final: integral de z a y₊
    set g : ℝ → ℝ := fun y => -(ppBracket μ σ ξ y ^ (-1 / ξ)) with hg
    have hbc : Continuous (ppBracket μ σ ξ) :=
      continuous_iff_continuousAt.2 fun y => (ppBracket_hasDerivAt μ σ ξ y).continuousAt
    have hcont : Continuous g := (hbc.rpow_const (fun _ => Or.inr ha.le)).neg
    have hderiv : ∀ y ∈ Ioo z yp, HasDerivAt g (ppIntensity μ σ ξ y) y :=
      fun y hy => neg_bracket_rpow_hasDerivAt hσ hξ.ne ((hq_iff y).2 hy.2)
    have hii : IntervalIntegrable (ppIntensity μ σ ξ) volume z yp :=
      intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := g) hcont.continuousOn
        (by simpa [min_eq_left hzp.le, max_eq_right hzp.le] using hderiv)
        (fun y _ => ppIntensity_nonneg hσ y)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hzp.le
      hcont.continuousOn hderiv hii
    have hsplit : ppTailMeasure μ σ ξ z = ∫ y in Ioc z yp, ppIntensity μ σ ξ y := by
      unfold ppTailMeasure
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        Ioc_subset_Ioi_self ?_
      intro y hy
      have : yp < y := by
        by_contra hc; push Not at hc; exact hy.2 ⟨hy.1, hc⟩
      exact hzero y this.le
    have hqyp : ppBracket μ σ ξ yp = 0 := by rw [hform, sub_self, mul_zero]
    rw [hsplit, ← intervalIntegral.integral_of_le hzp.le, hftc]
    simp only [hg, hqyp, Real.zero_rpow ha.ne', neg_zero, zero_sub, neg_neg]
    rw [max_eq_left ((hq_iff z).2 hzp).le]

/-- **Integral da intensidade (Equação `proof_lambda`).** Para `σ > 0` e `z`
tal que `q(z) > 0` ou `ξ < 0`,
`Λ(A_z) = ∫_z^∞ λ(y) dy = [1 + ξ(z - μ)/σ]₊^(-1/ξ)` se `ξ ≠ 0` e
`exp(-(z - μ)/σ)` se `ξ = 0`; isto é, `Λ(A_z) = gpdSurv ξ σ (z - μ)`.
A hipótese sobre `z` exclui só o caso `ξ > 0` abaixo do ponto final inferior,
onde a integral diverge (convenção `0^(-1/ξ) = +∞` do texto). -/
theorem tail_integral {μ σ ξ z : ℝ} (hσ : 0 < σ) (hz : ξ < 0 ∨ 0 < ppBracket μ σ ξ z) :
    ppTailMeasure μ σ ξ z = gpdSurv ξ σ (z - μ) := by
  unfold gpdSurv
  rcases lt_trichotomy ξ 0 with hξ | hξ | hξ
  · rw [if_neg hξ.ne, tail_integral_neg hσ hξ]; rfl
  · subst hξ; rw [if_pos rfl, tail_integral_gumbel hσ]
  · have hz' : 0 < ppBracket μ σ ξ z := hz.resolve_left (not_lt.2 hξ.le)
    rw [if_neg hξ.ne', tail_integral_pos hσ hξ hz']
    unfold ppBracket at hz' ⊢
    rw [max_eq_left hz'.le]

/-- `q(z) ≥ q(u)` quando `ξ ≥ 0` e `z ≥ u`. -/
lemma ppBracket_mono {μ σ ξ u z : ℝ} (hσ : 0 < σ) (hξ : 0 ≤ ξ) (huz : u ≤ z) :
    ppBracket μ σ ξ u ≤ ppBracket μ σ ξ z := by
  unfold ppBracket
  have : ξ * (u - μ) ≤ ξ * (z - μ) := mul_le_mul_of_nonneg_left (by linarith) hξ
  have := div_le_div_of_nonneg_right this hσ.le
  linarith

lemma tail_ok {μ σ ξ u z : ℝ} (hσ : 0 < σ) (hu : 0 < ppBracket μ σ ξ u) (huz : u ≤ z) :
    ξ < 0 ∨ 0 < ppBracket μ σ ξ z := by
  rcases lt_or_ge ξ 0 with h | h
  · exact Or.inl h
  · exact Or.inr (lt_of_lt_of_le hu (ppBracket_mono hσ h huz))

/-- **Proposição PP–GEV.** Bloco estacionário, `σ > 0`, `u` no interior do
suporte (`1 + ξ(u - μ)/σ > 0`) e `z > u`. Então
`P(M ≤ z) = exp(-Λ(A_z))` é a função de distribuição GEV(μ, σ, ξ) em `z`
(Gumbel quando `ξ = 0`). -/
theorem pp_gev {μ σ ξ u z : ℝ} (hσ : 0 < σ) (hu : 0 < 1 + ξ * (u - μ) / σ) (huz : u < z) :
    ppVoidProb μ σ ξ z = gevCdf μ σ ξ z := by
  unfold ppVoidProb gevCdf
  rw [tail_integral hσ (tail_ok hσ hu huz.le)]
  unfold gpdSurv
  split_ifs <;> rfl

/-- **Proposição PP–GPD.** Bloco estacionário, `σ > 0`,
`β = σ + ξ(u - μ) > 0` (equivalente a `u` no interior do suporte). Então
`0 < Λ(A_u)` e, para todo `y ≥ 0`,
`P(Y - u > y | Y > u) = Λ(A_{u+y})/Λ(A_u) = [1 + ξ y/β]₊^(-1/ξ)`, a sobrevivência
GPD(β, ξ); para `ξ = 0`, `exp(-y/β)` com `β = σ`. -/
theorem pp_gpd {μ σ ξ u y : ℝ} (hσ : 0 < σ) (hβ : 0 < gpdScale μ σ ξ u) (hy : 0 ≤ y) :
    0 < ppTailMeasure μ σ ξ u ∧
    ppMarkSurv μ σ ξ u (u + y) = gpdSurv ξ (gpdScale μ σ ξ u) y := by
  have hu : 0 < ppBracket μ σ ξ u := by
    have : ppBracket μ σ ξ u = gpdScale μ σ ξ u / σ := by
      unfold ppBracket gpdScale; field_simp
    rw [this]; positivity
  have hu' : 0 < 1 + ξ * (u - μ) / σ := hu
  refine ⟨?_, ?_⟩
  · rw [tail_integral hσ (tail_ok hσ hu le_rfl)]
    unfold gpdSurv
    split_ifs
    · positivity
    · rw [max_eq_left hu'.le]; exact Real.rpow_pos_of_pos hu' _
  · unfold ppMarkSurv gpdScale
    rw [tail_integral hσ (tail_ok hσ hu le_rfl),
      tail_integral hσ (tail_ok hσ hu (by linarith : u ≤ u + y)),
      show u + y - μ = (u - μ) + y by ring,
      gpdSurv_ratio hσ hu']

end MargEVT

#print axioms MargEVT.tail_integral
#print axioms MargEVT.pp_gev
#print axioms MargEVT.pp_gpd
