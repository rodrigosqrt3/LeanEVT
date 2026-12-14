/-
Complemento de `ShapeBound.lean` (hipótese 1 do cabeçalho de lá): a conta da
informação de Fisher em `μ` perto do extremo superior com a densidade GEV
COMPLETA, incluindo o termo extra do escore (dissertação, cap. 3,
03_methodology.tex, parágrafo "Lower bound on the shape parameter", linhas
1023 a 1054; Smith 1985; guia de provas, parte 2, Passo 3).

## Como ler este arquivo (para a defesa)

Para a GEV com `ξ < 0`, na variável `z = 1 + ξ(y - μ)/σ ∈ (0, 1]` (perto do
extremo superior `z → 0`) e com `a = 1/|ξ| = -1/ξ`:

* log-densidade: `ℓ(μ) = -log σ - (1 + 1/ξ) log z - z^{-1/ξ}`;
* escore em `μ` (`score_mu_hasDerivAt`, derivada provada):
  `∂ℓ/∂μ = (1 + ξ)/(σ z) - σ⁻¹ z^{a - 1}`. O primeiro termo é o de
  `ShapeBound.score_mu`; o segundo é o "termo a mais" da GEV completa;
* densidade: `σ⁻¹ z^{a - 1} exp(-z^a)`.

**Teorema** (`gev_fisher_mu_integrable_iff`): para `-1 < ξ < 0`,
`∫_0^1 (escore)² × densidade dz < ∞  ⇔  ξ > -1/2`.

Ou seja, o termo extra e o fator `exp(-z^a)` NÃO mudam a fronteira `-1/2`
encontrada em `ShapeBound.fisher_mu_integrable_iff`. A prova expande o
quadrado:

  `(escore)² × densidade = e^{-z^a} [K₁ z^{a-3} + K₂ z^{2a-3} + K₃ z^{3a-3}]`,

com `K₁ = (1+ξ)²/σ³ ≠ 0`. Como `a > 1`, os expoentes `2a - 3` e `3a - 3`
são `> -1` (partes integráveis); `e^{-z^a} ∈ [e^{-1}, 1]` em `(0, 1)`; logo
tudo se reduz a `∫_0^1 z^{a-3} dz < ∞ ⇔ a - 3 > -1 ⇔ |ξ| < 1/2`.

## Mapa (texto → Lean)

* `z` → variável de integração em `Ioo 0 1` (a mudança `y ↦ z` é afim e não
  altera a finitude, como em `ShapeBound`).
* log-densidade GEV (eq. `gev`, cap. 2, derivada em `y`) → `gevLogDens`.
* escore em `μ` → `gevScoreMu`; densidade → `gevDens`.

## Hipóteses

`σ > 0`, `-1 < ξ < 0` (para `ξ = -1` o fator `1 + ξ` se anula, como já
observado em `ShapeBound`; `ξ < -1` está fora da região de interesse).

## Lacunas

Só a componente `μμ` da informação é tratada (é a que fixa a fronteira, como
no guia). Os teoremas assintóticos de Smith (1985) e Drees et al. (2004)
continuam fora do escopo. Nada é falso no texto.
-/
import Mathlib

open Real MeasureTheory Set Filter

namespace MargEVT
namespace ShapeBoundGEV

/-- `z(μ) = 1 + ξ(y - μ)/σ`. -/
noncomputable def zf (σ ξ y μ : ℝ) : ℝ := 1 + ξ * (y - μ) / σ

/-- Log-densidade GEV em `y`, como função de `μ`. -/
noncomputable def gevLogDens (σ ξ y μ : ℝ) : ℝ :=
  -log σ - (1 + 1 / ξ) * log (zf σ ξ y μ) - zf σ ξ y μ ^ (-1 / ξ)

/-- Escore em `μ`: `(1 + ξ)/(σ z) - σ⁻¹ z^{1/|ξ| - 1}`. -/
noncomputable def gevScoreMu (σ ξ z : ℝ) : ℝ := (1 + ξ) / (σ * z) - σ⁻¹ * z ^ (1 / |ξ| - 1)

/-- Densidade GEV na variável `z`: `σ⁻¹ z^{1/|ξ| - 1} exp(-z^{1/|ξ|})`. -/
noncomputable def gevDens (σ ξ z : ℝ) : ℝ := σ⁻¹ * z ^ (1 / |ξ| - 1) * exp (-(z ^ (1 / |ξ|)))

variable {σ ξ : ℝ}

/-- **O escore em `μ`** é a derivada da log-densidade (para `ξ < 0`, `z > 0`). -/
theorem score_mu_hasDerivAt (hσ : 0 < σ) (hξ : ξ < 0) {y μ : ℝ} (hz : 0 < zf σ ξ y μ) :
    HasDerivAt (gevLogDens σ ξ y) (gevScoreMu σ ξ (zf σ ξ y μ)) μ := by
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hξ0 : ξ ≠ 0 := hξ.ne
  have hzd : HasDerivAt (zf σ ξ y) (-ξ / σ) μ := by
    have h := (((hasDerivAt_id μ).const_sub y).const_mul (ξ / σ)).const_add 1
    convert h using 1
    · funext m; simp [zf]; ring
    · simp; ring
  have hlog := hzd.log hz.ne'
  have hpow := hzd.rpow_const (p := -1 / ξ) (Or.inl hz.ne')
  have hall := ((hasDerivAt_const μ (-log σ)).sub (hlog.const_mul (1 + 1 / ξ))).sub hpow
  convert hall using 1
  · funext m
    simp only [gevLogDens, Pi.sub_apply]
  have habs : |ξ| = -ξ := abs_of_neg hξ
  have hexp : 1 / |ξ| - 1 = -1 / ξ - 1 := by rw [habs]; field_simp
  unfold gevScoreMu
  rw [hexp]
  field_simp
  ring

/-- **Informação em `μ` com a GEV completa**: integrável perto do extremo
superior se e somente se `ξ > -1/2`. -/
theorem gev_fisher_mu_integrable_iff (hσ : 0 < σ) (hξ : ξ < 0) (hξ1 : -1 < ξ) :
    IntegrableOn (fun z => gevScoreMu σ ξ z ^ 2 * gevDens σ ξ z) (Ioo 0 1) ↔ -1 / 2 < ξ := by
  have hσ0 : σ ≠ 0 := hσ.ne'
  have habs : |ξ| = -ξ := abs_of_neg hξ
  have hnξ : 0 < -ξ := by linarith
  set a := 1 / |ξ| with ha
  have ha1 : 1 < a := by
    rw [ha, habs, lt_div_iff₀ hnξ]
    linarith
  have hiff : -1 / 2 < ξ ↔ -1 < a - 3 := by
    rw [ha, habs]
    constructor
    · intro h
      have : 2 < 1 / -ξ := by rw [lt_div_iff₀ hnξ]; linarith
      linarith
    · intro h
      have h2 : 2 < 1 / -ξ := by linarith
      rw [lt_div_iff₀ hnξ] at h2
      linarith
  set K1 := (1 + ξ) ^ 2 / σ ^ 3 with hK1
  set K2 := -2 * (1 + ξ) / σ ^ 3 with hK2
  set K3 := 1 / σ ^ 3 with hK3
  have hK1ne : K1 ≠ 0 := by
    rw [hK1]
    have : 1 + ξ ≠ 0 := by linarith
    positivity
  -- identidade pontual em (0, 1)
  have hpt : EqOn (fun z => gevScoreMu σ ξ z ^ 2 * gevDens σ ξ z)
      (fun z => exp (-(z ^ a)) * (K1 * z ^ (a - 3)) +
        exp (-(z ^ a)) * (K2 * z ^ (2 * a - 3) + K3 * z ^ (3 * a - 3))) (Ioo 0 1) := by
    intro z hz
    have hz0 : 0 < z := hz.1
    have e1 : z ^ (a - 1) = z ^ a / z := by rw [rpow_sub hz0, rpow_one]
    have e3 : z ^ (a - 3) = z ^ a / z ^ 3 := by
      rw [rpow_sub hz0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
    have e23 : z ^ (2 * a - 3) = (z ^ a) ^ 2 / z ^ 3 := by
      rw [rpow_sub hz0, show (2 : ℝ) * a = a * 2 by ring, rpow_mul hz0.le, rpow_two,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
    have e33 : z ^ (3 * a - 3) = (z ^ a) ^ 3 / z ^ 3 := by
      rw [rpow_sub hz0, show (3 : ℝ) * a = a * 3 by ring, rpow_mul hz0.le,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast, rpow_natCast]
    simp only [gevScoreMu, gevDens, ← ha]
    rw [e1, e3, e23, e33, hK1, hK2, hK3]
    field_simp
    ring
  rw [integrableOn_congr_fun hpt measurableSet_Ioo]
  -- o fator exponencial: mensurável e em [e^{-1}, 1] em (0, 1)
  have hEm : AEStronglyMeasurable (fun z : ℝ => exp (-(z ^ a))) (volume.restrict (Ioo 0 1)) :=
    (measurable_exp.comp (measurable_id.pow_const a).neg).aestronglyMeasurable
  have hza : ∀ z ∈ Ioo (0 : ℝ) 1, 0 ≤ z ^ a ∧ z ^ a ≤ 1 := fun z hz =>
    ⟨rpow_nonneg hz.1.le a, rpow_le_one hz.1.le hz.2.le (by linarith)⟩
  have hEb : ∀ᵐ z ∂(volume.restrict (Ioo (0 : ℝ) 1)), ‖exp (-(z ^ a))‖ ≤ 1 := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun z hz => ?_
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff]
    linarith [(hza z hz).1]
  have hrp : ∀ s : ℝ, -1 < s → IntegrableOn (fun z : ℝ => z ^ s) (Ioo 0 1) := fun s hs =>
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 hs
  -- parte restante: integrável sempre (expoentes > -1)
  have hR : IntegrableOn (fun z => exp (-(z ^ a)) *
      (K2 * z ^ (2 * a - 3) + K3 * z ^ (3 * a - 3))) (Ioo 0 1) :=
    (((hrp _ (by linarith)).const_mul K2).add ((hrp _ (by linarith)).const_mul K3)).bdd_mul hEm hEb
  constructor
  · intro h
    have hM : IntegrableOn (fun z => exp (-(z ^ a)) * (K1 * z ^ (a - 3))) (Ioo 0 1) :=
      (h.sub hR).congr (Eventually.of_forall fun z => by simp)
    have hinvm : AEStronglyMeasurable (fun z : ℝ => K1⁻¹ * (exp (-(z ^ a)))⁻¹)
        (volume.restrict (Ioo 0 1)) :=
      (measurable_const.mul (measurable_exp.comp (measurable_id.pow_const a).neg).inv).aestronglyMeasurable
    have hinvb : ∀ᵐ z ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        ‖K1⁻¹ * (exp (-(z ^ a)))⁻¹‖ ≤ |K1⁻¹| * exp 1 := by
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun z hz => ?_
      rw [exp_neg, inv_inv, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (hza z hz).2) (abs_nonneg _)
    have hp1 : IntegrableOn (fun z : ℝ => z ^ (a - 3)) (Ioo 0 1) := by
      refine (hM.bdd_mul hinvm hinvb).congr (Eventually.of_forall fun z => ?_)
      have hE : exp (-(z ^ a)) ≠ 0 := (exp_pos _).ne'
      field_simp
    exact hiff.2 ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).1 hp1)
  · intro h
    have hM : IntegrableOn (fun z => exp (-(z ^ a)) * (K1 * z ^ (a - 3))) (Ioo 0 1) :=
      ((hrp _ (hiff.1 h)).const_mul K1).bdd_mul hEm hEb
    exact hM.add hR

end ShapeBoundGEV
end MargEVT

#print axioms MargEVT.ShapeBoundGEV.score_mu_hasDerivAt
#print axioms MargEVT.ShapeBoundGEV.gev_fisher_mu_integrable_iff
