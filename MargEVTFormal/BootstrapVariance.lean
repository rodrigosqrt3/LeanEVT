/-
Formalização da seção "Parametric bootstrap" da dissertação (cap. 3,
03_methodology.tex): o passo de simulação do Algoritmo `bootstrap_marginal`
(linhas 4128 a 4132) e a decomposição da variância total, eq.
`total_variance_occurrence` (linhas 4222 a 4236).

## Como ler este arquivo (para a defesa)

O texto faz duas afirmações matemáticas, que são as duas partes deste arquivo.

* **Parte 1 (simulação do excesso).** Para cada excedência, com escala
  `β > 0`, forma `ξ` e `U ~ U(0,1)`, o algoritmo gera o excesso
  `e = β (U^{-ξ} - 1)/ξ` (ou `e = -β log U` se `ξ = 0`). É o método da
  inversa aplicado à sobrevivência da GPD `S(e) = (1 + ξ e/β)^{-1/ξ}`:
  provamos que `e` está no suporte (`1 + ξ e/β > 0`, `e > 0`, e `e < β/(-ξ)`
  quando `ξ < 0`) e que `S(e) = U` exatamente. Também provamos que a fórmula
  de `ξ ≠ 0` converge para a de `ξ = 0` quando `ξ → 0`: o ramo Gumbel do
  algoritmo é o limite contínuo do ramo geral, e não um caso à parte.
  (A escala `β = σ + ξ(u - μ)` em si já está em `GEVtoGPD.lean`.)
  → `gpd_sample_base`, `gpd_sample_pos`, `gpd_sample_lt_endpoint`,
    `gpd_sample_surv`, `gumbel_sample_pos`, `gumbel_sample_surv`,
    `gpd_sample_tendsto_gumbel`.
* **Parte 2 (variância total).** Com `Ẑ = H(m, t, Y)` e `𝓜` a σ-álgebra
  gerada pelo padrão de ocorrências `(m, t)`,
  `Var Ẑ = E[Var(Ẑ | 𝓜)] + Var(E[Ẑ | 𝓜])` (a lei vem do Mathlib,
  `integral_condVar_add_variance_condExp`). Provamos as duas afirmações que o
  texto tira dela: o segundo termo é `≥ 0`, logo a parte condicional nunca
  passa da variância total; e o segundo termo é zero **exatamente** quando a
  média condicional é quase certamente constante.
  → `total_variance`, `cond_part_le_total`, `occurrence_term_eq_zero_iff`,
    e o exemplo do guia (`E[X | 𝓜] = 1`) em `occurrence_term_const`.

## Mapa (texto → Lean)

* `β̂(t_i)`, `ξ̂(t_i)`, `U_i` → `β`, `ξ`, `U` (uma excedência de cada vez).
* `y_i^{(b)} - u` (linhas 4130 e 4132) → `gpdSample β ξ U` e
  `gumbelSample β U`.
* `ẑ_T = H(m, t, Y)` → uma variável aleatória `Z : Ω → ℝ` com
  `MemLp Z 2` (variância finita).
* "conditional on the occurrence pattern `(m, t)`" → uma sub-σ-álgebra
  `𝓜 ≤ m₀`. Condicionar na σ-álgebra gerada por `(m, t)` é o caso do texto.
* Eq. `total_variance_occurrence` → `total_variance`.
* "The second term is non-negative and vanishes exactly when the conditional
  mean is almost surely constant" (linhas 4233 a 4235) →
  `occurrence_term_nonneg` e `occurrence_term_eq_zero_iff`.

## Hipóteses explícitas (além das do texto)

1. `0 < U < 1`: o texto diz `U ~ U(0,1)`; os extremos `0` e `1` têm
   probabilidade zero e são excluídos (em `U = 0` a fórmula não é finita).
2. `Ẑ` tem segundo momento finito (`MemLp Z 2`), implícito em falar de
   `Var(ẑ_T)`.
3. `μ` é uma probabilidade e `𝓜` é sub-σ-álgebra da σ-álgebra ambiente.

Nada é falso no texto. A observação do texto de que a condição "não é
equivalente à ancilaridade de `m`" não é formalizada (é um comentário, não
uma afirmação com conteúdo matemático preciso no texto).
-/
import Mathlib.Probability.CondVar
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope

open MeasureTheory ProbabilityTheory Filter Topology Set Real

namespace MargEVT
namespace BootstrapVariance

/-! ## Parte 1: simulação do excesso pelo método da inversa -/

/-- Excesso simulado para `ξ ≠ 0` (linha 4130): `β (U^{-ξ} - 1)/ξ`. -/
noncomputable def gpdSample (β ξ U : ℝ) : ℝ := β * (U ^ (-ξ) - 1) / ξ

/-- Excesso simulado para `ξ = 0` (linha 4132): `-β log U`. -/
noncomputable def gumbelSample (β U : ℝ) : ℝ := -β * Real.log U

/-- Sobrevivência da GPD para `ξ ≠ 0`: `(1 + ξ e/β)^{-1/ξ}`. -/
noncomputable def gpdSurv (β ξ e : ℝ) : ℝ := (1 + ξ * e / β) ^ (-1 / ξ)

variable {β ξ U : ℝ}

/-- A base da sobrevivência no ponto simulado é `U^{-ξ}`. -/
theorem gpd_sample_base (hβ : 0 < β) (hξ : ξ ≠ 0) :
    1 + ξ * gpdSample β ξ U / β = U ^ (-ξ) := by
  unfold gpdSample
  field_simp
  ring

/-- O ponto simulado está no suporte: `1 + ξ e/β > 0`. -/
theorem gpd_sample_support (hβ : 0 < β) (hξ : ξ ≠ 0) (hU : 0 < U) :
    0 < 1 + ξ * gpdSample β ξ U / β := by
  rw [gpd_sample_base hβ hξ]
  exact rpow_pos_of_pos hU _

/-- Método da inversa: `S(e) = U` exatamente. -/
theorem gpd_sample_surv (hβ : 0 < β) (hξ : ξ ≠ 0) (hU : 0 < U) :
    gpdSurv β ξ (gpdSample β ξ U) = U := by
  unfold gpdSurv
  rw [gpd_sample_base hβ hξ, ← rpow_mul hU.le]
  have : -ξ * (-1 / ξ) = 1 := by field_simp
  rw [this, rpow_one]

/-- O excesso simulado é positivo (o valor gerado fica acima do limiar). -/
theorem gpd_sample_pos (hβ : 0 < β) (hξ : ξ ≠ 0) (hU0 : 0 < U) (hU1 : U < 1) :
    0 < gpdSample β ξ U := by
  unfold gpdSample
  rcases lt_or_gt_of_ne hξ with hneg | hpos
  · -- `ξ < 0`: `U^{-ξ} < 1`, numerador negativo, dividido por `ξ < 0`.
    have h : U ^ (-ξ) < 1 := rpow_lt_one hU0.le hU1 (by linarith)
    apply div_pos_of_neg_of_neg _ hneg
    exact mul_neg_of_pos_of_neg hβ (by linarith)
  · -- `ξ > 0`: `U^{-ξ} > 1`.
    have h : 1 < U ^ (-ξ) := one_lt_rpow_of_pos_of_lt_one_of_neg hU0 hU1 (by linarith)
    exact div_pos (mul_pos hβ (by linarith)) hpos

/-- Com `ξ < 0` o excesso simulado fica abaixo do extremo superior `β/(-ξ)`. -/
theorem gpd_sample_lt_endpoint (hβ : 0 < β) (hξ : ξ < 0) (hU0 : 0 < U) :
    gpdSample β ξ U < β / (-ξ) := by
  unfold gpdSample
  have h : 0 < U ^ (-ξ) := rpow_pos_of_pos hU0 _
  have hξ' : 0 < -ξ := by linarith
  rw [show β * (U ^ (-ξ) - 1) / ξ = β * (1 - U ^ (-ξ)) / (-ξ) by
        field_simp; ring]
  exact div_lt_div_of_pos_right (by nlinarith) hξ'

/-- Ramo Gumbel: o excesso simulado é positivo. -/
theorem gumbel_sample_pos (hβ : 0 < β) (hU0 : 0 < U) (hU1 : U < 1) :
    0 < gumbelSample β U := by
  unfold gumbelSample
  have := Real.log_neg hU0 hU1
  nlinarith

/-- Ramo Gumbel, método da inversa: `exp(-e/β) = U`. -/
theorem gumbel_sample_surv (hβ : 0 < β) (hU : 0 < U) :
    Real.exp (-gumbelSample β U / β) = U := by
  unfold gumbelSample
  rw [show -(-β * Real.log U) / β = Real.log U by field_simp]
  exact Real.exp_log hU

/-- Continuidade em `ξ = 0`: `β (U^{-ξ} - 1)/ξ → -β log U` quando `ξ → 0`.
O ramo `ξ = 0` do algoritmo é o limite do ramo geral. -/
theorem gpd_sample_tendsto_gumbel (hU : 0 < U) :
    Tendsto (fun ξ => gpdSample β ξ U) (𝓝[≠] 0) (𝓝 (gumbelSample β U)) := by
  -- derivada de `ξ ↦ U^{-ξ} = exp(-ξ log U)` em `0` é `-log U`.
  have hd : HasDerivAt (fun ξ : ℝ => Real.exp (-(ξ * Real.log U))) (-Real.log U) 0 := by
    have h1 : HasDerivAt (fun ξ : ℝ => -(ξ * Real.log U)) (-(1 * Real.log U)) 0 :=
      ((hasDerivAt_id 0).mul_const _).neg
    have h2 := h1.exp
    simpa using h2
  have hs := hd.tendsto_slope_zero
  have heq : ∀ ξ : ℝ, ξ ≠ 0 →
      β * (ξ⁻¹ • (Real.exp (-((0 + ξ) * Real.log U)) - Real.exp (-((0 : ℝ) * Real.log U))))
        = gpdSample β ξ U := by
    intro ξ hξ
    unfold gpdSample
    rw [rpow_def_of_pos hU, smul_eq_mul]
    simp only [zero_add, zero_mul, neg_zero, Real.exp_zero]
    rw [show Real.log U * -ξ = -(ξ * Real.log U) by ring]
    field_simp
  have hlim := hs.const_mul β
  unfold gumbelSample
  rw [show -β * Real.log U = β * -Real.log U by ring]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ξ hξ
  exact heq ξ hξ

/-! ## Parte 2: decomposição da variância total -/

section TotalVariance

variable {Ω : Type*} {m₀ 𝓜 : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
  [IsProbabilityMeasure μ] {Z : Ω → ℝ}

/-- Variância nula para uma variável de quadrado integrável equivale a ser
quase certamente constante. -/
lemma variance_eq_zero_iff_ae_const {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    Var[Y; μ] = 0 ↔ ∃ c : ℝ, Y =ᵐ[μ] fun _ => c := by
  constructor
  · intro h
    exact ⟨μ[Y], ae_eq_integral_of_variance_eq_zero hY h⟩
  · rintro ⟨c, hc⟩
    rw [variance_congr hc, variance_eq_integral aemeasurable_const]
    simp

/-- Eq. `total_variance_occurrence`. -/
theorem total_variance (h𝓜 : 𝓜 ≤ m₀) (hZ : MemLp Z 2 μ) :
    Var[Z; μ] = μ[Var[Z; μ | 𝓜]] + Var[μ[Z | 𝓜]; μ] :=
  (integral_condVar_add_variance_condExp h𝓜 hZ).symm

omit [IsProbabilityMeasure μ] in
/-- O termo das ocorrências é não negativo. -/
theorem occurrence_term_nonneg : 0 ≤ Var[μ[Z | 𝓜]; μ] := variance_nonneg _ _

/-- A parte que o bootstrap condicional mira (média da variância condicional)
nunca passa da variância total. -/
theorem cond_part_le_total (h𝓜 : 𝓜 ≤ m₀) (hZ : MemLp Z 2 μ) :
    μ[Var[Z; μ | 𝓜]] ≤ Var[Z; μ] := by
  rw [total_variance h𝓜 hZ]
  linarith [occurrence_term_nonneg (μ := μ) (Z := Z) (𝓜 := 𝓜)]

/-- Linhas 4233 a 4235: o termo das ocorrências é zero exatamente quando a
média condicional é quase certamente constante. -/
theorem occurrence_term_eq_zero_iff (hZ : MemLp Z 2 μ) :
    Var[μ[Z | 𝓜]; μ] = 0 ↔ ∃ c : ℝ, μ[Z | 𝓜] =ᵐ[μ] fun _ => c :=
  variance_eq_zero_iff_ae_const (hZ.condExp one_le_two)

/-- Exemplo do guia ("quando o segundo termo some"): se `E[Z | 𝓜] = c`
quase certamente, a variância total é só a parte condicional. -/
theorem occurrence_term_const (h𝓜 : 𝓜 ≤ m₀) (hZ : MemLp Z 2 μ) {c : ℝ}
    (hc : μ[Z | 𝓜] =ᵐ[μ] fun _ => c) :
    Var[Z; μ] = μ[Var[Z; μ | 𝓜]] := by
  rw [total_variance h𝓜 hZ, (occurrence_term_eq_zero_iff hZ).2 ⟨c, hc⟩, add_zero]

end TotalVariance

end BootstrapVariance
end MargEVT
