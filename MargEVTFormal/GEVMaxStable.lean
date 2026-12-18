/-
Max-estabilidade da GEV e exemplos de domínio de atração (dissertação,
cap. 2, 02_theoretical_background.tex: Teorema de Fisher-Tippett-Gnedenko,
`teo:fisher`, linhas 44 a 69; GEV, eq. `gev`, linhas 59 a 64; a frase sobre
os tipos Fréchet, Gumbel e Weibull, linhas 82 a 91).

## Como ler este arquivo (para a defesa)

O teorema de Fisher-Tippett-Gnedenko (FTG) tem duas metades:

* **necessidade** (a do enunciado do texto): se `F^n(a_n z + b_n) → G(z)`
  com `G` não degenerada, então `G` é GEV. Esta é a parte difícil
  (teorema dos tipos de Khintchine + equação funcional de max-estabilidade)
  e **fica fora do escopo** deste arquivo: o Mathlib não tem o teorema dos
  tipos de convergência;
* **suficiência**: toda GEV de fato aparece como limite. Isso sai da
  **max-estabilidade**: `G(a_n z + b_n)^n = G(z)` com constantes explícitas
  (`maxStable_ne`, `maxStable_gumbel`), logo `G` está no próprio domínio de
  atração (`gev_mem_own_MDA`).

Além disso, três exemplos clássicos com o limite provado por inteiro,
como convergência pontual das funções de distribuição
`F(a_n z + b_n)^n → G(z)` em TODO `z` (as três `G` são contínuas):

| `F`                | `a_n`       | `b_n`   | limite                        | `ξ`     |
|--------------------|-------------|---------|-------------------------------|---------|
| `Exp(1)`           | `1`         | `log n` | Gumbel `exp(-e^{-z})`         | `0`     |
| Pareto(`α`), `x≥1` | `n^{1/α}`   | `0`     | Fréchet `exp(-z^{-α})`, `z>0` | `1/α`   |
| Uniforme(0,1)      | `1/n`       | `1`     | Weibull reversa `e^{z}`, `z<0`| `-1`    |

(`exp_attraction`, `pareto_attraction`, `uniform_attraction`). Os três
limites são identificados com a GEV da eq. `gev` com parâmetros
`(μ, σ, ξ) = (0, 1, 0)`, `(1, 1/α, 1/α)` e `(-1, 1, -1)`. São os exemplos
das linhas 85 a 90 do texto: Gumbel (cauda exponencial), Fréchet (cauda
potência), Weibull (ponto final finito). A ferramenta é o limite
`(1 + t/n)^n → e^t` do Mathlib.

## Mapa (texto → Lean)

* `G(z)` da eq. `gev` (linhas 59 a 64), com `[·]_+` e a convenção
  `0^{-1/ξ} = +∞` para `ξ > 0` → `gevCDF μ σ ξ z`: fora do suporte vale `0`
  se `ξ > 0` e `1` se `ξ < 0`, exatamente o que a convenção do texto dá
  (`exp(-∞) = 0`; para `ξ < 0`, `0^{-1/ξ} = 0` e `exp(0) = 1`). O caso
  `ξ = 0` é a Gumbel (linhas 68 e 90 a 91).
* `P(M_n ≤ z) = F^n(z)` (linha 34; usa a independência) → tomamos `F^n` como
  ponto de partida; `F(a_n z + b_n)^n` é a eq. `ftg_convergencia`.
* `F` da `Exp(1)` → `Fexp`, que é a `cdf (expMeasure 1)` do Mathlib
  (`Fexp_eq_cdf`).

## Hipóteses

`σ > 0`, `n ≥ 1`; no exemplo de Pareto, `α > 0`. Nada acrescentado ao texto.

## Lacunas declaradas

A metade de necessidade do FTG (todo limite não degenerado é GEV) está
provada em `FTGClassification`. Continua não formalizada a caracterização dos
domínios de atração (condições de von Mises, variação regular). Nada é falso
no texto.
-/
import Mathlib

open Filter Topology Real

namespace MargEVT
namespace GEVMaxStable

/-! ## 1. A GEV e a max-estabilidade -/

/-- Função de distribuição GEV (eq. `gev`), com a convenção do texto fora do
suporte. -/
noncomputable def gevCDF (μ σ ξ z : ℝ) : ℝ :=
  if ξ = 0 then exp (-exp (-((z - μ) / σ)))
  else if 0 < 1 + ξ * ((z - μ) / σ) then exp (-((1 + ξ * ((z - μ) / σ)) ^ (-1 / ξ)))
  else if 0 < ξ then 0 else 1

/-- Constantes de normalização da max-estabilidade, `ξ ≠ 0`:
`a_n = n^ξ`, `b_n = μ(1 - n^ξ) + σ(n^ξ - 1)/ξ`. -/
noncomputable def aN (ξ : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ ξ
noncomputable def bN (μ σ ξ : ℝ) (n : ℕ) : ℝ :=
  μ * (1 - (n : ℝ) ^ ξ) + σ * ((n : ℝ) ^ ξ - 1) / ξ

/-- **Max-estabilidade, `ξ ≠ 0`**: `G(a_n z + b_n)^n = G(z)`. -/
theorem maxStable_ne {μ σ ξ : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0) {n : ℕ} (hn : 1 ≤ n) (z : ℝ) :
    gevCDF μ σ ξ (aN ξ n * z + bN μ σ ξ n) ^ n = gevCDF μ σ ξ z := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set c := (n : ℝ) ^ ξ with hcdef
  have hc : 0 < c := rpow_pos_of_pos hn0 ξ
  set s := 1 + ξ * ((z - μ) / σ) with hsdef
  have key : 1 + ξ * ((aN ξ n * z + bN μ σ ξ n - μ) / σ) = c * s := by
    simp only [aN, bN, hsdef]
    rw [← hcdef]
    field_simp
    ring
  unfold gevCDF
  rw [if_neg hξ, if_neg hξ, key]
  by_cases hs : 0 < s
  · rw [if_pos (mul_pos hc hs), if_pos hs, ← exp_natCast_mul]
    congr 1
    have hcpow : c ^ (-1 / ξ) = (n : ℝ)⁻¹ := by
      rw [hcdef, ← rpow_mul hn0.le, show ξ * (-1 / ξ) = -1 by field_simp, rpow_neg_one]
    rw [mul_rpow hc.le hs.le, hcpow, mul_neg, ← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul]
  · have hcs : ¬ 0 < c * s := fun h => hs (pos_of_mul_pos_right h hc.le)
    rw [if_neg hcs, if_neg hs]
    split_ifs
    · exact zero_pow (by omega)
    · exact one_pow n

/-- **Max-estabilidade, `ξ = 0` (Gumbel)**: `G(z + σ log n)^n = G(z)`
(`a_n = 1`, `b_n = σ log n`). -/
theorem maxStable_gumbel {μ σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 1 ≤ n) (z : ℝ) :
    gevCDF μ σ 0 (z + σ * log n) ^ n = gevCDF μ σ 0 z := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold gevCDF
  rw [if_pos rfl, if_pos rfl, ← exp_natCast_mul]
  congr 1
  have h : (z + σ * log n - μ) / σ = (z - μ) / σ + log n := by
    field_simp
    ring
  rw [h, neg_add, exp_add, exp_neg (log n), exp_log hn0, mul_neg, mul_comm (exp _) _,
    ← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul]

/-- **Suficiência no FTG**: toda GEV está no próprio domínio de atração, com
as constantes da max-estabilidade (a sequência é até constante). -/
theorem gev_mem_own_MDA {μ σ ξ : ℝ} (hσ : 0 < σ) (z : ℝ) :
    Tendsto (fun n : ℕ => gevCDF μ σ ξ
        ((if ξ = 0 then 1 else aN ξ n) * z + (if ξ = 0 then σ * log n else bN μ σ ξ n)) ^ n)
      atTop (𝓝 (gevCDF μ σ ξ z)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  by_cases hξ : ξ = 0
  · subst hξ
    rw [if_pos rfl, if_pos rfl, one_mul]
    exact (maxStable_gumbel hσ hn z).symm
  · rw [if_neg hξ, if_neg hξ]
    exact (maxStable_ne hσ hξ hn z).symm

/-! ## 2. Exemplos de domínio de atração -/

/-- `n ↦ log n` tende a `+∞`. -/
lemma tendsto_log_nat : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- Função de distribuição da `Exp(1)`. -/
noncomputable def Fexp (x : ℝ) : ℝ := if 0 ≤ x then 1 - exp (-x) else 0

lemma Fexp_eq_cdf (x : ℝ) : Fexp x = ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) x := by
  rw [ProbabilityTheory.cdf_expMeasure_eq one_pos, Fexp, one_mul]

/-- **Exponencial → Gumbel**: `F(z + log n)^n → exp(-e^{-z})`, isto é,
`M_n - log n` converge para a Gumbel (`gevCDF 0 1 0`). -/
theorem exp_attraction (z : ℝ) :
    Tendsto (fun n : ℕ => Fexp (z + log n) ^ n) atTop (𝓝 (gevCDF 0 1 0 z)) := by
  have hG : gevCDF 0 1 0 z = exp (-exp (-z)) := by simp [gevCDF]
  rw [hG]
  refine (tendsto_one_add_div_pow_exp (-exp (-z))).congr' ?_
  filter_upwards [tendsto_log_nat.eventually_ge_atTop (-z), eventually_ge_atTop 1] with n hlog hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Fexp, if_pos (by linarith), neg_add, exp_add, exp_neg (log n), exp_log hn0]
  congr 1
  field_simp
  ring

/-- Função de distribuição de Pareto com índice `α`: `1 - x^{-α}` para `x ≥ 1`. -/
noncomputable def Fpareto (α x : ℝ) : ℝ := if 1 ≤ x then 1 - x ^ (-α) else 0

/-- **Pareto → Fréchet**: `F(n^{1/α} z)^n → G(z)` com `G` a GEV de
parâmetros `(1, 1/α, 1/α)`, isto é, `exp(-z^{-α})` para `z > 0` e `0` para
`z ≤ 0`. -/
theorem pareto_attraction {α : ℝ} (hα : 0 < α) (z : ℝ) :
    Tendsto (fun n : ℕ => Fpareto α ((n : ℝ) ^ (1 / α) * z) ^ n) atTop
      (𝓝 (gevCDF 1 (1 / α) (1 / α) z)) := by
  have hξ : (1 / α) ≠ 0 := by positivity
  have hs : 1 + 1 / α * ((z - 1) / (1 / α)) = z := by field_simp; ring
  have hexp : -1 / (1 / α) = -α := by field_simp
  by_cases hz : 0 < z
  · have hG : gevCDF 1 (1 / α) (1 / α) z = exp (-z ^ (-α)) := by
      simp only [gevCDF, if_neg hξ, hs, if_pos hz, hexp]
    rw [hG]
    refine (tendsto_one_add_div_pow_exp (-z ^ (-α))).congr' ?_
    have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / α)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hpow.eventually_ge_atTop (1 / z), eventually_ge_atTop 1] with n hbig hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hge : 1 ≤ (n : ℝ) ^ (1 / α) * z := by
      have := mul_le_mul_of_nonneg_right hbig hz.le
      rwa [one_div_mul_cancel hz.ne'] at this
    have hrp : ((n : ℝ) ^ (1 / α)) ^ (-α) = (n : ℝ)⁻¹ := by
      rw [← rpow_mul hn0.le, show 1 / α * -α = -1 by field_simp, rpow_neg_one]
    rw [Fpareto, if_pos hge, mul_rpow (rpow_nonneg hn0.le _) hz.le, hrp]
    congr 1
    field_simp
    ring
  · have hG : gevCDF 1 (1 / α) (1 / α) z = 0 := by
      have hpos : 0 < 1 / α := by positivity
      simp only [gevCDF, if_neg hξ, hs, if_neg hz, if_pos hpos]
    rw [hG]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hle : (n : ℝ) ^ (1 / α) * z ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (rpow_nonneg hn0.le _) (not_lt.1 hz)
    rw [Fpareto, if_neg (by linarith), zero_pow (by omega)]

/-- Função de distribuição da Uniforme(0,1). -/
noncomputable def Funif (x : ℝ) : ℝ := if x < 0 then 0 else if x ≤ 1 then x else 1

/-- **Uniforme → Weibull reversa**: `F(1 + z/n)^n → G(z)`, isto é,
`n(M_n - 1)` converge para a GEV de parâmetros `(-1, 1, -1)`: `e^{z}` para
`z < 0` e `1` para `z ≥ 0`. -/
theorem uniform_attraction (z : ℝ) :
    Tendsto (fun n : ℕ => Funif (1 + z / n) ^ n) atTop (𝓝 (gevCDF (-1) 1 (-1) z)) := by
  have hξ : (-1 : ℝ) ≠ 0 := by norm_num
  have hs : 1 + -1 * ((z - -1) / 1) = -z := by ring
  by_cases hz : z < 0
  · have hG : gevCDF (-1) 1 (-1) z = exp z := by
      simp only [gevCDF, if_neg hξ, hs, if_pos (neg_pos.2 hz)]
      norm_num
    rw [hG]
    refine (tendsto_one_add_div_pow_exp z).congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (-z)
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hnN : -z ≤ n := le_trans hN (by exact_mod_cast le_trans (le_max_left _ _) hn)
    have h1 : 0 ≤ 1 + z / n := by
      rw [← sub_nonneg]
      have : -z / n ≤ 1 := (div_le_one hn0).2 hnN
      have : z / n = -(-z / n) := by ring
      linarith
    have h2 : 1 + z / n ≤ 1 := by
      have : z / n < 0 := div_neg_of_neg_of_pos hz hn0
      linarith
    rw [Funif, if_neg (not_lt.2 h1), if_pos h2]
  · have hG : gevCDF (-1) 1 (-1) z = 1 := by
      have hz' : ¬ 0 < -z := by linarith [not_lt.1 hz]
      simp only [gevCDF, if_neg hξ, hs, if_neg hz']
      norm_num
    rw [hG]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : 1 ≤ 1 + z / n := by
      have : 0 ≤ z / n := div_nonneg (not_lt.1 hz) hn0.le
      linarith
    rw [Funif, if_neg (by linarith)]
    split_ifs with h
    · rw [le_antisymm h h1, one_pow]
    · rw [one_pow]

end GEVMaxStable
end MargEVT

#print axioms MargEVT.GEVMaxStable.maxStable_ne
#print axioms MargEVT.GEVMaxStable.maxStable_gumbel
#print axioms MargEVT.GEVMaxStable.gev_mem_own_MDA
#print axioms MargEVT.GEVMaxStable.Fexp_eq_cdf
#print axioms MargEVT.GEVMaxStable.exp_attraction
#print axioms MargEVT.GEVMaxStable.pareto_attraction
#print axioms MargEVT.GEVMaxStable.uniform_attraction
