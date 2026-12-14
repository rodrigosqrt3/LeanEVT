/-
Formalização do nível de retorno condicional (abordagem A; dissertação,
cap. 3, 03_methodology.tex, eqs. `fann_cond`, `fann_gev` e `rl_cond`).

## Como ler este arquivo (para a defesa)

As equações já estão formalizadas em outros arquivos:

* `fann_cond` e `fann_gev` (`G(z | x*) = exp(-Λ(A_z))` é a GEV): é
  `PPEquivalence.pp_gev` (com covariáveis fixas, a intensidade não depende
  de `t` e a integral em `t` dá fator 1).
* `rl_cond` (`z_T(x*)` resolve `G(z_T | x*) = 1 - 1/T`): é
  `GPDQuantile.gev_return_level` (e `gev_return_level_gumbel` para `ξ* = 0`).

Aqui ficam as afirmações do texto e do guia **sobre o nível** em si:

* `z_T` cresce com `T` (`zT_strictMono`).
* Com `ξ* < 0` o nível tem teto: `z_T → y_+ = μ* - σ*/ξ*` quando
  `T → ∞` (`zT_tendsto_endpoint`; pergunta da banca).
* A fórmula de `ξ* ≠ 0` converge para a de Gumbel quando `ξ* → 0`
  (`zT_tendsto_gumbel`; passo 6 do guia).
* Observação de exposição: um passo de `1/365` contra `1/365,25` dá
  diferença de exposição anual de `0,068%` (diário) e `0,34%` (semanal)
  (`exposure_gap_daily`, `exposure_gap_weekly`).

## Mapa (texto → Lean)

* `μ*`, `σ*`, `ξ*` → `μ`, `σ`, `ξ`.
* `z_T(x*)` → `zT μ σ ξ T`; `c = -log(1 - 1/T)` → `cT T`.

## Hipóteses explícitas

`σ > 0`, `T > 1`. O exemplo numérico `z_100 = 108,41` (envolve `exp` e
`log`) não é verificado aqui.
-/
import MargEVTFormal.GPDQuantile

open Filter Topology Real

namespace MargEVT
namespace ConditionalRL

open BootstrapVariance

/-- `c(T) = -log(1 - 1/T)`. -/
noncomputable def cT (T : ℝ) : ℝ := -Real.log (1 - 1 / T)

/-- Nível condicional, eq. `rl_cond`. -/
noncomputable def zT (μ σ ξ T : ℝ) : ℝ := μ + σ / ξ * (cT T ^ (-ξ) - 1)

variable {μ σ ξ T : ℝ}

lemma cT_pos (hT : 1 < T) : 0 < cT T := by
  unfold cT
  have h0 : 0 < 1 - 1 / T := by
    have : 1 / T < 1 := (div_lt_one (by linarith)).2 hT
    linarith
  have h1 : 1 - 1 / T < 1 := by
    have : 0 < 1 / T := by positivity
    linarith
  linarith [Real.log_neg h0 h1]

/-- `c(T)` decresce com `T`. -/
lemma cT_strictAnti {T₁ T₂ : ℝ} (h1 : 1 < T₁) (h12 : T₁ < T₂) : cT T₂ < cT T₁ := by
  unfold cT
  have hT₂ : 1 < T₂ := h1.trans h12
  have a1 : 0 < 1 - 1 / T₁ := by
    have : 1 / T₁ < 1 := (div_lt_one (by linarith)).2 h1
    linarith
  have hlt : 1 - 1 / T₁ < 1 - 1 / T₂ := by
    have : 1 / T₂ < 1 / T₁ := one_div_lt_one_div_of_lt (by linarith) h12
    linarith
  have := Real.log_lt_log a1 hlt
  linarith

/-- O nível cresce com o período de retorno. -/
theorem zT_strictMono (hσ : 0 < σ) (hξ : ξ ≠ 0) {T₁ T₂ : ℝ} (h1 : 1 < T₁) (h12 : T₁ < T₂) :
    zT μ σ ξ T₁ < zT μ σ ξ T₂ := by
  have hc2 : 0 < cT T₂ := cT_pos (h1.trans h12)
  have hc : cT T₂ < cT T₁ := cT_strictAnti h1 h12
  unfold zT
  rcases lt_or_gt_of_ne hξ with hneg | hpos
  · -- `ξ < 0`: expoente `-ξ > 0`, a potência decresce com `c`; `σ/ξ < 0`.
    have hp : cT T₂ ^ (-ξ) < cT T₁ ^ (-ξ) := rpow_lt_rpow hc2.le hc (by linarith)
    have hk : σ / ξ < 0 := div_neg_of_pos_of_neg hσ hneg
    nlinarith
  · -- `ξ > 0`: expoente negativo, a potência cresce quando `c` decresce.
    have hp : cT T₁ ^ (-ξ) < cT T₂ ^ (-ξ) := rpow_lt_rpow_of_neg hc2 hc (by linarith)
    have hk : 0 < σ / ξ := div_pos hσ hpos
    nlinarith

/-- `c(T) → 0` quando `T → ∞`. -/
lemma cT_tendsto_zero : Tendsto cT atTop (𝓝 0) := by
  have h1 : Tendsto (fun T : ℝ => 1 / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h : Tendsto (fun T : ℝ => 1 - 1 / T) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  have hl := ((Real.continuousAt_log one_ne_zero).tendsto.comp h).neg
  rw [Real.log_one, neg_zero] at hl
  exact hl.congr (fun T => by simp [cT])

/-- Com `ξ* < 0`, o nível tem teto: `z_T → μ* - σ*/ξ*` (o extremo superior). -/
theorem zT_tendsto_endpoint (hξ : ξ < 0) :
    Tendsto (fun T => zT μ σ ξ T) atTop (𝓝 (μ - σ / ξ)) := by
  have hp : Tendsto (fun T => cT T ^ (-ξ)) atTop (𝓝 ((0 : ℝ) ^ (-ξ))) :=
    (Real.continuousAt_rpow_const 0 (-ξ) (Or.inr (by linarith))).tendsto.comp cT_tendsto_zero
  rw [zero_rpow (by linarith)] at hp
  have h := (hp.sub_const 1).const_mul (σ / ξ) |>.const_add μ
  rw [show μ + σ / ξ * (0 - 1) = μ - σ / ξ by ring] at h
  exact h.congr (fun T => by simp only [zT])

/-- Limite de Gumbel do nível: quando `ξ → 0`,
`z_T → μ - σ log(-log(1 - 1/T))`. -/
theorem zT_tendsto_gumbel (hT : 1 < T) :
    Tendsto (fun ξ => zT μ σ ξ T) (𝓝[≠] 0) (𝓝 (μ - σ * Real.log (cT T))) := by
  have h := (gpd_sample_tendsto_gumbel (β := σ) (cT_pos hT)).const_add μ
  have hg : μ + gumbelSample σ (cT T) = μ - σ * Real.log (cT T) := by
    unfold gumbelSample; ring
  rw [hg] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ξ hξ
  unfold gpdSample zT
  ring

/-- Exposição de um ano simulado com passo `1/365,25` em vez de `1/365`:
falta `0,068%` (entre `0,068%` e `0,069%`). -/
theorem exposure_gap_daily :
    0.00068 < 1 - (365 : ℝ) / 365.25 ∧ 1 - (365 : ℝ) / 365.25 < 0.00069 := by
  constructor <;> norm_num

/-- Semanal (`52` passos contra `365,25/7` semanas): falta `0,34%`. -/
theorem exposure_gap_weekly :
    0.0034 < 1 - (52 : ℝ) / (365.25 / 7) ∧ 1 - (52 : ℝ) / (365.25 / 7) < 0.0035 := by
  constructor <;> norm_num

end ConditionalRL
end MargEVT
