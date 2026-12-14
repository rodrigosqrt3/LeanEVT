/-
Formalização da Seção "Connection between the Excess Distribution and the
Quantile Function" (dissertação, cap. 2, 02_theoretical_background.tex,
eqs. `tail_quantile` e `quantil`, linhas 229 a 260) e do parágrafo das
classes de cauda que a precede (linhas 215 a 226).

## Como ler este arquivo (para a defesa)

* **Eq. `quantil` (inversão).** Com `ζ_u = P(Y > u)`, escala `β > 0`,
  `ξ ≠ 0` e `0 < p < ζ_u`, o ponto `z = u + (β/ξ)[(p/ζ_u)^{-ξ} - 1]`
  resolve `ζ_u [1 + ξ (z-u)/β]^{-1/ξ} = p`, fica acima de `u`, e é a **única**
  solução no suporte. → `quantile_eq_formula`, `quantile_solves`,
  `quantile_gt`, `quantile_unique`.
  O excesso `z - u` é exatamente o `gpdSample β ξ (p/ζ_u)` do bootstrap
  (`BootstrapVariance.lean`): quantil e simulação pela inversa são a mesma
  conta, com `U` no lugar de `p/ζ_u`.
* **Caso `ξ = 0`.** `z = u + β log(ζ_u/p)` resolve `ζ_u e^{-(z-u)/β} = p`,
  unicamente, e é o limite da fórmula geral quando `ξ → 0` ("the continuous
  limit", linha 259). → `quantile_gumbel_solves`, `quantile_gumbel_unique`,
  `quantile_tendsto_gumbel`.
* **Classes de cauda.** Para `ξ < 0`, o extremo `u - β/ξ` não depende do
  limiar: é o extremo `μ - σ/ξ` da GEV (`endpoint_coherent`). Para `ξ > 0`,
  a sobrevivência da GPD é regularmente variante com índice `-1/ξ`
  (`gpd_regular_variation`).
* **Nível de retorno da GEV** (passo final do guia, Coles §3.1.3):
  `z_T = μ + (σ/ξ)[(-log(1 - 1/T))^{-ξ} - 1]` resolve `G(z_T) = 1 - 1/T`, e
  `z_T = μ - σ log(-log(1 - 1/T))` no caso `ξ = 0`. → `gev_return_level`,
  `gev_return_level_gumbel`.

## Mapa (texto → Lean)

* `ζ_u`, `β(u)`, `p` → `ζ`, `β`, `p`.
* `[1 + ξ y/β]^{-1/ξ}` → `gpdSurv β ξ y` (de `BootstrapVariance.lean`).
* `F^{-1}(1-p)` → `u + gpdSample β ξ (p/ζ)`.
* `G` da GEV → `GEVMaxStable.gevCDF`.

## Hipóteses explícitas

1. `0 < p < ζ_u` (o texto pede `p < ζ_u`; `p > 0` é implícito, pois é uma
   probabilidade de excedência de um quantil alto).
2. `β > 0`, `σ > 0`, `T > 1`.
3. A primeira igualdade de `tail_quantile` (regra do produto) é a definição
   de probabilidade condicional e não é repetida aqui; o conteúdo formal é a
   inversão.

A distinção entre `ζ_u` e `Λ(A_u)` (linhas 238 a 245) é um alerta de
interpretação, não uma afirmação a provar.
-/
import MargEVTFormal.BootstrapVariance
import MargEVTFormal.GEVMaxStable

open Filter Topology Real

namespace MargEVT
namespace GPDQuantile

open BootstrapVariance

variable {u β ξ ζ p : ℝ}

/-! ## Inversão, `ξ ≠ 0` -/

/-- O excesso do quantil é o `gpdSample` com `U = p/ζ`: a fórmula do texto. -/
theorem quantile_eq_formula :
    u + gpdSample β ξ (p / ζ) = u + β / ξ * ((p / ζ) ^ (-ξ) - 1) := by
  unfold gpdSample; ring

/-- Eq. `quantil` resolve eq. `tail_quantile`: `ζ · S(z - u) = p`. -/
theorem quantile_solves (hβ : 0 < β) (hξ : ξ ≠ 0) (hζ : 0 < ζ) (hp : 0 < p) :
    ζ * gpdSurv β ξ ((u + gpdSample β ξ (p / ζ)) - u) = p := by
  rw [add_sub_cancel_left, gpd_sample_surv hβ hξ (div_pos hp hζ)]
  field_simp

/-- O quantil fica acima do limiar (é para isso que se pede `p < ζ_u`). -/
theorem quantile_gt (hβ : 0 < β) (hξ : ξ ≠ 0) (hp : 0 < p) (hpζ : p < ζ) :
    u < u + gpdSample β ξ (p / ζ) := by
  have hζ : 0 < ζ := hp.trans hpζ
  have := gpd_sample_pos hβ hξ (div_pos hp hζ) ((div_lt_one hζ).2 hpζ)
  linarith

/-- Unicidade: qualquer excesso `e` no suporte com `ζ · S(e) = p` é o da
fórmula. -/
theorem quantile_unique (hβ : 0 < β) (hξ : ξ ≠ 0) (hζ : 0 < ζ) {e : ℝ}
    (hsupp : 0 < 1 + ξ * e / β) (h : ζ * gpdSurv β ξ e = p) :
    e = gpdSample β ξ (p / ζ) := by
  have hS : gpdSurv β ξ e = p / ζ := by
    rw [← h]; field_simp
  unfold gpdSurv at hS
  -- eleva os dois lados a `-ξ`.
  have hbase : 1 + ξ * e / β = (p / ζ) ^ (-ξ) := by
    rw [← hS, ← rpow_mul hsupp.le]
    have : -1 / ξ * -ξ = 1 := by field_simp
    rw [this, rpow_one]
  unfold gpdSample
  rw [← hbase]
  field_simp
  ring

/-! ## Caso `ξ = 0` -/

/-- `ξ = 0`: `z = u + β log(ζ/p)` resolve `ζ e^{-(z-u)/β} = p`. -/
theorem quantile_gumbel_solves (hβ : 0 < β) (hζ : 0 < ζ) (hp : 0 < p) :
    ζ * Real.exp (-((u + β * Real.log (ζ / p)) - u) / β) = p := by
  rw [add_sub_cancel_left, show -(β * Real.log (ζ / p)) / β = Real.log (p / ζ) by
    rw [Real.log_div hζ.ne' hp.ne', Real.log_div hp.ne' hζ.ne']; field_simp; ring]
  rw [Real.exp_log (div_pos hp hζ)]
  field_simp

/-- `ξ = 0`: unicidade. -/
theorem quantile_gumbel_unique (hβ : 0 < β) (hζ : 0 < ζ) (hp : 0 < p) {e : ℝ}
    (h : ζ * Real.exp (-e / β) = p) : e = β * Real.log (ζ / p) := by
  have h1 : Real.exp (-e / β) = p / ζ := by rw [← h]; field_simp
  have h2 : -e / β = Real.log (p / ζ) := by
    rw [← h1, Real.log_exp]
  rw [Real.log_div hp.ne' hζ.ne'] at h2
  rw [Real.log_div hζ.ne' hp.ne']
  field_simp at h2
  linarith

/-- "For `ξ = 0`, the continuous limit is `u + β log(ζ_u/p)`" (linha 259). -/
theorem quantile_tendsto_gumbel (hζ : 0 < ζ) (hp : 0 < p) :
    Tendsto (fun ξ => u + gpdSample β ξ (p / ζ)) (𝓝[≠] 0)
      (𝓝 (u + β * Real.log (ζ / p))) := by
  have h := (gpd_sample_tendsto_gumbel (β := β) (div_pos hp hζ)).const_add u
  have hg : gumbelSample β (p / ζ) = β * Real.log (ζ / p) := by
    unfold gumbelSample
    rw [Real.log_div hp.ne' hζ.ne', Real.log_div hζ.ne' hp.ne']; ring
  rwa [hg] at h

/-! ## Classes de cauda -/

/-- `ξ < 0`: o extremo do modelo de excessos, `u - β/ξ` com
`β = σ + ξ(u - μ)`, é o extremo `μ - σ/ξ` da GEV, qualquer que seja `u`. -/
theorem endpoint_coherent {μ σ : ℝ} (hξ : ξ ≠ 0) :
    u - (σ + ξ * (u - μ)) / ξ = μ - σ / ξ := by
  field_simp; ring

/-- `ξ > 0`: a sobrevivência da GPD é regularmente variante com índice
`-1/ξ`: `S(tx)/S(t) → x^{-1/ξ}` quando `t → ∞`. -/
theorem gpd_regular_variation (hβ : 0 < β) (hξ : 0 < ξ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t => gpdSurv β ξ (t * x) / gpdSurv β ξ t) atTop (𝓝 (x ^ (-1 / ξ))) := by
  -- a razão das bases tende a `x`.
  have hc : 0 < ξ / β := div_pos hξ hβ
  have hinner : Tendsto (fun t : ℝ => (t⁻¹ + ξ / β * x) / (t⁻¹ + ξ / β)) atTop
      (𝓝 ((0 + ξ / β * x) / (0 + ξ / β))) := by
    apply Tendsto.div _ _ (by positivity)
    · exact tendsto_inv_atTop_zero.add tendsto_const_nhds
    · exact tendsto_inv_atTop_zero.add tendsto_const_nhds
  have hlim : (0 + ξ / β * x) / (0 + ξ / β) = x := by field_simp; ring
  rw [hlim] at hinner
  have hcont := (Real.continuousAt_rpow_const x (-1 / ξ) (Or.inl hx.ne')).tendsto.comp hinner
  refine hcont.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hA : 0 < 1 + ξ * (t * x) / β := by positivity
  have hB : 0 < 1 + ξ * t / β := by positivity
  simp only [Function.comp, gpdSurv]
  rw [← Real.div_rpow hA.le hB.le]
  congr 1
  field_simp

/-! ## Nível de retorno da GEV -/

/-- `ξ ≠ 0`: `z_T = μ + (σ/ξ)[(-log(1 - 1/T))^{-ξ} - 1]` resolve
`G(z_T) = 1 - 1/T`. -/
theorem gev_return_level {μ σ T : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0) (hT : 1 < T) :
    GEVMaxStable.gevCDF μ σ ξ (μ + σ / ξ * ((-Real.log (1 - 1 / T)) ^ (-ξ) - 1))
      = 1 - 1 / T := by
  have hq0 : 0 < 1 - 1 / T := by
    have : 1 / T < 1 := (div_lt_one (by linarith)).2 hT
    linarith
  have hq1 : 1 - 1 / T < 1 := by
    have : 0 < 1 / T := by positivity
    linarith
  set y := -Real.log (1 - 1 / T) with hy
  have hy0 : 0 < y := by
    have := Real.log_neg hq0 hq1
    linarith
  have hbase : 1 + ξ * ((μ + σ / ξ * (y ^ (-ξ) - 1) - μ) / σ) = y ^ (-ξ) := by
    field_simp; ring
  unfold GEVMaxStable.gevCDF
  have hpos : 0 < y ^ (-ξ) := rpow_pos_of_pos hy0 _
  simp only [hξ, hbase, hpos, ↓reduceIte]
  rw [← rpow_mul hy0.le]
  have : -ξ * (-1 / ξ) = 1 := by field_simp
  rw [this, rpow_one, hy, neg_neg, Real.exp_log hq0]

/-- `ξ = 0`: `z_T = μ - σ log(-log(1 - 1/T))`. -/
theorem gev_return_level_gumbel {μ σ T : ℝ} (hσ : 0 < σ) (hT : 1 < T) :
    GEVMaxStable.gevCDF μ σ 0 (μ - σ * Real.log (-Real.log (1 - 1 / T))) = 1 - 1 / T := by
  have hq0 : 0 < 1 - 1 / T := by
    have : 1 / T < 1 := (div_lt_one (by linarith)).2 hT
    linarith
  have hq1 : 1 - 1 / T < 1 := by
    have : 0 < 1 / T := by positivity
    linarith
  have hy0 : 0 < -Real.log (1 - 1 / T) := by
    have := Real.log_neg hq0 hq1
    linarith
  unfold GEVMaxStable.gevCDF
  simp only [↓reduceIte]
  have : -((μ - σ * Real.log (-Real.log (1 - 1 / T)) - μ) / σ)
      = Real.log (-Real.log (1 - 1 / T)) := by
    field_simp; ring
  rw [this, Real.exp_log hy0, neg_neg, Real.exp_log hq0]

end GPDQuantile
end MargEVT
