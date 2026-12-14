/-
Formalização do parágrafo sobre dependência e índice extremal (dissertação,
cap. 2, 02_theoretical_background.tex, linhas 470 a 479) e da
declusterização por runs (cap. 3, 03_methodology.tex, linhas 651 a 668).

## Como ler este arquivo (para a defesa)

O teorema de Leadbetter (convergência para `G^θ` sob `D(u_n)`) é citado no
texto e não é formalizado (como Fisher–Tippett, está fora do escopo). O que o
texto *afirma a partir dele* é formalizado:

* **`G^θ` é de novo GEV, com a mesma forma.** Para `ξ ≠ 0` e `θ > 0`,
  `G(z)^θ = GEV(μ*, σ*, ξ)(z)` com `σ* = σ θ^ξ` e
  `μ* = μ - (σ/ξ)(1 - θ^ξ)`, para todo `z`, inclusive fora do suporte.
  → `gev_pow_theta`. Para `ξ = 0`, `μ* = μ + σ log θ`, `σ* = σ`.
  → `gev_pow_theta_gumbel`. A fórmula geral converge para a de Gumbel quando
  `ξ → 0` (`mu_star_tendsto`, `sigma_star_tendsto`): é a "conferência de
  coerência" do guia.
* **O máximo da série dependente é estocasticamente menor**: com
  `0 < θ ≤ 1`, `G ≤ G^θ` ponto a ponto. → `gev_le_pow_theta`.
* **`1/θ` como tamanho de grupo, no exemplo da média móvel máxima**
  `Y_i = max(W_{i-1}, W_i)`: se `n (1 - F_Y(u_n)) → τ`, com `F_Y = F_W²`,
  então `P(M_n ≤ u_n) = F_W(u_n)^{n+1} → e^{-τ/2}`, isto é, `θ = 1/2`.
  → `moving_max_theta`.
* **Coerência com a declusterização**: se os grupos são Poisson com taxa
  `θ Λ`, `P(M ≤ z) = e^{-θΛ} = (e^{-Λ})^θ`. → `cluster_rate`.
* **Regra de runs**: implementação executável e o exemplo do guia (limiar 30):
  `r = 1` dá os máximos `35, 31, 41` e `r = 2` dá `35, 41`, com 6
  excedências, logo `m/N_exc = 1/2` e `1/3`. → `runs_example_r1`,
  `runs_example_r2`, `runs_example_exc`.

## Mapa (texto → Lean)

* `G` (GEV) → `GEVMaxStable.gevCDF μ σ ξ`; `G^θ` → `gevCDF μ σ ξ z ^ θ`
  (potência real).
* "same shape and modified location and scale" (linha 475) →
  `gev_pow_theta`, com `μ*` e `σ*` explícitos (Coles, 2001, §5.2).
* `F_W(u_n)` → `F n`; a hipótese `n (1 - F_Y(u_n)) → τ` → `hτ` com
  `F_Y = F_W²`.
* Runs com comprimento `r` (linhas 651 a 660) → `clusterMaxima u r xs`.

## Hipóteses explícitas

1. `θ > 0` (o texto tem `θ ∈ (0,1]`; a monotonicidade usa também `θ ≤ 1`).
2. No exemplo da média móvel, a identidade `F_Y = F_W²` e
   `P(M_n ≤ u) = F_W(u)^{n+1}` usam a independência dos `W_i`; aqui elas
   entram como a forma das funções (o conteúdo é o limite).
3. Na regra de runs os dados são naturais (o exemplo é inteiro); a regra é a
   mesma para reais.
-/
import MargEVTFormal.BootstrapVariance
import MargEVTFormal.GEVMaxStable

open Filter Topology Real

namespace MargEVT
namespace ExtremalIndex

open GEVMaxStable BootstrapVariance

variable {μ σ ξ θ : ℝ}

/-! ## `G^θ` é GEV -/

/-- Locação e escala de `G^θ`, `ξ ≠ 0`. -/
noncomputable def muStar (μ σ ξ θ : ℝ) : ℝ := μ - σ / ξ * (1 - θ ^ ξ)
noncomputable def sigmaStar (σ ξ θ : ℝ) : ℝ := σ * θ ^ ξ

lemma base_star (hσ : 0 < σ) (hξ : ξ ≠ 0) (hθ : 0 < θ) (z : ℝ) :
    1 + ξ * ((z - muStar μ σ ξ θ) / sigmaStar σ ξ θ)
      = (1 + ξ * ((z - μ) / σ)) / θ ^ ξ := by
  have ht : 0 < θ ^ ξ := rpow_pos_of_pos hθ _
  unfold muStar sigmaStar
  field_simp
  ring

/-- **`G^θ = GEV(μ*, σ*, ξ)`**, para todo `z` (dentro e fora do suporte). -/
theorem gev_pow_theta (hσ : 0 < σ) (hξ : ξ ≠ 0) (hθ : 0 < θ) (z : ℝ) :
    gevCDF μ σ ξ z ^ θ = gevCDF (muStar μ σ ξ θ) (sigmaStar σ ξ θ) ξ z := by
  have ht : 0 < θ ^ ξ := rpow_pos_of_pos hθ _
  set s := 1 + ξ * ((z - μ) / σ) with hs
  unfold gevCDF
  rw [base_star hσ hξ hθ z, ← hs]
  by_cases hs0 : 0 < s
  · have hq : 0 < s / θ ^ ξ := div_pos hs0 ht
    simp only [hξ, hs0, hq, ↓reduceIte]
    rw [← Real.exp_mul, Real.div_rpow hs0.le ht.le, ← rpow_mul hθ.le]
    have : ξ * (-1 / ξ) = -1 := by field_simp
    rw [this, rpow_neg_one]
    congr 1
    field_simp
  · have hq : ¬ 0 < s / θ ^ ξ := fun h => hs0 ((div_pos_iff_of_pos_right ht).1 h)
    simp only [hξ, hs0, hq, ↓reduceIte]
    split_ifs
    · exact zero_rpow hθ.ne'
    · exact one_rpow θ

/-- `ξ = 0`: `G^θ` é Gumbel com `μ* = μ + σ log θ` e a mesma escala. -/
theorem gev_pow_theta_gumbel (hσ : 0 < σ) (hθ : 0 < θ) (z : ℝ) :
    gevCDF μ σ 0 z ^ θ = gevCDF (μ + σ * Real.log θ) σ 0 z := by
  unfold gevCDF
  simp only [↓reduceIte]
  rw [← Real.exp_mul]
  congr 1
  have : -((z - (μ + σ * Real.log θ)) / σ) = Real.log θ + -((z - μ) / σ) := by
    field_simp; ring
  rw [this, Real.exp_add, Real.exp_log hθ]
  ring

/-- Coerência em `ξ → 0`: `μ* → μ + σ log θ`. -/
theorem mu_star_tendsto (hθ : 0 < θ) :
    Tendsto (fun ξ => muStar μ σ ξ θ) (𝓝[≠] 0) (𝓝 (μ + σ * Real.log θ)) := by
  have h := (gpd_sample_tendsto_gumbel (β := σ) (inv_pos.2 hθ)).const_add μ
  have hg : gumbelSample σ θ⁻¹ = σ * Real.log θ := by
    unfold gumbelSample; rw [Real.log_inv]; ring
  rw [hg] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ξ hξ
  unfold gpdSample muStar
  rw [Real.inv_rpow hθ.le, rpow_neg hθ.le, inv_inv]
  field_simp
  ring

/-- Coerência em `ξ → 0`: `σ* → σ`. -/
theorem sigma_star_tendsto (hθ : 0 < θ) :
    Tendsto (fun ξ => sigmaStar σ ξ θ) (𝓝 0) (𝓝 σ) := by
  have h : Tendsto (fun ξ : ℝ => θ ^ ξ) (𝓝 0) (𝓝 (θ ^ (0 : ℝ))) :=
    (Real.continuousAt_const_rpow hθ.ne').tendsto
  rw [rpow_zero] at h
  simpa [sigmaStar] using h.const_mul σ

/-- Com `0 < θ ≤ 1`, `G ≤ G^θ`: o máximo da série dependente é
estocasticamente menor (menos observações efetivas). -/
theorem gev_le_pow_theta {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    x ≤ x ^ θ := by
  rcases hx0.eq_or_lt with h | h
  · rw [← h, zero_rpow hθ.ne']
  · calc x = x ^ (1 : ℝ) := (rpow_one x).symm
      _ ≤ x ^ θ := rpow_le_rpow_of_exponent_ge h hx1 hθ1

/-- Coerência com a declusterização: `e^{-θΛ} = (e^{-Λ})^θ`. -/
theorem cluster_rate (Λ : ℝ) : Real.exp (-(θ * Λ)) = Real.exp (-Λ) ^ θ := by
  rw [← Real.exp_mul]; ring_nf

/-! ## Exemplo: média móvel máxima, `θ = 1/2` -/

/-- `Y_i = max(W_{i-1}, W_i)`: com `F = F_W(u_n)`, `F_Y = F²` e
`P(M_n ≤ u_n) = F^{n+1}`. Se `n (1 - F_Y(u_n)) → τ`, então
`P(M_n ≤ u_n) → e^{-τ/2}`: índice extremal `θ = 1/2`. -/
theorem moving_max_theta {F : ℕ → ℝ} {τ : ℝ} (hF0 : ∀ n, 0 ≤ F n)
    (hτ : Tendsto (fun n : ℕ => (n : ℝ) * (1 - F n ^ 2)) atTop (𝓝 τ)) :
    Tendsto (fun n : ℕ => F n ^ (n + 1)) atTop (𝓝 (Real.exp (-(τ / 2)))) := by
  -- `1 - F² → 0`.
  have h1 : Tendsto (fun n : ℕ => 1 - F n ^ 2) atTop (𝓝 0) := by
    have := hτ.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    simp only [Function.comp_apply]
    field_simp
  -- `F → 1`.
  have h2 : Tendsto (fun n : ℕ => F n ^ 2) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    simpa using this
  have h3 : Tendsto F atTop (𝓝 1) := by
    have := (Real.continuous_sqrt.tendsto 1).comp h2
    simp only [Real.sqrt_one] at this
    refine this.congr ?_
    intro n
    simp [Function.comp, Real.sqrt_sq (hF0 n)]
  -- `n (1 - F) = n (1 - F²)/(1 + F) → τ/2`.
  have h4 : Tendsto (fun n : ℕ => (n : ℝ) * (-(1 - F n))) atTop (𝓝 (-(τ / 2))) := by
    have := (hτ.div (tendsto_const_nhds.add h3) (by norm_num : (1 : ℝ) + 1 ≠ 0)).neg
    rw [show (1 : ℝ) + 1 = 2 by norm_num] at this
    refine this.congr ?_
    intro n
    have hpos : 0 < 1 + F n := by linarith [hF0 n]
    simp only [Pi.div_apply]
    field_simp
    ring
  have h5 := Real.tendsto_one_add_pow_exp_of_tendsto h4
  have h6 := h5.mul h3
  rw [mul_one] at h6
  refine h6.congr ?_
  intro n
  rw [pow_succ]
  ring

/-! ## Regra de runs -/

/-- Um passo da regra de runs com limiar `u` e comprimento `r`: o estado é
(máximos já fechados, máximo do grupo aberto, nº de observações seguidas
abaixo do limiar). -/
def runsStep (u r : ℕ) : List ℕ × Option ℕ × ℕ → ℕ → List ℕ × Option ℕ × ℕ
  | (out, cur, gap), x =>
    if u < x then (out, some (max (cur.getD 0) x), 0)
    else match cur with
      | none => (out, none, gap + 1)
      | some c => if r ≤ gap + 1 then (out ++ [c], none, 0) else (out, some c, gap + 1)

/-- Máximos dos grupos (um representante por grupo). -/
def clusterMaxima (u r : ℕ) (xs : List ℕ) : List ℕ :=
  let st := xs.foldl (runsStep u r) ([], none, 0)
  st.1 ++ st.2.1.toList

/-- Série do exemplo do guia. -/
def exSeries : List ℕ := [25, 32, 35, 28, 31, 29, 29, 40, 41, 38, 20]

/-- `r = 1`: três grupos, máximos `35, 31, 41`. -/
theorem runs_example_r1 : clusterMaxima 30 1 exSeries = [35, 31, 41] := by decide

/-- `r = 2`: o `28` isolado não fecha o grupo; dois grupos, `35, 41`. -/
theorem runs_example_r2 : clusterMaxima 30 2 exSeries = [35, 41] := by decide

/-- Seis excedências, logo `m/N_exc = 3/6` (`r = 1`) e `2/6` (`r = 2`). -/
theorem runs_example_exc : (exSeries.filter (fun x => 30 < x)).length = 6 := by decide

end ExtremalIndex
end MargEVT
