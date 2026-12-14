/-
Formalização das medidas de dependência extremal (dissertação, cap. 3,
seção "Measures of Extremal Dependence"; guia de provas, parte 3, seção
"Medidas de dependência extremal e razão de risco composto").

## Como ler este arquivo (para a defesa)

Com margens uniformes `U, V` e `p(q) = P(U > q, V > q)`:
`χ(q) = p(q)/(1 - q)` e `χ̄(q) = 2 log(1 - q)/log p(q) - 1`.

* **Casos de referência** (passo 1): independência, `p = (1-q)²`, dá
  `χ(q) = 1 - q → 0` e `χ̄(q) = 0`; dependência perfeita, `p = 1 - q`, dá
  `χ = χ̄ = 1`. → `chi_indep`, `chi_indep_tendsto`, `chibar_indep`,
  `chi_perfect`, `chibar_perfect`.
* **`χ̄ = 2η - 1`** (passo 2): se `log p(q) = log L(1-q) + η⁻¹ log(1-q)` com
  `log L(1-q)/log(1-q) → 0` (variação lenta), então `χ̄(q) → 2η - 1`.
  → `chibar_tendsto`.
* **Cópula logística** (figura do guia): `C(q,q) = q^{c}` com `c = 2^α` dá
  `χ(q) → 2 - c`; com `α = 1/2`, `2 - √2`. → `chi_logistic_tendsto`.
* **Identidades dos estimadores**: `R = p̂_XY/(p̂_X p̂_Y) = T̂_ind/T̂_obs`
  (`ratio_eq`); a versão calibrada de `χ̄` coincide com a original quando
  `p̂_X = p̂_Y = 1 - q` (`chibar_cal_eq`); a transformação semiparamétrica é
  contínua no limiar (`semipar_continuous_at_u`); e o exemplo numérico
  (`χ̂ = 0,10`, `R = 2`, `T̂_obs/T̂_ind = 1/2`). → `example_chi`,
  `example_ratio`.

## Mapa (texto → Lean)

* `P(F_X(X) > q, F_Y(Y) > q)` → `p q` (uma função de `q`).
* `η_LT` → `η`; `L` (variação lenta) → a hipótese sobre `log L / log(1-q)`.
* `p̂_X`, `p̂_Y`, `p̂_XY`, `n_y` → `pX`, `pY`, `pXY`, `ny`.

## Hipóteses explícitas

1. No limite de `χ̄`, a variação lenta de `L` entra só pelo que a conta usa:
   `log L(1-q) = o(log(1-q))` quando `q → 1⁻`. (Isso vale para toda função
   de variação lenta; aqui é hipótese.)
2. Limites em `q → 1⁻` (`𝓝[<] 1`).
3. As afirmações sobre a cópula gaussiana (`χ = 0`, `χ̄ = ρ`) não são
   formalizadas.
-/
import Mathlib

open Filter Topology Real

namespace MargEVT
namespace ExtremalDependence

/-- `χ(q) = p(q)/(1 - q)`. -/
noncomputable def chi (p : ℝ → ℝ) (q : ℝ) : ℝ := p q / (1 - q)

/-- `χ̄(q) = 2 log(1 - q)/log p(q) - 1`. -/
noncomputable def chibar (p : ℝ → ℝ) (q : ℝ) : ℝ := 2 * Real.log (1 - q) / Real.log (p q) - 1

/-! ## Casos de referência -/

theorem chi_indep {q : ℝ} (hq : q < 1) : chi (fun q => (1 - q) ^ 2) q = 1 - q := by
  unfold chi
  have : 1 - q ≠ 0 := by linarith
  field_simp

theorem chi_indep_tendsto :
    Tendsto (fun q => chi (fun q => (1 - q) ^ 2) q) (𝓝[<] 1) (𝓝 0) := by
  have h : Tendsto (fun q : ℝ => 1 - q) (𝓝[<] 1) (𝓝 0) := by
    have h0 : Tendsto (fun q : ℝ => 1 - q) (𝓝 1) (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub tendsto_id
    rw [sub_self] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact (chi_indep hq).symm

theorem chibar_indep {q : ℝ} (hq0 : 0 < q) (hq : q < 1) :
    chibar (fun q => (1 - q) ^ 2) q = 0 := by
  unfold chibar
  have hlog : Real.log (1 - q) ≠ 0 := by
    have := Real.log_neg (by linarith) (by linarith : 1 - q < 1)
    linarith
  rw [Real.log_pow]
  field_simp
  ring

theorem chi_perfect {q : ℝ} (hq : q < 1) : chi (fun q => 1 - q) q = 1 := by
  unfold chi
  exact div_self (by linarith)

theorem chibar_perfect {q : ℝ} (hq0 : 0 < q) (hq : q < 1) :
    chibar (fun q => 1 - q) q = 1 := by
  unfold chibar
  have hlog : Real.log (1 - q) ≠ 0 := by
    have := Real.log_neg (by linarith) (by linarith : 1 - q < 1)
    linarith
  field_simp
  ring

/-! ## `χ̄ → 2η - 1` -/

/-- Passo 2 do guia: com `log p(q) = log L + η⁻¹ log(1 - q)` e
`log L / log(1 - q) → 0`, `χ̄(q) → 2η - 1`. -/
theorem chibar_tendsto {p : ℝ → ℝ} {logL : ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (hp : ∀ᶠ q in 𝓝[<] 1, Real.log (p q) = logL q + η⁻¹ * Real.log (1 - q))
    (hL : Tendsto (fun q => logL q / Real.log (1 - q)) (𝓝[<] 1) (𝓝 0)) :
    Tendsto (chibar p) (𝓝[<] 1) (𝓝 (2 * η - 1)) := by
  have hden : Tendsto (fun q => logL q / Real.log (1 - q) + η⁻¹) (𝓝[<] 1) (𝓝 (0 + η⁻¹)) :=
    hL.add tendsto_const_nhds
  rw [zero_add] at hden
  have hlim : Tendsto (fun q => 2 / (logL q / Real.log (1 - q) + η⁻¹) - 1) (𝓝[<] 1)
      (𝓝 (2 / η⁻¹ - 1)) :=
    (tendsto_const_nhds.div hden (inv_ne_zero hη.ne')).sub_const 1
  rw [div_inv_eq_mul] at hlim
  refine hlim.congr' ?_
  have hnear : ∀ᶠ q in 𝓝[<] (1 : ℝ), 0 < q := by
    have : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
    filter_upwards [this] with q hq using hq.1
  filter_upwards [hp, self_mem_nhdsWithin, hnear] with q hq hq1 hq0
  have hlog : Real.log (1 - q) ≠ 0 := by
    have := Real.log_neg (by linarith [Set.mem_Iio.1 hq1]) (by linarith [hq0] : 1 - q < 1)
    linarith
  unfold chibar
  rw [hq]
  congr 1
  field_simp

/-! ## Cópula logística -/

/-- Com `C(q, q) = q^c`, `χ(q) = (1 - 2q + q^c)/(1 - q) → 2 - c` quando
`q → 1⁻`. Para a logística, `c = 2^α`, logo `χ = 2 - 2^α`. -/
theorem chi_logistic_tendsto {c : ℝ} :
    Tendsto (fun q : ℝ => (1 - 2 * q + q ^ c) / (1 - q)) (𝓝[<] 1) (𝓝 (2 - c)) := by
  -- a derivada de `q ↦ q^c` em `1` é `c`.
  have hd : HasDerivAt (fun q : ℝ => q ^ c) c 1 := by
    simpa using Real.hasDerivAt_rpow_const (x := 1) (p := c) (Or.inl one_ne_zero)
  have hs := hd.tendsto_slope.mono_left (nhdsWithin_mono _
    (fun x (hx : x ∈ Set.Iio (1 : ℝ)) => Set.mem_compl_singleton_iff.2 (ne_of_lt hx)))
  have := (tendsto_const_nhds (x := (2 : ℝ))).sub hs
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hq1 : q - 1 ≠ 0 := by linarith [Set.mem_Iio.1 hq]
  have h1q : 1 - q ≠ 0 := by linarith [Set.mem_Iio.1 hq]
  rw [slope_def_field, one_rpow]
  field_simp
  ring

/-- `α = 1/2`: `χ = 2 - √2`. -/
theorem chi_logistic_half : (2 : ℝ) - 2 ^ (1 / 2 : ℝ) = 2 - Real.sqrt 2 := by
  rw [Real.sqrt_eq_rpow]

/-! ## Identidades dos estimadores -/

/-- `R = p̂_XY/(p̂_X p̂_Y) = T̂_ind/T̂_obs`. -/
theorem ratio_eq {pX pY pXY ny : ℝ} (hX : pX ≠ 0) (hY : pY ≠ 0) (hXY : pXY ≠ 0) (hny : ny ≠ 0) :
    pXY / (pX * pY) = (1 / (ny * pX * pY)) / (1 / (ny * pXY)) := by
  field_simp

/-- A versão calibrada `[log p̂_X + log p̂_Y]/log p̂_XY - 1` coincide com a
original quando `p̂_X = p̂_Y = 1 - q`. -/
theorem chibar_cal_eq {q pXY : ℝ} :
    (Real.log (1 - q) + Real.log (1 - q)) / Real.log pXY - 1
      = 2 * Real.log (1 - q) / Real.log pXY - 1 := by
  ring

/-- A transformação semiparamétrica é contínua no limiar: o ramo de baixo
vale `(1 - ζ)·1` e o de cima `1 - ζ [1 + 0]^{-1/ξ}`. -/
theorem semipar_continuous_at_u {ζ ξ β : ℝ} :
    (1 - ζ) * 1 = 1 - ζ * (1 + ξ * (0 : ℝ) / β) ^ (-1 / ξ) := by
  simp

/-- Exemplo do guia: `q = 0,95`, `p̂ = 0,05`, `p̂_XY = 0,005`: `χ̂ = 0,10`. -/
theorem example_chi : (0.005 : ℝ) / (1 - 0.95) = 0.10 := by norm_num

/-- `R = 2`, e `T̂_obs/T̂_ind = 1/2` com `n_y = 365`. -/
theorem example_ratio :
    (0.005 : ℝ) / (0.05 * 0.05) = 2 ∧
    (1 / (365 * (0.005 : ℝ))) / (1 / (365 * (0.05 * 0.05))) = 1 / 2 := by
  constructor <;> norm_num

end ExtremalDependence
end MargEVT
