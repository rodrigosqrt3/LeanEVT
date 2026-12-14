/-
Formalização do passo algébrico da Observação "Asymptotic connection between
the GEV and the GPD" (dissertação, cap. 2, 02_theoretical_background.tex,
linhas 141 a 211).

## Como ler este arquivo (para a defesa)

A observação tem dois tipos de passo:

* **aproximações** ("≈"): `F^n ≈ G` e `log F(x) ≈ -(1 - F(x))` na cauda,
  que levam à forma de cauda (eq. `surv_gev_tail`)
  `1 - F(x) ≈ (1/n) [1 + ξ (x - μ)/σ]^{-1/ξ}`;
* **álgebra exata**: SE a cauda tem exatamente essa forma (com qualquer
  constante `c` no lugar de `1/n`), ENTÃO o excesso acima de `u` é
  exatamente GPD com escala `β(u) = σ + ξ (u - μ)` e o MESMO `ξ`
  (eqs. `deriv_gpd` e a seguinte).

O texto já diz que o cálculo "is not a proof of the full domain-of-attraction
result"; aqui verificamos que a parte algébrica está certa, para `ξ ≠ 0` e
para `ξ = 0` (cauda exponencial, `β(u) = σ`), e que `β(u) > 0` sempre que `u`
está dentro do suporte. As aproximações não são formalizadas (são o conteúdo
do teorema de Pickands–Balkema–de Haan, que o texto cita).

## Mapa (texto → Lean)

* Eq. `surv_gev_tail` (como igualdade, com constante `c`) → hipótese `hS`.
* Eq. `deriv_gpd` + `β(u) = σ + ξ(u - μ)` (linhas 176 a 205) →
  `excess_gpd` (`ξ ≠ 0`) e `excess_gpd_gumbel` (`ξ = 0`).
* `β(u) > 0` → `beta_pos`.

## Hipóteses explícitas

* `σ > 0`, `c ≠ 0`.
* `1 + ξ (u - μ)/σ > 0` (o limiar está dentro do suporte da forma de cauda)
  e `1 + ξ (u + y - μ)/σ ≥ 0` (o ponto `u + y` também; com `ξ < 0` isto é
  `y ≤ -β(u)/ξ`, o extremo do suporte da GPD citado na linha 138). Assim a
  parte positiva `[·]_+` do texto é a própria base.

Nada é falso no texto.
-/
import Mathlib

open Real

namespace MargEVT
namespace GEVtoGPD

variable {μ σ ξ u y c : ℝ}

/-- A escala da GPD, `β(u) = σ + ξ (u - μ)`, é positiva quando o limiar está
dentro do suporte: `β(u) = σ [1 + ξ (u - μ)/σ]`. -/
theorem beta_pos (hσ : 0 < σ) (hu : 0 < 1 + ξ * ((u - μ) / σ)) : 0 < σ + ξ * (u - μ) := by
  have : σ + ξ * (u - μ) = σ * (1 + ξ * ((u - μ) / σ)) := by
    field_simp
  rw [this]
  exact mul_pos hσ hu

/-- **Eqs. `deriv_gpd` e seguinte (`ξ ≠ 0`).** Se `1 - F(x) = c [1 + ξ(x - μ)/σ]^{-1/ξ}`
na cauda, então `P(Y > u + y | Y > u) = (1 - F(u + y))/(1 - F(u))
= [1 + ξ y / β(u)]^{-1/ξ}` com `β(u) = σ + ξ(u - μ)`: a constante `c`
(o `1/n` do texto) cancela. -/
theorem excess_gpd (hσ : 0 < σ) (hc : c ≠ 0) (S : ℝ → ℝ)
    (hS : ∀ x, S x = c * (1 + ξ * ((x - μ) / σ)) ^ (-1 / ξ))
    (hu : 0 < 1 + ξ * ((u - μ) / σ)) (huy : 0 ≤ 1 + ξ * ((u + y - μ) / σ)) :
    S (u + y) / S u = (1 + ξ * (y / (σ + ξ * (u - μ)))) ^ (-1 / ξ) := by
  have hβ := beta_pos hσ hu
  rw [hS, hS, mul_div_mul_left _ _ hc, ← div_rpow huy hu.le]
  congr 1
  have hσ' : σ ≠ 0 := hσ.ne'
  have hβ' : σ + ξ * (u - μ) ≠ 0 := hβ.ne'
  have hu' : 1 + ξ * ((u - μ) / σ) ≠ 0 := hu.ne'
  rw [div_eq_iff hu']
  field_simp
  ring

/-- **Caso `ξ = 0` (cauda exponencial).** Se `1 - F(x) = c exp(-(x - μ)/σ)`,
o excesso é exponencial com escala `β(u) = σ` (= `σ + 0 · (u - μ)`). -/
theorem excess_gpd_gumbel (hσ : 0 < σ) (hc : c ≠ 0) (S : ℝ → ℝ)
    (hS : ∀ x, S x = c * exp (-((x - μ) / σ))) :
    S (u + y) / S u = exp (-(y / σ)) := by
  rw [hS, hS, mul_div_mul_left _ _ hc, ← exp_sub]
  congr 1
  field_simp
  ring

end GEVtoGPD
end MargEVT

#print axioms MargEVT.GEVtoGPD.beta_pos
#print axioms MargEVT.GEVtoGPD.excess_gpd
#print axioms MargEVT.GEVtoGPD.excess_gpd_gumbel
