/-
Exemplos do Teorema de Pickands-Balkema-de Haan (dissertação, cap. 2,
02_theoretical_background.tex, `thm:pbd`, linhas 118 a 140, com a GPD da
eq. `dgp`, linhas 128 a 137).

## Como ler este arquivo (para a defesa)

O teorema diz que, para `F` no domínio de atração da GEV com forma `ξ`,
existe uma escala `β(u) > 0` com

  `sup_{y ∈ [0, y_+ - u)} |F_u(y) - H_{ξ, β(u)}(y)| → 0`  quando `u → y_+`,

onde `F_u(y) = P(Y - u ≤ y | Y > u)`. Em sobrevivências:
`F̄_u(y) = F̄(u + y) / F̄(u)` (`excessSurv`). A prova geral (Pickands 1975;
Balkema e de Haan 1974) fica fora do escopo. Aqui o teorema é ilustrado nos
casos em que ele é EXATO (a diferença é zero para todo `u`, não só no
limite) e num caso de limite genuíno:

| `F`                 | `β(u)`    | `ξ`    | tipo            | teorema            |
|---------------------|-----------|--------|-----------------|--------------------|
| `Exp(r)`            | `1/r`     | `0`    | exato           | `exp_excess`       |
| Pareto(`α`), `x ≥ 1`| `u/α`     | `1/α`  | exato           | `pareto_excess`    |
| Uniforme(0,1)       | `1 - u`   | `-1`   | exato           | `uniform_excess`   |
| GPD(`ξ`, `β`)       | `β + ξ d` | `ξ`    | exato           | `gpd_excess`       |
| Normal padrão       | `1/u`     | `0`    | limite `u → ∞`  | `normal_excess_limit` |

Os três primeiros são os mesmos exemplos de `GEVMaxStable.lean` (Gumbel,
Fréchet, Weibull reversa), agora vistos pelos excessos: a forma `ξ` é a
mesma nos dois arquivos, como o teorema prevê. O quarto é a estabilidade de
limiar da GPD (`ModifiedScale.gpdSurv_threshold_stable`): a GPD é o seu
próprio limite.

**A normal** (linha 86: "the exponential, normal and lognormal" estão no
domínio da Gumbel). Com `β(u) = 1/u`,
`F̄(u + y/u)/F̄(u) → e^{-y}` quando `u → ∞`, para todo `y`. A prova usa só a
substituição `t = u + s/u`:
`∫_{u + c/u}^∞ e^{-t²/2} dt = (e^{-u²/2}/u) ∫_c^∞ e^{-s} e^{-s²/(2u²)} ds`,
de modo que a razão é `J_u(y)/J_u(0)` com
`J_u(c) = ∫_c^∞ e^{-s} e^{-s²/(2u²)} ds → ∫_c^∞ e^{-s} ds = e^{-c}` por
convergência dominada (dominante `e^{-s}`). A constante `1/√(2π)` da
densidade normal se cancela na razão, por isso trabalhamos com
`F̄(u) ∝ ∫_u^∞ e^{-t²/2} dt` (`normalTail`). O limite provado é pontual em
`y`; a convergência uniforme do enunciado do texto segue, para funções de
sobrevivência monótonas com limite contínuo, pelo argumento de Pólya (não
formalizado aqui; ver `UniformMC.uniform_of_monotone_pointwise` para o mesmo
argumento em outro contexto).

## Mapa (texto → Lean)

* `F_u(y)` (linha 128) → `1 - excessSurv F̄ u y`.
* `H_{ξ,β}` (eq. `dgp`) → `1 - gpdSurv ξ β y` (`ModifiedScale.lean`).
* `β(u)` (linha 125) → a escala explícita de cada teorema.

## Hipóteses

Exponencial: `r > 0`, `u ≥ 0`, `y ≥ 0`. Pareto: `α > 0`, `u ≥ 1`, `y ≥ 0`.
Uniforme: `0 ≤ u < 1`, `y ≥ 0` (vale também acima do ponto final: os dois
lados são 0). Normal: nenhuma (`u → ∞`, `y` real qualquer).

## Lacunas declaradas

As duas direções do teorema geral de Pickands-Balkema-de Haan estão
provadas em `PBdH` e `PBdHConverse`. Continua não formalizada a uniformidade
no caso normal. Nada é falso no texto.
-/
import Mathlib
import MargEVTFormal.ModifiedScale

open MeasureTheory Filter Topology Set Real

namespace MargEVT
namespace PBdHExamples

/-- Sobrevivência do excesso: `F̄_u(y) = F̄(u + y) / F̄(u)`. -/
noncomputable def excessSurv (Fbar : ℝ → ℝ) (u y : ℝ) : ℝ := Fbar (u + y) / Fbar u

/-! ## 1. Casos exatos -/

/-- Sobrevivência da `Exp(r)`. -/
noncomputable def expSurv (r x : ℝ) : ℝ := if 0 ≤ x then exp (-(r * x)) else 1

/-- **Exponencial**: o excesso é exatamente `Exp(r)` = GPD(`ξ = 0`, `β = 1/r`)
(falta de memória). -/
theorem exp_excess {r u y : ℝ} (hr : 0 < r) (hu : 0 ≤ u) (hy : 0 ≤ y) :
    excessSurv (expSurv r) u y = gpdSurv 0 (1 / r) y := by
  unfold excessSurv expSurv gpdSurv
  rw [if_pos (show (0 : ℝ) ≤ u + y by linarith), if_pos hu, if_pos rfl, ← exp_sub]
  congr 1
  rw [one_div, div_inv_eq_mul]
  ring

/-- Sobrevivência de Pareto com índice `α`: `x^{-α}` para `x ≥ 1`. -/
noncomputable def paretoSurv (α x : ℝ) : ℝ := if 1 ≤ x then x ^ (-α) else 1

/-- **Pareto**: o excesso sobre `u ≥ 1` é exatamente GPD(`ξ = 1/α`,
`β(u) = u/α`). -/
theorem pareto_excess {α u y : ℝ} (hα : 0 < α) (hu : 1 ≤ u) (hy : 0 ≤ y) :
    excessSurv (paretoSurv α) u y = gpdSurv (1 / α) (u / α) y := by
  have hu0 : 0 < u := by linarith
  have hξ : (1 / α) ≠ 0 := by positivity
  unfold excessSurv paretoSurv gpdSurv
  rw [if_pos (show (1 : ℝ) ≤ u + y by linarith), if_pos hu, if_neg hξ]
  have h1 : 1 + 1 / α * y / (u / α) = 1 + y / u := by field_simp
  have h2 : (0 : ℝ) ≤ 1 + y / u := by positivity
  have h3 : -1 / (1 / α) = -α := by field_simp
  rw [h1, max_eq_left h2, h3]
  have hfac : u + y = u * (1 + y / u) := by field_simp
  rw [hfac, mul_rpow hu0.le h2]
  have hpos : u ^ (-α) ≠ 0 := (rpow_pos_of_pos hu0 _).ne'
  exact mul_div_cancel_left₀ _ hpos

/-- Sobrevivência da Uniforme(0,1): `[min(1 - x, 1)]₊`. -/
noncomputable def unifSurv (x : ℝ) : ℝ := max (min (1 - x) 1) 0

/-- **Uniforme**: o excesso sobre `u ∈ [0, 1)` é exatamente GPD(`ξ = -1`,
`β(u) = 1 - u`), isto é, Uniforme(0, 1 - u). -/
theorem uniform_excess {u y : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (hy : 0 ≤ y) :
    excessSurv unifSurv u y = gpdSurv (-1) (1 - u) y := by
  have hβ : 0 < 1 - u := by linarith
  unfold excessSurv unifSurv gpdSurv
  rw [if_neg (by norm_num), show (-1 : ℝ) / -1 = 1 by norm_num, rpow_one,
    min_eq_left (by linarith : 1 - u ≤ 1), max_eq_left hβ.le,
    min_eq_left (by linarith : 1 - (u + y) ≤ 1)]
  have hfac : 1 + -1 * y / (1 - u) = (1 - (u + y)) / (1 - u) := by field_simp; ring
  rw [hfac]
  rcases le_total (1 - (u + y)) 0 with h | h
  · rw [max_eq_right h, zero_div, max_eq_right (div_nonpos_of_nonpos_of_nonneg h hβ.le)]
  · rw [max_eq_left h, max_eq_left (div_nonneg h hβ.le)]

/-- **GPD**: o excesso de uma GPD sobre `d ≥ 0` (no suporte) é GPD com a mesma
forma e escala `β + ξ d` (estabilidade de limiar, `ModifiedScale.lean`). -/
theorem gpd_excess {ξ β d y : ℝ} (hβ : 0 < β) (hd : 0 ≤ d) (hsupp : 0 < 1 + ξ * d / β)
    (hy : 0 ≤ y) :
    excessSurv (gpdSurv ξ β) d y = gpdSurv ξ (β + ξ * d) y :=
  gpdSurv_threshold_stable hβ hd hsupp hy

/-! ## 2. A normal: limite genuíno com `β(u) = 1/u` -/

/-- Cauda normal sem a constante: `∫_u^∞ e^{-t²/2} dt` (a sobrevivência da
normal padrão é `normalTail u / √(2π)`). -/
noncomputable def normalTail (u : ℝ) : ℝ := ∫ t in Ioi u, exp (-(t ^ 2) / 2)

/-- Translação numa semirreta: `∫_{(a, ∞)} f(u + x) dx = ∫_{(u + a, ∞)} f`. -/
lemma integral_Ioi_shift (f : ℝ → ℝ) (u a : ℝ) :
    ∫ x in Ioi a, f (u + x) = ∫ t in Ioi (u + a), f t := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have h : ∀ x, (Ioi a).indicator (fun x => f (u + x)) x = (Ioi (u + a)).indicator f (u + x) := by
    intro x
    by_cases hx : a < x
    · rw [indicator_of_mem (show x ∈ Ioi a from hx),
        indicator_of_mem (show u + x ∈ Ioi (u + a) by simp only [mem_Ioi]; linarith)]
    · rw [indicator_of_notMem (show x ∉ Ioi a from hx),
        indicator_of_notMem (show u + x ∉ Ioi (u + a) by simp only [mem_Ioi]; linarith)]
  simp_rw [h]
  exact integral_add_left_eq_self (fun t => (Ioi (u + a)).indicator f t) u

/-- `J_u(c) = ∫_c^∞ e^{-s} e^{-s²/(2u²)} ds`. -/
noncomputable def Jint (u c : ℝ) : ℝ := ∫ s in Ioi c, exp (-s) * exp (-(s ^ 2) / (2 * u ^ 2))

/-- **Substituição** `t = u + s/u`:
`∫_{u + c/u}^∞ e^{-t²/2} dt = (e^{-u²/2}/u) J_u(c)`. -/
lemma normalTail_subst {u : ℝ} (hu : 0 < u) (c : ℝ) :
    normalTail (u + c / u) = exp (-(u ^ 2) / 2) / u * Jint u c := by
  have hu0 : u ≠ 0 := hu.ne'
  -- integrando fatorado
  have hpt : ∀ s, exp (-((u + u⁻¹ * s) ^ 2) / 2) =
      exp (-(u ^ 2) / 2) * (exp (-s) * exp (-(s ^ 2) / (2 * u ^ 2))) := by
    intro s
    rw [← exp_add, ← exp_add]
    congr 1
    field_simp
    ring
  have hJ : Jint u c = (exp (-(u ^ 2) / 2))⁻¹ *
      ∫ s in Ioi c, exp (-((u + u⁻¹ * s) ^ 2) / 2) := by
    rw [Jint]
    simp_rw [hpt]
    rw [integral_const_mul, ← mul_assoc, inv_mul_cancel₀ (exp_pos _).ne', one_mul]
  -- mudança de escala e translação
  have hsc := integral_comp_mul_left_Ioi (fun x => exp (-((u + x) ^ 2) / 2)) c (inv_pos.2 hu)
  have hsh := integral_Ioi_shift (fun t => exp (-(t ^ 2) / 2)) u (u⁻¹ * c)
  rw [inv_inv, smul_eq_mul, hsh] at hsc
  rw [hJ, hsc, normalTail, show u + u⁻¹ * c = u + c / u by ring]
  field_simp

/-- `J_u(c) → e^{-c}` quando `u → ∞` (convergência dominada). -/
lemma Jint_tendsto (c : ℝ) : Tendsto (fun u => Jint u c) atTop (𝓝 (exp (-c))) := by
  rw [← integral_exp_neg_Ioi c]
  unfold Jint
  refine tendsto_integral_filter_of_dominated_convergence (fun s => exp (-s)) ?_ ?_
    (integrableOn_exp_neg_Ioi c) ?_
  · exact Eventually.of_forall fun u =>
      (by fun_prop : Continuous fun s : ℝ => exp (-s) * exp (-(s ^ 2) / (2 * u ^ 2))).aestronglyMeasurable
  · refine Eventually.of_forall fun u => Eventually.of_forall fun s => ?_
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (exp_pos _) (exp_pos _))]
    have : exp (-(s ^ 2) / (2 * u ^ 2)) ≤ 1 := by
      rw [exp_le_one_iff]
      have h1 : 0 ≤ s ^ 2 := sq_nonneg s
      have h2 : 0 ≤ 2 * u ^ 2 := by positivity
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) h2
    calc exp (-s) * exp (-(s ^ 2) / (2 * u ^ 2)) ≤ exp (-s) * 1 :=
          mul_le_mul_of_nonneg_left this (exp_pos _).le
      _ = exp (-s) := mul_one _
  · refine Eventually.of_forall fun s => ?_
    have h0 : Tendsto (fun u : ℝ => -(s ^ 2) / (2 * u ^ 2)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun u : ℝ => 2 * u ^ 2) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop two_ne_zero)
      have h1 := (tendsto_inv_atTop_zero.comp hsq).const_mul (-(s ^ 2))
      rw [mul_zero] at h1
      exact h1.congr fun u => (div_eq_mul_inv _ _).symm
    have := (tendsto_const_nhds (x := exp (-s))).mul ((continuous_exp.tendsto 0).comp h0)
    simpa using this

/-- **Normal → Gumbel nos excessos** (`ξ = 0`, `β(u) = 1/u`):
`F̄(u + y/u) / F̄(u) → e^{-y} = H̄_{0,1}(y)` quando `u → ∞`. -/
theorem normal_excess_limit (y : ℝ) :
    Tendsto (fun u => normalTail (u + y / u) / normalTail u) atTop (𝓝 (gpdSurv 0 1 y)) := by
  have hG : gpdSurv 0 1 y = exp (-y) / exp (-0) := by
    simp [gpdSurv]
  rw [hG]
  refine ((Jint_tendsto y).div (Jint_tendsto 0) (exp_pos _).ne').congr' ?_
  filter_upwards [eventually_gt_atTop 0] with u hu
  show Jint u y / Jint u 0 = _
  have h0 : normalTail u = exp (-(u ^ 2) / 2) / u * Jint u 0 := by
    have := normalTail_subst hu 0
    rwa [zero_div, add_zero] at this
  rw [normalTail_subst hu y, h0]
  have hc : exp (-(u ^ 2) / 2) / u ≠ 0 := div_ne_zero (exp_pos _).ne' hu.ne'
  rw [mul_div_mul_left _ _ hc]

end PBdHExamples
end MargEVT

#print axioms MargEVT.PBdHExamples.exp_excess
#print axioms MargEVT.PBdHExamples.pareto_excess
#print axioms MargEVT.PBdHExamples.uniform_excess
#print axioms MargEVT.PBdHExamples.gpd_excess
#print axioms MargEVT.PBdHExamples.normalTail_subst
#print axioms MargEVT.PBdHExamples.Jint_tendsto
#print axioms MargEVT.PBdHExamples.normal_excess_limit
