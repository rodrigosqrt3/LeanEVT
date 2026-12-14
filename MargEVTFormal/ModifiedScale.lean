/-
Formalização da Proposição "Threshold-Invariance of the Modified Scale"
(dissertação, cap. 3, `prop:beta_star`, 03_methodology.tex, linhas 559 a 571),
junto com o fato que a motiva: a estabilidade de limiar da GPD.

Conteúdo:
* `gpdSurv ξ β y`: função de sobrevivência da GPD, `P(Y - u > y | Y > u)`,
  com a convenção `[·]₊` do texto (Equação `dgp` e `pp_gpd_prop`);
* `beta_star_const`: a proposição propriamente dita (`β*(u) = σ - ξμ`);
* `gpdSurv_threshold_stable`: se o excesso sobre `u` é GPD(β, ξ), o excesso
  sobre `v = u + d ≥ u` é GPD(β + ξ d, ξ);
* `gpdScale_threshold_stable`: com `β(u) = σ + ξ(u - μ)`, a nova escala
  `β(u) + ξ(v - u)` é exatamente `β(v)`, de modo que o modelo é coerente
  entre limiares.

A afirmação de que o processo pontual induz escala `σ + ξ(u - μ)` em `u`
está em `PPEquivalence.lean` (proposição PP–GPD), que importa este arquivo.
-/
import Mathlib

open Real

namespace MargEVT

/-- Sobrevivência da GPD com forma `ξ` e escala `β`:
`[1 + ξ y / β]₊^(-1/ξ)` se `ξ ≠ 0`, e `exp(-y/β)` se `ξ = 0`.

Observação sobre a convenção: no Lean, `0 ^ r = 0` para `r ≠ 0`. Para `ξ < 0`
isso coincide com a convenção do texto (sobrevivência nula acima do ponto
final `-β/ξ`). Para `ξ > 0` o colchete só se anula para `y < 0`, região que
não é usada (todos os enunciados abaixo pedem `y ≥ 0`). -/
noncomputable def gpdSurv (ξ β y : ℝ) : ℝ :=
  if ξ = 0 then exp (-(y / β)) else (max (1 + ξ * y / β) 0) ^ (-1 / ξ)

/-- Escala da GPD no limiar `u` induzida pelos parâmetros `(μ, σ, ξ)` do
processo pontual estacionário (Equação `beta_u`). -/
def gpdScale (μ σ ξ u : ℝ) : ℝ := σ + ξ * (u - μ)

/-- Escala modificada `β*(u) = β(u) - ξ u`. -/
def modScale (μ σ ξ u : ℝ) : ℝ := gpdScale μ σ ξ u - ξ * u

/-- **Proposição `prop:beta_star`.** A escala modificada não depende do limiar:
`β*(u) = σ - ξ μ` para todo `u`. (Não precisa de hipótese alguma; a positividade
de `β(u)` só é necessária para que `β(u)` seja de fato uma escala de GPD.) -/
theorem beta_star_const (μ σ ξ u : ℝ) : modScale μ σ ξ u = σ - ξ * μ := by
  unfold modScale gpdScale
  ring

/-- Forma equivalente: `β*(u) = β*(v)` para quaisquer dois limiares. -/
theorem beta_star_indep (μ σ ξ u v : ℝ) : modScale μ σ ξ u = modScale μ σ ξ v := by
  rw [beta_star_const, beta_star_const]

/-- Consistência entre limiares: `β(v) = β(u) + ξ (v - u)`. -/
theorem gpdScale_shift (μ σ ξ u v : ℝ) :
    gpdScale μ σ ξ v = gpdScale μ σ ξ u + ξ * (v - u) := by
  unfold gpdScale
  ring

/-- Identidade algébrica por trás da estabilidade (válida para qualquer `d`
real com `1 + ξ d/β > 0` e qualquer `y`); é a forma usada na proposição
PP–GPD, em que `d = u - μ` pode ser negativo. -/
theorem gpdSurv_ratio {ξ β d y : ℝ} (hβ : 0 < β) (hsupp : 0 < 1 + ξ * d / β) :
    gpdSurv ξ β (d + y) / gpdSurv ξ β d = gpdSurv ξ (β + ξ * d) y := by
  unfold gpdSurv
  have hβ0 : β ≠ 0 := hβ.ne'
  by_cases hξ : ξ = 0
  · rw [if_pos hξ, if_pos hξ, if_pos hξ, hξ, zero_mul, add_zero, ← Real.exp_sub]
    congr 1
    ring
  · rw [if_neg hξ, if_neg hξ, if_neg hξ]
    have hβa : β + ξ * d = β * (1 + ξ * d / β) := by
      field_simp <;> ring
    have hβ' : 0 < β + ξ * d := by
      rw [hβa]; exact mul_pos hβ hsupp
    have hβ'0 : β + ξ * d ≠ 0 := hβ'.ne'
    -- fatoração: 1 + ξ(d+y)/β = (1 + ξ d/β) * (1 + ξ y / (β + ξ d))
    have hfac : 1 + ξ * (d + y) / β = (1 + ξ * d / β) * (1 + ξ * y / (β + ξ * d)) := by
      field_simp <;> ring
    have hmax : max (1 + ξ * (d + y) / β) 0
        = (1 + ξ * d / β) * max (1 + ξ * y / (β + ξ * d)) 0 := by
      rw [hfac]
      rcases le_total (1 + ξ * y / (β + ξ * d)) 0 with h | h
      · rw [max_eq_right h, mul_zero, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hsupp.le h)]
      · rw [max_eq_left h, max_eq_left (mul_nonneg hsupp.le h)]
    rw [hmax, max_eq_left hsupp.le, Real.mul_rpow hsupp.le (le_max_right _ _)]
    have hpos : (1 + ξ * d / β) ^ (-1 / ξ) ≠ 0 := (Real.rpow_pos_of_pos hsupp _).ne'
    rw [mul_div_cancel_left₀ _ hpos]

/-- **Estabilidade de limiar da GPD.** Seja o excesso `X = Y - u` com
sobrevivência `gpdSurv ξ β`, `β > 0`. Para `d ≥ 0` com `1 + ξ d / β > 0`
(isto é, `v = u + d` ainda está no suporte; automático se `ξ ≥ 0`), e para
todo `y ≥ 0`,
`P(X > d + y | X > d) = gpdSurv ξ β (d + y) / gpdSurv ξ β d = gpdSurv ξ (β + ξ d) y`.
Ou seja, o excesso sobre `v` é GPD com a mesma forma e escala `β + ξ d`.
Vale também para `ξ = 0` (caso exponencial, falta de memória). As hipóteses
`d ≥ 0` e `y ≥ 0` dão o sentido probabilístico; a identidade em si vale sem
elas (`gpdSurv_ratio`). -/
theorem gpdSurv_threshold_stable {ξ β d y : ℝ} (hβ : 0 < β) (_hd : 0 ≤ d)
    (hsupp : 0 < 1 + ξ * d / β) (_hy : 0 ≤ y) :
    gpdSurv ξ β (d + y) / gpdSurv ξ β d = gpdSurv ξ (β + ξ * d) y :=
  gpdSurv_ratio hβ hsupp

/-- Versão com os parâmetros do processo pontual: se o excesso sobre `u` é
GPD(β(u), ξ) com `β(u) = σ + ξ(u - μ) > 0`, então, para `v ≥ u` no suporte
(`β(v) > 0`) e `y ≥ 0`, o excesso sobre `v` é GPD(β(v), ξ). -/
theorem gpdScale_threshold_stable {μ σ ξ u v y : ℝ}
    (hβu : 0 < gpdScale μ σ ξ u) (huv : u ≤ v) (hβv : 0 < gpdScale μ σ ξ v)
    (hy : 0 ≤ y) :
    gpdSurv ξ (gpdScale μ σ ξ u) (v - u + y) / gpdSurv ξ (gpdScale μ σ ξ u) (v - u)
      = gpdSurv ξ (gpdScale μ σ ξ v) y := by
  have hsupp : 0 < 1 + ξ * (v - u) / gpdScale μ σ ξ u := by
    have h0 : gpdScale μ σ ξ u ≠ 0 := hβu.ne'
    have : 1 + ξ * (v - u) / gpdScale μ σ ξ u
        = gpdScale μ σ ξ v / gpdScale μ σ ξ u := by
      rw [gpdScale_shift μ σ ξ u v]
      field_simp <;> ring
    rw [this]; exact div_pos hβv hβu
  rw [gpdSurv_threshold_stable hβu (sub_nonneg.2 huv) hsupp hy, gpdScale_shift μ σ ξ u v]

end MargEVT

#print axioms MargEVT.beta_star_const
#print axioms MargEVT.gpdSurv_threshold_stable
#print axioms MargEVT.gpdScale_threshold_stable
