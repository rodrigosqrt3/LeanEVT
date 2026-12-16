/-
Formalização da Observação "Direction of the difference between conditional
and marginal levels" (dissertação, cap. 3, `rmk:gap_direction`,
03_methodology.tex, linhas 2946 a 2975).

A observação tem uma parte exata e uma parte aproximada. Formalizamos:
* `jensen_A`: se `x ↦ A(z | x)` é convexa (e contínua) num convexo fechado
  que contém quase certamente o estado `X` das covariáveis, então
  `E[A(z | X)] ≥ A(z | x̄)` com `x̄ = E[X]` (passo de Jensen do texto);
* `genQuantile_antitone`: se `G₁ ≤ G₂` ponto a ponto, o quantil generalizado
  de `G₁` é maior ou igual ao de `G₂`;
* `approx_level_ge`: na aproximação de período de retorno grande, em que
  `1 - G_Π(z) ≈ E[A(z | X)]` e `1 - G(z | x̄) ≈ A(z | x̄)`, o nível definido por
  `1 - E[A] ` é maior ou igual ao definido por `1 - A(· | x̄)`. Isto é a
  afirmação `z_T^Π ≥ z_T(x̄)` do texto, enunciada para os níveis
  aproximados (a aproximação em si não é um enunciado exato e não é
  formalizada);
* `exp_jensen`: `G_Π(z) = E[exp(-A)] ≥ exp(-E[A])`, o efeito em sentido
  contrário citado para `T` pequeno;
* `omega_convex_location`: a convexidade de `ω_z` num parâmetro de
  locação quando `ξ > -1` (1ª afirmação do texto), inclusive com a extensão
  no ponto final (`ω = 0` acima de `y₊`) quando `-1 < ξ < 0`.

A convexidade conjunta em `(μ, log σ)` (condição `z > μ + σ`), que o texto obtém
pela Hessiana, está provada em `JensenGapJoint.lean` (`omega_jointly_convex`); aqui
ela entra como a hipótese de convexidade de `A` nas covariáveis. A passagem da média para a mediana
(covariáveis simétricas) também não é formalizada.
-/
import MargEVTFormal.ReturnLevel

open MeasureTheory Set Real Filter

namespace MargEVT

section Jensen

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Passo de Jensen.** `A x = A(z | x)` para um `z` fixo; `X` é o estado das
covariáveis (com lei `Π`), `s` um convexo fechado que contém `X` quase
certamente e no qual `A` é convexa e contínua. Então
`A(z | E[X]) ≤ E[A(z | X)]`. -/
theorem jensen_A {A : E → ℝ} {s : Set E} {X : Ω → E}
    (hconv : ConvexOn ℝ s A) (hcont : ContinuousOn A s) (hclosed : IsClosed s)
    (hXs : ∀ᵐ ω ∂P, X ω ∈ s) (hXi : Integrable X P) (hAi : Integrable (A ∘ X) P) :
    A (∫ ω, X ω ∂P) ≤ ∫ ω, A (X ω) ∂P :=
  hconv.map_integral_le hcont hclosed hXs hXi hAi

/-- **Sentido contrário para `T` pequeno.** Com `A ≥ 0`,
`E[exp(-A)] ≥ exp(-E[A])` (convexidade de `a ↦ exp(-a)`); isto é,
`G_Π(z) ≥ exp(-E[A(z | X)])`. -/
theorem exp_jensen {Y : Ω → ℝ} (hY : Integrable Y P) (hYm : AEStronglyMeasurable Y P)
    (hY0 : ∀ᵐ ω ∂P, 0 ≤ Y ω) :
    exp (-∫ ω, Y ω ∂P) ≤ ∫ ω, exp (-Y ω) ∂P := by
  set m := ∫ ω, Y ω ∂P with hm
  -- reta tangente: exp(-y) ≥ exp(-m) (1 + m) - exp(-m) y
  have htan : ∀ y : ℝ, exp (-m) * (1 + m) - exp (-m) * y ≤ exp (-y) := by
    intro y
    have h1 := Real.add_one_le_exp (-(y - m))
    have h2 : exp (-y) = exp (-m) * exp (-(y - m)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2]
    have := Real.exp_pos (-m)
    nlinarith
  have hexpi : Integrable (fun ω => exp (-Y ω)) P := by
    refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · exact (Real.continuous_exp.comp_aestronglyMeasurable hYm.neg)
    · filter_upwards [hY0] with ω hω
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (by linarith)
  have hlin : Integrable (fun ω => exp (-m) * (1 + m) - exp (-m) * Y ω) P :=
    (integrable_const _).sub (hY.const_mul _)
  have hint := integral_mono hlin hexpi (fun ω => htan (Y ω))
  have hcalc : ∫ ω, (exp (-m) * (1 + m) - exp (-m) * Y ω) ∂P = exp (-m) := by
    rw [integral_sub (integrable_const _) (hY.const_mul _), integral_const, integral_const_mul,
      ← hm]
    simp only [probReal_univ, one_smul]
    ring
  rw [hcalc] at hint
  exact hint

end Jensen

section Levels

/-- O quantil generalizado é antítono na função: se `G₁ ≤ G₂` em `[u, ∞)` e o
conjunto de `G₁` é não vazio, então `genQuantile G₂ u p ≤ genQuantile G₁ u p`. -/
theorem genQuantile_antitone {G₁ G₂ : ℝ → ℝ} {u p : ℝ}
    (hle : ∀ z, u ≤ z → G₁ z ≤ G₂ z) (hne : {z | u ≤ z ∧ p ≤ G₁ z}.Nonempty) :
    genQuantile G₂ u p ≤ genQuantile G₁ u p := by
  unfold genQuantile
  apply csInf_le_csInf genQuantile_set_bddBelow hne
  intro z hz
  exact ⟨hz.1, hz.2.trans (hle z hz.1)⟩

/-- **Direção da diferença (aproximação de `T` grande).** Seja `Abar z = E[A(z | X)]`
e `A0 z = A(z | x̄)`, com `A0 z ≤ Abar z` para `z ≥ u` (o que `jensen_A`
garante sob convexidade). Definindo os níveis aproximados pelos quantis
generalizados de `1 - Abar` e `1 - A0` (isto é, `1 - G ≈ A`), tem-se
`z_T(x̄) ≤ z_T^Π`. A hipótese `hne` (existe `z ≥ u` com `1 - Abar z ≥ p`) só
garante que o nível marginal aproximado é finito. -/
theorem approx_level_ge {Abar A0 : ℝ → ℝ} {u p : ℝ}
    (hjensen : ∀ z, u ≤ z → A0 z ≤ Abar z)
    (hne : {z | u ≤ z ∧ p ≤ 1 - Abar z}.Nonempty) :
    genQuantile (fun z => 1 - A0 z) u p ≤ genQuantile (fun z => 1 - Abar z) u p :=
  genQuantile_antitone (fun z hz => by linarith [hjensen z hz]) hne

end Levels

section Location

/-- Tail integrada `ω_z` como função do parâmetro de locação `m`
(Equação `tau_path`, com `σ` e `ξ` fixos): `[1 + ξ(z - m)/σ]₊^(-1/ξ)` para
`ξ ≠ 0` e `exp(-(z - m)/σ)` para `ξ = 0`. Para `ξ > 0` só se usa a região
`1 + ξ(z - m)/σ > 0` (fora dela o texto põe `+∞`). -/
noncomputable def omegaLoc (σ ξ z m : ℝ) : ℝ :=
  if ξ = 0 then exp (-((z - m) / σ)) else (max (1 + ξ * (z - m) / σ) 0) ^ (-1 / ξ)

/-- Convexidade se preserva por composição com `m ↦ c + d m`. -/
lemma convexOn_comp_affine {g : ℝ → ℝ} {T : Set ℝ} (hg : ConvexOn ℝ T g) (c d : ℝ) :
    ConvexOn ℝ {m | c + d * m ∈ T} (fun m => g (c + d * m)) := by
  have hlin : ∀ x y a b : ℝ, a + b = 1 →
      c + d * (a • x + b • y) = a • (c + d * x) + b • (c + d * y) := by
    intro x y a b hab
    simp only [smul_eq_mul]
    have : b = 1 - a := by linarith
    subst this; ring
  refine ⟨fun x hx y hy a b ha hb hab => ?_, fun x hx y hy a b ha hb hab => ?_⟩
  · show c + d * (a • x + b • y) ∈ T
    rw [hlin x y a b hab]; exact hg.1 hx hy ha hb hab
  · show g (c + d * (a • x + b • y)) ≤ a • g (c + d * x) + b • g (c + d * y)
    rw [hlin x y a b hab]; exact hg.2 hx hy ha hb hab

/-- `t ↦ t^r` é convexa em `(0, ∞)` para `r < 0`. -/
lemma convexOn_rpow_of_neg {r : ℝ} (hr : r < 0) : ConvexOn ℝ (Ioi 0) (fun t : ℝ => t ^ r) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have hxy : 0 < a • x + b • y := (convex_Ioi (0 : ℝ)) hx hy ha hb hab
  have hlog : a • log x + b • log y ≤ log (a • x + b • y) :=
    strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hb hab
  have hexp := convexOn_exp.2 (mem_univ (log x * r)) (mem_univ (log y * r)) ha hb hab
  simp only [smul_eq_mul] at hlog hxy hexp ⊢
  rw [Real.rpow_def_of_pos hxy, Real.rpow_def_of_pos hx', Real.rpow_def_of_pos hy']
  have hmul := mul_le_mul_of_nonpos_left hlog hr.le
  calc exp (log (a * x + b * y) * r) ≤ exp (a * (log x * r) + b * (log y * r)) := by
        apply Real.exp_le_exp.2; nlinarith
    _ ≤ a * exp (log x * r) + b * exp (log y * r) := hexp

/-- `t ↦ (max t 0)^a` é convexa em ℝ para `a ≥ 1`. -/
lemma convexOn_max_rpow {a : ℝ} (ha : 1 ≤ a) :
    ConvexOn ℝ univ (fun t : ℝ => (max t 0) ^ a) := by
  have h1 : ConvexOn ℝ (Ici 0) (fun t : ℝ => t ^ a) := convexOn_rpow ha
  have hmono : MonotoneOn (fun t : ℝ => t ^ a) (Ici 0) :=
    fun x hx y _ hxy => Real.rpow_le_rpow hx hxy (by linarith)
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
  have hx0 : (0 : ℝ) ≤ max x 0 := le_max_right _ _
  have hy0 : (0 : ℝ) ≤ max y 0 := le_max_right _ _
  have hmn : (0 : ℝ) ≤ s • max x 0 + t • max y 0 := by
    simp only [smul_eq_mul]
    exact add_nonneg (mul_nonneg hs hx0) (mul_nonneg ht hy0)
  have hmx : max (s • x + t • y) 0 ≤ s • max x 0 + t • max y 0 := by
    apply max_le _ hmn
    simp only [smul_eq_mul]
    nlinarith [le_max_left x 0, le_max_left y 0]
  calc (max (s • x + t • y) 0) ^ a
      ≤ (s • max x 0 + t • max y 0) ^ a :=
        hmono (mem_Ici.2 (le_max_right (s • x + t • y) 0)) (mem_Ici.2 hmn) hmx
    _ ≤ s • (max x 0) ^ a + t • (max y 0) ^ a :=
        h1.2 (mem_Ici.2 hx0) (mem_Ici.2 hy0) hs ht hst

/-- **Convexidade em locação (1ª afirmação da observação).** Para `σ > 0` e
`ξ > -1`, `m ↦ ω_z(m)` é convexa no conjunto em que o colchete é positivo
(caso `ξ > 0`) ou em toda a reta (caso `-1 < ξ ≤ 0`, já com a extensão
`ω = 0` acima do ponto final). A hipótese `σ > 0` é a do modelo; a prova
não precisa dela, porque a convexidade vem de compor com uma função afim de
`m`. É o conteúdo da fórmula
`∂²ω/∂μ² = (1 + ξ) σ⁻² q^(-1/ξ - 2) ≥ 0` do texto. -/
theorem omega_convex_location {σ ξ z : ℝ} (_hσ : 0 < σ) (hξ : -1 < ξ) :
    ConvexOn ℝ {m | ξ ≤ 0 ∨ 0 < 1 + ξ * (z - m) / σ} (omegaLoc σ ξ z) := by
  -- o colchete é afim em m: 1 + ξ (z - m)/σ = c + d m
  set c := 1 + ξ * z / σ with hc
  set d := -(ξ / σ) with hd
  have hqaff : ∀ m, 1 + ξ * (z - m) / σ = c + d * m := by
    intro m; rw [hc, hd]; ring
  rcases lt_trichotomy ξ 0 with hneg | hzero | hpos
  · have ha : 1 ≤ -1 / ξ := by
      rw [le_div_iff_of_neg hneg]; linarith
    have hset : {m | ξ ≤ 0 ∨ 0 < 1 + ξ * (z - m) / σ} = {m | c + d * m ∈ (univ : Set ℝ)} := by
      ext m; simp [hneg.le]
    have hfun : omegaLoc σ ξ z = fun m => (max (c + d * m) 0) ^ (-1 / ξ) := by
      funext m; rw [omegaLoc, if_neg hneg.ne, hqaff]
    rw [hset, hfun]
    exact convexOn_comp_affine (convexOn_max_rpow ha) c d
  · subst hzero
    have hset : {m | (0 : ℝ) ≤ 0 ∨ 0 < 1 + 0 * (z - m) / σ}
        = {m | (-(z / σ)) + σ⁻¹ * m ∈ (univ : Set ℝ)} := by
      ext m; simp
    have hfun : omegaLoc σ 0 z = fun m => exp ((-(z / σ)) + σ⁻¹ * m) := by
      funext m; rw [omegaLoc, if_pos rfl]; congr 1; ring
    rw [hset, hfun]
    exact convexOn_comp_affine convexOn_exp _ _
  · have hset : {m | ξ ≤ 0 ∨ 0 < 1 + ξ * (z - m) / σ} = {m | c + d * m ∈ Ioi (0 : ℝ)} := by
      ext m; simp [not_le.2 hpos, hqaff]
    have hr : -1 / ξ < 0 := div_neg_of_neg_of_pos (by norm_num) hpos
    rw [hset]
    refine (convexOn_comp_affine (convexOn_rpow_of_neg hr) c d).congr ?_
    intro m hm
    have hm' : 0 < c + d * m := hm
    show (c + d * m) ^ (-1 / ξ) = omegaLoc σ ξ z m
    rw [omegaLoc, if_neg hpos.ne', hqaff, max_eq_left hm'.le]

end Location

end MargEVT

#print axioms MargEVT.jensen_A
#print axioms MargEVT.exp_jensen
#print axioms MargEVT.approx_level_ge
#print axioms MargEVT.omega_convex_location

