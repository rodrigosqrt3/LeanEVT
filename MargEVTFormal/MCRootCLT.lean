/-
Formalização da Proposição "Conditional Monte Carlo error of the return-level
inversion" (dissertação, cap. 3, `prop:mc_root_clt`, 03_methodology.tex,
linhas 3499 a 3591), parte principal: a eq. `mc_root_clt`,

  √n (ẑ_n - z_T) →d N(0, s_T² / g_z²),   s_T² = Var_Π{G(z_T | v)}.

## Como ler este arquivo (para a defesa)

A prova do texto tem três ingredientes, e os três estão aqui.

1. **Expansão pelo valor médio** (eq. `mc_root_expansion`, linha 3562).
   Como `Ĝ_n(ẑ_n) = p` e `G_Π(z_T) = p`,
   `0 = {Ĝ_n(z_T) - p} + ĝ_n(z̃) (ẑ_n - z_T)` com `z̃` entre `ẑ_n` e `z_T`.
   Em vez de carregar o ponto intermediário `z̃` (que nem é uma variável
   aleatória mensurável óbvia), usamos a **inclinação da secante**
   `q_n = (p - Ĝ_n(z_T)) / (ẑ_n - z_T)` (`rootSlope`): ela é mensurável, a
   identidade `(ẑ_n - z_T) q_n = p - Ĝ_n(z_T)` é exata, e o teorema do valor
   médio mostra que `q_n = ĝ_n(z̃)` → `g_z` (`root_expansion`, determinístico,
   trajetória a trajetória).
2. **TCL** no ponto fixo `z_T` (linha 3582): `√n {Ĝ_n(z_T) - p} →d N(0, s_T²)`.
   É o TCL do Mathlib (`tendstoInDistribution_inv_sqrt_mul_sum_sub`), aplicado
   a `X_r = G(z_T | v^{(r)})`, i.i.d., com média `p` e variância `s_T²`.
3. **Slutsky** (linha 3587): `√n (ẑ_n - z_T) = -√n {Ĝ_n(z_T) - p} / q_n`
   a partir de algum `n`, e `1/q_n → 1/g_z` em probabilidade. O Slutsky do
   Mathlib (`continuous_comp_prodMk_of_tendstoInMeasure_const`) dá o limite
   `-Y/g_z` com `Y ~ N(0, s_T²)`, que tem lei `N(0, s_T²/g_z²)`
   (`limit_law`).

## Mapa (texto → Lean)

* `v^{(1)}, v^{(2)}, ...` i.i.d. de `Π` e `G(z | v)` → `Gc z r ω` =
  `G(z | v^{(r)}(ω))`; `X_r = Gc z_T r`.
* `Ĝ_n(z) = n⁻¹ Σ_r G(z | v^{(r)})` → `mcMean (Gc z) n ω`.
* `s_T²` (eq. `mc_path_variance`) → `Var[X 0; P]`, a variância de
  `G(z_T | v)` sob `Π`.
* `g_z = ∂G_Π(z_T)/∂z > 0` → `g`, `0 < g`.
* `ĝ_n(z) = n⁻¹ Σ_r ∂G(z | v^{(r)})/∂z` (linha 3569) → `Dn n x ω`.
* `I_T` compacto com `z_T` no interior → o intervalo aberto `(a, b)` ∋ `z_T`.
* Eq. `mc_root_expansion` → `root_expansion`.
* Eq. `mc_root_clt` → `mc_root_clt` (versão com as hipóteses do texto) e
  `mc_root_clt_of_slope` (núcleo probabilístico).

## Hipóteses: o que é suposto e o que é provado

Provado aqui: o passo do valor médio, o TCL, o Slutsky e a lei do limite.
**Supostos como hipóteses** (são as conclusões de outras proposições ou de
lemas citados no texto):

1. `ẑ_n → z_T` quase certamente e `Ĝ_n(ẑ_n) = p` a partir de algum `n`
   (linhas 3515 a 3517 e 3557; é a `prop:uniform_mc_inversion`, verificada
   em `UniformMC.lean`).
2. Para quase todo `ω`, `x ↦ Ĝ_n(x)` tem derivada `ĝ_n(x)` em `(a, b)` (vem
   de `G(· | v)` ser C¹ em `I_T` e da derivação sob a soma finita).
3. **Lei uniforme dos grandes números para as derivadas**: `ĝ_n → ∂G_Π/∂z`
   uniformemente em `(a, b)`, quase certamente (linhas 3576 a 3580, Newey e
   McFadden 1994, Lemma 2.4). **Esta é a lacuna declarada**: a ULLN para
   funções contínuas com envelope integrável não está no Mathlib e não foi
   provada aqui. O texto a usa "em probabilidade"; aqui é pedida quase certa,
   que é o que o Lemma 2.4 entrega.
4. `∂G_Π/∂z` contínua em `z_T` com valor `g_z > 0`.
5. `X_r` mensuráveis, i.i.d. e com segundo momento finito (automático, pois
   `0 ≤ G ≤ 1`), com média `E X_0 = p` (isto é, `G_Π(z_T) = p_T`).

**Não formalizado:** a consistência do estimador do erro-padrão
(eq. `mc_root_se`): `ŝ_T → s_T` e `ĝ_z → g_z` pelas mesmas leis dos grandes
números (a de `ĝ_z` em `ẑ_n` usa de novo a ULLN da hipótese 3).

Nada é falso no texto. Uma imprecisão menor: na eq. `mc_root_expansion`, o
ponto intermediário `z̃` depende de `ω` e de `n` e a sua mensurabilidade não é
discutida; a formulação com a secante `q_n` evita a questão.
-/
import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Real

namespace MargEVT
namespace MCRootCLT

/-! ## Parte 1: o passo do valor médio (determinístico) -/

/-- Inclinação da secante entre `z_T` e a raiz de Monte Carlo `ẑ`:
`(p - Ĝ(z_T)) / (ẑ - z_T)`, e `g` quando `ẑ = z_T` (convenção). -/
noncomputable def rootSlope (Gz zh z p g : ℝ) : ℝ :=
  if zh = z then g else (p - Gz) / (zh - z)

/-- **Expansão pelo valor médio** (eq. `mc_root_expansion`). Se `ẑ_n → z`,
`Ĝ_n(ẑ_n) = p` a partir de algum `n`, cada `Ĝ_n` tem derivada `ĝ_n` em
`(a, b) ∋ z` e `ĝ_n → D` uniformemente em `(a, b)`, com `D` contínua em `z`
e `D(z) = g`, então a secante `q_n` converge para `g` e
`(ẑ_n - z) q_n = p - Ĝ_n(z)` a partir de algum `n`. -/
theorem root_expansion {Gn Dn : ℕ → ℝ → ℝ} {D : ℝ → ℝ} {a b z p g : ℝ} {zn : ℕ → ℝ}
    (hz : z ∈ Ioo a b)
    (hder : ∀ n, ∀ x ∈ Ioo a b, HasDerivAt (Gn n) (Dn n x) x)
    (hunif : TendstoUniformlyOn Dn D atTop (Ioo a b))
    (hDc : ContinuousAt D z) (hDg : D z = g)
    (hzn : Tendsto zn atTop (𝓝 z))
    (hroot : ∀ᶠ n in atTop, Gn n (zn n) = p) :
    Tendsto (fun n => rootSlope (Gn n z) (zn n) z p g) atTop (𝓝 g) ∧
    ∀ᶠ n in atTop, (zn n - z) * rootSlope (Gn n z) (zn n) z p g = p - Gn n z := by
  constructor
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hDδ⟩ := Metric.continuousAt_iff.1 hDc (ε / 2) (half_pos hε)
    have hU := Metric.tendstoUniformlyOn_iff.1 hunif (ε / 2) (half_pos hε)
    obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.1 (Ioo_mem_nhds hz.1 hz.2)
    have hclose : ∀ᶠ n in atTop, dist (zn n) z < min δ η :=
      (Metric.tendsto_nhds.1 hzn) _ (lt_min hδ hη)
    filter_upwards [hU, hclose, hroot] with n hUn hcn hrn
    unfold rootSlope
    split_ifs with heq
    · simpa using hε
    · -- pontos a distância < η de z estão em (a, b)
      have hmem : ∀ x, dist x z < η → x ∈ Ioo a b := fun x hx =>
        hηsub (Metric.mem_ball.2 hx)
      have hcn' : dist (zn n) z < η := lt_of_lt_of_le hcn (min_le_right _ _)
      -- valor médio no segmento entre zn n e z
      have key : ∃ c, dist c z < min δ η ∧ Dn n c = (p - Gn n z) / (zn n - z) := by
        rcases lt_or_gt_of_ne heq with hlt | hgt
        · have hsub : ∀ x ∈ Icc (zn n) z, x ∈ Ioo a b := by
            intro x hx
            apply hmem
            rw [Real.dist_eq, abs_of_nonpos (by linarith [hx.2])]
            rw [Real.dist_eq, abs_of_neg (by linarith)] at hcn'
            linarith [hx.1]
          obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (Gn n) (Dn n) hlt
            (fun x hx => (hder n x (hsub x hx)).continuousAt.continuousWithinAt)
            (fun x hx => hder n x (hsub x (Ioo_subset_Icc_self hx)))
          refine ⟨c, ?_, ?_⟩
          · have : dist c z < dist (zn n) z := by
              rw [Real.dist_eq, Real.dist_eq, abs_of_neg (by linarith [hc.2]),
                abs_of_neg (by linarith)]
              linarith [hc.1]
            exact lt_trans this hcn
          · rw [hcd, hrn]
            have h1 : z - zn n ≠ 0 := by linarith
            have h2 : zn n - z ≠ 0 := by linarith
            field_simp
            ring
        · have hsub : ∀ x ∈ Icc z (zn n), x ∈ Ioo a b := by
            intro x hx
            apply hmem
            rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]
            rw [Real.dist_eq, abs_of_pos (by linarith)] at hcn'
            linarith [hx.2]
          obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (Gn n) (Dn n) hgt
            (fun x hx => (hder n x (hsub x hx)).continuousAt.continuousWithinAt)
            (fun x hx => hder n x (hsub x (Ioo_subset_Icc_self hx)))
          refine ⟨c, ?_, ?_⟩
          · have : dist c z < dist (zn n) z := by
              rw [Real.dist_eq, Real.dist_eq, abs_of_pos (by linarith [hc.1]),
                abs_of_pos (by linarith)]
              linarith [hc.2]
            exact lt_trans this hcn
          · rw [hcd, hrn]
      obtain ⟨c, hcz, hc⟩ := key
      have hcI : c ∈ Ioo a b := hmem c (lt_of_lt_of_le hcz (min_le_right _ _))
      rw [← hc]
      calc dist (Dn n c) g ≤ dist (Dn n c) (D c) + dist (D c) g := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by
          refine add_lt_add ?_ ?_
          · rw [dist_comm]
            exact hUn c hcI
          · rw [← hDg]
            exact hDδ (lt_of_lt_of_le hcz (min_le_left _ _))
        _ = ε := add_halves ε
  · filter_upwards [hroot] with n hrn
    unfold rootSlope
    split_ifs with heq
    · rw [heq] at hrn ⊢
      rw [hrn]
      ring
    · have : zn n - z ≠ 0 := sub_ne_zero.2 heq
      field_simp

/-! ## Parte 2: TCL + Slutsky -/

section Prob

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

/-- Média de Monte Carlo `n⁻¹ Σ_{r<n} X_r`. -/
noncomputable def mcMean (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (1 / (n : ℝ)) * ∑ r ∈ Finset.range n, X r ω

lemma measurable_mcMean {X : ℕ → Ω → ℝ} (hX : ∀ r, Measurable (X r)) (n : ℕ) :
    Measurable (mcMean X n) :=
  measurable_const.mul (Finset.measurable_sum (Finset.range n) fun r _ => hX r)

/-- **Núcleo probabilístico de `mc_root_clt`.** Sejam `X_r` i.i.d. com segundo
momento finito e média `p`, `Y ~ N(0, Var X_0)`, e `ẑ_n` mensuráveis. Se, para
quase todo `ω`, a secante `q_n` converge para `g > 0` e
`(ẑ_n - z) q_n = p - Ĝ_n(z)` a partir de algum `n`, então
`√n (ẑ_n - z) →d Y · (-1/g)`. -/
theorem mc_root_clt_of_slope {X : ℕ → Ω → ℝ} {zhat : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {z p g : ℝ}
    (hg : 0 < g) (hXm : ∀ r, Measurable (X r)) (hX2 : MemLp (X 0) 2 P)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hp : P[X 0] = p)
    (hY : HasLaw Y (gaussianReal 0 Var[X 0; P].toNNReal) P')
    (hzm : ∀ n, Measurable (zhat n))
    (hpath : ∀ᵐ ω ∂P,
      Tendsto (fun n => rootSlope (mcMean X n ω) (zhat n ω) z p g) atTop (𝓝 g) ∧
      ∀ᶠ n in atTop, (zhat n ω - z) * rootSlope (mcMean X n ω) (zhat n ω) z p g =
        p - mcMean X n ω) :
    TendstoInDistribution (fun (n : ℕ) ω => √n * (zhat n ω - z)) atTop
      (fun ω' => Y ω' * (-g⁻¹)) (fun _ => P) P' := by
  set q : ℕ → Ω → ℝ := fun n ω => rootSlope (mcMean X n ω) (zhat n ω) z p g with hqdef
  have hq_meas : ∀ n, Measurable (q n) := by
    intro n
    simp only [hqdef, rootSlope]
    refine Measurable.ite (measurableSet_eq_fun (hzm n) measurable_const) measurable_const ?_
    exact (measurable_const.sub (measurable_mcMean hXm n)).div ((hzm n).sub measurable_const)
  -- TCL
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub hY hX2 hindep hident
  -- -1/q_n → -1/g em probabilidade
  have hinv : TendstoInMeasure P (fun n ω => -(q n ω)⁻¹) atTop (fun _ => -g⁻¹) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hq_meas n).inv.neg.aestronglyMeasurable)
      (hpath.mono fun ω h => (h.1.inv₀ hg.ne').neg)
  -- Slutsky
  have hB := hclt.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun x : ℝ × ℝ => x.1 * x.2) (by fun_prop) hinv
    (fun n => (hq_meas n).inv.neg.aemeasurable)
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hB ?_
    (fun n => (measurable_const.mul ((hzm n).sub measurable_const)).aemeasurable)
  -- a diferença é zero a partir de algum n, quase certamente
  refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) ?_
  · refine (Measurable.aestronglyMeasurable ?_)
    refine (measurable_const.mul ((hzm n).sub measurable_const)).sub ?_
    refine Measurable.mul ?_ (hq_meas n).inv.neg
    exact measurable_const.mul
      ((Finset.measurable_sum (Finset.range n) fun r _ => hXm r).sub measurable_const)
  · filter_upwards [hpath] with ω hω
    obtain ⟨hlim, hev⟩ := hω
    have hpos : ∀ᶠ n in atTop, 0 < q n ω := hlim.eventually (lt_mem_nhds hg)
    apply tendsto_const_nhds.congr'
    filter_upwards [hev, hpos, eventually_gt_atTop 0] with n hn hqn hn0
    have hq0 : q n ω ≠ 0 := hqn.ne'
    have hz' : zhat n ω - z = (p - mcMean X n ω) / q n ω := by
      rw [eq_div_iff hq0]
      exact hn
    have hsn : √(n : ℝ) ≠ 0 := by
      rw [Real.sqrt_ne_zero']
      exact_mod_cast hn0
    have hn2 : (n : ℝ) = √(n : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg n)).symm
    simp only [Pi.sub_apply, Pi.zero_apply]
    rw [hz', hp]
    unfold mcMean
    set t := √(n : ℝ) with ht
    rw [hn2]
    field_simp
    ring

/-- **A lei do limite é `N(0, s_T²/g_z²)`**: se `Y ~ N(0, s²)`, então
`Y · (-1/g) ~ N(0, s²/g²)` (escrito `(g²)⁻¹ · s²`). -/
theorem limit_law {Y : Ω' → ℝ} {v : NNReal} (hY : HasLaw Y (gaussianReal 0 v) P') (g : ℝ) :
    HasLaw (fun ω' => Y ω' * (-g⁻¹))
      (gaussianReal 0 (⟨(g ^ 2)⁻¹, by positivity⟩ * v)) P' := by
  have e : gaussianReal ((-g⁻¹) * 0) (⟨(-g⁻¹) ^ 2, sq_nonneg _⟩ * v) =
      gaussianReal 0 (⟨(g ^ 2)⁻¹, by positivity⟩ * v) := by
    congr 1
    · simp
    · ext
      simp [inv_pow]
  rw [← e]
  exact gaussianReal_mul_const hY _

/-- **Eq. `mc_root_clt`, com as hipóteses do texto.** `Gc x r ω` é
`G(x | v^{(r)}(ω))`; `Ĝ_n(x) = mcMean (Gc x) n`. Supondo (ver o cabeçalho)
convergência quase certa de `ẑ_n` para `z_T`, `Ĝ_n(ẑ_n) = p` a partir de
algum `n`, derivadas `ĝ_n` de `Ĝ_n` em `(a, b) ∋ z_T` convergindo
uniformemente para `D`, `D` contínua em `z_T`, `D(z_T) = g_z > 0`, e
`G(z_T | v^{(r)})` i.i.d. com média `p`, vale
`√n (ẑ_n - z_T) →d Y · (-1/g_z)`, com `Y ~ N(0, s_T²)`; pela `limit_law`,
o limite tem lei `N(0, s_T²/g_z²)`. -/
theorem mc_root_clt {Gc : ℝ → ℕ → Ω → ℝ} {Dn : ℕ → ℝ → Ω → ℝ} {D : ℝ → ℝ}
    {zhat : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {a b z p g : ℝ}
    (hz : z ∈ Ioo a b) (hg : 0 < g) (hDc : ContinuousAt D z) (hDg : D z = g)
    (hXm : ∀ r, Measurable (Gc z r)) (hX2 : MemLp (Gc z 0) 2 P)
    (hindep : iIndepFun (Gc z) P) (hident : ∀ i, IdentDistrib (Gc z i) (Gc z 0) P P)
    (hp : P[Gc z 0] = p)
    (hY : HasLaw Y (gaussianReal 0 Var[Gc z 0; P].toNNReal) P')
    (hzm : ∀ n, Measurable (zhat n))
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun n => zhat n ω) atTop (𝓝 z))
    (hroot : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, mcMean (fun r => Gc (zhat n ω) r) n ω = p)
    (hder : ∀ᵐ ω ∂P, ∀ n, ∀ x ∈ Ioo a b,
      HasDerivAt (fun y => mcMean (Gc y) n ω) (Dn n x ω) x)
    (hULLN : ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n x => Dn n x ω) D atTop (Ioo a b)) :
    TendstoInDistribution (fun (n : ℕ) ω => √n * (zhat n ω - z)) atTop
      (fun ω' => Y ω' * (-g⁻¹)) (fun _ => P) P' := by
  refine mc_root_clt_of_slope hg hXm hX2 hindep hident hp hY hzm ?_
  filter_upwards [hconv, hroot, hder, hULLN] with ω h1 h2 h3 h4
  exact root_expansion (Gn := fun n y => mcMean (Gc y) n ω) (Dn := fun n x => Dn n x ω)
    hz h3 h4 hDc hDg h1 h2

end Prob

end MCRootCLT
end MargEVT

#print axioms MargEVT.MCRootCLT.root_expansion
#print axioms MargEVT.MCRootCLT.mc_root_clt_of_slope
#print axioms MargEVT.MCRootCLT.limit_law
#print axioms MargEVT.MCRootCLT.mc_root_clt
