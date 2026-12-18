/-
Formalização da Proposição "Implicit sensitivity of the marginalized return
level" (dissertação, cap. 3, `prop:implicit_rl_derivative`,
03_methodology.tex, linhas 2983 a 3108).

O parâmetro `θ` vive num espaço de Banach real qualquer `Θ` (por exemplo
`ℝ^d`), de modo que a versão formalizada é a multiparamétrica.

Formalizado:
* `implicit_rl_derivative`: se `(θ, z) ↦ G_Π(z; θ)` é de classe C¹ perto de
  `(θ₀, z_T^Π)`, `∂G_Π/∂z = g_z > 0` em `(θ₀, z_T^Π)` e `G_Π(·; θ)` é monótona
  em `[u, ∞)` para `θ` perto de `θ₀`, então `θ ↦ z_T^Π(θ)` (o quantil
  generalizado `genQuantile` de `ReturnLevel.lean`) é C¹ perto de `θ₀` e
  `∇_θ z_T^Π(θ₀) = -∇_θ G_Π(z_T^Π; θ₀) / g_z` (Equação
  `implicit_rl_gradient_general`);
* `implicit_rl_gradient_explicit`: com `G = exp(-A)`, se
  `∇_θ G_Π = -E[G ∇_θ A]` e `g_z = E[G a_z]`, o gradiente é
  `E[G ∇_θ A] / E[G a_z]` (Equação `implicit_rl_gradient_explicit`).

Hipótese explícita neste módulo, depois descarregada:
* a passagem "C¹ em quase todo `v` com derivadas dominadas ⟹ `G_Π` é C¹"
  (diferenciação sob o sinal de integral); a hipótese `hC1` abaixo é a
  conclusão dessa etapa, provada em `IntegralC1` e usada em
  `ImplicitSensitivityDominated`;

Não formalizado:
* as fórmulas das derivadas parciais de `ω_j` (Equação
  `tau_return_level_derivatives`) e as extensões nos pontos finais; elas
  entram apenas através de `∇_θ A` e `a_z`.

Hipótese acrescentada em relação ao texto: a monotonia de `z ↦ G_Π(z; θ)` em
`[u, ∞)` para todo `θ` perto de `θ₀`. O texto a usa implicitamente (é ela
que garante que a solução local dada pelo teorema da função implícita é o
quantil generalizado `z_T^Π(θ)`, e não outra raiz); ela vale porque cada
`G(· | v; θ)` é uma função de distribuição.
-/
import MargEVTFormal.ReturnLevel

open Filter Topology Set

namespace MargEVT

/-- Se `r > u` é uma raiz de `G = p` com derivada positiva e `G` é monótona em
`[u, ∞)`, então `r` é o quantil generalizado. -/
lemma genQuantile_eq_of_root {G : ℝ → ℝ} {u p r d : ℝ} (hm : MonotoneOn G (Ici u))
    (hur : u < r) (hr : G r = p) (hd : HasDerivAt G d r) (hdpos : 0 < d) :
    genQuantile G u p = r := by
  have hrS : r ∈ {z | u ≤ z ∧ p ≤ G z} := ⟨hur.le, hr.ge⟩
  refine le_antisymm (csInf_le genQuantile_set_bddBelow hrS) (le_csInf ⟨r, hrS⟩ ?_)
  intro z hz
  by_contra hzr
  push Not at hzr
  have hslope : ∀ᶠ w in 𝓝[≠] r, 0 < slope G r w :=
    (hasDerivAt_iff_tendsto_slope.1 hd).eventually (lt_mem_nhds hdpos)
  rw [eventually_nhdsWithin_iff] at hslope
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hslope
  set δ := min (r - z) ε / 2 with hδ
  have hm0 : 0 < min (r - z) ε := lt_min (by linarith) hε
  have hδpos : 0 < δ := by linarith
  have hδ1 : δ < r - z := by have := min_le_left (r - z) ε; linarith
  have hδ2 : δ < ε := by have := min_le_right (r - z) ε; linarith
  have hk := hball (y := r - δ) (by
    rw [Real.dist_eq, show r - δ - r = -δ by ring, abs_neg, abs_of_pos hδpos]; exact hδ2)
    (by rw [mem_compl_singleton_iff]; intro h; linarith)
  rw [slope_def_field, show r - δ - r = -δ by ring] at hk
  have hlt : G (r - δ) < G r := by
    by_contra hc
    push Not at hc
    have : (G (r - δ) - G r) / -δ ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have hmono : G z ≤ G (r - δ) :=
    hm (mem_Ici.2 hz.1) (mem_Ici.2 (by linarith [hz.1])) (by linarith)
  linarith [hz.2]

variable {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [CompleteSpace Θ]

/-- **Proposição `prop:implicit_rl_derivative`, Equação
`implicit_rl_gradient_general`.** Notação: `F θ z = G_Π(z; θ)`,
`zT = z_T^Π(θ₀)`, `gz = ∂G_Π/∂z (zT; θ₀)`, `Dθ = ∇_θ G_Π(zT; θ₀)`.

Hipóteses:
* `hC1`: `(θ, z) ↦ G_Π(z; θ)` é C¹ numa vizinhança de `(θ₀, zT)` (no texto,
  consequência da dominação das derivadas; ver o cabeçalho);
* `hmono`: para `θ` perto de `θ₀`, `G_Π(·; θ)` é monótona em `[u, ∞)`
  (hipótese acrescentada, ver o cabeçalho);
* `hzu`, `hroot`: `zT > u` e `G_Π(zT; θ₀) = p` (conclusões de
  `marginal_rl_exists`); com as demais hipóteses isso já implica que `zT` é o
  quantil generalizado `z_T^Π(θ₀)` (lema `genQuantile_eq_of_root`);
* `hgz`, `hgzpos`: `g_z > 0` (Equação `rl_positive_slope`);
* `hDθ`: `Dθ` é a derivada parcial em `θ`.

Conclusão: `θ ↦ z_T^Π(θ)` é C¹ numa vizinhança de `θ₀` e sua derivada em
`θ₀` é `-(1/g_z) ∇_θ G_Π(zT; θ₀)`. -/
theorem implicit_rl_derivative (F : Θ → ℝ → ℝ) {θ₀ : Θ} {u p zT : ℝ}
    (hC1 : ContDiffAt ℝ 1 (Function.uncurry F) (θ₀, zT))
    (hmono : ∀ᶠ θ in 𝓝 θ₀, MonotoneOn (F θ) (Ici u))
    (hzu : u < zT) (hroot : F θ₀ zT = p)
    {gz : ℝ} (hgz : HasDerivAt (F θ₀) gz zT) (hgzpos : 0 < gz)
    {Dθ : Θ →L[ℝ] ℝ} (hDθ : HasFDerivAt (fun θ => F θ zT) Dθ θ₀) :
    ContDiffAt ℝ 1 (fun θ => genQuantile (F θ) u p) θ₀ ∧
    HasFDerivAt (fun θ => genQuantile (F θ) u p) (-(gz⁻¹) • Dθ) θ₀ := by
  set f := Function.uncurry F with hf
  set f' := fderiv ℝ f (θ₀, zT) with hf'
  have h10 : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  have hfd : HasFDerivAt f f' (θ₀, zT) := (hC1.differentiableAt h10).hasFDerivAt
  -- derivadas parciais de f' identificadas com Dθ e gz
  have hinl : f'.comp (ContinuousLinearMap.inl ℝ Θ ℝ) = Dθ := by
    have h1 := HasFDerivAt.comp θ₀ (f := fun e : Θ => (e, zT)) hfd
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) θ₀ zT)
    exact h1.unique hDθ
  have hinr1 : f' (0, 1) = gz := by
    have h1 : HasDerivAt (fun z => f (θ₀, z)) (f' (0, 1)) zT :=
      hfd.comp_hasDerivAt zT ((hasDerivAt_const zT θ₀).prodMk (hasDerivAt_id zT))
    exact h1.unique hgz
  have hinr : ∀ t : ℝ, f' (0, t) = t * gz := by
    intro t
    have : ((0 : Θ), t) = t • ((0 : Θ), (1 : ℝ)) := by simp
    rw [this, map_smul, hinr1, smul_eq_mul]
  -- invertibilidade de t ↦ f'(0, t) = t * gz
  have hinv : (f'.comp (ContinuousLinearMap.inr ℝ Θ ℝ)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 gz hgzpos.ne'), ?_⟩
    apply ContinuousLinearMap.ext_ring
    simp [ContinuousLinearEquiv.unitsEquivAut_apply, hinr]
  -- função implícita ψ
  set ψ := hC1.implicitFunction h10 hinv with hψ
  have hψ0 : ψ θ₀ = zT := hC1.implicitFunction_apply_self h10 hinv
  have hψC1 : ContDiffAt ℝ 1 ψ θ₀ := hC1.contDiffAt_implicitFunction h10 hinv
  have hψeq : ∀ᶠ θ in 𝓝 θ₀, F θ (ψ θ) = p := by
    filter_upwards [hC1.eventually_apply_implicitFunction h10 hinv] with θ hθ
    simpa [hf, hroot] using hθ
  -- derivada de ψ pela regra da cadeia
  set ψ' := fderiv ℝ ψ θ₀ with hψ'
  have hψd : HasFDerivAt ψ ψ' θ₀ := (hψC1.differentiableAt h10).hasFDerivAt
  have hcomp : HasFDerivAt (fun θ => f (θ, ψ θ))
      (f'.comp ((ContinuousLinearMap.id ℝ Θ).prod ψ')) θ₀ := by
    have h2 : HasFDerivAt (fun θ => (θ, ψ θ)) ((ContinuousLinearMap.id ℝ Θ).prod ψ') θ₀ :=
      (hasFDerivAt_id θ₀).prodMk hψd
    have hfd' : HasFDerivAt f f' (θ₀, ψ θ₀) := by rw [hψ0]; exact hfd
    exact hfd'.comp θ₀ h2
  have hconst : HasFDerivAt (fun θ => f (θ, ψ θ)) (0 : Θ →L[ℝ] ℝ) θ₀ :=
    (hasFDerivAt_const p θ₀).congr_of_eventuallyEq (by
      filter_upwards [hψeq] with θ hθ; simpa [hf] using hθ)
  have hzero := hcomp.unique hconst
  have hψ'formula : ψ' = -(gz⁻¹) • Dθ := by
    ext h
    have e := congrArg (fun L : Θ →L[ℝ] ℝ => L h) hzero
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.zero_apply] at e
    have hsplit : f' (h, ψ' h) = Dθ h + ψ' h * gz := by
      have : (h, ψ' h) = ((h, 0) : Θ × ℝ) + ((0 : Θ), ψ' h) := by simp
      rw [this, map_add, ← hinr, ← hinl, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply]
    rw [hsplit] at e
    have hgz0 : gz ≠ 0 := hgzpos.ne'
    have hD : Dθ h = -(ψ' h * gz) := by linarith
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [hD]
    field_simp
  -- identificação de ψ com o quantil generalizado perto de θ₀
  have hfcont : ContinuousAt (fderiv ℝ f) (θ₀, zT) := hC1.continuousAt_fderiv h10
  have hpath : ContinuousAt (fun θ => (θ, ψ θ)) θ₀ :=
    continuousAt_id.prodMk hψC1.continuousAt
  have hdz : ContinuousAt (fun θ => fderiv ℝ f (θ, ψ θ) (0, 1)) θ₀ := by
    have : ContinuousAt (fun θ => fderiv ℝ f (θ, ψ θ)) θ₀ := by
      apply ContinuousAt.comp (g := fderiv ℝ f) _ hpath
      simpa [hψ0] using hfcont
    exact this.clm_apply continuousAt_const
  have hdz0 : fderiv ℝ f (θ₀, ψ θ₀) (0, 1) = gz := by rw [hψ0]; exact hinr1
  have hdzpos : ∀ᶠ θ in 𝓝 θ₀, 0 < fderiv ℝ f (θ, ψ θ) (0, 1) :=
    hdz.tendsto.eventually (lt_mem_nhds (by rw [hdz0]; exact hgzpos))
  have hψu : ∀ᶠ θ in 𝓝 θ₀, u < ψ θ :=
    hψC1.continuousAt.tendsto.eventually (lt_mem_nhds (by rw [hψ0]; exact hzu))
  have hdiff : ∀ᶠ θ in 𝓝 θ₀, DifferentiableAt ℝ f (θ, ψ θ) := by
    have h1 : ∀ᶠ x in 𝓝 (θ₀, zT), DifferentiableAt ℝ f x :=
      (hC1.eventually (by simp)).mono fun x hx => hx.differentiableAt h10
    have h2 : Tendsto (fun θ => (θ, ψ θ)) (𝓝 θ₀) (𝓝 (θ₀, zT)) := by
      have := hpath.tendsto; simpa [hψ0] using this
    exact h2.eventually h1
  have hq : (fun θ => genQuantile (F θ) u p) =ᶠ[𝓝 θ₀] ψ := by
    filter_upwards [hmono, hψeq, hdzpos, hψu, hdiff] with θ hm hr hpos hu hdf
    have hder : HasDerivAt (F θ) (fderiv ℝ f (θ, ψ θ) (0, 1)) (ψ θ) := by
      have := hdf.hasFDerivAt.comp_hasDerivAt (ψ θ)
        ((hasDerivAt_const (ψ θ) θ).prodMk (hasDerivAt_id (ψ θ)))
      simpa [hf, Function.comp_def] using this
    exact genQuantile_eq_of_root hm hu hr hder hpos
  refine ⟨hψC1.congr_of_eventuallyEq hq, ?_⟩
  rw [← hψ'formula]
  exact hψd.congr_of_eventuallyEq hq

/-- **Forma explícita (Equação `implicit_rl_gradient_explicit`).** Com
`G(z | v; θ) = exp(-A(z | v; θ))`, a diferenciação sob o sinal de integral dá
`∇_θ G_Π = -E[G ∇_θ A]` e `∂G_Π/∂z = E[G a_z]` (pois `∂A/∂z = -a_z`). Nesse
caso o gradiente de `z_T^Π` é `E[G ∇_θ A] / E[G a_z]`. Aqui `EGgradA` e
`EGa` denotam essas duas esperanças. -/
theorem implicit_rl_gradient_explicit (F : Θ → ℝ → ℝ) {θ₀ : Θ} {u p zT : ℝ}
    (hC1 : ContDiffAt ℝ 1 (Function.uncurry F) (θ₀, zT))
    (hmono : ∀ᶠ θ in 𝓝 θ₀, MonotoneOn (F θ) (Ici u))
    (hzu : u < zT) (hroot : F θ₀ zT = p)
    {EGa : ℝ} (hgz : HasDerivAt (F θ₀) EGa zT) (hpos : 0 < EGa)
    {EGgradA : Θ →L[ℝ] ℝ} (hDθ : HasFDerivAt (fun θ => F θ zT) (-EGgradA) θ₀) :
    HasFDerivAt (fun θ => genQuantile (F θ) u p) (EGa⁻¹ • EGgradA) θ₀ := by
  have h := (implicit_rl_derivative F hC1 hmono hzu hroot hgz hpos hDθ).2
  convert h using 1
  rw [smul_neg, neg_smul, neg_neg]

end MargEVT

#print axioms MargEVT.implicit_rl_derivative
#print axioms MargEVT.implicit_rl_gradient_explicit
