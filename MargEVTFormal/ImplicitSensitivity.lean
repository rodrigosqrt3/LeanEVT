/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import MargEVTFormal.ReturnLevel

/-!
# Implicit sensitivity of the marginal return level

Let `θ` range over a real Banach space `Θ`. If `(θ, z) ↦ G_Π(z; θ)` is C¹ near
`(θ₀, z_T^Π)`, `∂G_Π/∂z = g_z > 0` there, and `G_Π(·; θ)` is monotone on `[u, ∞)` for `θ` near
`θ₀`, then `θ ↦ z_T^Π(θ)` (the generalized quantile `genQuantile` from `ReturnLevel`) is C¹ near
`θ₀` with `∇_θ z_T^Π(θ₀) = -∇_θ G_Π(z_T^Π; θ₀) / g_z` (`implicit_rl_derivative`). With
`G = exp(-A)` the gradient is `E[G ∇_θ A] / E[G a_z]` (`implicit_rl_gradient_explicit`). See the
dissertation, Chapter 3.

The C¹ hypothesis `hC1` is the conclusion of differentiation under the integral sign, proved
in `IntegralC1` and used in `ImplicitSensitivityDominated`. The monotonicity hypothesis is used
implicitly in the dissertation; it holds because each `G(· | v; θ)` is a distribution function,
and it makes the local implicit solution equal to the generalized quantile.

## Not formalized

The formulas for the partial derivatives of `ω_j` and their extensions at the endpoints; they
enter only through `∇_θ A` and `a_z`.
-/

open Filter Topology Set

namespace MargEVT

/-- If `r > u` is a root of `G = p` with positive derivative and `G` is monotone on
`[u, ∞)`, then `r` is the generalized quantile. -/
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

/-- Implicit differentiation of the marginal return level. Notation: `F θ z = G_Π(z; θ)`,
`zT = z_T^Π(θ₀)`, `gz = ∂G_Π/∂z (zT; θ₀)`, `Dθ = ∇_θ G_Π(zT; θ₀)`. The hypotheses `hzu`,
`hroot` (from `marginal_rl_exists`) together with `hmono` make `zT` the generalized quantile
(`genQuantile_eq_of_root`). Then `θ ↦ z_T^Π(θ)` is C¹ near `θ₀` with derivative
`-(1/g_z) ∇_θ G_Π(zT; θ₀)` at `θ₀`. -/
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
  -- partial derivatives of f' are Dθ and gz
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
  -- t ↦ f'(0, t) = t * gz is invertible
  have hinv : (f'.comp (ContinuousLinearMap.inr ℝ Θ ℝ)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 gz hgzpos.ne'), ?_⟩
    apply ContinuousLinearMap.ext_ring
    simp [ContinuousLinearEquiv.unitsEquivAut_apply, hinr]
  -- the implicit function ψ
  set ψ := hC1.implicitFunction h10 hinv with hψ
  have hψ0 : ψ θ₀ = zT := hC1.implicitFunction_apply_self h10 hinv
  have hψC1 : ContDiffAt ℝ 1 ψ θ₀ := hC1.contDiffAt_implicitFunction h10 hinv
  have hψeq : ∀ᶠ θ in 𝓝 θ₀, F θ (ψ θ) = p := by
    filter_upwards [hC1.eventually_apply_implicitFunction h10 hinv] with θ hθ
    simpa [hf, hroot] using hθ
  -- derivative of ψ by the chain rule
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
  -- ψ agrees with the generalized quantile near θ₀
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

/-- Explicit form. With `G(z | v; θ) = exp(-A(z | v; θ))`, if `∇_θ G_Π = -E[G ∇_θ A]` and
`∂G_Π/∂z = E[G a_z]` (denoted `EGgradA` and `EGa`), the gradient of `z_T^Π` is
`E[G ∇_θ A] / E[G a_z]`. -/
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
