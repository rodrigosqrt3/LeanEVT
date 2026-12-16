import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Convexidade conjunta de ω_z em (μ, log σ) (`rmk:gap_direction`)

Na observação `rmk:gap_direction` (03_methodology.tex, linhas 2944 a 2975), o texto afirma que
`ω_z = q^{-1/ξ}`, com `q = 1 + ξ (z − μ)/σ`, é conjuntamente convexo em `(μ, log σ)` quando
`ξ > −1` e `w = (z − μ)/σ > 1`, pela Hessiana:

  ∂²_μ ω = (1+ξ) σ⁻² q^{-1/ξ-2},  ∂²_{log σ} ω = w(w−1) q^{-1/ξ-2},
  ∂_μ ∂_{log σ} ω = (w−1) σ⁻¹ q^{-1/ξ-2},  det = (w−1) σ⁻² q^{-2/ξ-3} > 0.

As contas do texto estão corretas. Aqui provamos a conclusão (`omega_jointly_convex`): ω é
convexa em todo conjunto convexo `D` de pares `(μ, s)`, `s = log σ`, em que `q > 0` e `w > 1`.

Precisão acrescentada: quando `−1 < ξ < 0`, a região `{q > 0, w > 1}` não é convexa
(a condição `q > 0` é `μ > z + e^s/ξ`, um conjunto acima de uma função côncava), de modo que
a Hessiana positiva dá convexidade em cada conjunto convexo contido nela — exatamente o que
o passo de Jensen (`jensen_A` em `JensenGap.lean`) usa. Para `ξ ≥ 0`, `q > 0` segue de `w > 1`
e a região `{w > 1} = {μ + e^s < z}` é convexa.

Prova: convexidade em ℝ² equivale a convexidade em cada segmento (`convexOn_of_segments`); ao
longo de `t ↦ (μ₀ + t a, s₀ + t b)`, a segunda derivada é
`q^{r−2} [(1+ξ) P² + q P']`, com `r = −1/ξ`, `E = e^{−s}`, `P = aE + bw`, `P' = −2abE − b²w`, e
`(1+ξ)·[(1+ξ)P² + qP'] = ((1+ξ)aE + b(w−1))² + b²(w−1)(1+ξw) ≥ 0`.
-/

open Set Real

namespace MargEVT

/-- Uma função em ℝ × ℝ é convexa num convexo se for convexa ao longo de cada segmento. -/
lemma convexOn_of_segments {s : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (hs : Convex ℝ s)
    (h : ∀ x ∈ s, ∀ y ∈ s, ∃ φ : ℝ → ℝ, ConvexOn ℝ (Icc 0 1) φ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, φ t = f (x + t • (y - x))) :
    ConvexOn ℝ s f := by
  refine ⟨hs, fun x hx y hy a b ha hb hab => ?_⟩
  obtain ⟨φ, hφ, hφf⟩ := h x hx y hy
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hb1 : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have key := hφ.2 h0 h1 ha hb hab
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at key
  rw [hφf b hb1, hφf 0 h0, hφf 1 h1] at key
  have e : x + b • (y - x) = a • x + b • y := by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      linear_combination (-x.1) * hab
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      linear_combination (-x.2) * hab
  simpa [e] using key

/-- `ω_z(μ, s) = (1 + ξ (z − μ) e^{−s})^{−1/ξ}`, com `s = log σ`. -/
noncomputable def omegaJoint (ξ z : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 + ξ * ((z - p.1) * exp (-p.2))) ^ (-1 / ξ)

/-- **Convexidade conjunta de ω_z em (μ, log σ)** (`rmk:gap_direction`). -/
theorem omega_jointly_convex {ξ z : ℝ} (hξ0 : ξ ≠ 0) (hξ : -1 < ξ) {D : Set (ℝ × ℝ)}
    (hD : Convex ℝ D)
    (hDq : ∀ p ∈ D, 0 < 1 + ξ * ((z - p.1) * exp (-p.2)))
    (hDw : ∀ p ∈ D, 1 < (z - p.1) * exp (-p.2)) :
    ConvexOn ℝ D (omegaJoint ξ z) := by
  refine convexOn_of_segments hD fun x hx y hy => ?_
  set a := y.1 - x.1
  set b := y.2 - x.2
  set r : ℝ := -1 / ξ with hr
  let E : ℝ → ℝ := fun t => exp (-(x.2 + t * b))
  let w : ℝ → ℝ := fun t => (z - (x.1 + t * a)) * E t
  let q : ℝ → ℝ := fun t => 1 + ξ * w t
  let P : ℝ → ℝ := fun t => a * E t + b * w t
  -- os pontos do segmento
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ D := fun t ht =>
    hD.add_smul_sub_mem hx hy ht
  have hcoord : ∀ t, (x + t • (y - x)).1 = x.1 + t * a ∧ (x + t • (y - x)).2 = x.2 + t * b :=
    fun t => ⟨by simp [a], by simp [b]⟩
  have hqpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < q t := fun t ht => by
    have := hDq _ (hmem t ht); rw [(hcoord t).1, (hcoord t).2] at this; exact this
  have hw1 : ∀ t ∈ Icc (0 : ℝ) 1, 1 < w t := fun t ht => by
    have := hDw _ (hmem t ht); rw [(hcoord t).1, (hcoord t).2] at this; exact this
  -- derivadas
  have hE : ∀ t, HasDerivAt E (-b * E t) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => -(x.2 + t * b)) (-(1 * b)) t :=
      (((hasDerivAt_id t).mul_const b).const_add x.2).neg
    exact h1.exp.congr_deriv (by simp only [E]; ring)
  have hw : ∀ t, HasDerivAt w (-P t) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => z - (x.1 + t * a)) (-(1 * a)) t :=
      (((hasDerivAt_id t).mul_const a).const_add x.1).const_sub z
    exact (h1.mul (hE t)).congr_deriv (by simp only [P, w]; ring)
  have hq : ∀ t, HasDerivAt q (ξ * -P t) t := fun t => ((hw t).const_mul ξ).const_add 1
  have hP : ∀ t, HasDerivAt P (-2 * a * b * E t - b ^ 2 * w t) t := fun t =>
    (((hE t).const_mul a).add ((hw t).const_mul b)).congr_deriv (by simp only [P]; ring)
  -- primeira e segunda derivadas de φ = q^r
  have hφ' : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t => q t ^ r) (P t * q t ^ (r - 1)) t := fun t ht =>
    ((hq t).rpow_const (Or.inl (hqpos t ht).ne')).congr_deriv (by
      rw [hr]; field_simp)
  have hφ'' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => P t * q t ^ (r - 1))
      ((-2 * a * b * E t - b ^ 2 * w t) * q t ^ (r - 1)
        + P t * (ξ * -P t * (r - 1) * q t ^ (r - 1 - 1))) t := fun t ht =>
    (hP t).mul ((hq t).rpow_const (Or.inl (hqpos t ht).ne'))
  refine ⟨fun t => q t ^ r, ?_, fun t ht => ?_⟩
  · have hint : interior (Icc (0 : ℝ) 1) ⊆ Icc 0 1 := interior_subset
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
      (fun t ht => (hφ' t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hφ' t (hint ht)).hasDerivWithinAt)
      (fun t ht => (hφ'' t (hint ht)).hasDerivWithinAt) (fun t ht => ?_)
    have ht' := hint ht
    have hq0 := hqpos t ht'
    have hw' := hw1 t ht'
    have hr1 : q t ^ (r - 1) = q t ^ (r - 2) * q t := by
      rw [show r - 1 = (r - 2) + 1 by ring, rpow_add_one hq0.ne']
    have hr2 : r - 1 - 1 = r - 2 := by ring
    have hcoef : ξ * (r - 1) = -(1 + ξ) := by rw [hr]; field_simp; ring
    have hpow : 0 < q t ^ (r - 2) := rpow_pos_of_pos hq0 _
    rw [hr1, hr2]
    have hQ : 0 ≤ (1 + ξ) * P t ^ 2 + q t * (-2 * a * b * E t - b ^ 2 * w t) := by
      have hqd : q t = 1 + ξ * w t := rfl
      have hPd : P t = a * E t + b * w t := rfl
      have h1ξ : 0 < 1 + ξ := by linarith
      have key : 0 ≤ (1 + ξ) * ((1 + ξ) * P t ^ 2 + q t * (-2 * a * b * E t - b ^ 2 * w t)) := by
        rw [hqd, hPd]
        nlinarith [sq_nonneg ((1 + ξ) * (a * E t) + b * (w t - 1)),
          mul_nonneg (mul_nonneg (sq_nonneg b) (sub_nonneg.2 hw'.le)) (hqd ▸ hq0.le)]
      exact (mul_nonneg_iff_of_pos_left h1ξ).1 key
    have e : (-2 * a * b * E t - b ^ 2 * w t) * (q t ^ (r - 2) * q t)
        + P t * (ξ * -P t * (r - 1) * q t ^ (r - 2))
        = q t ^ (r - 2) * ((1 + ξ) * P t ^ 2 + q t * (-2 * a * b * E t - b ^ 2 * w t)) := by
      linear_combination (-(P t) ^ 2 * q t ^ (r - 2)) * hcoef
    rw [e]; exact mul_nonneg hpow.le hQ
  · simp only [omegaJoint, (hcoord t).1, (hcoord t).2, q, w, E, hr]

end MargEVT
