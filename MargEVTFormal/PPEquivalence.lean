/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import MargEVTFormal.ModifiedScale

/-!
# Point process, GEV and GPD

The analytic part of the PP–GEV and PP–GPD equivalences in the dissertation, Chapter 2.
For the stationary point-process intensity, the integral over `(z, ∞)` is
`[1 + ξ(z - μ)/σ]₊^(-1/ξ)` in all three cases `ξ > 0`, `ξ = 0`, `ξ < 0`
(`tail_integral`). Then `exp(-Λ(A_z))` is the GEV distribution function (`pp_gev`), and
`Λ(A_{u+y})/Λ(A_u)` is the GPD survival function with scale `β = σ + ξ(u - μ)`
(`pp_gpd`).

The Poisson-process part is taken as definitions: `P(M ≤ z) = exp(-Λ(A_z))`
(`ppVoidProb`) and `P(Y > z | Y > u) = Λ(A_z)/Λ(A_u)` (`ppMarkSurv`). The block has
length 1, so `Λ(A_z)` is the integral in `y` only.

## References

* J. F. C. Kingman, *Poisson Processes*, 1993, §2.4.
-/

open Real MeasureTheory Set Filter Topology

namespace MargEVT

/-- The bracket `q(y) = 1 + ξ (y - μ)/σ`. -/
noncomputable def ppBracket (μ σ ξ y : ℝ) : ℝ := 1 + ξ * (y - μ) / σ

/-- Intensity density of the stationary point process: `σ⁻¹ q(y)^(-1/ξ - 1)` where
`q(y) > 0` and `0` elsewhere; `σ⁻¹ exp(-(y - μ)/σ)` if `ξ = 0`. -/
noncomputable def ppIntensity (μ σ ξ y : ℝ) : ℝ :=
  if ξ = 0 then σ⁻¹ * exp (-((y - μ) / σ))
  else if 0 < ppBracket μ σ ξ y then σ⁻¹ * ppBracket μ σ ξ y ^ (-1 / ξ - 1) else 0

/-- `Λ(A_z)`, the intensity measure of `A_z = [0,1] × (z, ∞)`. -/
noncomputable def ppTailMeasure (μ σ ξ z : ℝ) : ℝ :=
  ∫ y in Ioi z, ppIntensity μ σ ξ y

/-- The GEV distribution function, with the Gumbel form at `ξ = 0`. -/
noncomputable def gevCdf (μ σ ξ z : ℝ) : ℝ :=
  if ξ = 0 then exp (-exp (-((z - μ) / σ)))
  else if 0 < ξ ∧ 1 + ξ * (z - μ) / σ ≤ 0 then 0
  else exp (-(max (1 + ξ * (z - μ) / σ) 0) ^ (-1 / ξ))

/-- `P(M ≤ z) := exp(-Λ(A_z))`, the Poisson void probability. -/
noncomputable def ppVoidProb (μ σ ξ z : ℝ) : ℝ := exp (-ppTailMeasure μ σ ξ z)

/-- `P(Y > z | Y > u) := Λ(A_z)/Λ(A_u)`, the law of the marks. -/
noncomputable def ppMarkSurv (μ σ ξ u z : ℝ) : ℝ :=
  ppTailMeasure μ σ ξ z / ppTailMeasure μ σ ξ u

lemma ppIntensity_nonneg {μ σ ξ : ℝ} (hσ : 0 < σ) (y : ℝ) : 0 ≤ ppIntensity μ σ ξ y := by
  unfold ppIntensity
  split_ifs with h1 h2
  · positivity
  · exact mul_nonneg (inv_nonneg.2 hσ.le) (Real.rpow_nonneg h2.le _)
  · exact le_refl 0

lemma ppBracket_hasDerivAt (μ σ ξ y : ℝ) :
    HasDerivAt (ppBracket μ σ ξ) (ξ / σ) y := by
  have h := ((((hasDerivAt_id' y).sub_const μ).const_mul ξ).div_const σ).const_add 1
  rw [show ξ / σ = ξ * 1 / σ by ring]
  exact h

/-- Derivative of the antiderivative `-q(y)^(-1/ξ)` where `q(y) > 0`. -/
lemma neg_bracket_rpow_hasDerivAt {μ σ ξ y : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0)
    (hq : 0 < ppBracket μ σ ξ y) :
    HasDerivAt (fun y => -(ppBracket μ σ ξ y ^ (-1 / ξ))) (ppIntensity μ σ ξ y) y := by
  have h := ((ppBracket_hasDerivAt μ σ ξ y).rpow_const (p := -1 / ξ) (Or.inl hq.ne')).neg
  have hσ0 : σ ≠ 0 := hσ.ne'
  have e1 : ξ / σ * (-1 / ξ) = -σ⁻¹ := by field_simp
  have e : -(ξ / σ * (-1 / ξ) * ppBracket μ σ ξ y ^ (-1 / ξ - 1))
      = ppIntensity μ σ ξ y := by
    rw [e1, ppIntensity, ite_eq_right hξ, ite_eq_left hq]; ring
  rw [e] at h
  exact h

/-- Case `ξ = 0`, with antiderivative `-exp(-(y - μ)/σ)`. -/
lemma tail_integral_gumbel {μ σ : ℝ} (hσ : 0 < σ) (z : ℝ) :
    ppTailMeasure μ σ 0 z = exp (-((z - μ) / σ)) := by
  have hderiv : ∀ y ∈ Ici z,
      HasDerivAt (fun y => -exp (-((y - μ) / σ))) (ppIntensity μ σ 0 y) y := by
    intro y _
    have h : HasDerivAt (fun y => -exp (-((y - μ) / σ)))
        (-(exp (-((y - μ) / σ)) * -(1 / σ))) y :=
      (((hasDerivAt_id' y).sub_const μ).div_const σ).neg.exp.neg
    have e : -(exp (-((y - μ) / σ)) * -(1 / σ)) = ppIntensity μ σ 0 y := by
      rw [ppIntensity, ite_eq_left rfl]; ring
    rw [e] at h
    exact h
  have hlim : Tendsto (fun y => -exp (-((y - μ) / σ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => (y - μ) / σ) atTop atTop :=
      (tendsto_atTop_add_const_right _ (-μ) tendsto_id).atTop_div_const hσ |>.congr
        (fun y => by simp [sub_eq_add_neg])
    have h2 := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)).neg
    simpa using h2
  have := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun y _ => ppIntensity_nonneg hσ y) hlim
  unfold ppTailMeasure
  rw [this]
  ring

/-- Case `ξ > 0`, with `q(z) > 0`. -/
lemma tail_integral_pos {μ σ ξ z : ℝ} (hσ : 0 < σ) (hξ : 0 < ξ)
    (hz : 0 < ppBracket μ σ ξ z) :
    ppTailMeasure μ σ ξ z = ppBracket μ σ ξ z ^ (-1 / ξ) := by
  have hq : ∀ y ∈ Ici z, 0 < ppBracket μ σ ξ y := by
    intro y hy
    have : ppBracket μ σ ξ z ≤ ppBracket μ σ ξ y := by
      unfold ppBracket
      have : ξ * (z - μ) ≤ ξ * (y - μ) :=
        mul_le_mul_of_nonneg_left (by linarith [hy.out]) hξ.le
      have := div_le_div_of_nonneg_right this hσ.le
      linarith
    linarith
  have hderiv : ∀ y ∈ Ici z,
      HasDerivAt (fun y => -(ppBracket μ σ ξ y ^ (-1 / ξ))) (ppIntensity μ σ ξ y) y :=
    fun y hy => neg_bracket_rpow_hasDerivAt hσ hξ.ne' (hq y hy)
  have hlim : Tendsto (fun y => -(ppBracket μ σ ξ y ^ (-1 / ξ))) atTop (𝓝 0) := by
    have h1 : Tendsto (ppBracket μ σ ξ) atTop atTop := by
      have : Tendsto (fun y : ℝ => ξ * (y - μ) / σ) atTop atTop :=
        ((tendsto_atTop_add_const_right _ (-μ) tendsto_id).const_mul_atTop hξ).atTop_div_const hσ
          |>.congr (fun y => by simp [sub_eq_add_neg])
      exact tendsto_atTop_add_const_left _ 1 this
    have h2 := ((tendsto_rpow_neg_atTop (one_div_pos.2 hξ)).comp h1).neg
    have he : -1 / ξ = -(1 / ξ) := by ring
    rw [he]
    simpa using h2
  have := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun y _ => ppIntensity_nonneg hσ y) hlim
  unfold ppTailMeasure
  rw [this]
  ring

/-- Case `ξ < 0`, with upper endpoint `y₊ = μ - σ/ξ`. -/
lemma tail_integral_neg {μ σ ξ z : ℝ} (hσ : 0 < σ) (hξ : ξ < 0) :
    ppTailMeasure μ σ ξ z = (max (ppBracket μ σ ξ z) 0) ^ (-1 / ξ) := by
  set yp := μ - σ / ξ with hyp
  have ha : 0 < -1 / ξ := div_pos_of_neg_of_neg (by norm_num) hξ
  -- q(y) > 0 iff y < y₊
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hξ0 : ξ ≠ 0 := hξ.ne
  -- q(y) = (ξ/σ) (y - y₊), with ξ/σ < 0
  have hform : ∀ y, ppBracket μ σ ξ y = (ξ / σ) * (y - yp) := by
    intro y; unfold ppBracket; rw [hyp]; field_simp <;> ring
  have hc : ξ / σ < 0 := div_neg_of_neg_of_pos hξ hσ
  have hq_iff : ∀ y, 0 < ppBracket μ σ ξ y ↔ y < yp := by
    intro y
    rw [hform]
    constructor
    · intro h
      by_contra h'
      push Not at h'
      nlinarith
    · intro h
      exact mul_pos_of_neg_of_neg hc (sub_neg.2 h)
  have hzero : ∀ y, yp ≤ y → ppIntensity μ σ ξ y = 0 := by
    intro y hy
    have : ¬ 0 < ppBracket μ σ ξ y := by rw [hq_iff]; exact not_lt.2 hy
    simp [ppIntensity, hξ.ne, this]
  rcases le_or_gt yp z with hzp | hzp
  · -- z above the endpoint: everything is zero
    have hint : ppTailMeasure μ σ ξ z = 0 := by
      unfold ppTailMeasure
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ))
        (fun y hy => hzero y (le_trans hzp (le_of_lt hy)))]
      simp
    have hq : ppBracket μ σ ξ z ≤ 0 := by
      by_contra hc; push Not at hc; exact absurd ((hq_iff z).1 hc) (not_lt.2 hzp)
    rw [hint, max_eq_right hq, Real.zero_rpow ha.ne']
  · -- z below the endpoint: integrate from z to y₊
    set g : ℝ → ℝ := fun y => -(ppBracket μ σ ξ y ^ (-1 / ξ)) with hg
    have hbc : Continuous (ppBracket μ σ ξ) :=
      continuous_iff_continuousAt.2 fun y => (ppBracket_hasDerivAt μ σ ξ y).continuousAt
    have hcont : Continuous g := (hbc.rpow_const (fun _ => Or.inr ha.le)).neg
    have hderiv : ∀ y ∈ Ioo z yp, HasDerivAt g (ppIntensity μ σ ξ y) y :=
      fun y hy => neg_bracket_rpow_hasDerivAt hσ hξ.ne ((hq_iff y).2 hy.2)
    have hii : IntervalIntegrable (ppIntensity μ σ ξ) volume z yp :=
      intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := g) hcont.continuousOn
        (by simpa [min_eq_left hzp.le, max_eq_right hzp.le] using hderiv)
        (fun y _ => ppIntensity_nonneg hσ y)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hzp.le
      hcont.continuousOn hderiv hii
    have hsplit : ppTailMeasure μ σ ξ z = ∫ y in Ioc z yp, ppIntensity μ σ ξ y := by
      unfold ppTailMeasure
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        Ioc_subset_Ioi_self ?_
      intro y hy
      have : yp < y := by
        by_contra hc; push Not at hc; exact hy.2 ⟨hy.1, hc⟩
      exact hzero y this.le
    have hqyp : ppBracket μ σ ξ yp = 0 := by rw [hform, sub_self, mul_zero]
    rw [hsplit, ← intervalIntegral.integral_of_le hzp.le, hftc]
    simp only [hg, hqyp, Real.zero_rpow ha.ne', neg_zero, zero_sub, neg_neg]
    rw [max_eq_left ((hq_iff z).2 hzp).le]

/-- For `σ > 0` and `z` with `q(z) > 0` or `ξ < 0`,
`Λ(A_z) = [1 + ξ(z - μ)/σ]₊^(-1/ξ)` (`exp(-(z - μ)/σ)` if `ξ = 0`). The hypothesis on
`z` excludes only `ξ > 0` below the lower endpoint, where the integral diverges. -/
theorem tail_integral {μ σ ξ z : ℝ} (hσ : 0 < σ) (hz : ξ < 0 ∨ 0 < ppBracket μ σ ξ z) :
    ppTailMeasure μ σ ξ z = gpdSurv ξ σ (z - μ) := by
  unfold gpdSurv
  rcases lt_trichotomy ξ 0 with hξ | hξ | hξ
  · rw [ite_eq_right hξ.ne, tail_integral_neg hσ hξ]; rfl
  · subst hξ; rw [ite_eq_left rfl, tail_integral_gumbel hσ]
  · have hz' : 0 < ppBracket μ σ ξ z := hz.resolve_left (not_lt.2 hξ.le)
    rw [ite_eq_right hξ.ne', tail_integral_pos hσ hξ hz']
    unfold ppBracket at hz' ⊢
    rw [max_eq_left hz'.le]

/-- `q(u) ≤ q(z)` when `0 ≤ ξ` and `u ≤ z`. -/
lemma ppBracket_mono {μ σ ξ u z : ℝ} (hσ : 0 < σ) (hξ : 0 ≤ ξ) (huz : u ≤ z) :
    ppBracket μ σ ξ u ≤ ppBracket μ σ ξ z := by
  unfold ppBracket
  have : ξ * (u - μ) ≤ ξ * (z - μ) := mul_le_mul_of_nonneg_left (by linarith) hξ
  have := div_le_div_of_nonneg_right this hσ.le
  linarith

lemma tail_ok {μ σ ξ u z : ℝ} (hσ : 0 < σ) (hu : 0 < ppBracket μ σ ξ u) (huz : u ≤ z) :
    ξ < 0 ∨ 0 < ppBracket μ σ ξ z := by
  rcases lt_or_ge ξ 0 with h | h
  · exact Or.inl h
  · exact Or.inr (lt_of_lt_of_le hu (ppBracket_mono hσ h huz))

/-- PP–GEV: for `σ > 0`, `1 + ξ(u - μ)/σ > 0` and `z > u`, `exp(-Λ(A_z))` is the
GEV(μ, σ, ξ) distribution function at `z`. -/
theorem pp_gev {μ σ ξ u z : ℝ} (hσ : 0 < σ) (hu : 0 < 1 + ξ * (u - μ) / σ) (huz : u < z) :
    ppVoidProb μ σ ξ z = gevCdf μ σ ξ z := by
  have h := tail_ok hσ hu huz.le
  have hb : ¬ (0 < ξ ∧ 1 + ξ * (z - μ) / σ ≤ 0) := by
    rintro ⟨h1, h2⟩
    rcases h with h | h
    · linarith
    · exact absurd h (not_lt.2 h2)
  unfold ppVoidProb gevCdf
  rw [tail_integral hσ h, ite_eq_right hb]
  unfold gpdSurv
  split_ifs <;> rfl

/-- PP–GPD: for `σ > 0` and `β = σ + ξ(u - μ) > 0`, `0 < Λ(A_u)` and for `y ≥ 0`,
`Λ(A_{u+y})/Λ(A_u)` is the GPD(β, ξ) survival function at `y`. -/
theorem pp_gpd {μ σ ξ u y : ℝ} (hσ : 0 < σ) (hβ : 0 < gpdScale μ σ ξ u) (hy : 0 ≤ y) :
    0 < ppTailMeasure μ σ ξ u ∧
    ppMarkSurv μ σ ξ u (u + y) = gpdSurv ξ (gpdScale μ σ ξ u) y := by
  have hu : 0 < ppBracket μ σ ξ u := by
    have : ppBracket μ σ ξ u = gpdScale μ σ ξ u / σ := by
      unfold ppBracket gpdScale; field_simp
    rw [this]; positivity
  have hu' : 0 < 1 + ξ * (u - μ) / σ := hu
  refine ⟨?_, ?_⟩
  · rw [tail_integral hσ (tail_ok hσ hu le_rfl)]
    unfold gpdSurv
    split_ifs
    · positivity
    · rw [max_eq_left hu'.le]; exact Real.rpow_pos_of_pos hu' _
  · unfold ppMarkSurv gpdScale
    rw [tail_integral hσ (tail_ok hσ hu le_rfl),
      tail_integral hσ (tail_ok hσ hu (by linarith : u ≤ u + y)),
      show u + y - μ = (u - μ) + y by ring,
      gpdSurv_ratio hσ hu']

end MargEVT
