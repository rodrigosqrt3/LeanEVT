/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import MargEVTFormal.ReturnLevel

/-!
# Conditional versus marginal return levels

Jensen-type comparisons between the marginal return level `z_T^Π` and the conditional level
`z_T(x̄)` at the mean covariate `x̄ = E[X]` (the dissertation, Chapter 3, remark on the direction
of the difference between conditional and marginal levels). If `x ↦ A(z | x)` is convex, then
`A(z | x̄) ≤ E[A(z | X)]` (`jensen_A`), and the levels defined from the large-`T` approximations
`1 - G ≈ A` satisfy `z_T(x̄) ≤ z_T^Π` (`approx_level_ge`). For small `T`,
`G_Π(z) = E[exp(-A)] ≥ exp(-E[A])` (`exp_jensen`). We also prove that the integrated tail `ω_z`
is convex in a location parameter when `ξ > -1` (`omega_convex_location`). Joint convexity in
`(μ, log σ)` is in `JensenGapJoint` (`omega_jointly_convex`); here it enters as the convexity
hypothesis on `A`.

## Not formalized

The large-`T` approximation itself, and the passage from the mean to the median for symmetric
covariates.
-/

open MeasureTheory Set Real Filter

namespace MargEVT

section Jensen

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Jensen step. Here `A x = A(z | x)` for fixed `z`, `X` is the covariate state (with law
`Π`), and `s` is a closed convex set containing `X` almost surely on which `A` is convex and
continuous. Then `A(z | E[X]) ≤ E[A(z | X)]`. -/
theorem jensen_A {A : E → ℝ} {s : Set E} {X : Ω → E}
    (hconv : ConvexOn ℝ s A) (hcont : ContinuousOn A s) (hclosed : IsClosed s)
    (hXs : ∀ᵐ ω ∂P, X ω ∈ s) (hXi : Integrable X P) (hAi : Integrable (A ∘ X) P) :
    A (∫ ω, X ω ∂P) ≤ ∫ ω, A (X ω) ∂P :=
  hconv.map_integral_le hcont hclosed hXs hXi hAi

/-- For `A ≥ 0`, `E[exp(-A)] ≥ exp(-E[A])`, i.e. `G_Π(z) ≥ exp(-E[A(z | X)])`. -/
theorem exp_jensen {Y : Ω → ℝ} (hY : Integrable Y P) (hYm : AEStronglyMeasurable Y P)
    (hY0 : ∀ᵐ ω ∂P, 0 ≤ Y ω) :
    exp (-∫ ω, Y ω ∂P) ≤ ∫ ω, exp (-Y ω) ∂P := by
  set m := ∫ ω, Y ω ∂P with hm
  -- tangent line: exp(-y) ≥ exp(-m) (1 + m) - exp(-m) y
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

/-- The generalized quantile is antitone in the function: if `G₁ ≤ G₂` on `[u, ∞)` and the
set for `G₁` is nonempty, then `genQuantile G₂ u p ≤ genQuantile G₁ u p`. -/
theorem genQuantile_antitone {G₁ G₂ : ℝ → ℝ} {u p : ℝ}
    (hle : ∀ z, u ≤ z → G₁ z ≤ G₂ z) (hne : {z | u ≤ z ∧ p ≤ G₁ z}.Nonempty) :
    genQuantile G₂ u p ≤ genQuantile G₁ u p := by
  unfold genQuantile
  apply csInf_le_csInf genQuantile_set_bddBelow hne
  intro z hz
  exact ⟨hz.1, hz.2.trans (hle z hz.1)⟩

/-- Let `Abar z = E[A(z | X)]` and `A0 z = A(z | x̄)` with `A0 z ≤ Abar z` for `z ≥ u` (as
given by `jensen_A`). If the levels are the generalized quantiles of `1 - Abar` and `1 - A0`,
then `z_T(x̄) ≤ z_T^Π`. The hypothesis `hne` makes the approximate marginal level finite. -/
theorem approx_level_ge {Abar A0 : ℝ → ℝ} {u p : ℝ}
    (hjensen : ∀ z, u ≤ z → A0 z ≤ Abar z)
    (hne : {z | u ≤ z ∧ p ≤ 1 - Abar z}.Nonempty) :
    genQuantile (fun z => 1 - A0 z) u p ≤ genQuantile (fun z => 1 - Abar z) u p :=
  genQuantile_antitone (fun z hz => by linarith [hjensen z hz]) hne

end Levels

section Location

/-- The integrated tail `ω_z` as a function of the location parameter `m`, with `σ`, `ξ`
fixed: `[1 + ξ(z - m)/σ]₊^(-1/ξ)` for `ξ ≠ 0` and `exp(-(z - m)/σ)` for `ξ = 0`. For `ξ > 0`
only the region `1 + ξ(z - m)/σ > 0` is used (outside it the dissertation sets `+∞`). -/
noncomputable def omegaLoc (σ ξ z m : ℝ) : ℝ :=
  if ξ = 0 then exp (-((z - m) / σ)) else (max (1 + ξ * (z - m) / σ) 0) ^ (-1 / ξ)

/-- Convexity is preserved by composition with `m ↦ c + d m`. -/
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

/-- `t ↦ t^r` is convex on `(0, ∞)` for `r < 0`. -/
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

/-- `t ↦ (max t 0)^a` is convex on ℝ for `a ≥ 1`. -/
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

/-- For `σ > 0` and `ξ > -1`, `m ↦ ω_z(m)` is convex on the set where the bracket is positive
(`ξ > 0`) or on all of ℝ (`-1 < ξ ≤ 0`, with `ω = 0` above the endpoint). This corresponds to
`∂²ω/∂μ² = (1 + ξ) σ⁻² q^(-1/ξ - 2) ≥ 0`. The hypothesis `σ > 0` is not used in the proof. -/
theorem omega_convex_location {σ ξ z : ℝ} (_hσ : 0 < σ) (hξ : -1 < ξ) :
    ConvexOn ℝ {m | ξ ≤ 0 ∨ 0 < 1 + ξ * (z - m) / σ} (omegaLoc σ ξ z) := by
  -- the bracket is affine in m: 1 + ξ (z - m)/σ = c + d m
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

