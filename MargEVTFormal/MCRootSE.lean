/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import MargEVTFormal.UniformLLNDeriv

/-!
# Consistency of the Monte Carlo standard error

The Monte Carlo standard error `ŝe = ŝ_T / (√n ĝ_z)` of the root `ẑ_n` (dissertation, Chapter 3)
is consistent in the sense that, almost surely, `ŝ_T² → s_T² = Var_Π{G(z_T | v)}`, `ĝ_z → g_z`
and `√n · ŝe_n → s_T / g_z` (`se_consistent`). Since `ŝ_T²` and `ĝ_z` are evaluated at the
estimated level `ẑ_n`, the proof uses the uniform law of large numbers
(`UniformLLNDeriv.ulln_Icc`) for `G(· | v^{(r)})`, its square and its derivative in `z`, viewed
as i.i.d. sequences in `C(I_T)`, together with `ẑ_n → z_T`.

The bound `‖G(· | v)‖_∞ ≤ 1` (`G` is a probability) is an explicit hypothesis; it makes the
square integrable.

## References

* Newey, McFadden, Large sample estimation and hypothesis testing (1994), Lemma 2.4.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace MargEVT
namespace MCRootSE

open MCRootCLT UniformLLNDeriv

/-! ## Sample variance algebra -/

/-- `Σ_{r<n} (x_r - x̄)² = n (mean of x² - x̄²)`. -/
lemma sum_sq_dev (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    ∑ r ∈ Finset.range n, (x r - (1 / (n : ℝ)) * ∑ j ∈ Finset.range n, x j) ^ 2 =
      n * ((1 / (n : ℝ)) * ∑ r ∈ Finset.range n, x r ^ 2 -
        ((1 / (n : ℝ)) * ∑ r ∈ Finset.range n, x r) ^ 2) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set m := (1 / (n : ℝ)) * ∑ j ∈ Finset.range n, x j with hm
  have hS : ∑ j ∈ Finset.range n, x j = n * m := by
    rw [hm, ← mul_assoc, mul_one_div_cancel hn', one_mul]
  have hexp : ∀ r, (x r - m) ^ 2 = x r ^ 2 - 2 * m * x r + m ^ 2 := fun r => by ring
  rw [Finset.sum_congr rfl (fun r _ => hexp r), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hS, mul_sub,
    show (n : ℝ) * (1 / n * ∑ r ∈ Finset.range n, x r ^ 2) = ∑ r ∈ Finset.range n, x r ^ 2 by
      field_simp]
  ring

/-! ## The estimators -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {a b : ℝ} (hab : a ≤ b)

/-- `G_r = G(ẑ_n | v^{(r)})`. -/
noncomputable def Gr (W : ℕ → Ω → C(Icc a b, ℝ)) (zhat : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (r : ℕ) : ℝ :=
  W r ω (projIcc a b hab (zhat n ω))

/-- The sample variance `ŝ_T² = (n-1)⁻¹ Σ_r (G_r - Ḡ)²`. -/
noncomputable def sHat2 (W : ℕ → Ω → C(Icc a b, ℝ)) (zhat : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (1 / ((n : ℝ) - 1)) * ∑ r ∈ Finset.range n,
    (Gr hab W zhat n ω r - (1 / (n : ℝ)) * ∑ j ∈ Finset.range n, Gr hab W zhat n ω j) ^ 2

/-- The slope estimator `ĝ_z = n⁻¹ Σ_r ∂G(ẑ_n | v^{(r)})/∂z`. -/
noncomputable def gHat (Wd : ℕ → Ω → C(Icc a b, ℝ)) (zhat : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (1 / (n : ℝ)) * ∑ r ∈ Finset.range n, Wd r ω (projIcc a b hab (zhat n ω))

/-- The standard error `ŝe = ŝ_T / (√n ĝ_z)`. -/
noncomputable def seHat (W Wd : ℕ → Ω → C(Icc a b, ℝ)) (zhat : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt (sHat2 hab W zhat n ω) / (Real.sqrt n * gHat hab Wd zhat n ω)

/-! ## Consistency -/

/-- Almost surely, `ŝ_T² → s_T²`, `ĝ_z → g_z` and `√n · ŝe_n → s_T / g_z`. -/
theorem se_consistent [MeasurableSpace C(Icc a b, ℝ)] [BorelSpace C(Icc a b, ℝ)]
    {W Wd : ℕ → Ω → C(Icc a b, ℝ)} {zhat : ℕ → Ω → ℝ} {z g : ℝ} (hg : 0 < g)
    (hWint : Integrable (W 0) P) (hWbd : ∀ᵐ ω ∂P, ‖W 0 ω‖ ≤ 1)
    (hWindep : Pairwise (fun i j => IndepFun (W i) (W j) P))
    (hWident : ∀ i, IdentDistrib (W i) (W 0) P P)
    (hDint : Integrable (Wd 0) P)
    (hDindep : Pairwise (fun i j => IndepFun (Wd i) (Wd j) P))
    (hDident : ∀ i, IdentDistrib (Wd i) (Wd 0) P P)
    (hDg : ∫ ω, Wd 0 ω (projIcc a b hab z) ∂P = g)
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun n => zhat n ω) atTop (𝓝 z)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n => sHat2 hab W zhat n ω) atTop
          (𝓝 (Var[fun ω => W 0 ω (projIcc a b hab z); P])) ∧
      Tendsto (fun n => gHat hab Wd zhat n ω) atTop (𝓝 g) ∧
      Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * seHat hab W Wd zhat n ω) atTop
          (𝓝 (Real.sqrt (Var[fun ω => W 0 ω (projIcc a b hab z); P]) / g)) := by
  -- the square `V_r = W_r²`, a continuous function of `W_r`
  set u : C(Icc a b, ℝ) → C(Icc a b, ℝ) := fun f => f * f with hu_def
  have hu : Measurable u := (continuous_id.mul continuous_id).measurable
  set V : ℕ → Ω → C(Icc a b, ℝ) := fun r => u ∘ W r with hV_def
  have hVint : Integrable (V 0) P := by
    refine Integrable.of_bound (hWint.aestronglyMeasurable.mul hWint.aestronglyMeasurable) 1 ?_
    filter_upwards [hWbd] with ω h
    calc ‖W 0 ω * W 0 ω‖ ≤ ‖W 0 ω‖ * ‖W 0 ω‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul h h (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hVindep : Pairwise (fun i j => IndepFun (V i) (V j) P) :=
    fun i j hij => (hWindep hij).comp hu hu
  have hVident : ∀ i, IdentDistrib (V i) (V 0) P P := fun i => (hWident i).comp hu
  -- the variable `X = G(z_T | v)` and its variance
  set X : Ω → ℝ := fun ω => W 0 ω (projIcc a b hab z) with hX_def
  have hXm : AEStronglyMeasurable X P :=
    (continuous_eval_const _).comp_aestronglyMeasurable hWint.aestronglyMeasurable
  have hX2 : MemLp X 2 P := by
    refine MemLp.of_bound hXm 1 ?_
    filter_upwards [hWbd] with ω h
    exact le_trans (ContinuousMap.norm_coe_le_norm _ _) h
  have hVar : Var[X; P] = (∫ ω, V 0 ω (projIcc a b hab z) ∂P) -
      (∫ ω, W 0 ω (projIcc a b hab z) ∂P) ^ 2 := by
    rw [variance_eq_sub hX2]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp [hX_def, hV_def, hu_def, pow_two]
  -- the three uniform laws of large numbers
  filter_upwards [ulln_Icc hab W hWint hWindep hWident, ulln_Icc hab V hVint hVindep hVident,
    ulln_Icc hab Wd hDint hDindep hDident, hconv] with ω h1 h2 h3 hz
  have t1 := h1.tendsto_comp (mean_continuous hab W hWint).continuousAt hz
  have t2 := h2.tendsto_comp (mean_continuous hab V hVint).continuousAt hz
  have t3 := h3.tendsto_comp (mean_continuous hab Wd hDint).continuousAt hz
  rw [hDg] at t3
  -- ŝ² = n/(n-1) · (m₂ - m₁²) for n ≥ 1
  have hs : Tendsto (fun n => sHat2 hab W zhat n ω) atTop (𝓝 (Var[X; P])) := by
    have hlim : Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) + (-1))) *
        (mcMean (fun r ω => V r ω (projIcc a b hab (zhat n ω))) n ω -
          (mcMean (fun r ω => W r ω (projIcc a b hab (zhat n ω))) n ω) ^ 2))
        atTop (𝓝 (1 * ((∫ ω, V 0 ω (projIcc a b hab z) ∂P) -
          (∫ ω, W 0 ω (projIcc a b hab z) ∂P) ^ 2))) :=
      (tendsto_natCast_div_add_atTop (-1 : ℝ)).mul (t2.sub (t1.pow 2))
    rw [one_mul, ← hVar] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : 0 < n := hn
    unfold sHat2
    rw [sum_sq_dev _ hn0]
    simp only [mcMean, Gr, hV_def, hu_def, Function.comp, ContinuousMap.mul_apply, pow_two]
    ring
  refine ⟨hs, t3, ?_⟩
  have hse : Tendsto (fun n => Real.sqrt (sHat2 hab W zhat n ω) / gHat hab Wd zhat n ω) atTop
      (𝓝 (Real.sqrt (Var[X; P]) / g)) :=
    (Real.continuous_sqrt.tendsto _ |>.comp hs).div t3 hg.ne'
  refine hse.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsq : Real.sqrt (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact (Real.sqrt_pos.2 this).ne'
  unfold seHat
  by_cases hgn : gHat hab Wd zhat n ω = 0
  · simp [hgn]
  · field_simp

end MCRootSE
end MargEVT

#print axioms MargEVT.MCRootSE.sum_sq_dev
#print axioms MargEVT.MCRootSE.se_consistent
