/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import Mathlib

/-!
# Central limit theorem for a Monte Carlo root

Let `Ĝ_n(z) = n⁻¹ Σ_{r<n} G(z | v^{(r)})` be a Monte Carlo average with `v^{(r)}` i.i.d., and
let `ẑ_n` solve `Ĝ_n(ẑ_n) = p`, with `ẑ_n → z_T`. We prove
`√n (ẑ_n − z_T) →d N(0, s_T² / g_z²)`, where `s_T² = Var G(z_T | v)` and `g_z > 0` is the
derivative of the averaged distribution function at `z_T` (the dissertation, Chapter 3).

The proof avoids the random intermediate point of the mean value expansion by using the secant
slope `q_n = (p − Ĝ_n(z_T)) / (ẑ_n − z_T)`, which is measurable and converges to `g_z`
(`root_expansion`). The limit then follows from the CLT and Slutsky's lemma in Mathlib.

The convergence `ẑ_n → z_T`, the differentiability of `Ĝ_n`, and the uniform convergence of
its derivatives are hypotheses here. The first is proved in `UniformMC`; the uniform law of
large numbers for the derivatives is proved in `UniformLLNDeriv` (`mc_root_clt_ulln`). The
standard error estimator is treated in `MCRootSE`.

## References

* W. K. Newey and D. McFadden, Large sample estimation and hypothesis testing (1994),
  Lemma 2.4.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Real

namespace MargEVT
namespace MCRootCLT

/-! ### The mean value step -/

/-- The secant slope `(p - Ĝ(z_T)) / (ẑ - z_T)`, defined as `g` when `ẑ = z_T`. -/
noncomputable def rootSlope (Gz zh z p g : ℝ) : ℝ :=
  if zh = z then g else (p - Gz) / (zh - z)

/-- Mean value expansion. If `ẑ_n → z`, eventually `Ĝ_n(ẑ_n) = p`, each `Ĝ_n` has derivative
`ĝ_n` on `(a, b) ∋ z`, and `ĝ_n → D` uniformly on `(a, b)` with `D` continuous at `z` and
`D(z) = g`, then `q_n → g` and eventually `(ẑ_n - z) q_n = p - Ĝ_n(z)`. -/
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
    · -- points within η of z lie in (a, b)
      have hmem : ∀ x, dist x z < η → x ∈ Ioo a b := fun x hx =>
        hηsub (Metric.mem_ball.2 hx)
      have hcn' : dist (zn n) z < η := lt_of_lt_of_le hcn (min_le_right _ _)
      -- mean value theorem between zn n and z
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

/-! ### CLT and Slutsky -/

section Prob

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

/-- The Monte Carlo average `n⁻¹ Σ_{r<n} X_r`. -/
noncomputable def mcMean (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (1 / (n : ℝ)) * ∑ r ∈ Finset.range n, X r ω

lemma measurable_mcMean {X : ℕ → Ω → ℝ} (hX : ∀ r, Measurable (X r)) (n : ℕ) :
    Measurable (mcMean X n) :=
  measurable_const.mul (Finset.measurable_sum (Finset.range n) fun r _ => hX r)

/-- Let `X_r` be i.i.d. with finite second moment and mean `p`, `Y ~ N(0, Var X_0)`, and `ẑ_n`
measurable. If for almost every `ω` the slope `q_n` tends to `g > 0` and eventually
`(ẑ_n - z) q_n = p - Ĝ_n(z)`, then `√n (ẑ_n - z) →d Y · (-1/g)`. -/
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
  -- CLT
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub hY hX2 hindep hident
  -- -1/q_n → -1/g in probability
  have hinv : TendstoInMeasure P (fun n ω => -(q n ω)⁻¹) atTop (fun _ => -g⁻¹) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hq_meas n).inv.neg.aestronglyMeasurable)
      (hpath.mono fun ω h => (h.1.inv₀ hg.ne').neg)
  -- Slutsky
  have hB := hclt.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun x : ℝ × ℝ => x.1 * x.2) (by fun_prop) hinv
    (fun n => (hq_meas n).inv.neg.aemeasurable)
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hB ?_
    (fun n => (measurable_const.mul ((hzm n).sub measurable_const)).aemeasurable)
  -- almost surely the difference is eventually zero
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

/-- If `Y ~ N(0, s²)`, then `Y · (-1/g) ~ N(0, s²/g²)`. -/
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

/-- Here `Gc x r ω = G(x | v^{(r)}(ω))` and `Ĝ_n(x) = mcMean (Gc x) n`. Under the hypotheses
listed in the module docstring, `√n (ẑ_n - z_T) →d Y · (-1/g_z)` with `Y ~ N(0, s_T²)`; by
`limit_law` the limit is `N(0, s_T²/g_z²)`. -/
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
