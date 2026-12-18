/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import Mathlib

/-!
# Existence and uniqueness of the marginal return level

The marginal distribution `G_Π(z) = ∫ G(z | v) dΠ(v)` inherits continuity, monotonicity and the
limit `1` at `+∞` from the conditional family `G(· | v)`. If `G_Π(u) < p < 1`, the generalized
quantile `z_T = inf {z ≥ u : G_Π(z) ≥ p}` satisfies `z_T > u` and `G_Π(z_T) = p`
(`marginal_rl_exists`); if `G_Π` has positive derivative at `z_T`, it is the unique root in
`[u, ∞)` (`marginal_rl_unique`). This is the proposition on the tail return level `z_T^Π` in the
dissertation, Chapter 3.
-/

open MeasureTheory Filter Topology Set

namespace MargEVT

/-! ## The generalized quantile of a real function -/

/-- The generalized quantile `inf {z ≥ u : p ≤ G z}`. -/
noncomputable def genQuantile (G : ℝ → ℝ) (u p : ℝ) : ℝ :=
  sInf {z | u ≤ z ∧ p ≤ G z}

section Analytic

variable {G : ℝ → ℝ} {u p : ℝ}

lemma genQuantile_set_nonempty (hlim : Tendsto G atTop (𝓝 1)) (hp1 : p < 1) :
    {z | u ≤ z ∧ p ≤ G z}.Nonempty := by
  have h1 : ∀ᶠ z in atTop, p < G z := hlim.eventually (lt_mem_nhds hp1)
  obtain ⟨z, hz⟩ := (h1.and (eventually_ge_atTop u)).exists
  exact ⟨z, hz.2, hz.1.le⟩

lemma genQuantile_set_bddBelow : BddBelow {z | u ≤ z ∧ p ≤ G z} :=
  ⟨u, fun _ hz => hz.1⟩

/-- The generalized quantile lies above `u` and solves `G z = p`. -/
theorem genQuantile_spec (hc : ContinuousOn G (Ici u))
    (hlim : Tendsto G atTop (𝓝 1)) (hu : G u < p) (hp1 : p < 1) :
    u < genQuantile G u p ∧ G (genQuantile G u p) = p := by
  set S := {z | u ≤ z ∧ p ≤ G z} with hS
  have hne : S.Nonempty := genQuantile_set_nonempty hlim hp1
  have hbdd : BddBelow S := genQuantile_set_bddBelow
  have hclosed : IsClosed S := by
    have hS' : S = Ici u ∩ G ⁻¹' Ici p := by ext; simp [S]
    rw [hS']
    exact hc.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
  have hzS : genQuantile G u p ∈ S := hclosed.csInf_mem hne hbdd
  set z := genQuantile G u p with hz
  have hzgt : u < z := by
    rcases hzS.1.lt_or_eq with h | h
    · exact h
    · exfalso
      have h2 := hzS.2
      rw [← h] at h2
      linarith
  refine ⟨hzgt, le_antisymm ?_ hzS.2⟩
  by_contra hlt
  push Not at hlt
  -- if G z > p, continuity gives a point below z that is still in S
  have hca : ContinuousAt G z := hc.continuousAt (Ici_mem_nhds hzgt)
  have hev : ∀ᶠ w in 𝓝 z, p < G w ∧ u < w :=
    (hca.eventually (lt_mem_nhds hlt)).and (lt_mem_nhds hzgt)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hw := hball (y := z - ε / 2) (by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    linarith)
  have hwS : z - ε / 2 ∈ S := ⟨hw.2.le, hw.1.le⟩
  have h1 : z ≤ z - ε / 2 := csInf_le hbdd hwS
  linarith

/-- If `G` is monotone on `[u, ∞)` with positive derivative at `z_T`, then `z_T` is the unique
solution of `G y = p` with `y ≥ u`. -/
theorem genQuantile_unique (hc : ContinuousOn G (Ici u)) (hm : MonotoneOn G (Ici u))
    (hlim : Tendsto G atTop (𝓝 1)) (hu : G u < p) (hp1 : p < 1)
    {d : ℝ} (hd : HasDerivAt G d (genQuantile G u p)) (hdpos : 0 < d)
    {y : ℝ} (hyu : u ≤ y) (hy : G y = p) : y = genQuantile G u p := by
  obtain ⟨hzgt, hGz⟩ := genQuantile_spec hc hlim hu hp1
  set z := genQuantile G u p with hz
  -- positive slope near z
  have hslope : ∀ᶠ w in 𝓝[≠] z, 0 < slope G z w :=
    (hasDerivAt_iff_tendsto_slope.1 hd).eventually (lt_mem_nhds hdpos)
  rw [eventually_nhdsWithin_iff] at hslope
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hslope
  have key : ∀ w, w ≠ z → |w - z| < ε → 0 < (G w - G z) / (w - z) := by
    intro w hwz hwε
    have h := hball (y := w) (by rw [Real.dist_eq]; exact hwε) hwz
    rwa [slope_def_field] at h
  rcases lt_trichotomy y z with hlt | heq | hgt
  · -- y < z: some w between y and z has G w < p, but G y ≤ G w
    exfalso
    set δ := min (z - y) ε / 2 with hδ
    have hδpos : 0 < δ := by
      have : 0 < min (z - y) ε := lt_min (by linarith) hε
      linarith
    have hδle : δ < z - y ∧ δ < ε := by
      constructor <;> [have := min_le_left (z - y) ε; have := min_le_right (z - y) ε] <;> linarith
    have hk := key (z - δ) (by linarith) (by
      rw [show z - δ - z = -δ by ring, abs_neg, abs_of_pos hδpos]; exact hδle.2)
    rw [show z - δ - z = -δ by ring] at hk
    have hGw : G (z - δ) < G z := by
      by_contra hcon
      push Not at hcon
      have : (G (z - δ) - G z) / -δ ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      linarith
    have hmono : G y ≤ G (z - δ) :=
      hm (mem_Ici.2 hyu) (mem_Ici.2 (by linarith)) (by linarith)
    linarith
  · exact heq
  · -- y > z: some w between z and y has G w > p, but G w ≤ G y
    exfalso
    set δ := min (y - z) ε / 2 with hδ
    have hδpos : 0 < δ := by
      have : 0 < min (y - z) ε := lt_min (by linarith) hε
      linarith
    have hδle : δ < y - z ∧ δ < ε := by
      constructor <;> [have := min_le_left (y - z) ε; have := min_le_right (y - z) ε] <;> linarith
    have hk := key (z + δ) (by linarith) (by
      rw [show z + δ - z = δ by ring, abs_of_pos hδpos]; exact hδle.2)
    rw [show z + δ - z = δ by ring] at hk
    have hGw : G z < G (z + δ) := by
      have := (div_pos_iff_of_pos_right hδpos).1 hk
      linarith
    have hmono : G (z + δ) ≤ G y :=
      hm (mem_Ici.2 (by linarith)) (mem_Ici.2 hyu) (by linarith)
    linarith

end Analytic

/-! ## The marginal function G_Π(z) = ∫ G(z | v) dΠ(v) -/

section Marginal

variable {V : Type*} [MeasurableSpace V] {μ : Measure V} [IsProbabilityMeasure μ]
  {Gc : ℝ → V → ℝ} {u : ℝ}

/-- `G_Π(z) = E_{v ∼ Π}[G(z | v)]`. -/
noncomputable def Gmarg (μ : Measure V) (Gc : ℝ → V → ℝ) (z : ℝ) : ℝ :=
  ∫ v, Gc z v ∂μ

/-- Hypotheses on the conditional family `G(· | v)`. The dissertation uses `meas` and `bound`
implicitly (`G(· | v)` is a distribution function); here they are explicit. -/
structure CondHyp (μ : Measure V) (Gc : ℝ → V → ℝ) (u : ℝ) : Prop where
  meas : ∀ z, AEStronglyMeasurable (Gc z) μ
  bound : ∀ z, ∀ᵐ v ∂μ, ‖Gc z v‖ ≤ 1
  cont : ∀ᵐ v ∂μ, ContinuousOn (fun z => Gc z v) (Ici u)
  mono : ∀ᵐ v ∂μ, MonotoneOn (fun z => Gc z v) (Ici u)
  lim : ∀ᵐ v ∂μ, Tendsto (fun z => Gc z v) atTop (𝓝 1)

variable (h : CondHyp μ Gc u)
include h

lemma CondHyp.integrable (z : ℝ) : Integrable (Gc z) μ :=
  (integrable_const (1 : ℝ)).mono' (h.meas z) (h.bound z)

theorem Gmarg_continuousOn : ContinuousOn (Gmarg μ Gc) (Ici u) :=
  continuousOn_of_dominated (fun z _ => h.meas z) (fun z _ => h.bound z)
    (integrable_const 1) h.cont

theorem Gmarg_monotoneOn : MonotoneOn (Gmarg μ Gc) (Ici u) := by
  intro a ha b hb hab
  exact integral_mono_ae (h.integrable a) (h.integrable b)
    (h.mono.mono fun v hv => hv ha hb hab)

theorem Gmarg_tendsto : Tendsto (Gmarg μ Gc) atTop (𝓝 1) := by
  have := tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    (Eventually.of_forall h.meas) (Eventually.of_forall h.bound) (integrable_const 1) h.lim
  have h2 : Tendsto (fun n => ∫ v, Gc n v ∂μ) atTop (𝓝 1) := by simpa using this
  exact h2

/-- If `G_Π(u) < p < 1`, the return level `z_T^Π` (the generalized quantile) satisfies
`z_T^Π > u` and `G_Π(z_T^Π) = p`. -/
theorem marginal_rl_exists {p : ℝ} (hu : Gmarg μ Gc u < p) (hp1 : p < 1) :
    u < genQuantile (Gmarg μ Gc) u p ∧ Gmarg μ Gc (genQuantile (Gmarg μ Gc) u p) = p :=
  genQuantile_spec (Gmarg_continuousOn h) (Gmarg_tendsto h) hu hp1

/-- If moreover `G_Π` has positive derivative at `z_T^Π`, then `z_T^Π` is the unique solution
of `G_Π(z) = p` in `[u, ∞)`. -/
theorem marginal_rl_unique {p : ℝ} (hu : Gmarg μ Gc u < p) (hp1 : p < 1) {d : ℝ}
    (hd : HasDerivAt (Gmarg μ Gc) d (genQuantile (Gmarg μ Gc) u p)) (hdpos : 0 < d)
    {y : ℝ} (hyu : u ≤ y) (hy : Gmarg μ Gc y = p) :
    y = genQuantile (Gmarg μ Gc) u p :=
  genQuantile_unique (Gmarg_continuousOn h) (Gmarg_monotoneOn h) (Gmarg_tendsto h)
    hu hp1 hd hdpos hyu hy

end Marginal

end MargEVT

#print axioms MargEVT.marginal_rl_exists
#print axioms MargEVT.marginal_rl_unique
