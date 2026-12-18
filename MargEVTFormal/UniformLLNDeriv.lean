/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import MargEVTFormal.MCRootCLT

/-!
# Uniform law of large numbers for the Monte Carlo derivatives

Removes two hypotheses of `MCRootCLT.mc_root_clt`: the uniform law of large numbers
(`hULLN`) and the continuity of ∂G_Π/∂z (`hDc`), used in the proof of the Monte Carlo
root CLT in the dissertation, Chapter 3 (which cites Newey and McFadden 1994,
Lemma 2.4).

A continuous function of z on a compact set I_T is a point of the Banach space C(I_T)
with the sup norm. If W_r = a(v^{(r)}, ·) are i.i.d. in C(I_T) and E ‖W_0‖_∞ < ∞, the
strong law in Banach spaces (`ProbabilityTheory.strong_law_ae`) gives
n⁻¹ Σ W_r → E W_0 almost surely in sup norm, i.e. uniformly in z (`ulln`). Evaluation
commutes with the integral, so the limit is z ↦ E a(v, z), which is continuous.
`mc_root_clt_ulln` is `mc_root_clt` without `hULLN` and `hDc`.

The intervals I_T = [a, b] are `Icc a b`, and functions on ℝ are read on I_T through
`projIcc`.

## Implementation notes

* The W_r are assumed pairwise independent and identically distributed as random
  variables in C(I_T) with the Borel σ-algebra. In the dissertation W_r is a fixed
  function of the i.i.d. draws v^{(r)}; deducing this from the measurability of
  v ↦ ∂G(· | v)/∂z as a map into C(I_T) is not done here.
* Integrability of W_0 in the Bochner sense is the envelope condition of Lemma 2.4.
* The conclusion is almost sure convergence, stronger than the convergence in
  probability used in the dissertation.

## References

* W. K. Newey and D. McFadden, Large sample estimation and hypothesis testing (1994),
  Lemma 2.4
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace MargEVT
namespace UniformLLNDeriv

open MCRootCLT

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

/-- Uniform law of large numbers (Newey and McFadden 1994, Lemma 2.4, almost sure
version). If `K` is compact and `W_r` are i.i.d. in `C(K, ℝ)` with `E ‖W_0‖_∞ < ∞`, then
almost surely `n⁻¹ Σ_{r<n} W_r → E W_0` uniformly on `K`. -/
theorem ulln {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace C(K, ℝ)] [BorelSpace C(K, ℝ)]
    (W : ℕ → Ω → C(K, ℝ)) (hint : Integrable (W 0) P)
    (hindep : Pairwise (fun i j => IndepFun (W i) (W j) P))
    (hident : ∀ i, IdentDistrib (W i) (W 0) P P) :
    ∀ᵐ ω ∂P, TendstoUniformly (fun (n : ℕ) z => (n : ℝ)⁻¹ * ∑ r ∈ Finset.range n, W r ω z)
      (fun z => ∫ ω', W 0 ω' z ∂P) atTop := by
  filter_upwards [strong_law_ae W hint hindep hident] with ω hω
  have hu := ContinuousMap.tendsto_iff_tendstoUniformly.1 hω
  have e1 : (fun (n : ℕ) (z : K) => (n : ℝ)⁻¹ * ∑ r ∈ Finset.range n, W r ω z) =
      fun (n : ℕ) => ⇑((n : ℝ)⁻¹ • ∑ r ∈ Finset.range n, W r ω) := by
    funext n z
    simp [ContinuousMap.smul_apply, ContinuousMap.coe_sum, Finset.sum_apply]
  have e2 : (fun z => ∫ ω', W 0 ω' z ∂P) = ⇑(∫ ω', W 0 ω' ∂P) := by
    funext z
    exact (ContinuousMap.integral_apply hint z).symm
  rw [e1, e2]
  exact hu

/-- `ulln` on `[a, b]`, read on `ℝ` through `projIcc` and written with `mcMean`. -/
theorem ulln_Icc {a b : ℝ} (hab : a ≤ b) [MeasurableSpace C(Icc a b, ℝ)] [BorelSpace C(Icc a b, ℝ)]
    (W : ℕ → Ω → C(Icc a b, ℝ)) (hint : Integrable (W 0) P)
    (hindep : Pairwise (fun i j => IndepFun (W i) (W j) P))
    (hident : ∀ i, IdentDistrib (W i) (W 0) P P) :
    ∀ᵐ ω ∂P, TendstoUniformly
      (fun (n : ℕ) x => mcMean (fun r ω => W r ω (projIcc a b hab x)) n ω)
      (fun x => ∫ ω', W 0 ω' (projIcc a b hab x) ∂P) atTop := by
  filter_upwards [ulln W hint hindep hident] with ω hω
  have h := hω.comp (projIcc a b hab)
  have e : (fun (n : ℕ) x => mcMean (fun r ω => W r ω (projIcc a b hab x)) n ω) =
      fun (n : ℕ) => (fun z => (n : ℝ)⁻¹ * ∑ r ∈ Finset.range n, W r ω z) ∘ projIcc a b hab := by
    funext n x
    simp [mcMean, Function.comp, one_div]
  rw [e]
  exact h

/-- The limit `z ↦ E W_0(z)` is continuous. -/
theorem mean_continuous {a b : ℝ} (hab : a ≤ b) [MeasurableSpace C(Icc a b, ℝ)] [BorelSpace C(Icc a b, ℝ)]
    (W : ℕ → Ω → C(Icc a b, ℝ)) (hint : Integrable (W 0) P) :
    Continuous (fun x => ∫ ω', W 0 ω' (projIcc a b hab x) ∂P) := by
  have e : (fun x => ∫ ω', W 0 ω' (projIcc a b hab x) ∂P) =
      fun x => (∫ ω', W 0 ω' ∂P) (projIcc a b hab x) := by
    funext x
    exact (ContinuousMap.integral_apply hint _).symm
  rw [e]
  exact (ContinuousMap.continuous _).comp continuous_projIcc

/-- `MCRootCLT.mc_root_clt` without `hULLN` and `hDc`: the Monte Carlo derivatives are
`n⁻¹ Σ_r W_r(x)` with `W_r` i.i.d. and integrable in `C([a, b])`, and `g = E W_0(z)`.
Then `√n (ẑ_n - z) → N(0, s²/g²)` in distribution, written as the law of `Y · (-1/g)`
with `Y ~ N(0, s²)`. -/
theorem mc_root_clt_ulln {Gc : ℝ → ℕ → Ω → ℝ} {a b : ℝ} (hab : a ≤ b)
    [MeasurableSpace C(Icc a b, ℝ)] [BorelSpace C(Icc a b, ℝ)] {W : ℕ → Ω → C(Icc a b, ℝ)}
    {zhat : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {z p g : ℝ}
    (hz : z ∈ Ioo a b) (hg : 0 < g)
    (hDg : ∫ ω, W 0 ω (projIcc a b hab z) ∂P = g)
    (hXm : ∀ r, Measurable (Gc z r)) (hX2 : MemLp (Gc z 0) 2 P)
    (hindep : iIndepFun (Gc z) P) (hident : ∀ i, IdentDistrib (Gc z i) (Gc z 0) P P)
    (hp : P[Gc z 0] = p)
    (hY : HasLaw Y (gaussianReal 0 Var[Gc z 0; P].toNNReal) P')
    (hzm : ∀ n, Measurable (zhat n))
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun n => zhat n ω) atTop (𝓝 z))
    (hroot : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, mcMean (fun r => Gc (zhat n ω) r) n ω = p)
    (hder : ∀ᵐ ω ∂P, ∀ n, ∀ x ∈ Ioo a b,
      HasDerivAt (fun y => mcMean (Gc y) n ω)
        (mcMean (fun r ω => W r ω (projIcc a b hab x)) n ω) x)
    (hWint : Integrable (W 0) P)
    (hWindep : Pairwise (fun i j => IndepFun (W i) (W j) P))
    (hWident : ∀ i, IdentDistrib (W i) (W 0) P P) :
    TendstoInDistribution (fun (n : ℕ) ω => √n * (zhat n ω - z)) atTop
      (fun ω' => Y ω' * (-g⁻¹)) (fun _ => P) P' := by
  refine mc_root_clt (Dn := fun n x ω => mcMean (fun r ω => W r ω (projIcc a b hab x)) n ω)
    (D := fun x => ∫ ω', W 0 ω' (projIcc a b hab x) ∂P) hz hg
    ((mean_continuous hab W hWint).continuousAt) hDg hXm hX2 hindep hident hp hY hzm hconv
    hroot hder ?_
  filter_upwards [ulln_Icc hab W hWint hWindep hWident] with ω hω
  exact hω.tendstoUniformlyOn

end UniformLLNDeriv
end MargEVT

#print axioms MargEVT.UniformLLNDeriv.ulln
#print axioms MargEVT.UniformLLNDeriv.ulln_Icc
#print axioms MargEVT.UniformLLNDeriv.mean_continuous
#print axioms MargEVT.UniformLLNDeriv.mc_root_clt_ulln
