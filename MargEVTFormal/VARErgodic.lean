/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import MargEVTFormal.ShiftErgodic
import MargEVTFormal.VARMAInfinity

/-!
# Ergodicity of the stationary solution of the VAR

On the canonical innovation space `Ω = ℤ → ℝⁿ` with the i.i.d. law `iidLaw ν`, the MA(∞)
path `Φ(ω)_t = Σ_ℓ F^ℓ ω_{t−ℓ}` (`maMap F`) is measurable and commutes with the shift
(`maMap_shift`). Hence the law of the path is shift-invariant and ergodic (`var_ergodic`),
and invariant path events have probability 0 or 1 (`invariant_event_zero_one`). This is
the ergodicity left open in `VARMAInfinity` (the dissertation, Chapter 3: "Since an i.i.d.
shift is ergodic, its measurable factor is also ergodic").

`var_stationary_solution` combines these: for `F` with geometric decay and `E‖ε_0‖ < ∞`,
the canonical innovations are i.i.d. with law `ν`, the path solves `V_t = ε_t + F V_{t−1}`
almost surely, and its law is stationary and ergodic.

Uniqueness among stationary solutions is proved in `VARUnique`, and Gaussianity in
`VARGaussian`.
-/

open MeasureTheory ProbabilityTheory Function
open scoped Matrix Matrix.Norms.Operator

namespace MargEVT
namespace VARErgodic

open ShiftErgodic VARMAInfinity

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Canonical coordinates `ε_t(ω) = ω_t`. -/
def coord (t : ℤ) (ω : ℤ → (n → ℝ)) : n → ℝ := ω t

/-- The MA(∞) path as a function of the innovations: `Φ(ω)_t = Σ_ℓ F^ℓ ω_{t−ℓ}`. -/
noncomputable def maMap (F : Matrix n n ℝ) (ω : ℤ → (n → ℝ)) : ℤ → (n → ℝ) :=
  fun t => maSum F coord t ω

lemma measurable_maMap (F : Matrix n n ℝ) : Measurable (maMap F) := by
  refine measurable_pi_iff.mpr fun t => ?_
  change Measurable fun ω : ℤ → (n → ℝ) => ∑' ℓ : ℕ, F ^ ℓ *ᵥ ω (t - ℓ)
  exact Measurable.tsum fun ℓ =>
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable.comp
      (measurable_pi_apply _)

/-- `Φ(Tω) = T Φ(ω)`. -/
lemma maMap_shift (F : Matrix n n ℝ) : Semiconj (maMap F) shift shift := by
  intro ω
  funext t
  change ∑' ℓ : ℕ, F ^ ℓ *ᵥ ω (t - ℓ + 1) = ∑' ℓ : ℕ, F ^ ℓ *ᵥ ω (t + 1 - ℓ)
  exact tsum_congr fun ℓ => by rw [show t - (ℓ : ℤ) + 1 = t + 1 - ℓ by ring]

/-- The law of the MA(∞) path is ergodic for the shift. -/
theorem var_ergodic (F : Matrix n n ℝ) (ν : Measure (n → ℝ)) [IsProbabilityMeasure ν] :
    Ergodic shift ((iidLaw ν).map (maMap F)) :=
  ((measurable_maMap F).measurePreserving _).ergodic_of_ergodic_semiconj (shift_ergodic ν)
    measurable_shift (maMap_shift F)

/-- Zero-one law for shift-invariant path events. -/
theorem invariant_event_zero_one (F : Matrix n n ℝ) (ν : Measure (n → ℝ))
    [IsProbabilityMeasure ν] {A : Set (ℤ → (n → ℝ))} (hA : MeasurableSet A)
    (hinv : shift ⁻¹' A = A) :
    (iidLaw ν) (maMap F ⁻¹' A) = 0 ∨ (iidLaw ν) (maMap F ⁻¹' A) = 1 := by
  have hinv' : shift ⁻¹' (maMap F ⁻¹' A) = maMap F ⁻¹' A := by
    rw [← Set.preimage_comp, (maMap_shift F).comp_eq, Set.preimage_comp, hinv]
  exact (shift_ergodic ν).toPreErgodic.prob_eq_zero_or_one
    ((measurable_maMap F) hA).nullMeasurableSet
    (Filter.Eventually.of_forall fun x => by rw [hinv'])

/-- The stationary solution of the VAR: i.i.d. innovations with law `ν`, the VAR recursion
almost surely, and an ergodic path law. -/
theorem var_stationary_solution {F : Matrix n n ℝ} (hF : VAR.GeomDecay F)
    (ν : Measure (n → ℝ)) [IsProbabilityMeasure ν] (hint : Integrable id ν) :
    iIndepFun coord (iidLaw ν) ∧ (∀ t, (iidLaw ν).map (coord t) = ν) ∧
      (∀ᵐ ω ∂(iidLaw ν), ∀ t : ℤ, maMap F ω t = ω t + F *ᵥ maMap F ω (t - 1)) ∧
      Ergodic shift ((iidLaw ν).map (maMap F)) := by
  have hmeas : ∀ t, Measurable (coord (n := n) t) := fun t => measurable_pi_apply t
  have hlaw : ∀ t, (iidLaw ν).map (coord t) = ν := fun t =>
    Measure.infinitePi_map_eval (μ := fun _ : ℤ => ν) t
  have hident : ∀ t, IdentDistrib (coord t) (coord 0) (iidLaw ν) (iidLaw ν) := fun t =>
    ⟨(hmeas t).aemeasurable, (hmeas 0).aemeasurable, by rw [hlaw t, hlaw 0]⟩
  have hint0 : Integrable (coord 0) (iidLaw ν) := by
    have : Integrable id ((iidLaw ν).map (coord 0)) := by rwa [hlaw 0]
    exact (integrable_map_measure aestronglyMeasurable_id (hmeas 0).aemeasurable).1 this
  refine ⟨indep_coord ν, hlaw, ?_, var_ergodic F ν⟩
  filter_upwards [ma_solves_var hF hmeas hident hint0] with ω hω t
  exact (hω t).2

end VARErgodic
end MargEVT
