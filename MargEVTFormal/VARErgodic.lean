import MargEVTFormal.ShiftErgodic
import MargEVTFormal.VARMAInfinity

/-!
# A solução estacionária do VAR é ergódica

Fecha a lacuna "ergodicidade" de `VARMAInfinity.lean` (dissertação, cap. 3,
`prop:var_stationary_law`, linhas 3189 e 3205 a 3208: "The solution is a shift-equivariant
measurable function of the two-sided i.i.d. innovation sequence. Since an i.i.d. shift is
ergodic, its measurable factor is also ergodic").

No espaço canônico das inovações `Ω = ℤ → ℝⁿ` com a lei i.i.d. `P = ⊗ ν` (`iidLaw ν`), a
trajetória MA(∞) `V = Φ(ω)`, `V_t = Σ_ℓ F^ℓ ω_{t−ℓ}` (`maMap F`), é uma função mensurável
(`measurable_maMap`) que comuta com o deslocamento: `Φ(Tω) = T Φ(ω)` (`maMap_shift`). Logo a lei
da trajetória, `Q = Φ_* P`, é invariante pelo deslocamento (estacionariedade estrita) e
ergódica (`var_ergodic`): todo evento de trajetória invariante tem probabilidade 0 ou 1
(`invariant_event_zero_one`).

`var_stationary_solution` junta os fatos: com `ρ(F) < 1` (decaimento geométrico) e
`E‖ε_0‖ < ∞`, as inovações canônicas são i.i.d. de lei `ν`, `V` resolve
`V_t = ε_t + F V_{t−1}` quase certamente (`VARMAInfinity.ma_solves_var`) e a lei de `V` é
estacionária e ergódica.

A gaussianidade e a unicidade entre soluções estacionárias continuam fora (cabeçalho de
`VARMAInfinity.lean`).
-/

open MeasureTheory ProbabilityTheory Function
open scoped Matrix Matrix.Norms.Operator

namespace MargEVT
namespace VARErgodic

open ShiftErgodic VARMAInfinity

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Coordenadas canônicas `ε_t(ω) = ω_t`. -/
def coord (t : ℤ) (ω : ℤ → (n → ℝ)) : n → ℝ := ω t

/-- A trajetória MA(∞) como função da sequência de inovações: `Φ(ω)_t = Σ_ℓ F^ℓ ω_{t−ℓ}`. -/
noncomputable def maMap (F : Matrix n n ℝ) (ω : ℤ → (n → ℝ)) : ℤ → (n → ℝ) :=
  fun t => maSum F coord t ω

lemma measurable_maMap (F : Matrix n n ℝ) : Measurable (maMap F) := by
  refine measurable_pi_iff.mpr fun t => ?_
  change Measurable fun ω : ℤ → (n → ℝ) => ∑' ℓ : ℕ, F ^ ℓ *ᵥ ω (t - ℓ)
  exact Measurable.tsum fun ℓ =>
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable.comp
      (measurable_pi_apply _)

/-- **Equivariância**: `Φ(Tω) = T Φ(ω)`. -/
lemma maMap_shift (F : Matrix n n ℝ) : Semiconj (maMap F) shift shift := by
  intro ω
  funext t
  change ∑' ℓ : ℕ, F ^ ℓ *ᵥ ω (t - ℓ + 1) = ∑' ℓ : ℕ, F ^ ℓ *ᵥ ω (t + 1 - ℓ)
  exact tsum_congr fun ℓ => by rw [show t - (ℓ : ℤ) + 1 = t + 1 - ℓ by ring]

/-- **A lei da trajetória MA(∞) é estacionária e ergódica** para o deslocamento. -/
theorem var_ergodic (F : Matrix n n ℝ) (ν : Measure (n → ℝ)) [IsProbabilityMeasure ν] :
    Ergodic shift ((iidLaw ν).map (maMap F)) :=
  ((measurable_maMap F).measurePreserving _).ergodic_of_ergodic_semiconj (shift_ergodic ν)
    measurable_shift (maMap_shift F)

/-- **Lei 0–1 para eventos invariantes da trajetória.** -/
theorem invariant_event_zero_one (F : Matrix n n ℝ) (ν : Measure (n → ℝ))
    [IsProbabilityMeasure ν] {A : Set (ℤ → (n → ℝ))} (hA : MeasurableSet A)
    (hinv : shift ⁻¹' A = A) :
    (iidLaw ν) (maMap F ⁻¹' A) = 0 ∨ (iidLaw ν) (maMap F ⁻¹' A) = 1 := by
  have hinv' : shift ⁻¹' (maMap F ⁻¹' A) = maMap F ⁻¹' A := by
    rw [← Set.preimage_comp, (maMap_shift F).comp_eq, Set.preimage_comp, hinv]
  exact (shift_ergodic ν).toPreErgodic.prob_eq_zero_or_one
    ((measurable_maMap F) hA).nullMeasurableSet
    (Filter.Eventually.of_forall fun x => by rw [hinv'])

/-- **A solução estacionária do VAR**: inovações i.i.d. de lei `ν`, recursão VAR quase certa e
lei da trajetória estacionária e ergódica. -/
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
