import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent

/-!
# O deslocamento de uma sequência i.i.d. bilateral é ergódico

Primeiro passo da ergodicidade do VAR (dissertação, cap. 3, `prop:var_stationary_law`, linhas
3189 e 3205 a 3208: "Since an i.i.d. shift is ergodic, its measurable factor is also ergodic").

No espaço canônico `Ω = ℤ → E`, com a medida produto `P = ⊗_{t ∈ ℤ} ν` (`iidLaw ν`), o
deslocamento `(Tω)_t = ω_{t+1}` preserva `P` (`measurePreserving_shift`) e é ergódico
(`shift_ergodic`).

Prova (mistura em cilindros): um evento invariante `A` é aproximado em medida por um cilindro
`B` que depende só das coordenadas num conjunto finito `s`. Para `N` grande, `s` e `s + N` são
disjuntos, logo `B` e `T^{-N} B` são independentes: `P(B ∩ T^{-N}B) = P(B)²`. Como
`T^{-N}A = A`, `P(A) = P(A ∩ T^{-N}A) ≈ P(B)² ≈ P(A)²`, com erro arbitrariamente pequeno;
então `P(A) = P(A)²`, isto é, `P(A) ∈ {0, 1}`.

Ingredientes do Mathlib: medida produto infinita (`Measure.infinitePi`), independência das
coordenadas (`iIndepFun_infinitePi`), aproximação por um anel gerador
(`exists_measure_symmDiff_lt_of_generateFrom_isSetRing`) e os cilindros mensuráveis.
-/

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal symmDiff

namespace MargEVT
namespace ShiftErgodic

section Aux

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

lemma toReal_le_add_symmDiff (U V : Set α) :
    (μ U).toReal ≤ (μ V).toReal + (μ (U ∆ V)).toReal := by
  have h1 : U ⊆ V ∪ U ∆ V := fun x hx => by
    by_cases hv : x ∈ V
    · exact Or.inl hv
    · exact Or.inr (Set.mem_symmDiff.2 (Or.inl ⟨hx, hv⟩))
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
    ((measure_mono h1).trans (measure_union_le _ _))

lemma abs_toReal_sub_le (U V : Set α) :
    |(μ U).toReal - (μ V).toReal| ≤ (μ (U ∆ V)).toReal := by
  have h1 := toReal_le_add_symmDiff (μ := μ) U V
  have h2 := toReal_le_add_symmDiff (μ := μ) V U
  rw [symmDiff_comm] at h2
  rw [abs_le]
  constructor <;> linarith

lemma toReal_inter_symmDiff_le (X Y X' Y' : Set α) :
    (μ ((X ∩ Y) ∆ (X' ∩ Y'))).toReal ≤ (μ (X ∆ X')).toReal + (μ (Y ∆ Y')).toReal := by
  have h : (X ∩ Y) ∆ (X' ∩ Y') ⊆ X ∆ X' ∪ Y ∆ Y' := by
    intro x hx
    simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union] at hx ⊢
    tauto
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
    ((measure_mono h).trans (measure_union_le _ _))

end Aux

variable {E : Type*} [MeasurableSpace E]

/-- Deslocamento bilateral `(Tω)_t = ω_{t+1}`. -/
def shift (ω : ℤ → E) : ℤ → E := fun t => ω (t + 1)

lemma measurable_shift : Measurable (shift (E := E)) :=
  measurable_pi_iff.mpr fun t => measurable_pi_apply (t + 1)

lemma shift_iterate (N : ℕ) (ω : ℤ → E) : shift^[N] ω = fun t => ω (t + N) := by
  induction N generalizing ω with
  | zero => funext t; simp
  | succ N ih =>
    rw [Function.iterate_succ_apply, ih]
    funext t
    simp only [shift]
    congr 1
    push_cast
    ring

variable (ν : Measure E) [IsProbabilityMeasure ν]

/-- Lei de uma sequência i.i.d. bilateral de lei `ν`: o produto infinito `⊗_{t ∈ ℤ} ν`. -/
noncomputable abbrev iidLaw : Measure (ℤ → E) := Measure.infinitePi (fun _ : ℤ => ν)

/-- As coordenadas canônicas são independentes sob `iidLaw ν`. -/
lemma indep_coord : iIndepFun (fun (i : ℤ) (ω : ℤ → E) => ω i) (iidLaw ν) :=
  iIndepFun_infinitePi (P := fun _ : ℤ => ν) (X := fun _ : ℤ => (id : E → E))
    (fun _ => measurable_id)

/-- **Estacionariedade**: o deslocamento preserva a lei i.i.d. -/
theorem measurePreserving_shift : MeasurePreserving shift (iidLaw ν) (iidLaw ν) := by
  refine ⟨measurable_shift, ?_⟩
  refine Measure.eq_infinitePi (μ := fun _ : ℤ => ν) (fun s t ht => ?_)
  rw [Measure.map_apply measurable_shift (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have hpre : shift ⁻¹' (Set.pi (s : Set ℤ) t) =
      Set.pi ((s.map (addRightEmbedding (1 : ℤ)) : Finset ℤ) : Set ℤ) (fun j => t (j - 1)) := by
    ext ω
    simp only [mem_preimage, mem_pi, Finset.coe_map, mem_image, Finset.mem_coe, shift]
    constructor
    · rintro h j ⟨i, hi, rfl⟩
      simpa using h i hi
    · intro h i hi
      simpa using h (i + 1) ⟨i, hi, rfl⟩
  rw [hpre, Measure.infinitePi_pi (μ := fun _ : ℤ => ν) (fun j _ => ht _), Finset.prod_map]
  simp

/-- **Mistura em cilindros**: para `N` grande, um cilindro e o seu deslocado por `N` são
independentes. -/
lemma cylinder_mixing {s : Finset ℤ} {S : Set ((i : s) → E)} (hS : MeasurableSet S) :
    ∃ N : ℕ, (iidLaw ν) (cylinder (α := fun _ : ℤ => E) s S ∩ shift^[N] ⁻¹' cylinder (α := fun _ : ℤ => E) s S) =
      (iidLaw ν) (cylinder (α := fun _ : ℤ => E) s S) * (iidLaw ν) (cylinder (α := fun _ : ℤ => E) s S) := by
  classical
  set M : ℕ := ∑ i ∈ s, i.natAbs with hM
  refine ⟨2 * M + 1, ?_⟩
  set N : ℕ := 2 * M + 1 with hN
  set T : Finset ℤ := s.map (addRightEmbedding (N : ℤ)) with hT
  have habs : ∀ i ∈ s, |i| ≤ (M : ℤ) := by
    intro i hi
    rw [← Int.natCast_natAbs]
    exact_mod_cast Finset.single_le_sum (f := fun k : ℤ => k.natAbs)
      (fun k _ => Nat.zero_le _) hi
  have hdisj : Disjoint s T := by
    rw [Finset.disjoint_left]
    intro i hi hiT
    obtain ⟨j, hj, hji⟩ := Finset.mem_map.1 hiT
    simp only [addRightEmbedding_apply] at hji
    have h1 := habs i hi
    have h2 := habs j hj
    have hNz : (N : ℤ) = 2 * M + 1 := by rw [hN]; push_cast; ring
    linarith [le_abs_self i, neg_abs_le j]
  have hind := (indep_coord ν).indepFun_finset s T hdisj (fun i => measurable_pi_apply i)
  let g : ((j : T) → E) → ((i : s) → E) :=
    fun y i => y ⟨(i : ℤ) + N, Finset.mem_map_of_mem _ i.property⟩
  have hg : Measurable g := measurable_pi_iff.mpr fun i => measurable_pi_apply _
  have hB : MeasurableSet (cylinder (α := fun _ : ℤ => E) s S) := MeasurableSet.cylinder (α := fun _ : ℤ => E) s hS
  have hpre : shift^[N] ⁻¹' cylinder (α := fun _ : ℤ => E) s S = (fun ω (j : T) => ω j) ⁻¹' (g ⁻¹' S) := by
    ext ω
    change s.restrict (shift^[N] ω) ∈ S ↔ _
    rw [shift_iterate]
    exact Iff.rfl
  have hmp : (iidLaw ν) (shift^[N] ⁻¹' cylinder (α := fun _ : ℤ => E) s S) = (iidLaw ν) (cylinder (α := fun _ : ℤ => E) s S) :=
    ((measurePreserving_shift ν).iterate N).measure_preimage hB.nullMeasurableSet
  have key := (indepFun_iff_measure_inter_preimage_eq_mul.1 hind) S (g ⁻¹' S) hS (hS.preimage hg)
  have key' : (iidLaw ν) (cylinder (α := fun _ : ℤ => E) s S ∩ shift^[N] ⁻¹' cylinder (α := fun _ : ℤ => E) s S) =
      (iidLaw ν) (cylinder (α := fun _ : ℤ => E) s S) * (iidLaw ν) (shift^[N] ⁻¹' cylinder (α := fun _ : ℤ => E) s S) := by
    rw [hpre]
    exact key
  rw [key', hmp]

/-- **O deslocamento i.i.d. bilateral é ergódico.** -/
theorem shift_ergodic : Ergodic shift (iidLaw ν) := by
  refine Ergodic.of_preimage_eq (measurePreserving_shift ν) (fun A hA hinv => ?_)
  have hinvN : ∀ N : ℕ, shift^[N] ⁻¹' A = A := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Function.iterate_succ, Set.preimage_comp, ih, hinv]
  set a : ℝ := ((iidLaw ν) A).toReal with ha
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have ha1 : a ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  have happrox : ∀ δ : ℝ, 0 < δ → |a - a ^ 2| ≤ 4 * δ := by
    intro δ hδ
    have hgen : (inferInstance : MeasurableSpace (ℤ → E)) =
        MeasurableSpace.generateFrom (measurableCylinders fun _ : ℤ => E) :=
      generateFrom_measurableCylinders.symm
    obtain ⟨B, hBC, hBA⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      (μ := iidLaw ν) isSetRing_measurableCylinders
      ⟨{univ}, countable_singleton _,
        Set.singleton_subset_iff.2 ((mem_measurableCylinders _).2
          ⟨∅, univ, MeasurableSet.univ, (cylinder_univ _).symm⟩), by simp⟩
      hgen hA (ENNReal.ofReal_pos.2 hδ)
    obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders _).1 hBC
    obtain ⟨N, hN⟩ := cylinder_mixing ν hS
    set B := cylinder (α := fun _ : ℤ => E) s S with hBdef
    have hB : MeasurableSet B := MeasurableSet.cylinder (α := fun _ : ℤ => E) s hS
    set b : ℝ := ((iidLaw ν) B).toReal with hb
    set d : ℝ := ((iidLaw ν) (B ∆ A)).toReal with hd
    have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
    have hb1 : b ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by rw [ENNReal.ofReal_one]; exact prob_le_one)
    have hdδ : d < δ := by
      have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hBA
      rwa [ENNReal.toReal_ofReal hδ.le] at this
    have hshift : ((iidLaw ν) ((shift^[N] ⁻¹' A) ∆ (shift^[N] ⁻¹' B))).toReal = d := by
      rw [← Set.preimage_symmDiff, symmDiff_comm,
        ((measurePreserving_shift ν).iterate N).measure_preimage
          (hB.symmDiff hA).nullMeasurableSet]
    have hab : |a - b| ≤ d := by
      have := abs_toReal_sub_le (μ := iidLaw ν) A B
      rwa [symmDiff_comm] at this
    have hAA : ((iidLaw ν) (A ∩ shift^[N] ⁻¹' A)).toReal = a := by
      rw [hinvN N, Set.inter_self]
    have hBB : ((iidLaw ν) (B ∩ shift^[N] ⁻¹' B)).toReal = b ^ 2 := by
      rw [hN, ENNReal.toReal_mul, sq]
    have h2 : |a - b ^ 2| ≤ 2 * d := by
      have e1 := abs_toReal_sub_le (μ := iidLaw ν) (A ∩ shift^[N] ⁻¹' A) (B ∩ shift^[N] ⁻¹' B)
      have e2 := toReal_inter_symmDiff_le (μ := iidLaw ν) A (shift^[N] ⁻¹' A) B
        (shift^[N] ⁻¹' B)
      have hAB : ((iidLaw ν) (A ∆ B)).toReal = d := by rw [symmDiff_comm]
      rw [hAA, hBB] at e1
      rw [hshift, hAB] at e2
      linarith
    have h3 : |b ^ 2 - a ^ 2| ≤ 2 * d := by
      rw [show b ^ 2 - a ^ 2 = (b - a) * (b + a) by ring, abs_mul]
      have hba : |b - a| ≤ d := by rw [abs_sub_comm]; exact hab
      have hsum : |b + a| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith
      have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
      nlinarith [abs_nonneg (b - a), abs_nonneg (b + a)]
    calc |a - a ^ 2| = |(a - b ^ 2) + (b ^ 2 - a ^ 2)| := by congr 1; ring
      _ ≤ |a - b ^ 2| + |b ^ 2 - a ^ 2| := abs_add_le _ _
      _ ≤ 4 * δ := by linarith
  have hz : a - a ^ 2 = 0 := by
    by_contra hne
    have hpos : 0 < |a - a ^ 2| := abs_pos.2 hne
    have := happrox (|a - a ^ 2| / 8) (by positivity)
    linarith
  have h01 : a = 0 ∨ a = 1 := by
    rcases mul_eq_zero.1 (show a * (1 - a) = 0 by linear_combination hz) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hfin : (iidLaw ν) A ≠ ⊤ := measure_ne_top _ _
  rw [Filter.eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ, prob_compl_eq_zero_iff hA]
  rcases h01 with h | h
  · exact Or.inl (((ENNReal.toReal_eq_zero_iff _).1 h).resolve_right hfin)
  · exact Or.inr ((ENNReal.toReal_eq_one_iff _).1 h)

end ShiftErgodic
end MargEVT
