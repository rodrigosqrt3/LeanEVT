/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import MargEVTFormal.PoissonCount
import MargEVTFormal.PoissonBlocks

/-!
# Independent increments of the Poisson process

Let `E_0, E_1, …` be i.i.d. `Exp(1)`, `S_k = E_0 + ⋯ + E_{k−1}` and `N(s)` the number of arrivals
`S_k` (`k ≥ 1`) in `[0, s]`. We show that for `0 = s_0 ≤ s_1 ≤ ⋯ ≤ s_m` the increments
`N(s_{j+1}) − N(s_j)` are independent and Poisson with means `s_{j+1} − s_j`
(`increments_law`, `increments_iIndep`). The time change `s = Λ(t)` gives the same statement for
the process with event times `Λ⁻¹(S_k)` (`nhpp_increments_law`, `nhpp_increments_iIndep`).

The proof is an induction on the first arrival, using the lack of memory of the exponential law.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal NNReal Nat

namespace MargEVT
namespace ResidualsIndep

/-! ### The canonical sequence of holding times -/

instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

/-- The law of an i.i.d. `Exp(1)` sequence. -/
noncomputable def seqExp : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => expMeasure 1

instance : IsProbabilityMeasure seqExp := by unfold seqExp; infer_instance

/-- The partial sum `x_0 + ⋯ + x_{k−1}`. -/
def psum (x : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, x i

/-- The sequence `y, z_0, z_1, …`. -/
def scons (y : ℝ) (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => y
  | i + 1 => z i

@[simp] lemma psum_zero (x : ℕ → ℝ) : psum x 0 = 0 := by simp [psum]

lemma psum_scons (y : ℝ) (z : ℕ → ℝ) (k : ℕ) : psum (scons y z) (k + 1) = y + psum z k := by
  simp [psum, Finset.sum_range_succ', scons, add_comm]

lemma measurable_psum (k : ℕ) : Measurable fun x : ℕ → ℝ => psum x k :=
  Finset.measurable_sum _ fun i _ => measurable_pi_apply i

lemma measurable_scons : Measurable fun p : ℝ × (ℕ → ℝ) => scons p.1 p.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  cases i with
  | zero => exact measurable_fst
  | succ i => exact (measurable_pi_apply i).comp measurable_snd

lemma iIndepFun_coord : iIndepFun (fun i (x : ℕ → ℝ) => x i) seqExp :=
  iIndepFun_infinitePi (P := fun _ : ℕ => expMeasure 1) (X := fun _ x => x)
    fun _ => measurable_id

lemma map_coord (i : ℕ) : seqExp.map (fun x => x i) = expMeasure 1 :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure 1) i).map_eq

/-- The law of any i.i.d. `Exp(1)` sequence is `seqExp`. -/
lemma map_seq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : ℕ → Ω → ℝ} (hmeas : ∀ i, Measurable (E i)) (hind : iIndepFun E P)
    (hlaw : ∀ i, P.map (E i) = expMeasure 1) :
    P.map (fun ω i => E i ω) = seqExp := by
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hmeas).1 hind]
  simp only [hlaw, seqExp]

/-- The first term is independent of the rest, which is again i.i.d. `Exp(1)`. -/
lemma map_scons : ((expMeasure 1).prod seqExp).map (fun p => scons p.1 p.2) = seqExp := by
  set X : ℕ → (ℕ → ℝ) → ℝ := fun i x => x i with hX
  have hmX : ∀ i, Measurable (X i) := fun i => measurable_pi_apply i
  set tail : (ℕ → ℝ) → ℕ → ℝ := fun x i => x (i + 1) with htail
  have hmtail : Measurable tail := measurable_pi_iff.2 fun i => measurable_pi_apply (i + 1)
  have htlaw : seqExp.map tail = seqExp :=
    map_seq_eq (P := seqExp) (E := fun i x => x (i + 1)) (fun i => measurable_pi_apply (i + 1))
      (iIndepFun_coord.precomp (add_left_injective 1)) fun i => map_coord (i + 1)
  have hindep : IndepFun (X 0) tail seqExp := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B hA hB
    have hA' : MeasurableSet[PoissonUnification.sig X {0}] (X 0 ⁻¹' A) :=
      PoissonUnification.measurable_of_mem_sig (mem_singleton 0) hA
    have hB' : MeasurableSet[PoissonUnification.sig X (Ici 1)] (tail ⁻¹' B) := by
      have : Measurable[PoissonUnification.sig X (Ici 1)] tail :=
        @Measurable.of_eval _ _ _ (PoissonUnification.sig X (Ici 1)) _ _ fun i =>
          PoissonUnification.measurable_of_mem_sig (X := X) (S := Ici 1) (i := i + 1)
            (by simp)
      exact this hB
    have h := PoissonUnification.indep_sig hmX iIndepFun_coord
      (S := {0}) (T := Ici 1) (by simp) hA' hB'
    rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul] at h
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).1 h
  have hpair := (indepFun_iff_map_prod_eq_prod_map_map (hmX 0).aemeasurable
    hmtail.aemeasurable).1 hindep
  rw [map_coord 0, htlaw] at hpair
  rw [← hpair, Measure.map_map measurable_scons ((hmX 0).prodMk hmtail)]
  have : ((fun p : ℝ × (ℕ → ℝ) => scons p.1 p.2) ∘ fun x => (X 0 x, tail x)) = id := by
    funext x i
    cases i <;> rfl
  rw [this, Measure.map_id]

/-- Conditioning on the first holding time. -/
lemma seqExp_real_eq_integral {M : Set (ℕ → ℝ)} (hM : MeasurableSet M) :
    seqExp.real M = ∫ y, seqExp.real {z | scons y z ∈ M} ∂(expMeasure 1) := by
  have hM' : MeasurableSet ((fun p : ℝ × (ℕ → ℝ) => scons p.1 p.2) ⁻¹' M) :=
    measurable_scons hM
  conv_lhs => rw [← map_scons]
  rw [measureReal_def, Measure.map_apply measurable_scons hM, Measure.prod_apply hM',
    ← integral_toReal (measurable_measure_prodMk_left hM').aemeasurable
      (ae_of_all _ fun y => measure_lt_top _ _)]
  rfl

/-! ### The joint law on a time grid

A grid is a list of pairs `(d, k)`: the length of an interval and the number of arrivals in it. -/

/-- The counts in the successive intervals are those of the grid, starting at time `t` after `c`
arrivals. -/
def Fits (x : ℕ → ℝ) : ℝ → ℕ → List (ℝ × ℕ) → Prop
  | _, _, [] => True
  | t, c, (d, k) :: L =>
    psum x (c + k) ≤ t + d ∧ t + d < psum x (c + k + 1) ∧ Fits x (t + d) (c + k) L

/-- The product of the Poisson probabilities of the grid. -/
noncomputable def gridProb : List (ℝ × ℕ) → ℝ
  | [] => 1
  | (d, k) :: L => exp (-d) * d ^ k / k ! * gridProb L

lemma measurableSet_fits (L : List (ℝ × ℕ)) (t : ℝ) (c : ℕ) :
    MeasurableSet {x : ℕ → ℝ | Fits x t c L} := by
  induction L generalizing t c with
  | nil => simp [Fits]
  | cons p L ih =>
    obtain ⟨d, k⟩ := p
    exact (measurableSet_le (measurable_psum _) measurable_const).inter
      ((measurableSet_lt measurable_const (measurable_psum _)).inter (ih _ _))

/-- No arrival before `d`: the clock restarts at `d` with first holding time `y − d`. -/
lemma fits_scons_restart {y d : ℝ} {z : ℕ → ℝ} (L : List (ℝ × ℕ)) (hL : ∀ p ∈ L, 0 ≤ p.1)
    {t : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ d) (c : ℕ) :
    Fits (scons y z) (d + t) c L ↔ Fits (scons (y - d) z) t c L := by
  induction L generalizing t c with
  | nil => simp [Fits]
  | cons p L ih =>
    obtain ⟨e, k⟩ := p
    have he : 0 ≤ e := hL (e, k) List.mem_cons_self
    have hstep := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)) (add_nonneg ht he) (c + k)
    rw [← add_assoc] at hstep
    have h1 : psum (scons y z) (c + k) ≤ d + t + e ↔ psum (scons (y - d) z) (c + k) ≤ t + e := by
      cases c + k with
      | zero =>
        simp only [psum_zero]
        exact iff_of_true (by linarith) (by linarith)
      | succ n =>
        rw [psum_scons, psum_scons]
        constructor <;> intro h <;> linarith
    have h2 : d + t + e < psum (scons y z) (c + k + 1) ↔
        t + e < psum (scons (y - d) z) (c + k + 1) := by
      rw [psum_scons, psum_scons]
      constructor <;> intro h <;> linarith
    simp only [Fits]
    rw [h1, h2, hstep]

/-- After the first arrival at `y`, the rest is a fresh sequence observed from time `y`. -/
lemma fits_scons_drop {y : ℝ} {z : ℕ → ℝ} (L : List (ℝ × ℕ)) (t : ℝ) (c : ℕ) :
    Fits (scons y z) t (c + 1) L ↔ Fits z (t - y) c L := by
  induction L generalizing t c with
  | nil => simp [Fits]
  | cons p L ih =>
    obtain ⟨e, k⟩ := p
    have hn : c + 1 + k = c + k + 1 := by omega
    have htime : t - y + e = t + e - y := by ring
    simp only [Fits, hn, psum_scons, htime, ih]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, h3⟩

/-- The counts over consecutive intervals have the product Poisson probabilities. -/
theorem seqExp_fits (L : List (ℝ × ℕ)) (hL : ∀ p ∈ L, 0 ≤ p.1) :
    seqExp.real {x | Fits x 0 0 L} = gridProb L := by
  induction L with
  | nil => simp [Fits, gridProb]
  | cons p L ih =>
    obtain ⟨d, k⟩ := p
    have hL' : ∀ q ∈ L, 0 ≤ q.1 := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    have hd : 0 ≤ d := hL (d, k) List.mem_cons_self
    induction k generalizing d with
    | zero =>
      clear hL
      rw [seqExp_real_eq_integral (measurableSet_fits _ _ _), integral_expMeasure_one]
      set ψ : ℝ → ℝ := fun r => seqExp.real {z | scons r z ∈ {x | Fits x 0 0 L}} with hψ
      have hsec : ∀ y, {z | scons y z ∈ {x | Fits x 0 0 ((d, 0) :: L)}} =
          if d < y then {z | scons (y - d) z ∈ {x | Fits x 0 0 L}} else ∅ := by
        intro y
        have hr := fun z => fits_scons_restart (y := y) (z := z) L hL' le_rfl hd 0
        ext z
        split_ifs with h
        · simp only [mem_ofPred_eq, Fits, add_zero, zero_add, psum_zero, psum_scons, ← hr z]
          exact ⟨fun h' => h'.2.2, fun h' => ⟨hd, h, h'⟩⟩
        · simp only [mem_ofPred_eq, Fits, add_zero, zero_add, psum_zero, psum_scons,
            mem_empty_iff_false, iff_false]
          exact fun h' => h h'.2.1
      have hint : EqOn (fun y => exp (-y) *
          seqExp.real {z | scons y z ∈ {x | Fits x 0 0 ((d, 0) :: L)}})
          ((Ioi d).indicator fun y => exp (-y) * ψ (y - d)) (Ioi 0) := by
        intro y _
        change exp (-y) * seqExp.real _ = _
        rw [hsec]
        by_cases h : d < y
        · rw [ite_eq_left h, indicator_of_mem (mem_Ioi.2 h)]
        · rw [ite_eq_right h, indicator_of_notMem (by simpa using h), measureReal_empty, mul_zero]
      rw [setIntegral_congr_fun measurableSet_Ioi hint, setIntegral_indicator measurableSet_Ioi,
        Ioi_inter_Ioi, max_eq_right hd]
      have htr := (measurePreserving_add_right volume d).setIntegral_preimage_emb
        (measurableEmbedding_addRight d) (fun y => exp (-y) * ψ (y - d)) (Ioi d)
      rw [preimage_add_const_Ioi, sub_self] at htr
      rw [← htr]
      have hmul : ∀ r : ℝ, exp (-(r + d)) * ψ (r + d - d) = exp (-d) * (exp (-r) * ψ r) := by
        intro r
        rw [add_sub_cancel_right, neg_add, Real.exp_add]
        ring
      simp_rw [hmul]
      rw [integral_const_mul, ← integral_expMeasure_one,
        ← seqExp_real_eq_integral (measurableSet_fits _ _ _), ih hL']
      simp [gridProb]
    | succ k ihk =>
      clear hL
      rw [seqExp_real_eq_integral (measurableSet_fits _ _ _), integral_expMeasure_one]
      have hsec : ∀ y, {z | scons y z ∈ {x | Fits x 0 0 ((d, k + 1) :: L)}} =
          {z | Fits z 0 0 ((d - y, k) :: L)} := by
        intro y
        ext z
        have h1 : d - y = d - y := rfl
        simp only [mem_ofPred_eq, Fits, zero_add, psum_scons, fits_scons_drop]
        constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨by linarith, by linarith, c⟩
      simp_rw [hsec]
      have hint : EqOn (fun y => exp (-y) * seqExp.real {z | Fits z 0 0 ((d - y, k) :: L)})
          ((Iic d).indicator fun y => exp (-d) * gridProb L / k ! * (d - y) ^ k) (Ioi 0) := by
        intro y _
        change exp (-y) * seqExp.real _ = _
        by_cases h : y ≤ d
        · have hgrid : ∀ p ∈ (d - y, k) :: L, 0 ≤ p.1 := by
            intro p hp
            rcases List.mem_cons.1 hp with rfl | hp
            exacts [sub_nonneg.2 h, hL' p hp]
          rw [indicator_of_mem (mem_Iic.2 h), ihk (d - y) hgrid (sub_nonneg.2 h)]
          have he : exp (-y) * exp (-(d - y)) = exp (-d) := by
            rw [← Real.exp_add]
            congr 1
            ring
          simp only [gridProb]
          rw [← he]
          ring
        · rw [indicator_of_notMem (by simpa using h)]
          have h0 : seqExp.real {z | Fits z 0 0 ((d - y, k) :: L)} = 0 := by
            have hnn : ∀ᵐ z ∂seqExp, ∀ i, 0 ≤ z i :=
              ae_nonneg (P := seqExp) (E := fun i (x : ℕ → ℝ) => x i)
                (fun i => measurable_pi_apply i) map_coord
            rw [measureReal_def, measure_eq_zero_iff_ae_notMem.2 ?_, ENNReal.toReal_zero]
            filter_upwards [hnn] with z hz hfit
            have hsum : 0 ≤ psum z k := Finset.sum_nonneg fun i _ => hz i
            have h1 := hfit.1
            simp only [zero_add] at h1
            linarith [not_le.1 h]
          rw [h0, mul_zero]
      rw [setIntegral_congr_fun measurableSet_Ioi hint, setIntegral_indicator measurableSet_Iic,
        Ioi_inter_Iic, ← intervalIntegral.integral_of_le hd, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun y => y ^ k), integral_pow, sub_self,
        sub_zero, zero_pow (Nat.succ_ne_zero k), sub_zero]
      simp only [gridProb]
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      have h1 : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
      have h2 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp

/-! ### The counting process -/

/-- The number of arrivals in `[0, s]`: the first `k` with `s < S_{k+1}`. -/
noncomputable def count (x : ℕ → ℝ) (s : ℝ) : ℕ := sInf {k | s < psum x (k + 1)}

lemma psum_mono {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) : Monotone (psum x) := fun _ _ h =>
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun i _ _ => hx i

lemma count_eq_of_fit {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) {s : ℝ} {k : ℕ} (h1 : psum x k ≤ s)
    (h2 : s < psum x (k + 1)) : count x s = k := by
  refine le_antisymm (Nat.sInf_le h2) (le_csInf ⟨k, h2⟩ fun j (hj : s < psum x (j + 1)) => ?_)
  by_contra h
  have : psum x (j + 1) ≤ psum x k := psum_mono hx (by omega)
  linarith

lemma measurable_count (s : ℝ) : Measurable fun x : ℕ → ℝ => count x s := by
  refine measurable_to_countable' fun k => ?_
  have hA : ∀ j, MeasurableSet {x : ℕ → ℝ | s < psum x (j + 1)} := fun j =>
    measurableSet_lt measurable_const (measurable_psum _)
  have : (fun x : ℕ → ℝ => count x s) ⁻¹' {k} =
      {x | s < psum x (k + 1) ∧ ∀ j < k, ¬ s < psum x (j + 1)} ∪
        {x | k = 0 ∧ ∀ j, ¬ s < psum x (j + 1)} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_ofPred_eq, count]
    by_cases h : ∃ j, s < psum x (j + 1)
    · classical
      rw [Nat.sInf_def (s := {k | s < psum x (k + 1)}) h]
      constructor
      · intro hk
        exact Or.inl ((Nat.find_eq_iff h).1 hk)
      · rintro (hk | ⟨_, hk⟩)
        · exact (Nat.find_eq_iff h).2 hk
        · exact absurd h (not_exists.2 hk)
    · have he : {k | s < psum x (k + 1)} = ∅ := by
        ext j
        simpa using not_lt.1 (not_exists.1 h j)
      rw [he, Nat.sInf_empty]
      constructor
      · intro hk
        exact Or.inr ⟨hk.symm, not_exists.1 h⟩
      · rintro (⟨hk, _⟩ | ⟨hk, _⟩)
        · exact absurd ⟨k, hk⟩ h
        · exact hk.symm
  rw [this]
  refine MeasurableSet.union ?_ ?_
  · simp only [ofPred_and, ofPred_forall]
    exact (hA k).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hA j).compl)
  · simp only [ofPred_and, ofPred_forall]
    exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun j => (hA j).compl)

/-- Almost surely there are finitely many arrivals in `[0, s]`. -/
lemma ae_exists_fit {s : ℝ} (hs : 0 ≤ s) :
    ∀ᵐ x ∂seqExp, ∃ k, psum x k ≤ s ∧ s < psum x (k + 1) := by
  have hnn : ∀ᵐ x ∂seqExp, ∀ i, 0 ≤ x i :=
    ae_nonneg (P := seqExp) (E := fun i (x : ℕ → ℝ) => x i) (fun i => measurable_pi_apply i)
      map_coord
  set A : ℕ → Set (ℕ → ℝ) := fun k => {x | Fits x 0 0 [(s, k)]} with hA
  have hmem : ∀ k x, x ∈ A k ↔ psum x k ≤ s ∧ s < psum x (k + 1) := by
    intro k x
    simp [hA, Fits]
  have hmA : ∀ k, MeasurableSet (A k) := fun k => measurableSet_fits _ _ _
  have hdisj : Pairwise fun i j => AEDisjoint seqExp (A i) (A j) := by
    intro i j hij
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hnn] with x hx h
    have hi := (hmem i x).1 h.1
    have hj := (hmem j x).1 h.2
    exact hij ((count_eq_of_fit hx hi.1 hi.2).symm.trans (count_eq_of_fit hx hj.1 hj.2))
  have hval : ∀ k, seqExp (A k) = ENNReal.ofReal (exp (-s) * s ^ k / k !) := by
    intro k
    have h := seqExp_fits [(s, k)] (by simpa using hs)
    simp only [gridProb, mul_one] at h
    rw [← h, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hsum : HasSum (fun k : ℕ => exp (-s) * s ^ k / k !) 1 := by
    have h := hasSum_one_poissonMeasure s.toNNReal
    simpa only [Real.coe_toNNReal s hs] using h
  have htot : seqExp (⋃ k, A k) = 1 := by
    rw [measure_iUnion₀ hdisj fun k => (hmA k).nullMeasurableSet]
    simp_rw [hval]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum.summable, hsum.tsum_eq,
      ENNReal.ofReal_one]
  have h0 : ∀ᵐ x ∂seqExp, x ∈ ⋃ k, A k :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.iUnion hmA)).2 htot
  filter_upwards [h0] with x hx
  obtain ⟨k, hk⟩ := mem_iUnion.1 hx
  exact ⟨k, (hmem k x).1 hk⟩

/-! ### Independent increments -/

/-- The grid with intervals `(s_j, s_{j+1}]`, `j = a, …, a + m − 1`, and counts `k_j`. -/
def grid (s : ℕ → ℝ) (k : ℕ → ℕ) : ℕ → ℕ → List (ℝ × ℕ)
  | 0, _ => []
  | m + 1, a => (s (a + 1) - s a, k a) :: grid s k m (a + 1)

lemma grid_nonneg {s : ℕ → ℝ} (hs : Monotone s) (k : ℕ → ℕ) (m a : ℕ) :
    ∀ p ∈ grid s k m a, 0 ≤ p.1 := by
  induction m generalizing a with
  | zero => simp [grid]
  | succ m ih =>
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact sub_nonneg.2 (hs (Nat.le_succ a))
    · exact ih (a + 1) p hp

lemma fits_grid (x : ℕ → ℝ) (s : ℕ → ℝ) (k : ℕ → ℕ) (m a : ℕ) :
    Fits x (s a) (∑ i ∈ Finset.range a, k i) (grid s k m a) ↔
      ∀ j < m, psum x (∑ i ∈ Finset.range (a + j + 1), k i) ≤ s (a + j + 1) ∧
        s (a + j + 1) < psum x (∑ i ∈ Finset.range (a + j + 1), k i + 1) := by
  induction m generalizing a with
  | zero => simp [grid, Fits]
  | succ m ih =>
    have ht : s a + (s (a + 1) - s a) = s (a + 1) := by ring
    have hc : ∑ i ∈ Finset.range a, k i + k a = ∑ i ∈ Finset.range (a + 1), k i :=
      (Finset.sum_range_succ k a).symm
    have hidx : ∀ j, a + 1 + j + 1 = a + (j + 1) + 1 := fun j => by omega
    simp only [grid, Fits, ht, hc, ih (a + 1), hidx]
    constructor
    · rintro ⟨h1, h2, h3⟩ j hj
      cases j with
      | zero => exact ⟨h1, h2⟩
      | succ j => exact h3 j (by omega)
    · intro h
      exact ⟨(h 0 (by omega)).1, (h 0 (by omega)).2, fun j hj => h (j + 1) (by omega)⟩

lemma gridProb_grid (s : ℕ → ℝ) (k : ℕ → ℕ) (m a : ℕ) :
    gridProb (grid s k m a) = ∏ j ∈ Finset.range m,
      exp (-(s (a + j + 1) - s (a + j))) * (s (a + j + 1) - s (a + j)) ^ k (a + j) /
        (k (a + j))! := by
  induction m generalizing a with
  | zero => simp [grid, gridProb]
  | succ m ih =>
    rw [Finset.prod_range_succ', grid, gridProb, ih (a + 1), mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [show a + 1 + j = a + (j + 1) by omega]

/-- The increment of the count over `(s_j, s_{j+1}]`. -/
noncomputable def increment (s : ℕ → ℝ) (j : ℕ) (x : ℕ → ℝ) : ℕ :=
  count x (s (j + 1)) - count x (s j)

lemma measurable_increment (s : ℕ → ℝ) (j : ℕ) : Measurable (increment s j) :=
  (measurable_of_countable fun p : ℕ × ℕ => p.1 - p.2).comp
    ((measurable_count (s (j + 1))).prodMk (measurable_count (s j)))

/-- The increments over `(s_j, s_{j+1}]`, `j < m`, have the product of the Poisson laws. -/
theorem increments_law_seqExp {s : ℕ → ℝ} (hs : Monotone s) (h0 : s 0 = 0) (m : ℕ) :
    seqExp.map (fun x (j : Fin m) => increment s j x) =
      Measure.pi fun j : Fin m => poissonMeasure (s (j + 1) - s j).toNNReal := by
  refine Measure.ext_of_singleton fun k => ?_
  set k' : ℕ → ℕ := fun i => if h : i < m then k ⟨i, h⟩ else 0 with hk'
  have hk'' : ∀ j : Fin m, k' j = k j := fun j => by simp [hk', j.isLt]
  have hmeas : Measurable fun x (j : Fin m) => increment s j x :=
    measurable_pi_iff.2 fun j => measurable_increment s j
  have hnonneg : ∀ j, 0 ≤ s j := fun j => h0 ▸ hs (Nat.zero_le j)
  have hnn : ∀ᵐ x ∂seqExp, ∀ i, 0 ≤ x i :=
    ae_nonneg (P := seqExp) (E := fun i (x : ℕ → ℝ) => x i) (fun i => measurable_pi_apply i)
      map_coord
  have hpos : ∀ᵐ x ∂seqExp, 0 < x 0 := by
    have h : ∀ᵐ y ∂(expMeasure 1), 0 < y := by
      rw [ae_iff]
      have he : {y : ℝ | ¬0 < y} = Iic 0 := by
        ext y
        simp
      have h1 : (expMeasure 1).real (Iic 0) = 0 := by
        rw [← cdf_eq_real, cdf_expMeasure_eq one_pos]
        simp
      rw [he]
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h1
    rw [← map_coord 0] at h
    exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable h
  have hfit : ∀ᵐ x ∂seqExp, ∀ j, ∃ c, psum x c ≤ s j ∧ s j < psum x (c + 1) :=
    ae_all_iff.2 fun j => ae_exists_fit (hnonneg j)
  have hset : (fun x (j : Fin m) => increment s j x) ⁻¹' {k} =ᵐ[seqExp]
      {x | Fits x 0 0 (grid s k' m 0)} := by
    filter_upwards [hnn, hpos, hfit] with x hx hx0 hf
    change (fun j : Fin m => increment s j x) = k ↔ Fits x 0 0 (grid s k' m 0)
    have hg := fits_grid x s k' m 0
    rw [h0, Finset.range_zero, Finset.sum_empty] at hg
    rw [hg]
    simp only [zero_add]
    have hc0 : count x (s 0) = 0 := by
      refine count_eq_of_fit hx ?_ ?_
      · rw [h0, psum_zero]
      · rw [h0]
        simpa [psum] using hx0
    have hmono : ∀ j, count x (s j) ≤ count x (s (j + 1)) := by
      intro j
      obtain ⟨c, hc1, hc2⟩ := hf j
      obtain ⟨c', hc1', hc2'⟩ := hf (j + 1)
      rw [count_eq_of_fit hx hc1 hc2, count_eq_of_fit hx hc1' hc2']
      by_contra h
      have h1 : psum x (c' + 1) ≤ psum x c := psum_mono hx (by omega)
      linarith [hs (Nat.le_succ j)]
    have hcum : (∀ j < m, increment s j x = k' j) ↔
        ∀ j < m, count x (s (j + 1)) = ∑ i ∈ Finset.range (j + 1), k' i := by
      constructor
      · intro h j
        induction j with
        | zero =>
          intro hj
          have h1 := h 0 hj
          unfold increment at h1
          rw [hc0, Nat.sub_zero] at h1
          simpa using h1
        | succ j ih =>
          intro hj
          have h1 := h (j + 1) hj
          unfold increment at h1
          rw [Finset.sum_range_succ, ← ih (by omega), ← h1]
          exact (Nat.add_sub_cancel' (hmono (j + 1))).symm
      · intro h j hj
        unfold increment
        rw [h j hj]
        cases j with
        | zero => simp [hc0]
        | succ j =>
          rw [h j (by omega), Finset.sum_range_succ _ (j + 1)]
          omega
    have hfun : (fun j : Fin m => increment s j x) = k ↔ ∀ j < m, increment s j x = k' j := by
      constructor
      · intro h j hj
        rw [hk'' ⟨j, hj⟩]
        exact congrFun h ⟨j, hj⟩
      · intro h
        funext j
        rw [← hk'' j]
        exact h j j.isLt
    rw [hfun, hcum]
    refine forall₂_congr fun j _ => ?_
    constructor
    · intro h
      obtain ⟨c, hc1, hc2⟩ := hf (j + 1)
      rw [count_eq_of_fit hx hc1 hc2] at h
      rw [← h]
      exact ⟨hc1, hc2⟩
    · intro h
      exact count_eq_of_fit hx h.1 h.2
  rw [Measure.map_apply hmeas (measurableSet_singleton k), measure_congr hset,
    Measure.pi_singleton]
  have hfin := seqExp_fits (grid s k' m 0) (grid_nonneg hs k' m 0)
  rw [gridProb_grid, Finset.prod_range] at hfin
  rw [← ENNReal.ofReal_toReal (measure_ne_top seqExp _), ← measureReal_def, hfin,
    ENNReal.ofReal_prod_of_nonneg]
  · refine Finset.prod_congr rfl fun j _ => ?_
    have hd : 0 ≤ s (j + 1) - s j := sub_nonneg.2 (hs (Nat.le_succ _))
    rw [poissonMeasure_singleton, zero_add, hk'', Real.coe_toNNReal _ hd]
  · intro j _
    have hd : 0 ≤ s (0 + j + 1) - s (0 + j) := sub_nonneg.2 (hs (Nat.le_succ _))
    positivity

/-! ### Any i.i.d. `Exp(1)` sequence, and the time change -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {E : ℕ → Ω → ℝ}

/-- The increments of `N` over `(s_j, s_{j+1}]`, `j < m`, have the product of the Poisson laws. -/
theorem increments_law (hmeas : ∀ i, Measurable (E i)) (hind : iIndepFun E P)
    (hlaw : ∀ i, P.map (E i) = expMeasure 1) {s : ℕ → ℝ} (hs : Monotone s) (h0 : s 0 = 0)
    (m : ℕ) :
    P.map (fun ω (j : Fin m) => increment s j fun i => E i ω) =
      Measure.pi fun j : Fin m => poissonMeasure (s (j + 1) - s j).toNNReal := by
  have hE : Measurable fun ω i => E i ω := measurable_pi_iff.2 hmeas
  have hI : Measurable fun x (j : Fin m) => increment s j x :=
    measurable_pi_iff.2 fun j => measurable_increment s j
  rw [← increments_law_seqExp hs h0 m, ← map_seq_eq hmeas hind hlaw, Measure.map_map hI hE]
  rfl

/-- Each increment is Poisson distributed. -/
theorem increment_law (hmeas : ∀ i, Measurable (E i)) (hind : iIndepFun E P)
    (hlaw : ∀ i, P.map (E i) = expMeasure 1) {s : ℕ → ℝ} (hs : Monotone s) (h0 : s 0 = 0)
    (j : ℕ) :
    P.map (fun ω => increment s j fun i => E i ω) = poissonMeasure (s (j + 1) - s j).toNNReal := by
  have hI : Measurable fun ω (i : Fin (j + 1)) => increment s i fun n => E n ω :=
    measurable_pi_iff.2 fun i =>
      (measurable_increment s i).comp (measurable_pi_iff.2 hmeas)
  have h := congrArg (fun μ => μ.map (Function.eval (Fin.last j)))
    (increments_law hmeas hind hlaw hs h0 (j + 1))
  rw [Measure.map_map (measurable_pi_apply _) hI,
    (measurePreserving_eval
      (fun i : Fin (j + 1) => poissonMeasure (s (i + 1) - s i).toNNReal) (Fin.last j)).map_eq] at h
  exact h

/-- The increments over disjoint intervals are independent. -/
theorem increments_iIndep (hmeas : ∀ i, Measurable (E i)) (hind : iIndepFun E P)
    (hlaw : ∀ i, P.map (E i) = expMeasure 1) {s : ℕ → ℝ} (hs : Monotone s) (h0 : s 0 = 0)
    (m : ℕ) : iIndepFun (fun (j : Fin m) ω => increment s j fun i => E i ω) P := by
  refine (iIndepFun_iff_map_fun_eq_pi_map fun j : Fin m =>
    (show Measurable fun ω => increment s j fun i => E i ω from
      (measurable_increment s j).comp (measurable_pi_iff.2 hmeas)).aemeasurable).2 ?_
  rw [increments_law hmeas hind hlaw hs h0 m]
  congr 1
  funext j
  exact (increment_law hmeas hind hlaw hs h0 j).symm

/-- For the process with compensator `Λ`: the increments over `(t_j, t_{j+1}]` have the product of
the Poisson laws with means `Λ(t_{j+1}) − Λ(t_j)`. -/
theorem nhpp_increments_law {Λ : ℝ → ℝ} (hΛ : IsCompensator Λ) (hmeas : ∀ i, Measurable (E i))
    (hind : iIndepFun E P) (hlaw : ∀ i, P.map (E i) = expMeasure 1) {t : ℕ → ℝ} (ht : Monotone t)
    (h0 : t 0 = 0) (m : ℕ) :
    P.map (fun ω (j : Fin m) => increment (Λ ∘ t) j fun i => E i ω) =
      Measure.pi fun j : Fin m => poissonMeasure (Λ (t (j + 1)) - Λ (t j)).toNNReal :=
  increments_law hmeas hind hlaw (hΛ.mono.comp ht) (by simp [h0, hΛ.zero]) m

/-- For the process with compensator `Λ`, increments over disjoint intervals are independent. -/
theorem nhpp_increments_iIndep {Λ : ℝ → ℝ} (hΛ : IsCompensator Λ) (hmeas : ∀ i, Measurable (E i))
    (hind : iIndepFun E P) (hlaw : ∀ i, P.map (E i) = expMeasure 1) {t : ℕ → ℝ} (ht : Monotone t)
    (h0 : t 0 = 0) (m : ℕ) :
    iIndepFun (fun (j : Fin m) ω => increment (Λ ∘ t) j fun i => E i ω) P :=
  increments_iIndep hmeas hind hlaw (hΛ.mono.comp ht) (by simp [h0, hΛ.zero]) m

/-- `count x (Λ(t))` is the number of event times `Λ⁻¹(S_k)`, `k ≥ 1`, in `[0, t]`. -/
theorem count_eq_ncard {Λ : ℝ → ℝ} (hΛ : IsCompensator Λ) (hmeas : ∀ i, Measurable (E i))
    (hind : iIndepFun E P) (hlaw : ∀ i, P.map (E i) = expMeasure 1) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, count (fun i => E i ω) (Λ t) = {k | 1 ≤ k ∧ eventTime Λ E k ω ≤ t}.ncard := by
  have hΛt : 0 ≤ Λ t := by have := hΛ.mono ht; rwa [hΛ.zero] at this
  have hfit := ae_exists_fit hΛt
  rw [← map_seq_eq hmeas hind hlaw] at hfit
  filter_upwards [ae_of_ae_map (measurable_pi_iff.2 hmeas).aemeasurable hfit,
    ae_nonneg hmeas hlaw] with ω ⟨c, hc1, hc2⟩ hnn
  rw [count_eq_of_fit hnn hc1 hc2, counting_eq hΛ ω ht]
  have : {k | 1 ≤ k ∧ arrival E k ω ≤ Λ t} = Finset.Icc 1 c := by
    ext j
    simp only [mem_ofPred_eq, Finset.coe_Icc, mem_Icc]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hlt
      have h1 : psum (fun i => E i ω) (c + 1) ≤ psum (fun i => E i ω) j :=
        psum_mono hnn (by omega)
      exact absurd (hc2.trans_le (h1.trans h)) (lt_irrefl _)
    · exact (psum_mono hnn h).trans hc1
  rw [this, ncard_coe_finset, Nat.card_Icc, Nat.add_sub_cancel]

end ResidualsIndep
end MargEVT
