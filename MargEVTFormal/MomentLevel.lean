/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import Mathlib

/-!
# Moment bounds for the marginal distribution

The marginal distribution is `G = E[exp(−A)]`, where `A = Σ_j a_j w_j` is the annual tail measure
of a random year and the daily terms `w_j` may be infinite. Let `A_c` be `A` with each daily term
truncated at `c`, with mean `m`, variance `V`, and let `δ = P(some w_j > c)`. We show
`exp(−m) − δ ≤ G ≤ exp(−m) + V/2` (`moment_bounds`),
`|G − exp(−m)(1 + V/2)| ≤ E|A_c − m|³/6 + δ` (`moment_approx`), and the resulting bounds for the
return level (`level_bounds`).

No assumption is made on the law of the daily terms.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace MargEVT
namespace MomentLevel

/-! ### Inequalities for the exponential -/

lemma nonneg_of_deriv {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x) (h0 : f 0 = 0)
    (h' : ∀ x, 0 ≤ x → 0 ≤ f' x) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt)
      (fun x hx => h' x (interior_subset hx))
  have h := hmono self_mem_Ici ht ht
  rwa [h0] at h

lemma hasDerivAt_expNeg (x : ℝ) : HasDerivAt (fun t : ℝ => exp (-t)) (-exp (-x)) x := by
  simpa using (hasDerivAt_neg x).exp

lemma one_sub_le_expNeg (t : ℝ) : 1 - t ≤ exp (-t) := by
  linarith [add_one_le_exp (-t)]

lemma expNeg_le_quadratic {t : ℝ} (ht : 0 ≤ t) : exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  have h := nonneg_of_deriv (f := fun t => 1 - t + t ^ 2 / 2 - exp (-t))
    (f' := fun x => exp (-x) - (1 - x)) (fun x => by
      have h := (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
        ((hasDerivAt_pow 2 x).div_const 2)).sub (hasDerivAt_expNeg x)
      exact h.congr_deriv (by push_cast; ring))
    (by simp) (fun x _ => by linarith [one_sub_le_expNeg x]) ht
  linarith

lemma cubic_le_expNeg {t : ℝ} (ht : 0 ≤ t) : 1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ exp (-t) := by
  have h := nonneg_of_deriv (f := fun t => exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6))
    (f' := fun x => 1 - x + x ^ 2 / 2 - exp (-x)) (fun x => by
      have h := (hasDerivAt_expNeg x).sub ((((hasDerivAt_const x (1 : ℝ)).sub
        (hasDerivAt_id x)).add ((hasDerivAt_pow 2 x).div_const 2)).sub
        ((hasDerivAt_pow 3 x).div_const 6))
      exact h.congr_deriv (by push_cast; ring))
    (by simp) (fun x hx => by linarith [expNeg_le_quadratic hx]) ht
  linarith

lemma exp_mul_expNeg (t : ℝ) : exp t * exp (-t) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, exp_zero]

lemma exp_le_of_second {t : ℝ} (ht : 0 ≤ t) : exp t ≤ 1 + t + exp t * (t ^ 2 / 2) := by
  have h := nonneg_of_deriv (f := fun t => t ^ 2 / 2 + (1 + t) * exp (-t) - 1)
    (f' := fun x => x * (1 - exp (-x))) (fun x => by
      have h := (((hasDerivAt_pow 2 x).div_const 2).add
        (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).mul (hasDerivAt_expNeg x))).sub
        (hasDerivAt_const x (1 : ℝ))
      refine h.congr_deriv ?_
      simp only [Pi.add_apply, id_eq]
      push_cast
      ring)
    (by simp) (fun x hx => mul_nonneg hx (by
      linarith [exp_le_one_iff.2 (show -x ≤ 0 by linarith)])) ht
  have h2 := mul_nonneg (exp_pos t).le h
  have h3 : exp t * (t ^ 2 / 2 + (1 + t) * exp (-t) - 1) =
      exp t * (t ^ 2 / 2) + (1 + t) - exp t := by
    linear_combination (1 + t) * exp_mul_expNeg t
  linarith

lemma quadratic_le_exp {t : ℝ} (ht : 0 ≤ t) : 1 + t + t ^ 2 / 2 ≤ exp t :=
  Real.quadratic_le_exp_of_nonneg ht

lemma exp_le_of_third {t : ℝ} (ht : 0 ≤ t) :
    exp t ≤ 1 + t + t ^ 2 / 2 + exp t * (t ^ 3 / 6) := by
  have h := nonneg_of_deriv (f := fun t => t ^ 3 / 6 - 1 + (1 + t + t ^ 2 / 2) * exp (-t))
    (f' := fun x => x ^ 2 / 2 * (1 - exp (-x))) (fun x => by
      have h := (((hasDerivAt_pow 3 x).div_const 6).sub (hasDerivAt_const x (1 : ℝ))).add
        ((((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).add
          ((hasDerivAt_pow 2 x).div_const 2)).mul (hasDerivAt_expNeg x))
      refine h.congr_deriv ?_
      simp only [Pi.add_apply, id_eq]
      push_cast
      ring)
    (by simp) (fun x hx => mul_nonneg (by positivity) (by
      linarith [exp_le_one_iff.2 (show -x ≤ 0 by linarith)])) ht
  have h2 := mul_nonneg (exp_pos t).le h
  have h3 : exp t * (t ^ 3 / 6 - 1 + (1 + t + t ^ 2 / 2) * exp (-t)) =
      exp t * (t ^ 3 / 6) - exp t + (1 + t + t ^ 2 / 2) := by
    linear_combination (1 + t + t ^ 2 / 2) * exp_mul_expNeg t
  linarith

/-- Second-order Taylor bounds of `exp(−x)` around `m`, for `x, m ≥ 0`. -/
lemma taylor_two {x m : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m) :
    exp (-m) * (1 - (x - m)) ≤ exp (-x) ∧
      exp (-x) ≤ exp (-m) * (1 - (x - m)) + (x - m) ^ 2 / 2 := by
  have hsplit : exp (-x) = exp (-m) * exp (-(x - m)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  constructor
  · rw [hsplit]
    exact mul_le_mul_of_nonneg_left (one_sub_le_expNeg _) (exp_pos _).le
  rcases le_total m x with h | h
  · have h1 := expNeg_le_quadratic (sub_nonneg.2 h)
    have h2 : exp (-m) ≤ 1 := exp_le_one_iff.2 (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h1 (exp_pos (-m)).le
    have h4 := mul_le_of_le_one_left (show (0 : ℝ) ≤ (x - m) ^ 2 / 2 by positivity) h2
    rw [hsplit]
    nlinarith [h3, h4]
  · have h1 := exp_le_of_second (sub_nonneg.2 h)
    have h3 := mul_le_mul_of_nonneg_left h1 (exp_pos (-m)).le
    have he : exp (-m) * exp (m - x) = exp (-x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h4 := mul_le_of_le_one_left (show (0 : ℝ) ≤ (m - x) ^ 2 / 2 by positivity)
      (exp_le_one_iff.2 (show -x ≤ 0 by linarith))
    have h5 : exp (-m) * (1 + (m - x) + exp (m - x) * ((m - x) ^ 2 / 2)) =
        exp (-m) * (1 - (x - m)) + exp (-x) * ((m - x) ^ 2 / 2) := by
      rw [← he]
      ring
    have h6 : (x - m) ^ 2 = (m - x) ^ 2 := by ring
    rw [he, h5] at h3
    rw [h6]
    linarith

/-- Third-order Taylor bound of `exp(−x)` around `m`, for `x, m ≥ 0`. -/
lemma taylor_three {x m : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m) :
    |exp (-x) - exp (-m) * (1 - (x - m) + (x - m) ^ 2 / 2)| ≤ |x - m| ^ 3 / 6 := by
  rcases le_total m x with h | h
  · have ht := sub_nonneg.2 h
    have h1 := expNeg_le_quadratic ht
    have h2 := cubic_le_expNeg ht
    have h3 : exp (-m) ≤ 1 := exp_le_one_iff.2 (by linarith)
    have hsplit : exp (-x) = exp (-m) * exp (-(x - m)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h4 := mul_le_mul_of_nonneg_left h1 (exp_pos (-m)).le
    have h5 := mul_le_mul_of_nonneg_left h2 (exp_pos (-m)).le
    have h6 := mul_le_of_le_one_left (show (0 : ℝ) ≤ (x - m) ^ 3 / 6 by positivity) h3
    rw [abs_of_nonneg ht, hsplit, abs_le]
    constructor <;> nlinarith [h4, h5, h6, (show (0 : ℝ) ≤ (x - m) ^ 3 by positivity)]
  · have ht := sub_nonneg.2 h
    have h1 := exp_le_of_third ht
    have h2 := quadratic_le_exp ht
    have he : exp (-m) * exp (m - x) = exp (-x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h4 := mul_le_mul_of_nonneg_left h1 (exp_pos (-m)).le
    have h5 := mul_le_mul_of_nonneg_left h2 (exp_pos (-m)).le
    have h6 := mul_le_of_le_one_left (show (0 : ℝ) ≤ (m - x) ^ 3 / 6 by positivity)
      (exp_le_one_iff.2 (show -x ≤ 0 by linarith))
    have h7 : exp (-m) * (1 + (m - x) + (m - x) ^ 2 / 2 + exp (m - x) * ((m - x) ^ 3 / 6)) =
        exp (-m) * (1 + (m - x) + (m - x) ^ 2 / 2) + exp (-x) * ((m - x) ^ 3 / 6) := by
      rw [← he]
      ring
    have h8 : exp (-m) * (1 - (x - m) + (x - m) ^ 2 / 2) =
        exp (-m) * (1 + (m - x) + (m - x) ^ 2 / 2) := by ring
    rw [he, h7] at h4
    rw [he] at h5
    have habs : |x - m| = m - x := by rw [abs_sub_comm, abs_of_nonneg ht]
    rw [habs, h8, abs_le]
    constructor <;> linarith [(show (0 : ℝ) ≤ (m - x) ^ 3 / 6 by positivity)]

/-! ### The annual tail measure and its truncation -/

/-- `exp(−a)` for `a ∈ [0, ∞]`. -/
noncomputable def expNegE (a : ℝ≥0∞) : ℝ := if a = ∞ then 0 else exp (-a.toReal)

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The annual tail measure `Σ_j a_j w_j`. -/
noncomputable def annual (a : ι → ℝ≥0) (w : ι → Ω → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ := ∑ j, a j * w j ω

/-- The annual tail measure with each daily term truncated at `c`. -/
noncomputable def truncated (a : ι → ℝ≥0) (w : ι → Ω → ℝ≥0∞) (c : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ j, (a j : ℝ) * (min (w j ω) c).toReal

variable {a : ι → ℝ≥0} {w : ι → Ω → ℝ≥0∞} {c : ℝ≥0}

omit [MeasurableSpace Ω] in
lemma truncated_nonneg (ω : Ω) : 0 ≤ truncated a w c ω :=
  Finset.sum_nonneg fun j _ => mul_nonneg (a j).coe_nonneg ENNReal.toReal_nonneg

omit [MeasurableSpace Ω] in
lemma truncated_le (ω : Ω) : truncated a w c ω ≤ ∑ j, (a j : ℝ) * c :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono ENNReal.coe_ne_top (min_le_right _ _)) (a j).coe_nonneg

lemma measurable_truncated (hw : ∀ j, Measurable (w j)) : Measurable (truncated a w c) :=
  Finset.measurable_sum _ fun j _ =>
    (((hw j).min measurable_const).ennreal_toReal).const_mul _

lemma measurable_expNegE_annual (hw : ∀ j, Measurable (w j)) :
    Measurable fun ω => expNegE (annual a w ω) := by
  have hA : Measurable (annual a w) :=
    Finset.measurable_sum _ fun j _ => (hw j).const_mul _
  exact Measurable.ite (hA (measurableSet_singleton ∞)) measurable_const
    hA.ennreal_toReal.neg.exp

omit [MeasurableSpace Ω] in
/-- Truncating lowers the annual measure, so `exp(−A) ≤ exp(−A_c)`. -/
lemma expNegE_annual_le (ω : Ω) : expNegE (annual a w ω) ≤ exp (-truncated a w c ω) := by
  unfold expNegE
  split_ifs with h
  · exact (exp_pos _).le
  refine exp_le_exp.2 (neg_le_neg ?_)
  have hfin : ∀ j ∈ Finset.univ, (a j : ℝ≥0∞) * w j ω ≠ ∞ := fun j _ =>
    (ENNReal.sum_ne_top.1 h) j (Finset.mem_univ j)
  unfold annual truncated
  rw [ENNReal.toReal_sum hfin]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
  by_cases ha : a j = 0
  · simp [ha]
  have hwj : w j ω ≠ ∞ := by
    intro htop
    exact hfin j hj (by rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.2 ha)])
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hwj (min_le_left _ _)) (a j).coe_nonneg

omit [MeasurableSpace Ω] in
/-- Without exceeding the truncation level, `A = A_c`. -/
lemma expNegE_annual_eq {ω : Ω} (h : ∀ j, w j ω ≤ c) :
    expNegE (annual a w ω) = exp (-truncated a w c ω) := by
  have hA : annual a w ω = ∑ j, (a j : ℝ≥0∞) * w j ω := rfl
  have hfin : ∀ j ∈ Finset.univ, (a j : ℝ≥0∞) * w j ω ≠ ∞ := fun j _ =>
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ne_top_of_le_ne_top ENNReal.coe_ne_top (h j))
  have hne : annual a w ω ≠ ∞ := by
    rw [hA]
    exact ENNReal.sum_ne_top.2 hfin
  have heq : (annual a w ω).toReal = truncated a w c ω := by
    rw [hA, ENNReal.toReal_sum hfin]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, min_eq_left (h j)]
  rw [expNegE, ite_eq_right hne, heq]

/-! ### Moment bounds -/

/-- The marginal distribution `G = E[exp(−A)]`. -/
noncomputable def marginal (P : Measure Ω) (a : ι → ℝ≥0) (w : ι → Ω → ℝ≥0∞) : ℝ :=
  ∫ ω, expNegE (annual a w ω) ∂P

/-- The probability that some daily term exceeds `c`. -/
noncomputable def excess (P : Measure Ω) (w : ι → Ω → ℝ≥0∞) (c : ℝ≥0) : ℝ :=
  P.real {ω | ∃ j, (c : ℝ≥0∞) < w j ω}

variable (P a w c) in
/-- The mean of the truncated annual measure. -/
noncomputable def meanTr : ℝ := ∫ ω, truncated a w c ω ∂P

variable (P a w c) in
/-- The variance of the truncated annual measure. -/
noncomputable def varTr : ℝ := ∫ ω, (truncated a w c ω - meanTr P a w c) ^ 2 ∂P

lemma integrable_of_bounded {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ ω, |f ω| ≤ C) :
    Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun ω => h ω)

lemma integrable_truncated (hw : ∀ j, Measurable (w j)) : Integrable (truncated a w c) P :=
  integrable_of_bounded (measurable_truncated hw) (∑ j, (a j : ℝ) * c) fun ω => by
    rw [abs_of_nonneg (truncated_nonneg ω)]
    exact truncated_le ω

lemma integrable_exp_truncated (hw : ∀ j, Measurable (w j)) :
    Integrable (fun ω => exp (-truncated a w c ω)) P :=
  integrable_of_bounded (measurable_truncated hw).neg.exp 1 fun ω => by
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.2 (neg_nonpos.2 (truncated_nonneg ω))

lemma integrable_expNegE_annual (hw : ∀ j, Measurable (w j)) :
    Integrable (fun ω => expNegE (annual a w ω)) P :=
  integrable_of_bounded (measurable_expNegE_annual hw) 1 fun ω => by
    unfold expNegE
    split_ifs
    · simp
    · rw [abs_of_pos (exp_pos _)]
      exact exp_le_one_iff.2 (neg_nonpos.2 ENNReal.toReal_nonneg)

lemma integrable_pow_dev (hw : ∀ j, Measurable (w j)) (m : ℝ) (n : ℕ) :
    Integrable (fun ω => |truncated a w c ω - m| ^ n) P := by
  refine integrable_of_bounded (((measurable_truncated hw).sub_const m).norm.pow_const n)
    ((∑ j, (a j : ℝ) * c + |m|) ^ n) fun ω => ?_
  rw [abs_of_nonneg (by positivity)]
  refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) n
  rw [abs_of_nonneg (truncated_nonneg ω)]
  exact add_le_add (truncated_le ω) le_rfl

/-- The cost of the truncation: `0 ≤ E[exp(−A_c)] − G ≤ δ`. -/
lemma truncation_error (hw : ∀ j, Measurable (w j)) :
    0 ≤ (∫ ω, exp (-truncated a w c ω) ∂P) - marginal P a w ∧
      (∫ ω, exp (-truncated a w c ω) ∂P) - marginal P a w ≤ excess P w c := by
  have hS : MeasurableSet {ω | ∃ j, (c : ℝ≥0∞) < w j ω} := by
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun j => measurableSet_lt measurable_const (hw j)
  have h1 := integrable_exp_truncated (P := P) (a := a) (c := c) hw
  have h2 := integrable_expNegE_annual (P := P) (a := a) hw
  unfold marginal excess
  rw [← integral_sub h1 h2]
  refine ⟨integral_nonneg fun ω => sub_nonneg.2 (expNegE_annual_le ω), ?_⟩
  rw [← integral_indicator_one hS]
  refine integral_mono (h1.sub h2) ((integrable_const 1).indicator hS) fun ω => ?_
  by_cases h : ∃ j, (c : ℝ≥0∞) < w j ω
  · rw [indicator_of_mem (show ω ∈ {ω | ∃ j, (c : ℝ≥0∞) < w j ω} from h)]
    have he : exp (-truncated a w c ω) ≤ 1 :=
      exp_le_one_iff.2 (neg_nonpos.2 (truncated_nonneg ω))
    have h0 : 0 ≤ expNegE (annual a w ω) := by
      unfold expNegE
      split_ifs
      exacts [le_rfl, (exp_pos _).le]
    simp only [Pi.one_apply]
    linarith
  · rw [indicator_of_notMem (show ω ∉ {ω | ∃ j, (c : ℝ≥0∞) < w j ω} from h)]
    have h' : ∀ j, w j ω ≤ c := fun j => not_lt.1 (not_exists.1 h j)
    rw [expNegE_annual_eq h', sub_self]

lemma integral_linear (hw : ∀ j, Measurable (w j)) (k : ℝ) :
    ∫ ω, k * (1 - (truncated a w c ω - meanTr P a w c)) ∂P = k := by
  have hi := integrable_truncated (P := P) (a := a) (c := c) hw
  have h0 : ∫ ω, (truncated a w c ω - meanTr P a w c) ∂P = 0 := by
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
    exact sub_self _
  have hd : Integrable (fun ω => truncated a w c ω - meanTr P a w c) P :=
    hi.sub (integrable_const _)
  rw [integral_const_mul, integral_sub (integrable_const _) hd, h0, integral_const,
    probReal_univ, one_smul, sub_zero, mul_one]

omit [IsProbabilityMeasure P] in
lemma meanTr_nonneg : 0 ≤ meanTr P a w c :=
  integral_nonneg fun ω => truncated_nonneg ω

/-- `exp(−m) − δ ≤ G ≤ exp(−m) + V/2`. -/
theorem moment_bounds (hw : ∀ j, Measurable (w j)) :
    exp (-meanTr P a w c) - excess P w c ≤ marginal P a w ∧
      marginal P a w ≤ exp (-meanTr P a w c) + varTr P a w c / 2 := by
  set m := meanTr P a w c with hm
  have hm0 : 0 ≤ m := meanTr_nonneg
  have htr := truncation_error (P := P) (a := a) (c := c) hw
  have hi := integrable_truncated (P := P) (a := a) (c := c) hw
  have he := integrable_exp_truncated (P := P) (a := a) (c := c) hw
  have hlin : Integrable (fun ω => exp (-m) * (1 - (truncated a w c ω - m))) P :=
    ((integrable_const 1).sub (hi.sub (integrable_const m))).const_mul _
  have hsq : Integrable (fun ω => (truncated a w c ω - m) ^ 2 / 2) P := by
    have h := (integrable_pow_dev (P := P) (a := a) (c := c) hw m 2).div_const 2
    simpa only [sq_abs] using h
  have hlow : exp (-m) ≤ ∫ ω, exp (-truncated a w c ω) ∂P := by
    have h := integral_mono hlin he fun ω => (taylor_two (truncated_nonneg ω) hm0).1
    rwa [hm, integral_linear hw, ← hm] at h
  have hup : ∫ ω, exp (-truncated a w c ω) ∂P ≤ exp (-m) + varTr P a w c / 2 := by
    have h := integral_mono (g := fun ω => exp (-m) * (1 - (truncated a w c ω - m)) +
        (truncated a w c ω - m) ^ 2 / 2) he (hlin.add hsq)
      fun ω => (taylor_two (truncated_nonneg ω) hm0).2
    rw [integral_add hlin hsq, integral_div] at h
    rwa [hm, integral_linear hw, ← hm] at h
  constructor <;> linarith [htr.1, htr.2]

/-- `|G − exp(−m)(1 + V/2)| ≤ E|A_c − m|³/6 + δ`. -/
theorem moment_approx (hw : ∀ j, Measurable (w j)) :
    |marginal P a w - exp (-meanTr P a w c) * (1 + varTr P a w c / 2)| ≤
      (∫ ω, |truncated a w c ω - meanTr P a w c| ^ 3 ∂P) / 6 + excess P w c := by
  set m := meanTr P a w c with hm
  have hm0 : 0 ≤ m := meanTr_nonneg
  have htr := truncation_error (P := P) (a := a) (c := c) hw
  have hi := integrable_truncated (P := P) (a := a) (c := c) hw
  have he := integrable_exp_truncated (P := P) (a := a) (c := c) hw
  have hlin : Integrable (fun ω => exp (-m) * (1 - (truncated a w c ω - m))) P :=
    ((integrable_const 1).sub (hi.sub (integrable_const m))).const_mul _
  have hsq : Integrable (fun ω => exp (-m) * ((truncated a w c ω - m) ^ 2 / 2)) P := by
    have h := (integrable_pow_dev (P := P) (a := a) (c := c) hw m 2).div_const 2
    exact (by simpa only [sq_abs] using h :
      Integrable (fun ω => (truncated a w c ω - m) ^ 2 / 2) P).const_mul _
  have hquad : ∫ ω, exp (-m) * (1 - (truncated a w c ω - m) +
      (truncated a w c ω - m) ^ 2 / 2) ∂P = exp (-m) * (1 + varTr P a w c / 2) := by
    simp_rw [mul_add (exp (-m)) (1 - _)]
    rw [integral_add hlin hsq, integral_const_mul (exp (-m)) fun ω =>
      (truncated a w c ω - m) ^ 2 / 2, integral_div]
    rw [hm, integral_linear hw, ← hm, varTr, ← hm]
    ring
  have hq : Integrable (fun ω => exp (-m) * (1 - (truncated a w c ω - m) +
      (truncated a w c ω - m) ^ 2 / 2)) P := by
    simp_rw [mul_add (exp (-m)) (1 - _)]
    exact hlin.add hsq
  have h3 : |(∫ ω, exp (-truncated a w c ω) ∂P) - exp (-m) * (1 + varTr P a w c / 2)| ≤
      (∫ ω, |truncated a w c ω - m| ^ 3 ∂P) / 6 := by
    rw [← hquad, ← integral_sub he hq, ← integral_div]
    exact (abs_integral_le_integral_abs).trans (integral_mono (he.sub hq).abs
      ((integrable_pow_dev hw m 3).div_const 6)
      fun ω => taylor_three (truncated_nonneg ω) hm0)
  rw [abs_le] at h3 ⊢
  constructor <;> linarith [htr.1, htr.2, h3.1, h3.2]

/-! ### The return level -/

/-- The smallest `z ≥ u` with `p ≤ F z`; `∞` if there is none. -/
noncomputable def level (F : ℝ → ℝ) (u p : ℝ) : EReal :=
  sInf ((fun z : ℝ => (z : EReal)) '' {z | u ≤ z ∧ p ≤ F z})

/-- Bounds on the distribution give bounds on the level, in reverse order. -/
theorem level_bounds {G lower upper : ℝ → ℝ} (hl : ∀ z, lower z ≤ G z)
    (hu : ∀ z, G z ≤ upper z) (u p : ℝ) :
    level upper u p ≤ level G u p ∧ level G u p ≤ level lower u p :=
  ⟨sInf_le_sInf (image_mono fun z hz => ⟨hz.1, hz.2.trans (hu z)⟩),
    sInf_le_sInf (image_mono fun z hz => ⟨hz.1, hz.2.trans (hl z)⟩)⟩

/-- The return level of the marginal distribution lies between the levels of the two bounds. -/
theorem return_level_bounds {w : ℝ → ι → Ω → ℝ≥0∞} (hw : ∀ z j, Measurable (w z j))
    (c : ℝ≥0) (u p : ℝ) :
    level (fun z => exp (-meanTr P a (w z) c) + varTr P a (w z) c / 2) u p ≤
        level (fun z => marginal P a (w z)) u p ∧
      level (fun z => marginal P a (w z)) u p ≤
        level (fun z => exp (-meanTr P a (w z) c) - excess P (w z) c) u p :=
  level_bounds (fun z => (moment_bounds (hw z)).1) (fun z => (moment_bounds (hw z)).2) u p

end MomentLevel
end MargEVT
