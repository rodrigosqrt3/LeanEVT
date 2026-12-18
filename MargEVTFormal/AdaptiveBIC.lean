/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import MargEVTFormal.LassoKKT

/-!
# Smoothed penalty, adaptive weights and BIC selection

Elementary facts behind the penalized objective and BIC selection in the dissertation,
Chapter 3 (the KKT conditions and soft thresholding are in `LassoKKT`): bounds and derivative of
the smoothed penalty `s(θ) = √(θ² + ε)`; positivity, boundedness and monotonicity of the adaptive
weights `w = 1/max(|θ̃|, 10⁻⁴)`; a numerical uniform versus adaptive LASSO example; the score
and curvature of the Poisson log-likelihood `ℓ(β) = Nβ - D e^β`, whose Fisher information
`D e^β` is the expected count; bounds on `log 150` and `log 3650`; and the rule that adding a
parameter lowers the BIC iff the log-likelihood gain exceeds `log(m)/2`.

## Not formalized

The oracle property of the adaptive LASSO (Zou, 2006).
-/

open Real

namespace MargEVT
namespace AdaptiveBIC

/-! ## Smoothed penalty -/

/-- `s(θ) = √(θ² + ε)`. -/
noncomputable def smoothAbs (ε θ : ℝ) : ℝ := Real.sqrt (θ ^ 2 + ε)

variable {ε θ : ℝ}

theorem smooth_bounds (hε : 0 < ε) :
    |θ| ≤ smoothAbs ε θ ∧ smoothAbs ε θ ≤ |θ| + Real.sqrt ε := by
  unfold smoothAbs
  constructor
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  · rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h1 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
    have h2 : 0 ≤ |θ| * Real.sqrt ε := by positivity
    nlinarith [sq_abs θ]

theorem smooth_hasDerivAt (hε : 0 < ε) :
    HasDerivAt (smoothAbs ε) (θ / Real.sqrt (θ ^ 2 + ε)) θ := by
  have hpos : 0 < θ ^ 2 + ε := by positivity
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + ε) (2 * θ) θ := by
    simpa using (hasDerivAt_pow 2 θ).add_const ε
  have h2 := h1.sqrt hpos.ne'
  have hs : smoothAbs ε = fun y => Real.sqrt (y ^ 2 + ε) := rfl
  rw [hs]
  convert h2 using 1
  field_simp

theorem smooth_deriv_lt_one (hε : 0 < ε) : |θ / Real.sqrt (θ ^ 2 + ε)| < 1 := by
  have hpos : 0 < Real.sqrt (θ ^ 2 + ε) := Real.sqrt_pos.2 (by positivity)
  rw [abs_div, abs_of_pos hpos, div_lt_one hpos, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

theorem smooth_deriv_at_sqrt (hε : 0 < ε) :
    Real.sqrt ε / Real.sqrt (Real.sqrt ε ^ 2 + ε) = 1 / Real.sqrt 2 := by
  rw [Real.sq_sqrt hε.le, show ε + ε = 2 * ε by ring, Real.sqrt_mul (by norm_num)]
  have : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  field_simp

/-! ## Adaptive weights -/

/-- `w = 1/max(|θ̃|, 10⁻⁴)`. -/
noncomputable def weight (t : ℝ) : ℝ := 1 / max |t| 1e-4

theorem weight_pos (t : ℝ) : 0 < weight t := by
  unfold weight; positivity

theorem weight_le (t : ℝ) : weight t ≤ 1e4 := by
  unfold weight
  rw [div_le_iff₀ (by positivity)]
  have : (1e-4 : ℝ) ≤ max |t| 1e-4 := le_max_right _ _
  nlinarith

theorem weight_anti {s t : ℝ} (h : |s| ≤ |t|) : weight t ≤ weight s := by
  unfold weight
  apply one_div_le_one_div_of_le (by positivity)
  exact max_le_max h le_rfl

/-! ## Uniform versus adaptive example (soft thresholding from `LassoKKT`) -/

open LassoKKT in
theorem example_uniform : softThr 3 0.9 = 2.1 ∧ softThr 0.5 0.9 = 0 := by
  unfold softThr; norm_num

open LassoKKT in
theorem example_adaptive : softThr 3 (0.9 / 3) = 2.7 ∧ softThr 0.5 (0.9 / 0.5) = 0 := by
  unfold softThr; norm_num

/-! ## Poisson Fisher information and `log(m)` -/

theorem poisson_score (N D β : ℝ) :
    HasDerivAt (fun b => N * b - D * Real.exp b) (N - D * Real.exp β) β := by
  have h := ((hasDerivAt_id β).const_mul N).sub ((Real.hasDerivAt_exp β).const_mul D)
  simp only [id, mul_one] at h
  exact h

/-- The curvature of `ℓ` is `-D e^β`, so the information is `D e^β = E[N]`. -/
theorem poisson_curvature (N D β : ℝ) :
    HasDerivAt (fun b => N - D * Real.exp b) (-(D * Real.exp β)) β := by
  simpa using ((Real.hasDerivAt_exp β).const_mul D).const_sub N

theorem log_150 : 5 < Real.log 150 ∧ Real.log 150 < 5.02 := by
  have e1 := Real.exp_one_lt_d9
  have e0 := Real.exp_one_gt_d9
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [this]
    calc Real.exp 1 ^ 5 < (2.7182818286 : ℝ) ^ 5 :=
          pow_lt_pow_left₀ e1 (Real.exp_pos 1).le (by norm_num)
      _ < 150 := by norm_num
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h5 : Real.exp 5.02 = Real.exp 1 ^ 5 * Real.exp 0.02 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]; norm_num
    rw [h5]
    have hq : (1.02 : ℝ) ≤ Real.exp 0.02 := by
      have := Real.add_one_le_exp (0.02 : ℝ); linarith
    have hp : (2.7182818283 : ℝ) ^ 5 < Real.exp 1 ^ 5 :=
      pow_lt_pow_left₀ e0 (by norm_num) (by norm_num)
    calc (150 : ℝ) < (2.7182818283 : ℝ) ^ 5 * 1.02 := by norm_num
      _ ≤ Real.exp 1 ^ 5 * Real.exp 0.02 := by
          apply mul_le_mul hp.le hq (by norm_num) (by positivity)

theorem log_3650 : 8.2 < Real.log 3650 ∧ Real.log 3650 < 8.21 := by
  have e1 := Real.exp_one_lt_d9
  have e0 := Real.exp_one_gt_d9
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    -- `exp(8.2)^5 = e^41`.
    have h41 : Real.exp 8.2 ^ 5 = Real.exp 1 ^ 41 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; norm_num
    have hlt : Real.exp 8.2 ^ 5 < (3650 : ℝ) ^ 5 := by
      rw [h41]
      calc Real.exp 1 ^ 41 < (2.7182818286 : ℝ) ^ 41 :=
            pow_lt_pow_left₀ e1 (Real.exp_pos 1).le (by norm_num)
        _ < 3650 ^ 5 := by norm_num
    exact lt_of_pow_lt_pow_left₀ 5 (by norm_num) hlt
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h8 : Real.exp 8.21 = Real.exp 1 ^ 8 * Real.exp 0.21 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]; norm_num
    rw [h8]
    have hq : 1 + 0.21 + (0.21 : ℝ) ^ 2 / 2 ≤ Real.exp 0.21 :=
      Real.quadratic_le_exp_of_nonneg (by norm_num)
    have hp : (2.7182818283 : ℝ) ^ 8 < Real.exp 1 ^ 8 :=
      pow_lt_pow_left₀ e0 (by norm_num) (by norm_num)
    calc (3650 : ℝ) < (2.7182818283 : ℝ) ^ 8 * (1 + 0.21 + 0.21 ^ 2 / 2) := by norm_num
      _ ≤ Real.exp 1 ^ 8 * Real.exp 0.21 := by
          apply mul_le_mul hp.le hq (by norm_num) (by positivity)

/-! ## BIC rule -/

/-- `BIC = -2ℓ + k log m`. -/
noncomputable def bic (ℓ : ℝ) (k : ℕ) (m : ℝ) : ℝ := -2 * ℓ + k * Real.log m

/-- Adding a parameter lowers the BIC iff the log-likelihood gain exceeds `log(m)/2`. -/
theorem bic_add_param (ℓ ℓ' m : ℝ) (k : ℕ) :
    bic ℓ' (k + 1) m < bic ℓ k m ↔ Real.log m / 2 < ℓ' - ℓ := by
  unfold bic
  push_cast
  constructor <;> intro h <;> linarith

end AdaptiveBIC
end MargEVT
