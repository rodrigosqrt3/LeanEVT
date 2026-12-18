/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import Mathlib

/-!
# Variance of the mean of a stationary series over a finite horizon

For f_0, …, f_{J-1} with finite second moment and Cov(f_j, f_k) = σ² ρ(|j − k|),
ρ(0) = 1,

  Var((1/J) Σ_k f_k) = (σ²/J) [1 + 2 Σ_{h=1}^{J-1} (1 − h/J) ρ(h)]

(`var_mean_stationary`; the dissertation, Chapter 3). The variance of the sum is the sum
of all covariances (`variance_fun_sum'`), and `double_sum_toeplitz` counts the entries
of a J × J matrix depending only on |j − k|:
Σ_{j,k} c(|j − k|) = J c(0) + 2 Σ_{h=1}^{J-1} (J − h) c(h).

Only second-order stationarity is used; the series need not come from the VAR.
Indices run over 0, …, J − 1 instead of 1, …, J.
-/

open MeasureTheory ProbabilityTheory Finset

namespace MargEVT
namespace FiniteHorizonVar

/-- Reflection: `Σ_{j<J} c(J - j) = Σ_{h=1}^{J} c(h)`. -/
lemma sum_reflect (c : ℕ → ℝ) (J : ℕ) :
    ∑ j ∈ range J, c (J - j) = ∑ h ∈ Ico 1 (J + 1), c h := by
  refine Finset.sum_nbij' (fun j => J - j) (fun h => J - h) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_coe, Finset.coe_range, Finset.coe_Ico, Set.mem_Iio, Set.mem_Ico, mem_range, mem_Ico] at *
    omega
  · intro h hh
    simp only [Finset.mem_coe, Finset.coe_range, Finset.coe_Ico, Set.mem_Iio, Set.mem_Ico, mem_range, mem_Ico] at *
    omega
  · intro j hj
    simp only [Finset.mem_coe, Finset.coe_range, Finset.coe_Ico, Set.mem_Iio, Set.mem_Ico, mem_range, mem_Ico] at *
    omega
  · intro h hh
    simp only [Finset.mem_coe, Finset.coe_range, Finset.coe_Ico, Set.mem_Iio, Set.mem_Ico, mem_range, mem_Ico] at *
    omega
  · intro j _
    rfl

/-- Counting the diagonals of a Toeplitz matrix:
`Σ_{j,k<J} c(|j-k|) = J c(0) + 2 Σ_{h=1}^{J-1} (J - h) c(h)`. -/
theorem double_sum_toeplitz (c : ℕ → ℝ) (J : ℕ) :
    ∑ j ∈ range J, ∑ k ∈ range J, c (Nat.dist j k) =
      J * c 0 + 2 * ∑ h ∈ Ico 1 J, ((J : ℝ) - h) * c h := by
  induction J with
  | zero => simp
  | succ J ih =>
    rcases Nat.eq_zero_or_pos J with rfl | hJ
    · simp [Nat.dist]
    -- split off the last row and column
    have hcol : ∀ j ∈ range J, c (Nat.dist j J) = c (J - j) := by
      intro j hj
      simp only [Finset.mem_coe, Finset.coe_range, Finset.coe_Ico, Set.mem_Iio, Set.mem_Ico, mem_range, mem_Ico] at *
      congr 1
      unfold Nat.dist
      omega
    have hrow : ∀ k ∈ range J, c (Nat.dist J k) = c (J - k) := by
      intro k hk
      simp only [mem_range] at hk
      congr 1
      unfold Nat.dist
      omega
    have hsplit : ∑ j ∈ range (J + 1), ∑ k ∈ range (J + 1), c (Nat.dist j k) =
        (∑ j ∈ range J, ∑ k ∈ range J, c (Nat.dist j k)) +
          2 * (∑ j ∈ range J, c (J - j)) + c 0 := by
      rw [sum_range_succ]
      simp only [sum_range_succ]
      rw [sum_add_distrib, sum_congr rfl hcol, sum_congr rfl hrow]
      simp [Nat.dist]
      ring
    rw [hsplit, ih, sum_reflect, sum_Ico_succ_top (by omega : 1 ≤ J),
      sum_Ico_succ_top (by omega : 1 ≤ J)]
    have hw : ∑ h ∈ Ico 1 J, (((J + 1 : ℕ) : ℝ) - h) * c h =
        ∑ h ∈ Ico 1 J, ((J : ℝ) - h) * c h + ∑ h ∈ Ico 1 J, c h := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun h _ => ?_
      push_cast
      ring
    rw [hw]
    push_cast
    ring

/-- If `f_0, ..., f_{J-1}` are in `L²` with `Cov(f_j, f_k) = σ² ρ(|j - k|)` and
`ρ(0) = 1`, then `Var((1/J) Σ f_k) = (σ²/J) [1 + 2 Σ_{h=1}^{J-1} (1 - h/J) ρ(h)]`. -/
theorem var_mean_stationary {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (f : ℕ → Ω → ℝ) (J : ℕ) (hJ : 0 < J)
    (hf : ∀ k, MemLp (f k) 2 P) (σ2 : ℝ) (ρ : ℕ → ℝ)
    (hcov : ∀ j k, cov[f j, f k; P] = σ2 * ρ (Nat.dist j k)) (hρ0 : ρ 0 = 1) :
    Var[fun ω => (1 / (J : ℝ)) * ∑ k ∈ range J, f k ω; P] =
      σ2 / J * (1 + 2 * ∑ h ∈ Ico 1 J, (1 - (h : ℝ) / J) * ρ h) := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  rw [variance_const_mul, variance_fun_sum' (fun k _ => hf k)]
  simp only [hcov]
  rw [double_sum_toeplitz (fun h => σ2 * ρ h) J, hρ0]
  have hs : ∑ h ∈ Ico 1 J, ((J : ℝ) - h) * (σ2 * ρ h) =
      σ2 * J * ∑ h ∈ Ico 1 J, (1 - (h : ℝ) / J) * ρ h := by
    rw [mul_sum]
    refine sum_congr rfl fun h _ => ?_
    field_simp
  rw [hs]
  field_simp

end FiniteHorizonVar
end MargEVT

#print axioms MargEVT.FiniteHorizonVar.double_sum_toeplitz
#print axioms MargEVT.FiniteHorizonVar.var_mean_stationary
