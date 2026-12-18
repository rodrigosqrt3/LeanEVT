/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import Mathlib

/-!
# Stable VAR: geometric decay, stationary moments and stationary law

For the companion form `S_k = c + F S_{k-1} + E_k` with `ρ(F) < 1` (`ρ` the complex spectral
radius), `‖F^k‖ ≤ C r^k` for some `r < 1` and `(I - F)⁻¹ = Σ_k F^k`. Pathwise, the initial
state is forgotten geometrically; the stationary mean `(I - F)⁻¹ c` and the stationary
covariance `Σ∞ = Σ_k F^k Q (F^k)ᵀ` are the unique solutions of their fixed-point and Lyapunov
equations; after a finite burn-in the error is small but in general nonzero. With Gaussian
shocks, `N((I - F)⁻¹ c, Σ∞)` is invariant, and the law of an annual block does not depend on
the starting year. This is the proposition on the stationary law of the VAR in the
dissertation, Chapter 3. Here `Q` is the shock covariance of the companion form.

## Not formalized

* The passage from VAR(p) to companion form, and the equivalence between the root condition
  on `det(I - Σ Φ_i z^i)` and `ρ(F) < 1` (Lütkepohl, §2.1).
* That the mean and covariance of the random process follow the recursions proved here
  pathwise.
* That every invariant law, not only Gaussian ones, is `N((I - F)⁻¹ c, Σ∞)`.

The MA(∞) representation is in `VARMAInfinity` and `VARMAInfinityL2`, ergodicity in
`VARErgodic`, uniqueness of the stationary process in `VARUnique`, and Gaussianity in
`VARGaussian`.
-/

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix

namespace MargEVT
namespace VAR

/-! ## Geometric decay in a normed algebra -/

section Abstract

variable {A : Type*} [NormedRing A]

/-- `F` has geometric decay if `‖F^k‖ ≤ C r^k` for all `k`, for some `C ≥ 0` and
`0 ≤ r < 1`. -/
def GeomDecay (F : A) : Prop :=
  ∃ C r : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧ ∀ k : ℕ, ‖F ^ k‖ ≤ C * r ^ k

/-- In a complex Banach algebra, spectral radius `< 1` implies `‖a^k‖ ≤ C r^k` with `r < 1`.
Gelfand's formula gives `‖a^k‖ ≤ r^k` for `k ≥ N`; the finitely many `k < N` go into `C`. -/
theorem geomDecay_of_spectralRadius_lt_one {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] (a : B) (h : spectralRadius ℂ a < 1) : GeomDecay a := by
  obtain ⟨r, hr0, hρr, hr1⟩ := ENNReal.lt_iff_exists_real_btwn.1 h
  have hrpos : 0 < r := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le hρr)
  have hr1' : r < 1 := ENNReal.ofReal_lt_one.1 hr1
  have hev := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a).eventually
    (gt_mem_nhds hρr)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  set N' := max N 1 with hN'
  have hsum : 0 ≤ ∑ k ∈ Finset.range N', ‖a ^ k‖ / r ^ k :=
    Finset.sum_nonneg (fun k _ => div_nonneg (norm_nonneg _) (pow_nonneg hr0 _))
  refine ⟨1 + ∑ k ∈ Finset.range N', ‖a ^ k‖ / r ^ k, r, by linarith, hr0, hr1', fun k => ?_⟩
  have hrk : 0 < r ^ k := pow_pos hrpos k
  rcases lt_or_ge k N' with hk | hk
  · -- finitely many initial terms: absorbed into the constant
    have h1 : ‖a ^ k‖ / r ^ k ≤ 1 + ∑ k ∈ Finset.range N', ‖a ^ k‖ / r ^ k := by
      have := Finset.single_le_sum (f := fun k => ‖a ^ k‖ / r ^ k)
        (fun i _ => div_nonneg (norm_nonneg _) (pow_nonneg hr0 _)) (Finset.mem_range.2 hk)
      linarith
    rwa [div_le_iff₀ hrk] at h1
  · -- from N on, Gelfand gives ‖a^k‖ ≤ r^k
    have hkN : N ≤ k := le_trans (le_max_left _ _) hk
    have hk1 : k ≠ 0 := by
      have := le_trans (le_max_right N 1) hk
      omega
    have h3 : ‖a ^ k‖ ^ (1 / (k : ℝ)) < r := (ENNReal.ofReal_lt_ofReal_iff hrpos).1 (hN k hkN)
    have h4 : ‖a ^ k‖ ≤ r ^ k := by
      have h5 := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) h3.le k
      rwa [one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) hk1] at h5
    calc ‖a ^ k‖ ≤ r ^ k := h4
      _ ≤ (1 + ∑ k ∈ Finset.range N', ‖a ^ k‖ / r ^ k) * r ^ k :=
        le_mul_of_one_le_left hrk.le (by linarith)

variable {F : A}

/-- With geometric decay, `F^k → 0`. -/
theorem GeomDecay.tendsto_pow_zero (h : GeomDecay F) :
    Tendsto (fun k : ℕ => F ^ k) atTop (𝓝 0) := by
  obtain ⟨C, r, -, hr0, hr1, hb⟩ := h
  have : Tendsto (fun k : ℕ => C * r ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul C
  exact squeeze_zero_norm hb this

/-- `Σ ‖F^k‖ < ∞`, by comparison with a geometric series. -/
theorem GeomDecay.summable_norm (h : GeomDecay F) : Summable (fun k : ℕ => ‖F ^ k‖) := by
  obtain ⟨C, r, -, hr0, hr1, hb⟩ := h
  exact Summable.of_nonneg_of_le (fun k => norm_nonneg _) hb
    ((summable_geometric_of_lt_one hr0 hr1).mul_left C)

variable [CompleteSpace A]

/-- The Neumann series `Σ_k F^k` converges. -/
theorem GeomDecay.summable (h : GeomDecay F) : Summable (fun k : ℕ => F ^ k) :=
  h.summable_norm.of_norm

/-- `(1 - F) · Σ F^k = 1`. -/
theorem GeomDecay.one_sub_mul_tsum (h : GeomDecay F) :
    (1 - F) * ∑' k : ℕ, F ^ k = 1 := by
  have hs := h.summable
  have e1 : ∑' k : ℕ, F ^ k = 1 + ∑' k : ℕ, F ^ (k + 1) := by
    rw [hs.tsum_eq_zero_add, pow_zero]
  have e2 : F * ∑' k : ℕ, F ^ k = ∑' k : ℕ, F ^ (k + 1) := by
    rw [← hs.tsum_mul_left F]
    simp only [pow_succ']
  rw [sub_mul, one_mul, e2]
  nth_rewrite 1 [e1]
  abel

/-- `(Σ F^k) · (1 - F) = 1`. -/
theorem GeomDecay.tsum_mul_one_sub (h : GeomDecay F) :
    (∑' k : ℕ, F ^ k) * (1 - F) = 1 := by
  have hs := h.summable
  have e1 : ∑' k : ℕ, F ^ k = 1 + ∑' k : ℕ, F ^ (k + 1) := by
    rw [hs.tsum_eq_zero_add, pow_zero]
  have e2 : (∑' k : ℕ, F ^ k) * F = ∑' k : ℕ, F ^ (k + 1) := by
    rw [← hs.tsum_mul_right F]
    simp only [pow_succ]
  rw [mul_sub, mul_one, e2]
  nth_rewrite 1 [e1]
  abel

end Abstract

/-! ## Real matrices and the complex spectral radius -/

section Matrices

open scoped Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Real matrices with the `ℓ∞` operator norm form a complete space. -/
theorem completeSpace_matrix_real : CompleteSpace (Matrix n n ℝ) :=
  FiniteDimensional.completeSpace ℝ _

attribute [local instance] completeSpace_matrix_real

/-- The spectral radius `ρ(F)` of a real matrix, taken over `ℂ`: the largest modulus of a
complex eigenvalue of `F`. Over `ℝ` only the real eigenvalues would be seen. -/
noncomputable def rho (F : Matrix n n ℝ) : ℝ≥0∞ :=
  spectralRadius ℂ (Complex.ofRealHom.mapMatrix F)

/-- Viewing a real matrix as a complex matrix preserves the `ℓ∞` operator norm. -/
theorem norm_mapMatrix_ofReal (M : Matrix n n ℝ) :
    ‖Complex.ofRealHom.mapMatrix M‖ = ‖M‖ := by
  rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
  simp [Complex.nnNorm_real]

/-- If `ρ(F) < 1`, there are `C ≥ 0` and `0 ≤ r < 1` with `‖F^k‖ ≤ C r^k` for all `k`. -/
theorem geomDecay_of_rho_lt_one (F : Matrix n n ℝ) (h : rho F < 1) : GeomDecay F := by
  have : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.completeSpace ℂ _
  obtain ⟨C, r, hC, hr0, hr1, hb⟩ :=
    geomDecay_of_spectralRadius_lt_one (Complex.ofRealHom.mapMatrix F) h
  refine ⟨C, r, hC, hr0, hr1, fun k => ?_⟩
  rw [← norm_mapMatrix_ofReal, map_pow]
  exact hb k

/-- `I - F` is invertible and `(I - F)⁻¹ = Σ_{k ≥ 0} F^k`. -/
theorem inv_one_sub_eq_tsum {F : Matrix n n ℝ} (h : GeomDecay F) :
    (1 - F)⁻¹ = ∑' k : ℕ, F ^ k :=
  Matrix.inv_eq_right_inv h.one_sub_mul_tsum

/-- Matrix versions, stated with the default topology on `Matrix`; the proofs are the
abstract ones up to definitional equality. -/
theorem one_sub_mul_tsum' {F : Matrix n n ℝ} (h : GeomDecay F) :
    (1 - F) * ∑' k : ℕ, F ^ k = 1 := h.one_sub_mul_tsum

theorem tsum_mul_one_sub' {F : Matrix n n ℝ} (h : GeomDecay F) :
    (∑' k : ℕ, F ^ k) * (1 - F) = 1 := h.tsum_mul_one_sub

/-- Summary of the consequences of `ρ(F) < 1` above. -/
theorem neumann_of_rho_lt_one {F : Matrix n n ℝ} (h : rho F < 1) :
    (∃ C r : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧ ∀ k : ℕ, ‖F ^ k‖ ≤ C * r ^ k) ∧
    Summable (fun k : ℕ => F ^ k) ∧
    (1 - F) * (∑' k : ℕ, F ^ k) = 1 ∧ (∑' k : ℕ, F ^ k) * (1 - F) = 1 ∧
    (1 - F)⁻¹ = ∑' k : ℕ, F ^ k := by
  have hg := geomDecay_of_rho_lt_one F h
  exact ⟨hg, hg.summable, hg.one_sub_mul_tsum, hg.tsum_mul_one_sub, inv_one_sub_eq_tsum hg⟩

/-! ## The recursion `S_t = c + F S_{t-1} + E_t` -/

/-- The companion-form path from `x₀` with intercept `c` and a fixed shock sequence
`E 1, E 2, ...`. -/
def path (F : Matrix n n ℝ) (c : n → ℝ) (E : ℕ → n → ℝ) (x₀ : n → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | t + 1 => c + F *ᵥ path F c E x₀ t + E (t + 1)

variable {F : Matrix n n ℝ} {c : n → ℝ} {E : ℕ → n → ℝ}

/-- Backward iteration: `S_t = F^t S_0 + Σ_{k<t} F^k (c + E_{t-k})`. -/
theorem path_eq (x₀ : n → ℝ) (t : ℕ) :
    path F c E x₀ t = (F ^ t) *ᵥ x₀ +
      ∑ k ∈ Finset.range t, (F ^ k) *ᵥ (c + E (t - k)) := by
  induction t with
  | zero => simp [path]
  | succ t ih =>
    rw [path, ih, Finset.sum_range_succ']
    simp only [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_mulVec, ← pow_succ',
      pow_zero, Matrix.one_mulVec, Nat.add_sub_add_right, Nat.sub_zero]
    abel

/-- Two paths with the same shocks differ by exactly `F^t (x₀ - y₀)`. -/
theorem path_sub (x₀ y₀ : n → ℝ) (t : ℕ) :
    path F c E x₀ t - path F c E y₀ t = (F ^ t) *ᵥ (x₀ - y₀) := by
  rw [path_eq, path_eq, Matrix.mulVec_sub]
  abel

/-- `‖S_t - S'_t‖ ≤ C r^t ‖x₀ - y₀‖`. -/
theorem norm_path_sub_le {C r : ℝ} (hb : ∀ k : ℕ, ‖F ^ k‖ ≤ C * r ^ k)
    (x₀ y₀ : n → ℝ) (t : ℕ) :
    ‖path F c E x₀ t - path F c E y₀ t‖ ≤ C * r ^ t * ‖x₀ - y₀‖ := by
  rw [path_sub]
  exact (Matrix.linfty_opNorm_mulVec _ _).trans
    (mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _))

/-- Under geometric decay, the difference between two paths with the same shocks tends
to zero. -/
theorem tendsto_path_sub (h : GeomDecay F) (x₀ y₀ : n → ℝ) :
    Tendsto (fun t => path F c E x₀ t - path F c E y₀ t) atTop (𝓝 0) := by
  obtain ⟨C, r, -, hr0, hr1, hb⟩ := h
  refine squeeze_zero_norm (fun t => norm_path_sub_le hb x₀ y₀ t) ?_
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul C).mul_const
    ‖x₀ - y₀‖

/-- The stationary mean `m = (I - F)⁻¹ c` satisfies `m = c + F m`. -/
theorem stationary_mean_fixed (h : GeomDecay F) (c : n → ℝ) :
    (1 - F)⁻¹ *ᵥ c = c + F *ᵥ ((1 - F)⁻¹ *ᵥ c) := by
  have key : (1 - F) *ᵥ ((1 - F)⁻¹ *ᵥ c) = c := by
    rw [inv_one_sub_eq_tsum h, Matrix.mulVec_mulVec, one_sub_mul_tsum' h, Matrix.one_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at key
  exact eq_add_of_sub_eq key

/-- If `m = c + F m`, then `m = (I - F)⁻¹ c`. -/
theorem stationary_mean_unique (h : GeomDecay F) {c m : n → ℝ} (hm : m = c + F *ᵥ m) :
    m = (1 - F)⁻¹ *ᵥ c := by
  have h1 : (1 - F) *ᵥ m = c := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    exact sub_eq_of_eq_add hm
  rw [← h1, Matrix.mulVec_mulVec, inv_one_sub_eq_tsum h, tsum_mul_one_sub' h, Matrix.one_mulVec]

/-- Without shocks, the path started at the stationary mean stays there. -/
theorem path_stationary_mean (h : GeomDecay F) (c : n → ℝ) (t : ℕ) :
    path F c 0 ((1 - F)⁻¹ *ᵥ c) t = (1 - F)⁻¹ *ᵥ c := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [path, ih, Pi.zero_apply, add_zero, ← stationary_mean_fixed h c]

/-- The mean `m_t = E[S_t]` follows the recursion with zero shocks; from any `m₀`,
`m_t → (I - F)⁻¹ c`. -/
theorem mean_tendsto (h : GeomDecay F) (c m₀ : n → ℝ) :
    Tendsto (fun t => path F c 0 m₀ t) atTop (𝓝 ((1 - F)⁻¹ *ᵥ c)) := by
  have h1 := tendsto_path_sub (c := c) (E := 0) h m₀ ((1 - F)⁻¹ *ᵥ c)
  simp_rw [path_stationary_mean h c] at h1
  have h2 := h1.add_const ((1 - F)⁻¹ *ᵥ c)
  rw [zero_add] at h2
  exact h2.congr (fun t => sub_add_cancel _ _)

/-! ### Finite burn-in, pathwise -/

/-- If `y₀` is drawn from the stationary law and the chain starts at `x₀` with the same
shocks, after `b` steps the difference is exactly `F^b (x₀ - y₀)`. -/
theorem burnin_mean_exact (x₀ y₀ : n → ℝ) (b : ℕ) :
    path F c E x₀ b = path F c E y₀ b + (F ^ b) *ᵥ (x₀ - y₀) := by
  rw [← path_sub]
  abel

/-- The error after `b` burn-in steps is at most `C r^b ‖x₀ - y₀‖`. -/
theorem burnin_mean_bound {C r : ℝ} (hb : ∀ k : ℕ, ‖F ^ k‖ ≤ C * r ^ k)
    (x₀ y₀ : n → ℝ) (b : ℕ) :
    ‖path F c E x₀ b - path F c E y₀ b‖ ≤ ‖F ^ b‖ * ‖x₀ - y₀‖ ∧
    ‖path F c E x₀ b - path F c E y₀ b‖ ≤ C * r ^ b * ‖x₀ - y₀‖ := by
  refine ⟨?_, norm_path_sub_le hb x₀ y₀ b⟩
  rw [path_sub]
  exact Matrix.linfty_opNorm_mulVec _ _

/-- A finite burn-in does not reach the stationary law exactly: with `F = (1/2) I` and
`x₀ ≠ y₀`, the difference after `b` steps is `(1/2)^b (x₀ - y₀) ≠ 0`. -/
theorem burnin_not_exact_example (c : n → ℝ) (E : ℕ → n → ℝ) {x₀ y₀ : n → ℝ}
    (hxy : x₀ ≠ y₀) (b : ℕ) :
    path ((1 / 2 : ℝ) • (1 : Matrix n n ℝ)) c E x₀ b ≠
      path ((1 / 2 : ℝ) • (1 : Matrix n n ℝ)) c E y₀ b := by
  intro heq
  have h0 := path_sub (F := (1 / 2 : ℝ) • (1 : Matrix n n ℝ)) (c := c) (E := E) x₀ y₀ b
  rw [heq, sub_self, smul_pow, one_pow, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
  have hne : x₀ - y₀ ≠ 0 := sub_ne_zero.2 hxy
  have hpos : ((1 / 2 : ℝ) ^ b) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact hne (smul_eq_zero.1 h0.symm |>.resolve_left hpos)

/-! ## Second moments and the Lyapunov equation -/

omit [DecidableEq n] in
/-- `‖Mᵀ‖ ≤ d ‖M‖` with `d` the dimension. The `ℓ∞` operator norm (maximum row sum) is not
preserved by transposition, but each column sum is at most the sum of all rows. -/
theorem nnNorm_transpose_le (M : Matrix n n ℝ) :
    ‖Mᵀ‖₊ ≤ (Fintype.card n : ℝ≥0) * ‖M‖₊ := by
  rw [Matrix.linfty_opNNNorm_def, Matrix.linfty_opNNNorm_def]
  refine Finset.sup_le fun i _ => ?_
  simp only [Matrix.transpose_apply]
  calc ∑ j, ‖M j i‖₊ ≤ ∑ j, ∑ k, ‖M j k‖₊ :=
        Finset.sum_le_sum fun j _ =>
          Finset.single_le_sum (f := fun k => ‖M j k‖₊) (fun _ _ => by positivity)
            (Finset.mem_univ i)
    _ ≤ ∑ _j : n, (Finset.univ.sup fun r => ∑ k, ‖M r k‖₊) :=
        Finset.sum_le_sum fun j _ =>
          Finset.le_sup (f := fun r => ∑ k, ‖M r k‖₊) (Finset.mem_univ j)
    _ = (Fintype.card n : ℝ≥0) * (Finset.univ.sup fun r => ∑ k, ‖M r k‖₊) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- There is `K ≥ 0` with `‖Mᵀ‖ ≤ K ‖M‖` for every matrix `M`. -/
theorem exists_transpose_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M : Matrix n n ℝ, ‖Mᵀ‖ ≤ K * ‖M‖ := by
  refine ⟨Fintype.card n, by positivity, fun M => ?_⟩
  have h := NNReal.coe_le_coe.2 (nnNorm_transpose_le M)
  simpa using h

/-- The term `F^k Q (F^k)ᵀ` of the stationary covariance series. -/
def covTerm (F Q : Matrix n n ℝ) (k : ℕ) : Matrix n n ℝ := F ^ k * Q * (F ^ k)ᵀ

/-- `‖F^k D (F^k)ᵀ‖ ≤ K C² ‖D‖ (r²)^k`. -/
theorem norm_covTerm_le {C r K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ M : Matrix n n ℝ, ‖Mᵀ‖ ≤ K * ‖M‖)
    (hb : ∀ k : ℕ, ‖F ^ k‖ ≤ C * r ^ k) (D : Matrix n n ℝ) (k : ℕ) :
    ‖covTerm F D k‖ ≤ (K * ‖D‖ * C ^ 2) * (r ^ 2) ^ k := by
  have hnk := norm_nonneg (F ^ k)
  have h1 : ‖covTerm F D k‖ ≤ ‖F ^ k‖ * ‖D‖ * (K * ‖F ^ k‖) := by
    unfold covTerm
    calc ‖F ^ k * D * (F ^ k)ᵀ‖ ≤ ‖F ^ k * D‖ * ‖(F ^ k)ᵀ‖ := norm_mul_le _ _
      _ ≤ (‖F ^ k‖ * ‖D‖) * (K * ‖F ^ k‖) :=
        mul_le_mul (norm_mul_le _ _) (hK _) (norm_nonneg _)
          (mul_nonneg hnk (norm_nonneg _))
  have h2 : ‖F ^ k‖ ^ 2 ≤ (C * r ^ k) ^ 2 := pow_le_pow_left₀ hnk (hb k) 2
  have h3 : ‖F ^ k‖ * ‖D‖ * (K * ‖F ^ k‖) = (K * ‖D‖) * ‖F ^ k‖ ^ 2 := by ring
  have h4 : (K * ‖D‖ * C ^ 2) * (r ^ 2) ^ k = (K * ‖D‖) * (C * r ^ k) ^ 2 := by ring
  rw [h3] at h1
  rw [h4]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hK0 (norm_nonneg _)))

/-- `F^k D (F^k)ᵀ → 0` for every `D`. -/
theorem tendsto_covTerm (h : GeomDecay F) (D : Matrix n n ℝ) :
    Tendsto (covTerm F D) atTop (𝓝 0) := by
  obtain ⟨C, r, -, hr0, hr1, hb⟩ := h
  obtain ⟨K, hK0, hK⟩ := exists_transpose_bound (n := n)
  have hr2 : r ^ 2 < 1 := by nlinarith
  have : Tendsto (fun k : ℕ => (K * ‖D‖ * C ^ 2) * (r ^ 2) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr2).const_mul
      (K * ‖D‖ * C ^ 2)
  exact squeeze_zero_norm (norm_covTerm_le hK0 hK hb D) this

/-- The series `Σ_k F^k Q (F^k)ᵀ` converges absolutely. -/
theorem summable_covTerm (h : GeomDecay F) (Q : Matrix n n ℝ) :
    Summable (covTerm F Q) := by
  obtain ⟨C, r, -, hr0, hr1, hb⟩ := h
  obtain ⟨K, hK0, hK⟩ := exists_transpose_bound (n := n)
  have hr2 : r ^ 2 < 1 := by nlinarith
  refine Summable.of_norm ?_
  exact Summable.of_nonneg_of_le (fun k => norm_nonneg _) (norm_covTerm_le hK0 hK hb Q)
    ((summable_geometric_of_lt_one (by positivity) hr2).mul_left _)

/-- The stationary covariance `Σ∞ = Σ_{k ≥ 0} F^k Q (F^k)ᵀ`. -/
noncomputable def statCov (F Q : Matrix n n ℝ) : Matrix n n ℝ := ∑' k : ℕ, covTerm F Q k

/-- `F (F^k D (F^k)ᵀ) Fᵀ = F^{k+1} D (F^{k+1})ᵀ`. -/
theorem conj_covTerm (D : Matrix n n ℝ) (k : ℕ) :
    F * covTerm F D k * Fᵀ = covTerm F D (k + 1) := by
  simp only [covTerm, pow_succ', Matrix.transpose_mul, mul_assoc]

/-- The discrete Lyapunov equation `Σ∞ = F Σ∞ Fᵀ + Q`. -/
theorem lyapunov (h : GeomDecay F) (Q : Matrix n n ℝ) :
    statCov F Q = F * statCov F Q * Fᵀ + Q := by
  have hs := summable_covTerm h Q
  have e1 : F * statCov F Q * Fᵀ = ∑' k : ℕ, covTerm F Q (k + 1) := by
    unfold statCov
    rw [← hs.tsum_mul_left F, ← (hs.mul_left F).tsum_mul_right Fᵀ]
    simp only [conj_covTerm]
  rw [e1]
  unfold statCov
  rw [hs.tsum_eq_zero_add]
  simp only [covTerm, pow_zero, one_mul, mul_one, Matrix.transpose_one]
  abel

/-- If `D_{t+1} = F D_t Fᵀ`, then `D_t = F^t D_0 (F^t)ᵀ`. -/
theorem conj_iterate {D : ℕ → Matrix n n ℝ} (hD : ∀ t, D (t + 1) = F * D t * Fᵀ) (t : ℕ) :
    D t = covTerm F (D 0) t := by
  induction t with
  | zero => simp [covTerm]
  | succ t ih =>
    rw [hD, ih, conj_covTerm]

/-- Uniqueness for the Lyapunov equation: if `S = F S Fᵀ + Q`, then `S = Σ∞`. -/
theorem lyapunov_unique (h : GeomDecay F) {Q S : Matrix n n ℝ} (hS : S = F * S * Fᵀ + Q) :
    S = statCov F Q := by
  set D := S - statCov F Q with hDdef
  have hD : D = F * D * Fᵀ := by
    rw [hDdef, mul_sub, sub_mul]
    nth_rewrite 1 [hS, lyapunov h Q]
    abel
  have hall : ∀ t : ℕ, D = covTerm F D t := fun t =>
    conj_iterate (D := fun _ => D) (fun _ => hD) t
  have hlim : Tendsto (fun _ : ℕ => D) atTop (𝓝 0) := by
    have := tendsto_covTerm h D
    have hfun : covTerm F D = fun _ => D := funext fun t => (hall t).symm
    rw [hfun] at this
    exact this
  have hD0 : D = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  exact sub_eq_zero.1 hD0

/-- The covariance recursion `V_{t+1} = F V_t Fᵀ + Q` from a given `V_0`. This is the
covariance of `S_t` when `E_{t+1}` has covariance `Q` and is independent of `S_t`. -/
def covPath (F Q V₀ : Matrix n n ℝ) : ℕ → Matrix n n ℝ
  | 0 => V₀
  | t + 1 => F * covPath F Q V₀ t * Fᵀ + Q

/-- `V_t - Σ∞ = F^t (V_0 - Σ∞) (F^t)ᵀ`. -/
theorem covPath_sub (h : GeomDecay F) (Q V₀ : Matrix n n ℝ) (t : ℕ) :
    covPath F Q V₀ t - statCov F Q = covTerm F (V₀ - statCov F Q) t := by
  have key : ∀ X : Matrix n n ℝ,
      F * X * Fᵀ + Q - statCov F Q = F * (X - statCov F Q) * Fᵀ := by
    intro X
    rw [mul_sub, sub_mul]
    conv_lhs => rw [lyapunov h Q]
    abel
  exact conj_iterate (F := F) (D := fun t => covPath F Q V₀ t - statCov F Q)
    (fun t => key (covPath F Q V₀ t)) t

/-- Started at `Σ∞`, the covariance stays at `Σ∞`. -/
theorem covPath_stationary (h : GeomDecay F) (Q : Matrix n n ℝ) (t : ℕ) :
    covPath F Q (statCov F Q) t = statCov F Q := by
  have := covPath_sub h Q (statCov F Q) t
  have h0 : covTerm F (statCov F Q - statCov F Q) t = 0 := by simp [covTerm]
  rw [h0] at this
  exact sub_eq_zero.1 this

/-- From any `V_0`, the covariance converges to `Σ∞`. -/
theorem covPath_tendsto (h : GeomDecay F) (Q V₀ : Matrix n n ℝ) :
    Tendsto (covPath F Q V₀) atTop (𝓝 (statCov F Q)) := by
  have h1 := tendsto_covTerm h (V₀ - statCov F Q)
  have h2 : covTerm F (V₀ - statCov F Q) = fun t => covPath F Q V₀ t - statCov F Q :=
    funext fun t => (covPath_sub h Q V₀ t).symm
  rw [h2] at h1
  simpa using h1.add_const (statCov F Q)

/-- `‖V_b - Σ∞‖ ≤ K C² ‖V_0 - Σ∞‖ (r²)^b`. -/
theorem covPath_burnin_bound (h : GeomDecay F) (Q V₀ : Matrix n n ℝ) :
    ∃ K' ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ b : ℕ, ‖covPath F Q V₀ b - statCov F Q‖ ≤ K' * ρ ^ b := by
  obtain ⟨C, r, -, hr0, hr1, hb⟩ := h
  obtain ⟨K, hK0, hK⟩ := exists_transpose_bound (n := n)
  refine ⟨K * ‖V₀ - statCov F Q‖ * C ^ 2, r ^ 2, by positivity, by nlinarith, fun b => ?_⟩
  rw [covPath_sub ⟨C, r, by
    have := hb 0
    simp only [pow_zero, mul_one] at this
    exact (norm_nonneg _).trans this, hr0, hr1, hb⟩]
  exact norm_covTerm_le hK0 hK hb _ b

end Matrices

/-! ## Laws: stationarity and the law of an annual block -/

section Laws

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {S B V : Type*} [MeasurableSpace S] [MeasurableSpace B] [MeasurableSpace V]

/-- If `X` and `Y` are independent with `X ~ ν` and `Y ~ η`, then `Φ(X, Y) ~ Φ_*(ν ⊗ η)`. -/
theorem law_of_indep {X : Ω → S} {Y : Ω → B} {ν : Measure S} {η : Measure B}
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y P)
    (hνX : P.map X = ν) (hηY : P.map Y = η) {Φ : S × B → V} (hΦ : Measurable Φ) :
    P.map (fun ω => Φ (X ω, Y ω)) = (ν.prod η).map Φ := by
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 hind
  rw [← hνX, ← hηY, ← hprod, Measure.map_map hΦ (hX.prodMk hY)]
  rfl

/-- Let `S_{k+1} = step(S_k, E_{k+1})` with `E_{k+1} ~ η` independent of `S_k`, and let `ν`
satisfy `step_*(ν ⊗ η) = ν`. If `S_0 ~ ν`, then `S_k ~ ν` for all `k`. -/
theorem law_stationary_of_invariant {X : ℕ → Ω → S} {Eps : ℕ → Ω → B}
    {ν : Measure S} {η : Measure B} {step : S × B → S} (hstep : Measurable step)
    (hX : ∀ k, Measurable (X k)) (hE : ∀ k, Measurable (Eps k))
    (hrec : ∀ k ω, X (k + 1) ω = step (X k ω, Eps (k + 1) ω))
    (hind : ∀ k, IndepFun (X k) (Eps (k + 1)) P) (hlawE : ∀ k, P.map (Eps (k + 1)) = η)
    (hinv : (ν.prod η).map step = ν) (h0 : P.map (X 0) = ν) :
    ∀ k, P.map (X k) = ν := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    have : X (k + 1) = fun ω => step (X k ω, Eps (k + 1) ω) := funext (hrec k)
    rw [this, law_of_indep (hX k) (hE (k + 1)) (hind k) ih (hlawE k) hstep, hinv]

/-- The law `Π` of an annual block does not depend on the starting year. The block for
year `k` is `Φ(S_k, W_k)`, where `W_k ~ η_J` collects the shocks of that year and is
independent of `S_k`, and `Φ` is a fixed measurable map. If `S_k ~ ν` for all `k`, the block
has law `Π = Φ_*(ν ⊗ η_J)` for every `k`. -/
theorem block_law_indep_start {X : ℕ → Ω → S} {W : ℕ → Ω → B}
    {ν : Measure S} {ηJ : Measure B} {Φ : S × B → V} (hΦ : Measurable Φ)
    (hX : ∀ k, Measurable (X k)) (hW : ∀ k, Measurable (W k))
    (hind : ∀ k, IndepFun (X k) (W k) P) (hlawX : ∀ k, P.map (X k) = ν)
    (hlawW : ∀ k, P.map (W k) = ηJ) (k : ℕ) :
    P.map (fun ω => Φ (X k ω, W k ω)) = (ν.prod ηJ).map Φ :=
  law_of_indep (hX k) (hW k) (hind k) (hlawX k) (hlawW k) hΦ

end Laws

/-! ## Invariance of the stationary Gaussian law

We work in a finite-dimensional Euclidean space `E`, with `A : E →L[ℝ] E` the operator
`x ↦ F x` and `A†` its adjoint. A Gaussian law is determined by its mean and the covariance
form `t ↦ Var(⟪t, X⟫)` (`IsGaussian.ext`). -/

section Gaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The characteristic function of `A X` is `φ_{AX}(t) = φ_X(A† t)`. -/
theorem charFun_map_clm (ν : Measure E) (A : E →L[ℝ] E) (t : E) :
    charFun (ν.map A) t = charFun ν (ContinuousLinearMap.adjoint A t) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rw [charFun_apply, charFun_apply, integral_map A.continuous.aemeasurable (by fun_prop)]
  simp_rw [ContinuousLinearMap.adjoint_inner_right]

/-- Let `ν` and `η` be Gaussian, `ν` with mean `m` and `η` centered. If `m = c + A m` and
`Var_ν⟪t, ·⟫ = Var_ν⟪A† t, ·⟫ + Var_η⟪t, ·⟫` for all `t` (the Lyapunov equation in quadratic
form), then `c + A X + ε` has law `ν` when `X ~ ν` and `ε ~ η` are independent. -/
theorem gaussian_invariant (A : E →L[ℝ] E) (c : E) (ν η : Measure E)
    [IsGaussian ν] [IsGaussian η]
    (hm : ν[id] = c + A (ν[id])) (hη : η[id] = 0)
    (hcov : ∀ t, covarianceBilin ν t t =
      covarianceBilin ν (ContinuousLinearMap.adjoint A t) (ContinuousLinearMap.adjoint A t) +
        covarianceBilin η t t) :
    (ν.map (fun x => c + A x)) ∗ η = ν := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h1 : ν.map (fun x => c + A x) = (ν.map A).map (fun y => c + y) := by
    rw [Measure.map_map (by fun_prop) A.continuous.measurable]
    rfl
  apply Measure.ext_of_charFun
  funext t
  rw [h1, charFun_conv, charFun_map_const_add, charFun_map_clm, IsGaussian.charFun_eq',
    IsGaussian.charFun_eq', IsGaussian.charFun_eq', hη, hcov t, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  have e1 : inner ℝ (ContinuousLinearMap.adjoint A t) (ν[id]) + inner ℝ c t =
      inner ℝ t (ν[id]) := by
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm t c, add_comm,
      ← inner_add_right, ← hm]
  rw [← e1]
  simp only [inner_zero_right]
  push_cast
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- For `S_{k+1} = c + A S_k + ε_{k+1}` with `ε_{k+1} ~ η` centered Gaussian and independent
of `S_k`, if `S_0 ~ ν` with `ν` the stationary Gaussian law, then `S_k ~ ν` for all `k`. -/
theorem gaussian_law_stationary (A : E →L[ℝ] E) (c : E) {ν η : Measure E}
    [IsGaussian ν] [IsGaussian η]
    (hm : ν[id] = c + A (ν[id])) (hη : η[id] = 0)
    (hcov : ∀ t, covarianceBilin ν t t =
      covarianceBilin ν (ContinuousLinearMap.adjoint A t) (ContinuousLinearMap.adjoint A t) +
        covarianceBilin η t t)
    {X : ℕ → Ω → E} {Eps : ℕ → Ω → E}
    (hX : ∀ k, Measurable (X k)) (hE : ∀ k, Measurable (Eps k))
    (hrec : ∀ k ω, X (k + 1) ω = c + A (X k ω) + Eps (k + 1) ω)
    (hind : ∀ k, IndepFun (X k) (Eps (k + 1)) P) (hlawE : ∀ k, P.map (Eps (k + 1)) = η)
    (h0 : P.map (X 0) = ν) :
    ∀ k, P.map (X k) = ν := by
  have hf : Measurable (fun x : E => c + A x) := by fun_prop
  have hstep : Measurable (fun p : E × E => c + A p.1 + p.2) := by fun_prop
  have hinv : (ν.prod η).map (fun p : E × E => c + A p.1 + p.2) = ν := by
    conv_rhs => rw [← gaussian_invariant A c ν η hm hη hcov]
    have hp : (ν.map (fun x => c + A x)).prod η =
        (ν.prod η).map (Prod.map (fun x => c + A x) id) := by
      have := Measure.map_prod_map ν η hf measurable_id
      rwa [Measure.map_id] at this
    rw [Measure.conv, hp, Measure.map_map measurable_add (hf.prodMap measurable_id)]
    rfl
  exact law_stationary_of_invariant hstep hX hE hrec hind hlawE hinv h0

end Gaussian

/-! ## Matrix version with `N(m, S)` on `ℝ^d`

`multivariateGaussian m S` is the normal law `N(m, S)` on `EuclideanSpace ℝ n`, and the state
operator is `toEuclideanCLM F`. -/

section GaussianMatrix

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The adjoint of `x ↦ F x` is `x ↦ Fᵀ x`. -/
theorem adjoint_toEuclideanCLM (F : Matrix n n ℝ) :
    ContinuousLinearMap.adjoint (toEuclideanCLM (n := n) (𝕜 := ℝ) F) =
      toEuclideanCLM (n := n) (𝕜 := ℝ) Fᵀ := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial]

/-- If `S` and `Q` are positive semidefinite, `m = c + F m` and `S = F S Fᵀ + Q`, then
`N(m, S)` is invariant under `x ↦ c + F x + ε` with independent `ε ~ N(0, Q)`. When
`ρ(F) < 1`, necessarily `S = Σ∞` (`lyapunov_unique`) and `m = (I - F)⁻¹ c`. -/
theorem gaussian_invariant_matrix (F S Q : Matrix n n ℝ) (c m : EuclideanSpace ℝ n)
    (hS : S.PosSemidef) (hQ : Q.PosSemidef)
    (hm : m = c + toEuclideanCLM (n := n) (𝕜 := ℝ) F m) (hL : S = F * S * Fᵀ + Q) :
    ((multivariateGaussian m S).map (fun x => c + toEuclideanCLM (n := n) (𝕜 := ℝ) F x)) ∗
      multivariateGaussian 0 Q = multivariateGaussian m S := by
  refine gaussian_invariant _ c _ _ ?_ ?_ (fun t => ?_)
  · rw [integral_id_multivariateGaussian']
    exact hm
  · exact integral_id_multivariateGaussian'
  · rw [covarianceBilin_multivariateGaussian hS, covarianceBilin_multivariateGaussian hS,
      covarianceBilin_multivariateGaussian hQ, adjoint_toEuclideanCLM, ofLp_toEuclideanCLM]
    nth_rewrite 1 [hL]
    rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose]

/-- If `ρ(F) < 1`, the only covariance satisfying the hypotheses of
`gaussian_invariant_matrix` is `Σ∞`. -/
theorem lyapunov_solution_eq_statCov {F S Q : Matrix n n ℝ} (h : rho F < 1)
    (hL : S = F * S * Fᵀ + Q) : S = statCov F Q :=
  lyapunov_unique (geomDecay_of_rho_lt_one F h) hL

/-- `Σ∞` is positive semidefinite when `Q` is. -/
theorem statCov_posSemidef (F : Matrix n n ℝ) {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) :
    (statCov F Q).PosSemidef := by
  unfold statCov
  refine PosSemidef.tsum (fun k => ?_)
  have := hQ.mul_mul_conjTranspose_same (F ^ k)
  rwa [conjTranspose_eq_transpose_of_trivial] at this

/-- If `ρ(F) < 1` and `Q` is positive semidefinite, then `N((I - F)⁻¹ c, Σ∞)` is invariant
under `x ↦ c + F x + ε` with independent `ε ~ N(0, Q)`. -/
theorem stationary_gaussian_invariant (F Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n)
    (h : rho F < 1) (hQ : Q.PosSemidef) :
    ((multivariateGaussian (toEuclideanCLM (n := n) (𝕜 := ℝ) (1 - F)⁻¹ c) (statCov F Q)).map
        (fun x => c + toEuclideanCLM (n := n) (𝕜 := ℝ) F x)) ∗ multivariateGaussian 0 Q =
      multivariateGaussian (toEuclideanCLM (n := n) (𝕜 := ℝ) (1 - F)⁻¹ c) (statCov F Q) := by
  have hg := geomDecay_of_rho_lt_one F h
  refine gaussian_invariant_matrix F (statCov F Q) Q c _ (statCov_posSemidef F hQ) hQ ?_
    (lyapunov hg Q)
  apply WithLp.ofLp_injective
  simp only [WithLp.ofLp_add, ofLp_toEuclideanCLM]
  exact stationary_mean_fixed hg (WithLp.ofLp c)

end GaussianMatrix

end VAR
end MargEVT

#print axioms MargEVT.VAR.neumann_of_rho_lt_one
#print axioms MargEVT.VAR.path_eq
#print axioms MargEVT.VAR.tendsto_path_sub
#print axioms MargEVT.VAR.mean_tendsto
#print axioms MargEVT.VAR.stationary_mean_unique
#print axioms MargEVT.VAR.lyapunov
#print axioms MargEVT.VAR.lyapunov_unique
#print axioms MargEVT.VAR.covPath_tendsto
#print axioms MargEVT.VAR.covPath_burnin_bound
#print axioms MargEVT.VAR.burnin_mean_bound
#print axioms MargEVT.VAR.burnin_not_exact_example
#print axioms MargEVT.VAR.law_stationary_of_invariant
#print axioms MargEVT.VAR.block_law_indep_start
#print axioms MargEVT.VAR.gaussian_invariant
#print axioms MargEVT.VAR.gaussian_law_stationary
#print axioms MargEVT.VAR.gaussian_invariant_matrix
#print axioms MargEVT.VAR.lyapunov_solution_eq_statCov
#print axioms MargEVT.VAR.stationary_gaussian_invariant
