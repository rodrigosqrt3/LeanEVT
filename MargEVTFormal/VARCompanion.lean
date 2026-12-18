/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import Mathlib
import MargEVTFormal.VARStable

/-!
# Companion form of a VAR(p)

The VAR(p) recursion `V_k = Σ_{i=1}^p Φ_i V_{k-i} + ε_k` is written in companion form
`S_k = F S_{k-1} + E_k` (`companion_form`). The roots of `det(I - Σ_i Φ_i z^i) = 0` are the
inverses of the nonzero eigenvalues of `F` (`root_iff_inv_mem_spectrum`), so all roots lie
outside the unit circle iff `ρ(F) < 1` (`roots_outside_iff_rho_lt_one`). This gives the
geometric decay of `‖F^k‖` used in `VARStable` (`geomDecay_of_roots_outside`).

## Not formalized

The identity `det(I - zF) = det(I - Σ z^i Φ_i)` for all `z`; only the equality of the zero sets
for `z ≠ 0` is proved.
-/

open Matrix
open scoped Matrix ENNReal NNReal

namespace MargEVT
namespace VARCompanion

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-! ### The companion matrix -/

/-- The companion matrix of a VAR(m+1), where `Φ j` is the coefficient of lag `j + 1`.
Block row `0` is `Φ_1 ... Φ_p`; block row `i ≥ 1` has the identity in block column `i - 1`. -/
def companion (Φ : Fin (m + 1) → Matrix ι ι K) :
    Matrix (Fin (m + 1) × ι) (Fin (m + 1) × ι) K :=
  Matrix.of fun r c =>
    if r.1 = 0 then Φ c.1 r.2 c.2
    else if c.1.val + 1 = r.1.val then (1 : Matrix ι ι K) r.2 c.2 else 0

/-- Block `i` of a state vector. -/
def blk (x : Fin (m + 1) × ι → K) (i : Fin (m + 1)) : ι → K := fun a => x (i, a)

variable {Φ : Fin (m + 1) → Matrix ι ι K}

/-- First block row: `(F x)_0 = Σ_j Φ_{j+1} x_j`. -/
lemma companion_mulVec_zero (x : Fin (m + 1) × ι → K) (a : ι) :
    (companion Φ *ᵥ x) (0, a) = ∑ j, (Φ j *ᵥ blk x j) a := by
  simp [companion, mulVec, dotProduct, Fintype.sum_prod_type, blk]

/-- Lower block rows: `(F x)_{i+1} = x_i`. -/
lemma companion_mulVec_succ (x : Fin (m + 1) × ι → K) (i : Fin m) (a : ι) :
    (companion Φ *ᵥ x) (i.succ, a) = x (i.castSucc, a) := by
  simp only [companion, mulVec, dotProduct, of_apply, Fintype.sum_prod_type]
  simp only [Fin.succ_ne_zero, if_false]
  rw [Finset.sum_eq_single i.castSucc]
  · simp [Matrix.one_apply]
  · intro j _ hj
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg]
    · simp
    · intro h
      apply hj
      ext
      simp only [Fin.val_succ, Fin.coe_castSucc] at h ⊢
      omega
  · simp

/-! ### From VAR(p) to companion form -/

/-- The stacked state `S_k = (V_k, V_{k-1}, ..., V_{k-m})`. -/
def state (V : ℤ → ι → K) (k : ℤ) : Fin (m + 1) × ι → K := fun r => V (k - r.1.val) r.2

/-- The shock `E_k = (ε_k, 0, ..., 0)` of the companion form. -/
def shock (ε : ℤ → ι → K) (k : ℤ) : Fin (m + 1) × ι → K :=
  fun r => if r.1 = 0 then ε k r.2 else 0

/-- If the VAR recursion `V_k = Σ_{i=1}^{p} Φ_i V_{k-i} + ε_k` holds at time `k`, then
`S_k = F S_{k-1} + E_k`. -/
theorem companion_form (V ε : ℤ → ι → K) (k : ℤ)
    (hk : V k = ∑ j : Fin (m + 1), Φ j *ᵥ V (k - 1 - j.val) + ε k) :
    state (m := m) V k = companion Φ *ᵥ state V (k - 1) + shock ε k := by
  funext r
  obtain ⟨i, a⟩ := r
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
  · rw [Pi.add_apply, companion_mulVec_zero]
    simp only [state, shock, Fin.val_zero, Nat.cast_zero, sub_zero]
    rw [hk]
    simp only [Pi.add_apply, Finset.sum_apply]
    rfl
  · rw [Pi.add_apply, companion_mulVec_succ]
    simp only [state, shock, if_neg (Fin.succ_ne_zero i'), add_zero, Fin.val_succ,
      Fin.coe_castSucc]
    congr 1
    push_cast
    ring

/-! ### Eigenvalues of `F` and roots of `det(I - Σ Φ_i z^i)` -/

/-- The matrix `λ^p I - Σ_{i=1}^p λ^{p-i} Φ_i` (with `p = m + 1`, `i = j + 1`). -/
def stdPoly (Φ : Fin (m + 1) → Matrix ι ι K) (t : K) : Matrix ι ι K :=
  t ^ (m + 1) • (1 : Matrix ι ι K) - ∑ j : Fin (m + 1), t ^ (m - j.val) • Φ j

/-- `det(I - Σ_{i=1}^p Φ_i z^i)`. -/
def revDet (Φ : Fin (m + 1) → Matrix ι ι K) (z : K) : K :=
  det ((1 : Matrix ι ι K) - ∑ j : Fin (m + 1), z ^ (j.val + 1) • Φ j)

/-- An eigenvector of `F` satisfies `x_i = λ^{m-i} x_m`. -/
lemma eigvec_blocks {x : Fin (m + 1) × ι → K} {t : K} (hx : companion Φ *ᵥ x = t • x)
    (d : ℕ) (hd : d ≤ m) :
    blk x ⟨m - d, by omega⟩ = t ^ d • blk x (Fin.last m) := by
  induction d with
  | zero => simp [Fin.last]
  | succ d ih =>
    have ih' := ih (by omega)
    funext a
    -- block row `m - d` of the eigenvalue equation
    have hrow := congrFun hx (Fin.succ ⟨m - d - 1, by omega⟩, a)
    rw [companion_mulVec_succ] at hrow
    have e1 : (Fin.castSucc (⟨m - d - 1, by omega⟩ : Fin m)) = ⟨m - (d + 1), by omega⟩ := by
      ext; simp; omega
    have e2 : (Fin.succ (⟨m - d - 1, by omega⟩ : Fin m)) = ⟨m - d, by omega⟩ := by
      ext; simp; omega
    rw [e1, e2] at hrow
    have h3 := congrFun ih' a
    simp only [blk, Pi.smul_apply, smul_eq_mul] at hrow h3 ⊢
    rw [hrow, h3, pow_succ]
    ring

/-- `λ` is an eigenvalue of `F` iff `stdPoly Φ λ` has a nontrivial kernel. -/
theorem eigen_iff (t : K) :
    (∃ x ≠ 0, companion Φ *ᵥ x = t • x) ↔ (∃ w ≠ 0, stdPoly Φ t *ᵥ w = 0) := by
  constructor
  · rintro ⟨x, hx0, hx⟩
    set w := blk x (Fin.last m) with hw
    have hblk : ∀ j : Fin (m + 1), blk x j = t ^ (m - j.val) • w := by
      intro j
      have := eigvec_blocks hx (m - j.val) (by omega)
      have hj : (⟨m - (m - j.val), by omega⟩ : Fin (m + 1)) = j := by ext; simp; omega
      rwa [hj] at this
    refine ⟨w, ?_, ?_⟩
    · intro hw0
      apply hx0
      funext ⟨j, a⟩
      have := congrFun (hblk j) a
      simp only [blk, hw0, smul_zero, Pi.zero_apply] at this
      simpa using this
    · -- first block row
      funext a
      have hrow := congrFun hx (0, a)
      rw [companion_mulVec_zero] at hrow
      have h0 := congrFun (hblk 0) a
      simp only [blk, Pi.smul_apply, smul_eq_mul, Fin.val_zero, Nat.sub_zero] at hrow h0
      simp only [stdPoly, sub_mulVec, smul_mulVec, one_mulVec, sum_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.zero_apply]
      simp only [hblk, mulVec_smul, Pi.smul_apply, smul_eq_mul] at hrow
      rw [hrow, h0, pow_succ]
      ring
  · rintro ⟨w, hw0, hw⟩
    refine ⟨fun r => t ^ (m - r.1.val) * w r.2, ?_, ?_⟩
    · intro h
      apply hw0
      funext a
      have := congrFun h (Fin.last m, a)
      simpa using this
    · funext ⟨i, a⟩
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · rw [companion_mulVec_zero]
        have hwa := congrFun hw a
        simp only [stdPoly, sub_mulVec, smul_mulVec, one_mulVec, sum_mulVec, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.zero_apply, sub_eq_zero] at hwa
        have hb : ∀ j : Fin (m + 1), blk (fun r : Fin (m + 1) × ι => t ^ (m - r.1.val) * w r.2) j =
            t ^ (m - j.val) • w := fun j => by funext b; simp [blk]
        simp only [hb, mulVec_smul, Pi.smul_apply, smul_eq_mul, Fin.val_zero, Nat.sub_zero]
        rw [← hwa, pow_succ]
        ring
      · rw [companion_mulVec_succ]
        simp only [Pi.smul_apply, smul_eq_mul, Fin.val_succ, Fin.coe_castSucc]
        have hi : m - i'.val = (m - (i'.val + 1)) + 1 := by have := i'.isLt; omega
        rw [hi, pow_succ]
        ring

/-- The spectrum of a matrix is its set of eigenvalues. -/
lemma mem_spectrum_iff_eig {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n K) (t : K) :
    t ∈ spectrum K A ↔ ∃ x ≠ 0, A *ᵥ x = t • x := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
  exact eq_comm

/-- `λ` is an eigenvalue of `F` iff `det(λ^p I - Σ λ^{p-i} Φ_i) = 0`. -/
theorem mem_spectrum_companion_iff (t : K) :
    t ∈ spectrum K (companion Φ) ↔ det (stdPoly Φ t) = 0 := by
  rw [mem_spectrum_iff_eig, eigen_iff, Matrix.exists_mulVec_eq_zero_iff]

/-- `z = 0` is never a root of `det(I - Σ Φ_i z^i)`. -/
lemma revDet_zero_ne : revDet Φ 0 ≠ 0 := by
  simp [revDet]

/-- For `z ≠ 0`, `λ^p I - Σ λ^{p-i} Φ_i = λ^p (I - Σ z^i Φ_i)` with `λ = 1/z`. -/
lemma stdPoly_inv (z : K) (hz : z ≠ 0) :
    stdPoly Φ z⁻¹ = z⁻¹ ^ (m + 1) • ((1 : Matrix ι ι K) - ∑ j : Fin (m + 1), z ^ (j.val + 1) • Φ j) := by
  rw [stdPoly, smul_sub, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]
  congr 1
  have hj : z⁻¹ ^ (m + 1) = z⁻¹ ^ (m - j.val) * z⁻¹ ^ (j.val + 1) := by
    rw [← pow_add]
    congr 1
    have := j.isLt
    omega
  rw [hj, mul_assoc, ← mul_pow, inv_mul_cancel₀ hz, one_pow, mul_one]

/-- For `z ≠ 0`, `det(I - Σ Φ_i z^i) = 0` iff `1/z` is an eigenvalue of `F`. -/
theorem root_iff_inv_mem_spectrum (z : K) (hz : z ≠ 0) :
    revDet Φ z = 0 ↔ z⁻¹ ∈ spectrum K (companion Φ) := by
  rw [mem_spectrum_companion_iff, stdPoly_inv z hz, det_smul, revDet]
  have : (z⁻¹ ^ (m + 1)) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero hz))
  constructor
  · intro h; rw [h, mul_zero]
  · intro h; exact (mul_eq_zero.1 h).resolve_left this

/-- For complex coefficients, every root of `det(I - Σ Φ_i z^i) = 0` has `|z| > 1` iff every
eigenvalue of `F` has `|λ| < 1`. -/
theorem roots_outside_iff_eigs_inside (Φ : Fin (m + 1) → Matrix ι ι ℂ) :
    (∀ z : ℂ, revDet Φ z = 0 → 1 < ‖z‖) ↔ (∀ t ∈ spectrum ℂ (companion Φ), ‖t‖ < 1) := by
  constructor
  · intro h t ht
    by_cases ht0 : t = 0
    · simp [ht0]
    · have hz : t⁻¹ ≠ 0 := inv_ne_zero ht0
      have hroot : revDet Φ t⁻¹ = 0 := by
        rw [root_iff_inv_mem_spectrum _ hz, inv_inv]
        exact ht
      have h1 := h _ hroot
      rw [norm_inv] at h1
      have hpos : 0 < ‖t‖ := norm_pos_iff.2 ht0
      exact (one_lt_inv₀ hpos).1 h1
  · intro h z hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact revDet_zero_ne hz
    have h1 := h _ ((root_iff_inv_mem_spectrum z hz0).1 hz)
    rw [norm_inv] at h1
    have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    exact (inv_lt_one₀ hpos).1 h1

/-- The spectral radius of a matrix is `< 1` iff every eigenvalue has modulus `< 1`. -/
theorem spectralRadius_lt_one_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    spectralRadius ℂ A < 1 ↔ ∀ t ∈ spectrum ℂ A, ‖t‖ < 1 := by
  have hs := Matrix.finite_spectrum A
  rw [spectralRadius_eq_of_unital]
  have e : (⨆ k ∈ spectrum ℂ A, ‖k‖ₑ) = hs.toFinset.sup (fun k => ‖k‖ₑ) := by
    rw [Finset.sup_eq_iSup]
    simp
  rw [e, Finset.sup_lt_iff (by simp)]
  simp only [Set.Finite.mem_toFinset]
  refine forall₂_congr fun t _ => ?_
  rw [enorm_eq_nnnorm, ENNReal.coe_lt_one_iff, ← NNReal.coe_lt_one, coe_nnnorm]

/-! ### Real coefficients -/

/-- Mapping real coefficients to `ℂ` commutes with forming the companion matrix. -/
lemma companion_map (Φ : Fin (m + 1) → Matrix ι ι ℝ) :
    Complex.ofRealHom.mapMatrix (companion Φ) =
      companion (fun j => Complex.ofRealHom.mapMatrix (Φ j)) := by
  ext r c
  simp only [RingHom.mapMatrix_apply, map_apply, companion, of_apply]
  split_ifs <;> simp [Matrix.one_apply]

/-- For real `Φ_i`, all complex roots of `det(I - Σ Φ_i z^i) = 0` lie outside the unit circle
iff `ρ(F) < 1`, where `ρ = VAR.rho` is the complex spectral radius. -/
theorem roots_outside_iff_rho_lt_one (Φ : Fin (m + 1) → Matrix ι ι ℝ) :
    (∀ z : ℂ, revDet (fun j => Complex.ofRealHom.mapMatrix (Φ j)) z = 0 → 1 < ‖z‖) ↔
      VAR.rho (companion Φ) < 1 := by
  rw [VAR.rho, spectralRadius_lt_one_iff, companion_map, roots_outside_iff_eigs_inside]

open scoped Matrix.Norms.Operator in
/-- Under the root condition, `‖F^k‖ ≤ C r^k` for some `r < 1`. -/
theorem geomDecay_of_roots_outside (Φ : Fin (m + 1) → Matrix ι ι ℝ)
    (h : ∀ z : ℂ, revDet (fun j => Complex.ofRealHom.mapMatrix (Φ j)) z = 0 → 1 < ‖z‖) :
    VAR.GeomDecay (companion Φ) :=
  VAR.geomDecay_of_rho_lt_one _ ((roots_outside_iff_rho_lt_one Φ).1 h)

end VARCompanion
end MargEVT

#print axioms MargEVT.VARCompanion.companion_form
#print axioms MargEVT.VARCompanion.eigen_iff
#print axioms MargEVT.VARCompanion.mem_spectrum_companion_iff
#print axioms MargEVT.VARCompanion.root_iff_inv_mem_spectrum
#print axioms MargEVT.VARCompanion.roots_outside_iff_eigs_inside
#print axioms MargEVT.VARCompanion.spectralRadius_lt_one_iff
#print axioms MargEVT.VARCompanion.roots_outside_iff_rho_lt_one
#print axioms MargEVT.VARCompanion.geomDecay_of_roots_outside
