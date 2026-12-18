/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import MargEVTFormal.VARCompanion

/-!
# The companion determinant identity for VAR(p)

For the companion matrix `F` of a VAR(p) we prove the polynomial identity
`det(I - z F) = det(I - Σ_{i=1}^p Φ_i z^i)` for all `z`, over any field
(`det_one_sub_smul_companion`). `VARCompanion` only shows that both sides vanish at the same
`z`; this identity closes item 4 of its hypotheses. See the dissertation, Chapter 3, and
Lütkepohl (2005), §2.1.

## Proof sketch

Write `M = I - zF` and let `U = (z^{r-j} I)_{r ≥ j}` (`elimU`), block lower triangular with
identity diagonal blocks, so `det U = 1`. Then `L = M U` (`elimL`, `mul_elimU`) is block upper
triangular with `(0, 0)` block `I - Σ_i z^i Φ_i` and identity blocks elsewhere on the
diagonal, so `det M = det L = det(I - Σ_i z^i Φ_i)`. Here `Φ j` stands for `Φ_{j+1}`, and
`p = m + 1`.
-/

open Matrix

namespace MargEVT
namespace VARPolyIdentity

open VARCompanion

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- `U = (z^{r-j} I)_{r ≥ j}`: block lower triangular with identity diagonal blocks. -/
def elimU (z : K) : Matrix (Fin (m + 1) × ι) (Fin (m + 1) × ι) K :=
  Matrix.of fun r c =>
    if c.1 ≤ r.1 then z ^ (r.1.val - c.1.val) * (1 : Matrix ι ι K) r.2 c.2 else 0

/-- `L = (I - zF) U`: block row 0 is
`(I - Σ_{k ≥ 0} z^{k+1} Φ_k, -Σ_{k ≥ 1} z^k Φ_k, ...)`; rows `r ≥ 1` are those of the
identity. -/
def elimL (Φ : Fin (m + 1) → Matrix ι ι K) (z : K) :
    Matrix (Fin (m + 1) × ι) (Fin (m + 1) × ι) K :=
  Matrix.of fun r c =>
    if r.1 = 0 then
      (if c.1 = 0 then (1 : Matrix ι ι K) r.2 c.2 else 0) -
        ∑ k : Fin (m + 1), if c.1 ≤ k then z ^ (k.val - c.1.val + 1) * Φ k r.2 c.2 else 0
    else if c.1 = r.1 then (1 : Matrix ι ι K) r.2 c.2 else 0

variable {Φ : Fin (m + 1) → Matrix ι ι K}

/-- Column `c` of `U` as a vector. -/
lemma blk_col (z : K) (c : Fin (m + 1) × ι) (j : Fin (m + 1)) :
    blk (fun x => elimU (m := m) z x c) j =
      fun b => if c.1 ≤ j then z ^ (j.val - c.1.val) * (1 : Matrix ι ι K) b c.2 else 0 := by
  funext b
  simp [blk, elimU]

/-- `(I - zF) U = L`. -/
theorem mul_elimU (z : K) :
    ((1 : Matrix _ _ K) - z • companion Φ) * elimU z = elimL Φ z := by
  ext ⟨i, a⟩ ⟨j, c⟩
  rw [sub_mul, one_mul, Matrix.sub_apply, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  have hcol : (companion Φ * elimU z : Matrix (Fin (m + 1) × ι) (Fin (m + 1) × ι) K) (i, a) (j, c) =
      (companion Φ *ᵥ fun x => elimU (m := m) z x (j, c)) (i, a) := rfl
  rw [hcol]
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
  · rw [companion_mulVec_zero]
    simp only [blk_col]
    have hrow : ∀ k : Fin (m + 1), (Φ k *ᵥ fun b =>
        if j ≤ k then z ^ (k.val - j.val) * (1 : Matrix ι ι K) b c else 0) a =
        if j ≤ k then z ^ (k.val - j.val) * Φ k a c else 0 := by
      intro k
      split_ifs with hjk
      · simp [mulVec, dotProduct, Matrix.one_apply] <;> ring
      · simp [mulVec, dotProduct]
    simp only [hrow, elimL, elimU, of_apply, if_true, Finset.mul_sum]
    congr 1
    · by_cases hj : j = 0
      · subst hj; simp
      · have : ¬ j ≤ 0 := by
          intro h; exact hj (le_antisymm h (Fin.zero_le _))
        simp [hj, this]
    · refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
  · rw [companion_mulVec_succ]
    simp only [elimL, elimU, of_apply, Fin.succ_ne_zero, if_false]
    have hv : ∀ x : Fin (m + 1), x.val = x.val := fun _ => rfl
    by_cases h1 : j ≤ i'.castSucc
    · have h2 : j ≤ i'.succ := le_trans h1 (Fin.castSucc_le_succ i')
      have h3 : j ≠ i'.succ := by
        intro h; rw [h] at h1; exact absurd h1 (not_le.2 Fin.castSucc_lt_succ)
      rw [if_pos h1, if_pos h2, if_neg h3]
      have he : i'.succ.val - j.val = (i'.castSucc.val - j.val) + 1 := by
        have := Fin.le_def.1 h1
        simp only [Fin.val_succ, Fin.coe_castSucc] at this ⊢
        omega
      rw [he, pow_succ]
      ring
    · rw [if_neg h1]
      by_cases h2 : j ≤ i'.succ
      · have h3 : j = i'.succ := by
          apply Fin.ext
          have a1 := Fin.le_def.1 h2
          have a2 : ¬ j.val ≤ i'.val := by
            intro h; exact h1 (Fin.le_def.2 (by simpa using h))
          simp only [Fin.val_succ] at a1 ⊢
          omega
        rw [if_pos h2, if_pos h3, h3, Nat.sub_self, pow_zero]
        ring
      · have h3 : j ≠ i'.succ := fun h => h2 (le_of_eq h)
        rw [if_neg h2, if_neg h3]
        ring

/-- `L` is block upper triangular. -/
lemma elimL_blockTriangular (z : K) : BlockTriangular (elimL Φ z) Prod.fst := by
  intro r c hlt
  have hr : r.1 ≠ 0 := by
    intro h; rw [h] at hlt; exact absurd hlt (not_lt.2 (Fin.zero_le _))
  simp only [elimL, of_apply, if_neg hr]
  rw [if_neg (ne_of_lt hlt)]

/-- `U` is block lower triangular. -/
lemma elimU_blockTriangular (z : K) :
    BlockTriangular (elimU (ι := ι) (m := m) z) (fun x => OrderDual.toDual x.1) := by
  intro r c hlt
  have h : r.1 < c.1 := OrderDual.toDual_lt_toDual.1 hlt
  simp only [elimU, of_apply, if_neg (not_le.2 h)]

/-- The diagonal blocks of `U` are identities, so `det U = 1`. -/
lemma det_elimU (z : K) : det (elimU (ι := ι) (m := m) z) = 1 := by
  rw [(elimU_blockTriangular z).det_fintype]
  refine Finset.prod_eq_one fun k _ => ?_
  have : (elimU (ι := ι) (m := m) z).toSquareBlock (fun x => OrderDual.toDual x.1) k = 1 := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    have hxy : x.1 = y.1 := by
      have := hx.trans hy.symm
      exact OrderDual.toDual_inj.1 this
    simp only [toSquareBlock_def, toBlock_apply, elimU, of_apply, hxy, le_refl, if_true,
      Nat.sub_self, pow_zero, one_mul]
    rw [Matrix.one_apply, Matrix.one_apply]
    by_cases h2 : x.2 = y.2
    · have : (⟨x, hx⟩ : {i // OrderDual.toDual i.1 = k}) = ⟨y, hy⟩ :=
        Subtype.ext (Prod.ext hxy h2)
      rw [if_pos h2, if_pos this]
    · have : (⟨x, hx⟩ : {i // OrderDual.toDual i.1 = k}) ≠ ⟨y, hy⟩ := by
        intro h; exact h2 (congrArg (fun w => w.1.2) h)
      rw [if_neg h2, if_neg this]
  rw [this, det_one]

/-- The `(0,0)` block of `L` is `I - Σ z^{k+1} Φ_k` and the other diagonal blocks are
identities, so `det L = det(I - Σ z^i Φ_i)`. -/
lemma det_elimL (z : K) : det (elimL Φ z) = revDet Φ z := by
  rw [(elimL_blockTriangular z).det_fintype, Fin.prod_univ_succ]
  have hsucc : ∀ i : Fin m, det ((elimL Φ z).toSquareBlock Prod.fst i.succ) = 1 := by
    intro i
    have : (elimL Φ z).toSquareBlock Prod.fst i.succ = 1 := by
      ext ⟨x, hx⟩ ⟨y, hy⟩
      have hx0 : x.1 ≠ 0 := by rw [hx]; exact Fin.succ_ne_zero i
      have hxy : y.1 = x.1 := hy.trans hx.symm
      simp only [toSquareBlock_def, toBlock_apply, elimL, of_apply, if_neg hx0, if_pos hxy]
      rw [Matrix.one_apply, Matrix.one_apply]
      by_cases h2 : x.2 = y.2
      · have : (⟨x, hx⟩ : {r // r.1 = i.succ}) = ⟨y, hy⟩ :=
          Subtype.ext (Prod.ext hxy.symm h2)
        rw [if_pos h2, if_pos this]
      · have : (⟨x, hx⟩ : {r // r.1 = i.succ}) ≠ ⟨y, hy⟩ := by
          intro h; exact h2 (congrArg (fun w => w.1.2) h)
        rw [if_neg h2, if_neg this]
    rw [this, det_one]
  simp only [hsucc, Finset.prod_const_one, mul_one]
  -- block 0, reindexed by ι
  let e : ι ≃ {r : Fin (m + 1) × ι // r.1 = 0} :=
    { toFun := fun a => ⟨(0, a), rfl⟩
      invFun := fun r => r.1.2
      left_inv := fun _ => rfl
      right_inv := fun r => Subtype.ext (Prod.ext r.2.symm rfl) }
  rw [← det_submatrix_equiv_self e, revDet]
  congr 1
  ext a c
  simp only [submatrix_apply, toSquareBlock_def, toBlock_apply, elimL, of_apply, e,
    Equiv.coe_fn_mk, if_true, Fin.zero_le, Fin.val_zero, Nat.sub_zero, sub_apply,
    Finset.sum_apply, smul_apply, smul_eq_mul]
  simp [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply]

/-- `det(I - z F) = det(I - Σ_{i=1}^p Φ_i z^i)` for all `z`. -/
theorem det_one_sub_smul_companion (z : K) :
    det ((1 : Matrix _ _ K) - z • companion Φ) = revDet Φ z := by
  have h := det_mul ((1 : Matrix _ _ K) - z • companion Φ) (elimU z)
  rw [mul_elimU, det_elimL, det_elimU, mul_one] at h
  exact h.symm

end VARPolyIdentity
end MargEVT

#print axioms MargEVT.VARPolyIdentity.mul_elimU
#print axioms MargEVT.VARPolyIdentity.det_elimU
#print axioms MargEVT.VARPolyIdentity.det_elimL
#print axioms MargEVT.VARPolyIdentity.det_one_sub_smul_companion
