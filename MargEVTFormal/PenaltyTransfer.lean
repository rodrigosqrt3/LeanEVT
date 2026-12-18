/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import Mathlib

/-!
# Curvature-mediated transfer of penalization

Let S = ∇ℓ be the score, H = ∇²ℓ its derivative, θ̃ the unpenalized stationary point and
θ̂ the penalized one, with S(θ̂) = ∇P(θ̂). With the average information
Ī = −∫₀¹ H(θ̃ + s(θ̂ − θ̃)) ds, we prove θ̂ − θ̃ = −Ī⁻¹ ∇P(θ̂) in a Banach space
(`penalty_transfer`), and in ℝ^d, if ∇P vanishes outside the set `Pset` of penalized
coordinates, (θ̂ − θ̃)_i = −Σ_{j ∈ Pset} (Ī⁻¹)_{ij} (∇P)_j for every i, including the
unpenalized ones (`penalty_transfer_block`). This is a proposition in the dissertation,
Chapter 3.

Twice continuous differentiability of ℓ on the segment is stated as: S has derivative H at
each point of the segment and s ↦ H(θ̃ + sΔ) is continuous on [0, 1].
-/

open Set MeasureTheory

namespace MargEVT

section General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- `Ī = -∫₀¹ H(θ̃ + s(θ̂ - θ̃)) ds`. -/
noncomputable def avgInfo (H : E → E →L[ℝ] F) (θt θh : E) : E →L[ℝ] F :=
  -∫ s in (0 : ℝ)..1, H (θt + s • (θh - θt))

/-- Integral identity for the score along the segment:
`S(θ̂) - S(θ̃) = -Ī (θ̂ - θ̃)`. -/
theorem score_increment {S : E → F} {H : E → E →L[ℝ] F} {θt θh : E}
    (hderiv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasFDerivAt S (H (θt + s • (θh - θt))) (θt + s • (θh - θt)))
    (hcont : ContinuousOn (fun s : ℝ => H (θt + s • (θh - θt))) (Icc 0 1)) :
    S θh - S θt = -(avgInfo H θt θh (θh - θt)) := by
  have hγ : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => S (θt + s • (θh - θt)))
        (H (θt + s • (θh - θt)) (θh - θt)) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have hline : HasDerivAt (fun s : ℝ => θt + s • (θh - θt)) (θh - θt) s := by
      simpa using ((hasDerivAt_id s).smul_const (θh - θt)).const_add θt
    exact (hderiv s hs).comp_hasDerivAt s hline
  have hsub : uIcc (0 : ℝ) 1 ⊆ Icc 0 1 := (uIcc_of_le zero_le_one).le
  have hint : IntervalIntegrable (fun s : ℝ => H (θt + s • (θh - θt))) volume 0 1 :=
    (hcont.mono hsub).intervalIntegrable
  have hintΔ : IntervalIntegrable (fun s : ℝ => H (θt + s • (θh - θt)) (θh - θt)) volume 0 1 :=
    ((hcont.clm_apply continuousOn_const).mono hsub).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hγ hintΔ
  have e1 : θt + (1 : ℝ) • (θh - θt) = θh := by rw [one_smul]; abel
  have e0 : θt + (0 : ℝ) • (θh - θt) = θt := by rw [zero_smul, add_zero]
  simp only [e1, e0] at hftc
  unfold avgInfo
  rw [ContinuousLinearMap.neg_apply, neg_neg, ContinuousLinearMap.intervalIntegral_apply hint]
  exact hftc.symm

/-- If `S(θ̃) = 0`, `S(θ̂) = gP`, `S` has derivative `H` along the segment with `H`
continuous there, and `Ī` is invertible, then `θ̂ - θ̃ = -Ī⁻¹ gP`. -/
theorem penalty_transfer {S : E → F} {H : E → E →L[ℝ] F} {θt θh : E} {gP : F}
    (hderiv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasFDerivAt S (H (θt + s • (θh - θt))) (θt + s • (θh - θt)))
    (hcont : ContinuousOn (fun s : ℝ => H (θt + s • (θh - θt))) (Icc 0 1))
    (hstat : S θt = 0) (hpen : S θh = gP) (hinv : (avgInfo H θt θh).IsInvertible) :
    θh - θt = -((avgInfo H θt θh).inverse gP) := by
  have hinc := score_increment hderiv hcont
  rw [hstat, hpen, sub_zero] at hinc
  obtain ⟨e, he⟩ := hinv
  rw [← he] at hinc
  rw [← he, ContinuousLinearMap.inverse_equiv]
  have : (e : E →L[ℝ] F) (θh - θt) = -gP := by rw [hinc, neg_neg]
  rw [← map_neg, ← this]
  simp

end General

section Block

variable {d : ℕ}

/-- In `ℝ^d`, with `M i j = (Ī⁻¹ e_j)_i`, if `gP j = 0` for `j ∉ Pset`, then
`(θ̂ - θ̃)_i = -∑_{j ∈ Pset} M i j gP j` for every coordinate `i`. -/
theorem penalty_transfer_block {S : (Fin d → ℝ) → (Fin d → ℝ)}
    {H : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {θt θh gP : Fin d → ℝ}
    (hderiv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasFDerivAt S (H (θt + s • (θh - θt))) (θt + s • (θh - θt)))
    (hcont : ContinuousOn (fun s : ℝ => H (θt + s • (θh - θt))) (Icc 0 1))
    (hstat : S θt = 0) (hpen : S θh = gP) (hinv : (avgInfo H θt θh).IsInvertible)
    (Pset : Finset (Fin d)) (hzero : ∀ j, j ∉ Pset → gP j = 0) (i : Fin d) :
    θh i - θt i = -∑ j ∈ Pset,
      (avgInfo H θt θh).inverse (Pi.single j 1) i * gP j := by
  have h := congrFun (penalty_transfer hderiv hcont hstat hpen hinv) i
  simp only [Pi.sub_apply, Pi.neg_apply] at h
  rw [h]
  congr 1
  -- gP = ∑_j gP j • e_j, and the sum restricts to Pset
  have hg : gP = ∑ j ∈ Pset, gP j • (Pi.single j 1 : Fin d → ℝ) := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hk : k ∈ Pset
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [hjk.symm]
      · intro h'; exact absurd hk h'
    · rw [hzero k hk]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      have : j ≠ k := fun h' => hk (h' ▸ hj)
      simp [this.symm]
  conv_lhs => rw [hg]
  rw [map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end Block

end MargEVT

#print axioms MargEVT.penalty_transfer
#print axioms MargEVT.penalty_transfer_block
