/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import MargEVTFormal.VARMAInfinity

/-!
# L² convergence of the MA(∞) series of a stable VAR

With identically distributed shocks and `E‖ε_0‖² < ∞`, the sum `V_t = Σ_ℓ F^ℓ ε_{t−ℓ}`
(defined pointwise in `maSum`, see `VARMAInfinity`) is in L² and the partial sums converge
to it in L² (`ma_L2`). This is the first gap listed in `VARMAInfinity`. Independence is not
used.

The proof bounds `‖F^ℓ ε_{t−ℓ}‖_{L²} ≤ ‖F^ℓ‖ ‖ε_0‖_{L²}`; since `Σ_ℓ ‖F^ℓ‖ < ∞`
(geometric decay, `VARStable`), the series converges in L². Its L² limit agrees a.e. with
the pointwise sum (`Lp.coeFn_tsum`).
-/

open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Matrix Matrix.Norms.Operator

namespace MargEVT
namespace VARMAInfinity

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The MA(∞) sum `V_t` is in L² and `E‖V_t − Σ_{ℓ<N} F^ℓ ε_{t−ℓ}‖² → 0`. -/
theorem ma_L2 {F : Matrix n n ℝ} (hF : VAR.GeomDecay F)
    {ε : ℤ → Ω → (n → ℝ)} (hmeas : ∀ t, Measurable (ε t))
    (hident : ∀ t, IdentDistrib (ε t) (ε 0) P P) (h2 : MemLp (ε 0) 2 P) (t : ℤ) :
    MemLp (maSum F ε t) 2 P ∧
      Tendsto (fun N => eLpNorm (fun ω => maSum F ε t ω -
        ∑ ℓ ∈ range N, F ^ ℓ *ᵥ ε (t - ℓ) ω) 2 P) atTop (𝓝 0) := by
  haveI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  set term : ℕ → Ω → (n → ℝ) := fun ℓ ω => F ^ ℓ *ᵥ ε (t - ℓ) ω with hterm_def
  have hmeasT : ∀ ℓ, AEStronglyMeasurable (term ℓ) P := fun ℓ =>
    ((Continuous.matrix_mulVec continuous_const continuous_id).measurable.comp
      (hmeas _)).aestronglyMeasurable
  have hε : ∀ s, MemLp (ε s) 2 P := fun s => (hident s).symm.memLp_snd h2
  have hbd : ∀ ℓ ω, ‖term ℓ ω‖ ≤ ‖((‖F ^ ℓ‖ : ℝ) • ε (t - ℓ)) ω‖ := fun ℓ ω => by
    simp only [hterm_def, Pi.smul_apply, norm_smul, norm_norm]
    exact Matrix.linfty_opNorm_mulVec (F ^ ℓ) (ε (t - ℓ) ω)
  have hT : ∀ ℓ, MemLp (term ℓ) 2 P := fun ℓ =>
    ((hε (t - ℓ)).const_smul (‖F ^ ℓ‖ : ℝ)).of_le (hmeasT ℓ) (Eventually.of_forall (hbd ℓ))
  set g : ℕ → Lp (n → ℝ) 2 P := fun ℓ => (hT ℓ).toLp (term ℓ) with hg
  set K : ℝ≥0∞ := eLpNorm (ε 0) 2 P with hK
  have hKtop : K ≠ ⊤ := h2.eLpNorm_ne_top
  -- the L² norms are summable
  have hgle : ∀ ℓ, ‖g ℓ‖ₑ ≤ ((‖F ^ ℓ‖₊ : ℝ≥0) : ℝ≥0∞) * K := fun ℓ => by
    rw [hg, Lp.eNorm_toLp]
    calc eLpNorm (term ℓ) 2 P ≤ eLpNorm ((‖F ^ ℓ‖ : ℝ) • ε (t - ℓ)) 2 P :=
          eLpNorm_mono (hmeasT ℓ) (hbd ℓ)
      _ = ((‖F ^ ℓ‖₊ : ℝ≥0) : ℝ≥0∞) * K := by
          rw [eLpNorm_const_smul, (hident (t - ℓ)).eLpNorm_eq, hK]
          congr 1
          simp [enorm_eq_nnnorm]
  have hsum : ∑' ℓ, ‖g ℓ‖ₑ ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hgle)
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top (tsum_nnnorm_pow_ne_top hF) hKtop
  have hSum : Summable g := Summable.of_eNorm hsum
  -- a.e. identification with the pointwise sum
  have hall : ∀ᵐ ω ∂P, ∀ ℓ, g ℓ ω = term ℓ ω :=
    ae_all_iff.2 fun ℓ => (hT ℓ).coeFn_toLp
  have hSeq : (⇑(∑' ℓ, g ℓ) : Ω → n → ℝ) =ᵐ[P] maSum F ε t := by
    filter_upwards [Lp.coeFn_tsum hsum, hall] with ω h1 h2'
    rw [h1]
    simp only [maSum]
    exact tsum_congr fun ℓ => h2' ℓ
  have hmem : MemLp (maSum F ε t) 2 P := (Lp.memLp (∑' ℓ, g ℓ)).ae_eq hSeq
  refine ⟨hmem, ?_⟩
  -- partial sums converge in L²
  have htend : Tendsto (fun N => ∑ ℓ ∈ range N, g ℓ) atTop (𝓝 (∑' ℓ, g ℓ)) :=
    hSum.hasSum.tendsto_sum_nat
  have h' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ (∑' ℓ, g ℓ)).1 htend
  refine h'.congr fun N => ?_
  rw [eLpNorm_sub_comm]
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_fun_finsetSum (range N) g, hSeq, hall] with ω h1 h2' h3
  simp only [Pi.sub_apply, h1, h2']
  congr 1
  exact Finset.sum_congr rfl fun ℓ _ => h3 ℓ

end VARMAInfinity
end MargEVT
