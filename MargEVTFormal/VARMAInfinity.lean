/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import MargEVTFormal.VARStable

/-!
# MA(∞) representation of a stable VAR

For a VAR in companion form `S_t = F S_{t-1} + E_t` with `‖F^k‖ ≤ C r^k`, `r < 1`
(`VAR.GeomDecay`, see `VARStable`), and identically distributed shocks with `E‖E_0‖ < ∞`, the
series `V_t = Σ_{k ≥ 0} F^k E_{t-k}` converges absolutely almost surely, simultaneously for all
`t ∈ ℤ` (`ma_summable_ae`), solves `V_t = E_t + F V_{t-1}` (`ma_solves_var`) and has finite first
moment (`ma_lintegral_lt_top`). The proof bounds `E Σ_k ‖F^k‖ ‖E_{t-k}‖` by Tonelli.
Independence of the shocks is not used. This is the representation stated in the dissertation,
Chapter 3, for the stationary law of the VAR.

L² convergence is proved in `VARMAInfinityL2`, strict stationarity and ergodicity in
`VARErgodic`, uniqueness among stationary solutions in `VARUnique`, and Gaussianity of the
limit in `VARGaussian`.
-/

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix Matrix.Norms.Operator

namespace MargEVT
namespace VARMAInfinity

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The MA(∞) sum `V_t = Σ_{ℓ ≥ 0} F^ℓ ε_{t-ℓ}`. -/
noncomputable def maSum (F : Matrix n n ℝ) (ε : ℤ → Ω → (n → ℝ)) (t : ℤ) (ω : Ω) : n → ℝ :=
  ∑' ℓ : ℕ, F ^ ℓ *ᵥ ε (t - ℓ) ω

/-- The nonnegative majorant `Σ_ℓ ‖F^ℓ‖ ‖ε_{t-ℓ}‖`, in `ℝ≥0∞`. -/
noncomputable def majorant (F : Matrix n n ℝ) (ε : ℤ → Ω → (n → ℝ)) (t : ℤ) (ω : Ω) : ℝ≥0∞ :=
  ∑' ℓ : ℕ, ((‖F ^ ℓ‖₊ * ‖ε (t - ℓ) ω‖₊ : ℝ≥0) : ℝ≥0∞)

/-- `Σ_ℓ ‖F^ℓ‖ < ∞` as a series in `ℝ≥0∞`. -/
lemma tsum_nnnorm_pow_ne_top {F : Matrix n n ℝ} (hF : VAR.GeomDecay F) :
    ∑' ℓ : ℕ, ((‖F ^ ℓ‖₊ : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := by
  rw [ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
  simpa using hF.summable_norm

/-- `E Σ_ℓ ‖F^ℓ‖ ‖ε_{t-ℓ}‖ = (Σ_ℓ ‖F^ℓ‖) E‖ε_0‖ < ∞`. -/
theorem lintegral_majorant_lt_top {F : Matrix n n ℝ} (hF : VAR.GeomDecay F)
    {ε : ℤ → Ω → (n → ℝ)} (hmeas : ∀ t, Measurable (ε t))
    (hident : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hint : Integrable (ε 0) P) (t : ℤ) :
    ∫⁻ ω, majorant F ε t ω ∂P < ⊤ := by
  have hB : ∀ s, ∫⁻ ω, (‖ε s ω‖₊ : ℝ≥0∞) ∂P = ∫⁻ ω, (‖ε 0 ω‖₊ : ℝ≥0∞) ∂P := by
    intro s
    have := (hident s).comp (measurable_nnnorm.coe_nnreal_ennreal)
    exact this.lintegral_eq
  have hB0 : ∫⁻ ω, (‖ε 0 ω‖₊ : ℝ≥0∞) ∂P ≠ ⊤ := by
    have := hint.hasFiniteIntegral
    rw [HasFiniteIntegral] at this
    simpa [enorm_eq_nnnorm] using this.ne
  unfold majorant
  rw [lintegral_tsum (fun ℓ => (((hmeas _).nnnorm.const_mul _).coe_nnreal_ennreal).aemeasurable)]
  simp_rw [ENNReal.coe_mul]
  have : ∀ ℓ : ℕ, ∫⁻ ω, (‖F ^ ℓ‖₊ : ℝ≥0∞) * (‖ε (t - ℓ) ω‖₊ : ℝ≥0∞) ∂P =
      (‖F ^ ℓ‖₊ : ℝ≥0∞) * ∫⁻ ω, (‖ε 0 ω‖₊ : ℝ≥0∞) ∂P := by
    intro ℓ
    rw [lintegral_const_mul _ (hmeas _).nnnorm.coe_nnreal_ennreal, hB]
  simp_rw [this]
  rw [ENNReal.tsum_mul_right]
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.2 (tsum_nnnorm_pow_ne_top hF))
    (lt_top_iff_ne_top.2 hB0)

/-- If the majorant is finite, the MA(∞) series converges absolutely. -/
lemma summable_of_majorant {F : Matrix n n ℝ} {ε : ℤ → Ω → (n → ℝ)} {t : ℤ} {ω : Ω}
    (h : majorant F ε t ω ≠ ⊤) : Summable (fun ℓ : ℕ => F ^ ℓ *ᵥ ε (t - ℓ) ω) := by
  unfold majorant at h
  rw [ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe] at h
  refine Summable.of_norm_bounded h (fun ℓ => ?_)
  simpa using Matrix.linfty_opNorm_mulVec (F ^ ℓ) (ε (t - ℓ) ω)

/-- The MA(∞) series converges almost surely, for all `t ∈ ℤ` simultaneously. -/
theorem ma_summable_ae {F : Matrix n n ℝ} (hF : VAR.GeomDecay F)
    {ε : ℤ → Ω → (n → ℝ)} (hmeas : ∀ t, Measurable (ε t))
    (hident : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hint : Integrable (ε 0) P) :
    ∀ᵐ ω ∂P, ∀ t : ℤ, Summable (fun ℓ : ℕ => F ^ ℓ *ᵥ ε (t - ℓ) ω) := by
  rw [ae_all_iff]
  intro t
  have hm : Measurable (majorant F ε t) := by
    have e : majorant F ε t = fun ω => ⨆ N : ℕ, ∑ ℓ ∈ Finset.range N,
        ((‖F ^ ℓ‖₊ * ‖ε (t - ℓ) ω‖₊ : ℝ≥0) : ℝ≥0∞) := by
      funext ω
      exact ENNReal.tsum_eq_iSup_nat
    rw [e]
    exact Measurable.iSup fun N => Finset.measurable_sum _ fun ℓ _ =>
      ((hmeas _).nnnorm.const_mul _).coe_nnreal_ennreal
  filter_upwards [ae_lt_top hm (lintegral_majorant_lt_top hF hmeas hident hint t).ne]
    with ω hω
  exact summable_of_majorant hω.ne

/-- If both series converge, `Σ_ℓ F^ℓ e_ℓ = e_0 + F Σ_ℓ F^ℓ e_{ℓ+1}`. -/
lemma tsum_shift {F : Matrix n n ℝ} {e : ℕ → n → ℝ}
    (h0 : Summable (fun ℓ : ℕ => F ^ ℓ *ᵥ e ℓ))
    (h1 : Summable (fun ℓ : ℕ => F ^ ℓ *ᵥ e (ℓ + 1))) :
    ∑' ℓ : ℕ, F ^ ℓ *ᵥ e ℓ = e 0 + F *ᵥ ∑' ℓ : ℕ, F ^ ℓ *ᵥ e (ℓ + 1) := by
  rw [h0.tsum_eq_zero_add]
  congr 1
  · simp
  · let L : (n → ℝ) →L[ℝ] (n → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin F)
    have hL : ∀ x, L x = F *ᵥ x := fun x => rfl
    rw [← hL, L.map_tsum h1]
    refine tsum_congr fun ℓ => ?_
    rw [hL, Matrix.mulVec_mulVec, pow_succ']

/-- Almost surely, for every `t ∈ ℤ`, the MA(∞) series converges and
`V_t = ε_t + F V_{t-1}` (companion form, no intercept). -/
theorem ma_solves_var {F : Matrix n n ℝ} (hF : VAR.GeomDecay F)
    {ε : ℤ → Ω → (n → ℝ)} (hmeas : ∀ t, Measurable (ε t))
    (hident : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hint : Integrable (ε 0) P) :
    ∀ᵐ ω ∂P, ∀ t : ℤ, Summable (fun ℓ : ℕ => F ^ ℓ *ᵥ ε (t - ℓ) ω) ∧
      maSum F ε t ω = ε t ω + F *ᵥ maSum F ε (t - 1) ω := by
  filter_upwards [ma_summable_ae hF hmeas hident hint] with ω hω t
  refine ⟨hω t, ?_⟩
  have h1 : Summable (fun ℓ : ℕ => F ^ ℓ *ᵥ ε (t - ((ℓ + 1 : ℕ) : ℤ)) ω) := by
    have := hω (t - 1)
    refine this.congr fun ℓ => ?_
    rw [show t - ((ℓ + 1 : ℕ) : ℤ) = t - 1 - ℓ by push_cast; ring]
  have := tsum_shift (F := F) (e := fun ℓ : ℕ => ε (t - ℓ) ω) (hω t) h1
  unfold maSum
  rw [this]
  simp only [Nat.cast_zero, sub_zero]
  congr 2
  refine tsum_congr fun ℓ => ?_
  rw [show t - ((ℓ + 1 : ℕ) : ℤ) = t - 1 - ℓ by push_cast; ring]

/-- `E‖V_t‖ < ∞`. -/
theorem ma_lintegral_lt_top {F : Matrix n n ℝ} (hF : VAR.GeomDecay F)
    {ε : ℤ → Ω → (n → ℝ)} (hmeas : ∀ t, Measurable (ε t))
    (hident : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hint : Integrable (ε 0) P) (t : ℤ) :
    ∫⁻ ω, (‖maSum F ε t ω‖₊ : ℝ≥0∞) ∂P < ⊤ := by
  refine lt_of_le_of_lt (lintegral_mono fun ω => ?_)
    (lintegral_majorant_lt_top hF hmeas hident hint t)
  by_cases h : majorant F ε t ω = ⊤
  · rw [h]; exact le_top
  · have hs := summable_of_majorant h
    unfold majorant at h ⊢
    have hsn : Summable (fun ℓ : ℕ => ‖F ^ ℓ‖₊ * ‖ε (t - ℓ) ω‖₊) :=
      ENNReal.tsum_coe_ne_top_iff_summable.1 h
    rw [← ENNReal.coe_tsum hsn, ENNReal.coe_le_coe]
    unfold maSum
    have hb : ∀ ℓ : ℕ, ‖F ^ ℓ *ᵥ ε (t - ℓ) ω‖₊ ≤ ‖F ^ ℓ‖₊ * ‖ε (t - ℓ) ω‖₊ := fun ℓ => by
      have := Matrix.linfty_opNorm_mulVec (F ^ ℓ) (ε (t - ℓ) ω)
      exact_mod_cast this
    have hs2 := NNReal.summable_of_le hb hsn
    calc ‖∑' ℓ : ℕ, F ^ ℓ *ᵥ ε (t - ℓ) ω‖₊
        ≤ ∑' ℓ : ℕ, ‖F ^ ℓ *ᵥ ε (t - ℓ) ω‖₊ := nnNorm_tsum_le hs2
      _ ≤ ∑' ℓ : ℕ, ‖F ^ ℓ‖₊ * ‖ε (t - ℓ) ω‖₊ := hs2.tsum_le_tsum hb hsn

end VARMAInfinity
end MargEVT

#print axioms MargEVT.VARMAInfinity.lintegral_majorant_lt_top
#print axioms MargEVT.VARMAInfinity.ma_summable_ae
#print axioms MargEVT.VARMAInfinity.ma_solves_var
#print axioms MargEVT.VARMAInfinity.ma_lintegral_lt_top
