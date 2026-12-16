import MargEVTFormal.VARMAInfinity

/-!
# A série MA(∞) do VAR estável converge em L²

Fecha a primeira lacuna declarada em `VARMAInfinity.lean`: com choques identicamente distribuídos
e `E‖ε_0‖² < ∞`, a soma `V_t = Σ_ℓ F^ℓ ε_{t−ℓ}` (definida pontualmente em `maSum`) tem segundo
momento finito e as somas parciais convergem para ela em L² (`ma_L2`).

Prova: cada termo está em L² com `‖F^ℓ ε_{t−ℓ}‖_{L²} ≤ ‖F^ℓ‖ ‖ε_0‖_{L²}` (mesma lei para todo
`t`); como `Σ_ℓ ‖F^ℓ‖ < ∞` (decaimento geométrico, `VARStable.lean`), as normas em L² são
somáveis e a série converge no espaço completo L² (desigualdade de Minkowski embutida na
completude). O limite em L² coincide quase certamente com a soma pontual
(`Lp.coeFn_tsum`), de modo que é o mesmo `V_t` de `VARMAInfinity.lean`.

Como em `VARMAInfinity.lean`, não se usa independência.
-/

open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Matrix Matrix.Norms.Operator

namespace MargEVT
namespace VARMAInfinity

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Convergência em L² da representação MA(∞)**: `V_t ∈ L²` e
`E‖V_t − Σ_{ℓ<N} F^ℓ ε_{t−ℓ}‖² → 0`. -/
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
  -- normas em L² somáveis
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
  -- identificação quase certa com a soma pontual
  have hall : ∀ᵐ ω ∂P, ∀ ℓ, g ℓ ω = term ℓ ω :=
    ae_all_iff.2 fun ℓ => (hT ℓ).coeFn_toLp
  have hSeq : (⇑(∑' ℓ, g ℓ) : Ω → n → ℝ) =ᵐ[P] maSum F ε t := by
    filter_upwards [Lp.coeFn_tsum hsum, hall] with ω h1 h2'
    rw [h1]
    simp only [maSum]
    exact tsum_congr fun ℓ => h2' ℓ
  have hmem : MemLp (maSum F ε t) 2 P := (Lp.memLp (∑' ℓ, g ℓ)).ae_eq hSeq
  refine ⟨hmem, ?_⟩
  -- somas parciais → S em L²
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
