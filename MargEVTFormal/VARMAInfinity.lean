/-
Fecha em parte a lacuna declarada em `VARStable.lean` (item 5): a
representação MA(∞) do VAR estável como série aleatória (dissertação, cap. 3,
03_methodology.tex, `prop:var_stationary_law`, eq. `var_ma_infinity`,
linhas 3183 a 3214: "Iterating the companion recursion backward yields the
convergent causal linear representation").

## Como ler este arquivo (para a defesa)

Na forma companheira `S_t = F S_{t-1} + E_t`, a solução causal é
`S_t = Σ_{k ≥ 0} F^k E_{t-k}`. É uma série de VETORES ALEATÓRIOS; ela
converge em que sentido? A resposta usa só o decaimento geométrico
`‖F^k‖ ≤ C r^k` (de `ρ(F) < 1`, `VARStable.lean`) e um primeiro momento
finito dos choques:

  `E Σ_k ‖F^k‖ ‖E_{t-k}‖ = Σ_k ‖F^k‖ E‖E_0‖ ≤ C E‖E_0‖ / (1 - r) < ∞`

(Tonelli: soma e esperança de termos não negativos comutam). Uma variável
não negativa com esperança finita é finita quase certamente; logo, quase
certamente, `Σ_k ‖F^k E_{t-k}‖ < ∞` e a série converge ABSOLUTAMENTE
(`ma_summable_ae`). Fazendo isso para todos os `t ∈ ℤ` de uma vez (conjunto
enumerável), o limite `V_t = Σ_k F^k E_{t-k}` resolve a recursão
`V_t = E_t + F V_{t-1}` para todo `t`, quase certamente (`ma_solves_var`),
e tem primeiro momento finito (`ma_lintegral_lt_top`).

Não se usa independência: basta os choques terem a mesma lei e
`E‖E_0‖ < ∞` (no texto, gaussianos i.i.d., o que é mais que suficiente).

## Mapa (texto → Lean)

* `F` (forma companheira) → `F : Matrix n n ℝ` com `VAR.GeomDecay F` (norma
  operador `ℓ∞`, a mesma de `VARStable.lean`).
* `E_t` → `ε t : Ω → (n → ℝ)`, `t ∈ ℤ` (sequência bilateral de choques).
* `Ψ_ℓ ε_{k-ℓ}` (eq. `var_ma_infinity`) → `F^ℓ *ᵥ ε (t - ℓ)` (na forma
  companheira, `Ψ_ℓ` é o bloco `(0,0)` de `F^ℓ`).
* `V_t` → `maSum F ε t ω = Σ' ℓ, F^ℓ *ᵥ ε (t - ℓ) ω`.

## Hipóteses e lacunas

1. `ε t` mensuráveis, identicamente distribuídos, `E‖ε_0‖ < ∞`.
2. **Não formalizado (lacunas restantes):** a convergência em `L²` (com
   `E‖ε_0‖² < ∞` ela vale pelo mesmo argumento com a desigualdade de
   Minkowski, mas não foi escrita), a gaussianidade do limite, a
   estacionariedade estrita como processo, a ergodicidade e a unicidade
   entre soluções estacionárias não gaussianas.
-/
import MargEVTFormal.VARStable

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix Matrix.Norms.Operator

namespace MargEVT
namespace VARMAInfinity

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Soma MA(∞) `V_t = Σ_{ℓ ≥ 0} F^ℓ ε_{t-ℓ}`. -/
noncomputable def maSum (F : Matrix n n ℝ) (ε : ℤ → Ω → (n → ℝ)) (t : ℤ) (ω : Ω) : n → ℝ :=
  ∑' ℓ : ℕ, F ^ ℓ *ᵥ ε (t - ℓ) ω

/-- Majorante não negativa `Σ_ℓ ‖F^ℓ‖ ‖ε_{t-ℓ}‖` (em `ℝ≥0∞`). -/
noncomputable def majorant (F : Matrix n n ℝ) (ε : ℤ → Ω → (n → ℝ)) (t : ℤ) (ω : Ω) : ℝ≥0∞ :=
  ∑' ℓ : ℕ, ((‖F ^ ℓ‖₊ * ‖ε (t - ℓ) ω‖₊ : ℝ≥0) : ℝ≥0∞)

/-- `Σ_ℓ ‖F^ℓ‖ < ∞` como série em `ℝ≥0∞`. -/
lemma tsum_nnnorm_pow_ne_top {F : Matrix n n ℝ} (hF : VAR.GeomDecay F) :
    ∑' ℓ : ℕ, ((‖F ^ ℓ‖₊ : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := by
  rw [ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
  simpa using hF.summable_norm

/-- **Primeiro momento da majorante** (Tonelli):
`E Σ_ℓ ‖F^ℓ‖ ‖ε_{t-ℓ}‖ = (Σ_ℓ ‖F^ℓ‖) E‖ε_0‖ < ∞`. -/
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

/-- Se a majorante é finita, a série MA(∞) converge absolutamente. -/
lemma summable_of_majorant {F : Matrix n n ℝ} {ε : ℤ → Ω → (n → ℝ)} {t : ℤ} {ω : Ω}
    (h : majorant F ε t ω ≠ ⊤) : Summable (fun ℓ : ℕ => F ^ ℓ *ᵥ ε (t - ℓ) ω) := by
  unfold majorant at h
  rw [ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe] at h
  refine Summable.of_norm_bounded h (fun ℓ => ?_)
  simpa using Matrix.linfty_opNorm_mulVec (F ^ ℓ) (ε (t - ℓ) ω)

/-- **Convergência quase certa da série MA(∞)**, para todos os instantes
`t ∈ ℤ` simultaneamente. -/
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

/-- Identidade determinística: se as duas séries convergem,
`Σ_ℓ F^ℓ e_ℓ = e_0 + F Σ_ℓ F^ℓ e_{ℓ+1}`. -/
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

/-- **A soma MA(∞) resolve o VAR** (forma companheira, sem intercepto):
quase certamente, para todo `t ∈ ℤ`, a série converge e
`V_t = ε_t + F V_{t-1}`. -/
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

/-- **Primeiro momento finito** do limite: `E‖V_t‖ < ∞`. -/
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
