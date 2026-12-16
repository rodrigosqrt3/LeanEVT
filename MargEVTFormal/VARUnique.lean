import MargEVTFormal.VARMAInfinity

/-!
# Unicidade da solução estacionária do VAR

Fecha a lacuna "unicidade entre soluções estacionárias" de `VARMAInfinity.lean` (dissertação,
`03_methodology.tex`, discussão da representação MA(∞): a solução estacionária é única porque a
recursão homogênea esquece a condição inicial).

Enunciado (`var_stationary_unique`): se `Y` resolve quase certamente `Y_t = ε_t + F Y_{t−1}` para
todo `t ∈ ℤ` e os `Y_t` são identicamente distribuídos (estacionariedade marginal basta), então
`Y_t = Σ_{ℓ ≥ 0} F^ℓ ε_{t−ℓ}` quase certamente, para todo `t`.

Prova: iterando a recursão `N` vezes,
`Y_t = Σ_{ℓ<N} F^ℓ ε_{t−ℓ} + F^N Y_{t−N}` (`iterate_recursion`). O resto satisfaz
`‖F^N Y_{t−N}‖ ≤ ‖F^N‖ ‖Y_{t−N}‖`, e `‖Y_{t−N}‖` tem a mesma lei que `‖Y_0‖`, logo o resto
tende a zero em probabilidade (`‖F^N‖ → 0`, decaimento geométrico). Assim as somas parciais
convergem em probabilidade para `Y_t`; como também convergem quase certamente para a soma
MA(∞), os limites coincidem quase certamente (`tendstoInMeasure_ae_unique`).

Nenhuma independência nem momento de `Y` é usado; a gaussianidade não é formalizada.
-/

open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Matrix Matrix.Norms.Operator

namespace MargEVT
namespace VARUnique

open VARMAInfinity

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Iteração determinística da recursão**: `Y_t = Σ_{ℓ<N} F^ℓ e_{t−ℓ} + F^N Y_{t−N}`. -/
lemma iterate_recursion {F : Matrix n n ℝ} {e Y : ℤ → n → ℝ}
    (h : ∀ t, Y t = e t + F *ᵥ Y (t - 1)) (t : ℤ) (N : ℕ) :
    Y t = (∑ ℓ ∈ range N, F ^ ℓ *ᵥ e (t - ℓ)) + F ^ N *ᵥ Y (t - N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih, sum_range_succ, h (t - N), Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ]
    rw [show t - (N : ℤ) - 1 = t - ((N + 1 : ℕ) : ℤ) by push_cast; ring]
    abel

/-- **Unicidade da solução estacionária.** Toda solução quase certa da recursão VAR com
marginais identicamente distribuídas coincide quase certamente com a soma MA(∞). -/
theorem var_stationary_unique {F : Matrix n n ℝ} (hF : VAR.GeomDecay F) [IsProbabilityMeasure P]
    {ε Y : ℤ → Ω → (n → ℝ)} (hε : ∀ t, Measurable (ε t)) (hY : ∀ t, Measurable (Y t))
    (hYid : ∀ t, IdentDistrib (Y t) (Y 0) P P)
    (hrec : ∀ᵐ ω ∂P, ∀ t, Y t ω = ε t ω + F *ᵥ Y (t - 1) ω)
    (hsum : ∀ᵐ ω ∂P, ∀ t, Summable (fun ℓ : ℕ => F ^ ℓ *ᵥ ε (t - ℓ) ω)) (t : ℤ) :
    Y t =ᵐ[P] maSum F ε t := by
  set S : ℕ → Ω → (n → ℝ) := fun N ω => ∑ ℓ ∈ range N, F ^ ℓ *ᵥ ε (t - ℓ) ω with hS
  set G : ℕ → Ω → (n → ℝ) := fun N ω => F ^ N *ᵥ Y (t - N) ω with hG
  have hmv : ∀ M : Matrix n n ℝ, Measurable (fun v : n → ℝ => M *ᵥ v) := fun M =>
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  -- (1) as somas parciais convergem (q.c., logo em medida) para a soma MA(∞)
  have hSm : ∀ N, AEStronglyMeasurable (S N) P := fun N =>
    (Finset.measurable_sum _ fun ℓ _ => (hmv _).comp (hε _)).aestronglyMeasurable
  have hSconv : TendstoInMeasure P S atTop (maSum F ε t) := by
    refine tendstoInMeasure_of_tendsto_ae hSm ?_
    filter_upwards [hsum] with ω hω
    exact (hω t).hasSum.tendsto_sum_nat
  -- (2) o resto `F^N Y_{t−N}` tende a zero em medida
  have hnorm : Tendsto (fun N : ℕ => ‖F ^ N‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hF.tendsto_pow_zero
  have hdom : TendstoInMeasure P (fun (N : ℕ) (ω : Ω) => ‖F ^ N‖ * ‖Y 0 ω‖) atTop
      (fun _ => (0 : ℝ)) := by
    refine tendstoInMeasure_of_tendsto_ae (fun N =>
      ((hY 0).norm.const_mul _).aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
    simpa using hnorm.mul_const ‖Y 0 ω‖
  have hGsmall : ∀ δ, 0 < δ → Tendsto (fun N => P {ω | δ ≤ ‖G N ω‖}) atTop (𝓝 0) := by
    intro δ hδ
    have h0 := (tendstoInMeasure_iff_norm.mp hdom) δ hδ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ => zero_le) fun N => ?_
    have hms : MeasurableSet {y : n → ℝ | δ ≤ ‖F ^ N‖ * ‖y‖} :=
      measurableSet_le measurable_const (measurable_norm.const_mul _)
    calc P {ω | δ ≤ ‖G N ω‖}
        ≤ P (Y (t - N) ⁻¹' {y | δ ≤ ‖F ^ N‖ * ‖y‖}) := by
          refine measure_mono fun ω hω => ?_
          exact le_trans hω (Matrix.linfty_opNorm_mulVec _ _)
      _ = P (Y 0 ⁻¹' {y | δ ≤ ‖F ^ N‖ * ‖y‖}) := (hYid _).measure_mem_eq hms
      _ = P {ω | δ ≤ ‖‖F ^ N‖ * ‖Y 0 ω‖ - 0‖} := by
          congr 1
          ext ω
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  -- (3) logo as somas parciais convergem em medida para `Y_t`
  have hYconv : TendstoInMeasure P (fun N ω => Y t ω - G N ω) atTop (Y t) := by
    refine tendstoInMeasure_iff_norm.mpr fun δ hδ => ?_
    simpa only [sub_sub_cancel_left, norm_neg] using hGsmall δ hδ
  have hSY : TendstoInMeasure P S atTop (Y t) := by
    refine hYconv.congr_left fun N => ?_
    filter_upwards [hrec] with ω hω
    have := iterate_recursion (e := fun s => ε s ω) (Y := fun s => Y s ω) hω t N
    beta_reduce at this
    simp only [hS, hG]
    rw [this]
    abel
  -- (4) unicidade do limite em medida
  exact tendstoInMeasure_ae_unique hSY hSconv

/-- **Forma com inovações i.i.d. integráveis.** Com choques identicamente distribuídos e
`E‖ε_0‖ < ∞`, a soma MA(∞) converge q.c. (`ma_solves_var`), e toda solução estacionária da
recursão é igual a ela: a representação MA(∞) é a única solução estacionária. -/
theorem var_stationary_unique_of_integrable {F : Matrix n n ℝ} (hF : VAR.GeomDecay F)
    [IsProbabilityMeasure P] {ε Y : ℤ → Ω → (n → ℝ)} (hε : ∀ t, Measurable (ε t))
    (hεid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hint : Integrable (ε 0) P)
    (hY : ∀ t, Measurable (Y t)) (hYid : ∀ t, IdentDistrib (Y t) (Y 0) P P)
    (hrec : ∀ᵐ ω ∂P, ∀ t, Y t ω = ε t ω + F *ᵥ Y (t - 1) ω) (t : ℤ) :
    Y t =ᵐ[P] maSum F ε t := by
  refine var_stationary_unique hF hε hY hYid hrec ?_ t
  filter_upwards [ma_solves_var hF hε hεid hint] with ω hω s
  exact (hω s).1

end VARUnique
end MargEVT
