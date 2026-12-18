import MargEVTFormal.VARMAInfinityL2
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Gaussianidade da solução estacionária do VAR

Fecha a última lacuna declarada em `VARMAInfinity.lean`: com inovações i.i.d. gaussianas, a
soma MA(∞) `V_t = Σ_{ℓ ≥ 0} F^ℓ ε_{t−ℓ}` é gaussiana (`ma_hasGaussianLaw`).

O ingrediente geral é `hasGaussianLaw_of_tendsto`: **um limite de variáveis reais gaussianas,
quase certo e em L¹, é gaussiano.** Prova pelas funções características:

* `φ_N(t) = exp(i m_N t − v_N t²/2) → φ(t)` (convergência dominada, `tendsto_charFun_map`);
* as médias convergem pela convergência em L¹;
* as variâncias convergem porque `|φ_N(t₀)| = exp(−v_N t₀²/2)` e `φ(t₀) ≠ 0` para algum
  `t₀ ≠ 0` (continuidade de `φ` em `0`, `φ(0) = 1`);
* logo `φ(t) = exp(i m t − v t²/2)`, e a unicidade da função característica identifica a lei
  como `N(m, v)`.

Para o VAR: as somas parciais são gaussianas (soma finita de gaussianas independentes,
`iIndepFun.hasGaussianLaw_fun_sum`), convergem q.c. (`ma_summable_ae`) e em L²
(`ma_L2`), e uma lei sobre `ℝⁿ` é gaussiana quando todas as suas projeções lineares o são.
-/

open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Matrix Matrix.Norms.Operator

namespace MargEVT
namespace VARGaussian

open VARMAInfinity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A função característica da lei converge sob convergência quase certa. -/
lemma tendsto_charFun_map {Y : ℕ → Ω → ℝ} {Z : Ω → ℝ} (hY : ∀ N, AEMeasurable (Y N) P)
    (hZ : AEMeasurable Z P) (hlim : ∀ᵐ ω ∂P, Tendsto (fun N => Y N ω) atTop (𝓝 (Z ω)))
    (t : ℝ) :
    Tendsto (fun N => charFun (P.map (Y N)) t) atTop (𝓝 (charFun (P.map Z) t)) := by
  have hg : Continuous fun x : ℝ => Complex.exp (t * x * Complex.I) := by fun_prop
  have hrw : ∀ X : Ω → ℝ, AEMeasurable X P →
      charFun (P.map X) t = ∫ ω, Complex.exp (t * X ω * Complex.I) ∂P := by
    intro X hX
    rw [charFun_apply_real, integral_map hX hg.aestronglyMeasurable]
  have hfun : (fun N => charFun (P.map (Y N)) t) =
      fun N => ∫ ω, Complex.exp (t * Y N ω * Complex.I) ∂P := funext fun N => hrw _ (hY N)
  rw [hfun, hrw Z hZ]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun N => hg.comp_aestronglyMeasurable (hY N).aestronglyMeasurable) (integrable_const _)
    (fun N => ae_of_all _ fun ω => ?_) ?_
  · exact le_of_eq (by rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  · filter_upwards [hlim] with ω hω
    exact (hg.tendsto _).comp hω

/-- **Limites de gaussianas são gaussianos.** Se `Y_N` são variáveis reais gaussianas e
`Y_N → Z` quase certamente e em L¹, então `Z` é gaussiana. -/
theorem hasGaussianLaw_of_tendsto {Y : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    (hG : ∀ N, HasGaussianLaw (Y N) P) (hZ : AEMeasurable Z P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun N => Y N ω) atTop (𝓝 (Z ω)))
    (hL1 : Tendsto (fun N => ∫⁻ ω, ‖Y N ω - Z ω‖ₑ ∂P) atTop (𝓝 0)) :
    HasGaussianLaw Z P := by
  have hφN : ∀ N (t : ℝ), charFun (P.map (Y N)) t = Complex.exp (t * (P[Y N] : ℝ) * Complex.I
      - ((Var[Y N; P].toNNReal : ℝ) : ℂ) * t ^ 2 / 2) := by
    intro N t
    rw [(hG N).map_eq_gaussianReal, charFun_gaussianReal]
  have hφ := tendsto_charFun_map (fun N => (hG N).aemeasurable) hZ hlim
  -- médias
  have hm : Tendsto (fun N => P[Y N]) atTop (𝓝 (P[Z])) :=
    tendsto_integral_of_L1 Z hZ.aestronglyMeasurable
      (Eventually.of_forall fun N => (hG N).integrable) hL1
  -- um ponto `t₀ ≠ 0` onde `φ` não se anula
  have h1 : charFun (P.map Z) 0 = 1 := by simp [charFun_zero]
  have hev : ∀ᶠ s in 𝓝[≠] (0 : ℝ), charFun (P.map Z) s ≠ 0 :=
    nhdsWithin_le_nhds ((continuous_charFun (μ := P.map Z)).continuousAt.eventually_ne
      (by rw [h1]; exact one_ne_zero))
  obtain ⟨t₀, ht₀, ht₀0⟩ := (hev.and eventually_mem_nhdsWithin).exists
  have ht₀0' : t₀ ≠ 0 := Set.mem_compl_singleton_iff.mp ht₀0
  have ht2 : t₀ ^ 2 ≠ 0 := pow_ne_zero 2 ht₀0'
  -- variâncias, pelo módulo de `φ_N(t₀)`
  have hnorm : ∀ N, ‖charFun (P.map (Y N)) t₀‖ =
      Real.exp (-((Var[Y N; P].toNNReal : ℝ) * t₀ ^ 2 / 2)) := by
    intro N
    have : (t₀ : ℂ) * (P[Y N] : ℝ) * Complex.I - ((Var[Y N; P].toNNReal : ℝ) : ℂ) * t₀ ^ 2 / 2
        = ((t₀ * P[Y N] : ℝ) : ℂ) * Complex.I
          - (((Var[Y N; P].toNNReal : ℝ) * t₀ ^ 2 / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hφN, this, Complex.norm_exp]
    congr 1
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hvform : ∀ N, (Var[Y N; P].toNNReal : ℝ) =
      -2 * Real.log ‖charFun (P.map (Y N)) t₀‖ / t₀ ^ 2 := by
    intro N
    rw [hnorm, Real.log_exp, eq_div_iff ht2]
    ring
  obtain ⟨vlim, hvlim⟩ : ∃ v : ℝ, v = -2 * Real.log ‖charFun (P.map Z) t₀‖ / t₀ ^ 2 :=
    ⟨_, rfl⟩
  have hv : Tendsto (fun N => (Var[Y N; P].toNNReal : ℝ)) atTop (𝓝 vlim) := by
    have hn : Tendsto (fun N => ‖charFun (P.map (Y N)) t₀‖) atTop
        (𝓝 ‖charFun (P.map Z) t₀‖) := (hφ t₀).norm
    have hlog := (Real.continuousAt_log (norm_ne_zero_iff.mpr ht₀)).tendsto.comp hn
    rw [show (fun N => (Var[Y N; P].toNNReal : ℝ)) =
      fun N => -2 * Real.log ‖charFun (P.map (Y N)) t₀‖ / t₀ ^ 2 from funext hvform]
    rw [hvlim]
    exact (hlog.const_mul (-2)).div_const (t₀ ^ 2)
  have hvlim0 : 0 ≤ vlim := ge_of_tendsto' hv fun N => NNReal.coe_nonneg _
  -- a função característica do limite é gaussiana
  have hφZ : ∀ t : ℝ, charFun (P.map Z) t =
      Complex.exp (t * (P[Z] : ℝ) * Complex.I - (vlim : ℂ) * t ^ 2 / 2) := by
    intro t
    have hm' : Tendsto (fun N => ((P[Y N] : ℝ) : ℂ)) atTop (𝓝 ((P[Z] : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hm
    have hv' : Tendsto (fun N => ((Var[Y N; P].toNNReal : ℝ) : ℂ)) atTop (𝓝 (vlim : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hv
    have h2 : Tendsto (fun N => Complex.exp (t * (P[Y N] : ℝ) * Complex.I
        - ((Var[Y N; P].toNNReal : ℝ) : ℂ) * t ^ 2 / 2)) atTop
        (𝓝 (Complex.exp (t * (P[Z] : ℝ) * Complex.I - (vlim : ℂ) * t ^ 2 / 2))) :=
      (((tendsto_const_nhds.mul hm').mul tendsto_const_nhds).sub
        ((hv'.mul tendsto_const_nhds).div_const 2)).cexp
    have h2' : Tendsto (fun N => charFun (P.map (Y N)) t) atTop
        (𝓝 (Complex.exp (t * (P[Z] : ℝ) * Complex.I - (vlim : ℂ) * t ^ 2 / 2))) :=
      h2.congr fun N => (hφN N t).symm
    exact tendsto_nhds_unique (hφ t) h2'
  have hmap : P.map Z = gaussianReal (P[Z]) vlim.toNNReal := by
    apply Measure.ext_of_charFun
    funext t
    rw [hφZ, charFun_gaussianReal, Real.coe_toNNReal _ hvlim0]
  exact ⟨hZ, by rw [hmap]; infer_instance⟩

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **A solução MA(∞) do VAR com inovações i.i.d. gaussianas é gaussiana.** -/
theorem ma_hasGaussianLaw {F : Matrix n n ℝ} (hF : VAR.GeomDecay F)
    {ε : ℤ → Ω → (n → ℝ)} (hmeas : ∀ t, Measurable (ε t)) (hind : iIndepFun ε P)
    (hident : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hG : HasGaussianLaw (ε 0) P) (t : ℤ) :
    HasGaussianLaw (maSum F ε t) P := by
  have hmv : ∀ M : Matrix n n ℝ, Measurable (fun v : n → ℝ => M *ᵥ v) := fun M =>
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  have hGs : ∀ s, HasGaussianLaw (ε s) P := fun s =>
    ⟨(hmeas s).aemeasurable, by rw [(hident s).map_eq]; exact hG.isGaussian_map⟩
  have hXm : Measurable (maSum F ε t) := by
    unfold maSum
    exact Measurable.tsum fun ℓ => (hmv _).comp (hmeas _)
  set S : ℕ → Ω → (n → ℝ) := fun N ω => ∑ ℓ ∈ range N, F ^ ℓ *ᵥ ε (t - ℓ) ω with hS
  have hSm : ∀ N, Measurable (S N) := fun N =>
    Finset.measurable_sum _ fun ℓ _ => (hmv _).comp (hmeas _)
  -- somas parciais gaussianas
  have hSG : ∀ N, HasGaussianLaw (S N) P := by
    intro N
    let X' : Fin N → Ω → (n → ℝ) := fun i ω => F ^ (i : ℕ) *ᵥ ε (t - (i : ℕ)) ω
    have hinj : Function.Injective fun i : Fin N => t - ((i : ℕ) : ℤ) := by
      intro a b h
      exact Fin.ext (by simpa using h)
    have hind' : iIndepFun X' P :=
      (hind.precomp hinj).comp (fun i v => F ^ (i : ℕ) *ᵥ v) (fun i => hmv _)
    have hGi : ∀ i, HasGaussianLaw (X' i) P := fun i =>
      ((hGs (t - (i : ℕ))).map_fun (Matrix.mulVecLin (F ^ (i : ℕ))).toContinuousLinearMap).congr
        (ae_of_all _ fun ω => by
          simp only [X', LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply])
    have hsum := iIndepFun.hasGaussianLaw_fun_sum hGi hind'
    have : S N = fun ω => ∑ i : Fin N, X' i ω := funext fun ω =>
      Finset.sum_range (fun ℓ => F ^ ℓ *ᵥ ε (t - ℓ) ω)
    rw [this]
    exact hsum
  -- convergência q.c. e em L²
  have hsumm := ma_summable_ae hF hmeas hident hG.integrable
  have hL2 := (ma_L2 hF hmeas hident hG.memLp_two t).2
  refine ⟨hXm.aemeasurable, isGaussian_of_map_eq_gaussianReal fun L => ?_⟩
  rw [Measure.map_map L.measurable hXm]
  have hZ : HasGaussianLaw (fun ω => L (maSum F ε t ω)) P := by
    refine hasGaussianLaw_of_tendsto (Y := fun N ω => L (S N ω)) (fun N => (hSG N).map_fun L)
      (L.measurable.comp hXm).aemeasurable ?_ ?_
    · filter_upwards [hsumm] with ω hω
      exact (L.continuous.tendsto _).comp (hω t).hasSum.tendsto_sum_nat
    · have hbound : ∀ N, ∫⁻ ω, ‖L (S N ω) - L (maSum F ε t ω)‖ₑ ∂P ≤
          ‖L‖ₑ * eLpNorm (fun ω => maSum F ε t ω - ∑ ℓ ∈ range N, F ^ ℓ *ᵥ ε (t - ℓ) ω) 2 P := by
        intro N
        calc ∫⁻ ω, ‖L (S N ω) - L (maSum F ε t ω)‖ₑ ∂P
            ≤ ∫⁻ ω, ‖L‖ₑ * ‖maSum F ε t ω - S N ω‖ₑ ∂P := by
              refine lintegral_mono fun ω => ?_
              rw [← map_sub, eNorm_sub_rev]
              exact L.le_opENorm _
          _ = ‖L‖ₑ * ∫⁻ ω, ‖maSum F ε t ω - S N ω‖ₑ ∂P :=
              lintegral_const_mul' _ _ eNorm_ne_top
          _ = ‖L‖ₑ * eLpNorm (fun ω => maSum F ε t ω - S N ω) 1 P := by
              rw [eLpNorm_one_eq_lintegral_eNorm (f := fun ω => maSum F ε t ω - S N ω)
                (hXm.sub (hSm N)).aestronglyMeasurable]
          _ ≤ ‖L‖ₑ * eLpNorm (fun ω => maSum F ε t ω - S N ω) 2 P := by
              gcongr ‖L‖ₑ * ?_
              exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
      have hup : Tendsto (fun N => ‖L‖ₑ * eLpNorm (fun ω => maSum F ε t ω -
          ∑ ℓ ∈ range N, F ^ ℓ *ᵥ ε (t - ℓ) ω) 2 P) atTop (𝓝 0) := by
        have := ENNReal.Tendsto.const_mul hL2 (a := ‖L‖ₑ) (Or.inr eNorm_ne_top)
        rwa [mul_zero] at this
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
        (fun _ => zero_le) hbound
  exact ⟨_, _, hZ.map_eq_gaussianReal⟩

end VARGaussian
end MargEVT
