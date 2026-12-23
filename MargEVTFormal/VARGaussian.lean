/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import MargEVTFormal.VARMAInfinityL2
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Gaussianity of the stationary VAR solution

With i.i.d. Gaussian innovations, the MA(∞) sum `V_t = Σ_{ℓ ≥ 0} F^ℓ ε_{t−ℓ}` from
`VARMAInfinity` is Gaussian (`ma_hasGaussianLaw`). The general step is
`hasGaussianLaw_of_tendsto`: an a.s. and L¹ limit of real Gaussian random variables is Gaussian,
proved by showing that the means and variances converge and passing to the limit in the
characteristic functions. The partial sums of the MA(∞) series are Gaussian as finite sums of
independent Gaussians, and a law on `ℝⁿ` is Gaussian when all its linear projections are.
-/

open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Matrix Matrix.Norms.Operator

namespace MargEVT
namespace VARGaussian

open VARMAInfinity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Almost sure convergence implies pointwise convergence of the characteristic functions. -/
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

/-- If `Y_N` are real Gaussian random variables and `Y_N → Z` almost surely and in L¹, then `Z`
is Gaussian. -/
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
  -- the means converge
  have hm : Tendsto (fun N => P[Y N]) atTop (𝓝 (P[Z])) :=
    tendsto_integral_of_L1 Z hZ.aestronglyMeasurable
      (Eventually.of_forall fun N => (hG N).integrable) hL1
  -- a point `t₀ ≠ 0` where `φ` does not vanish
  have h1 : charFun (P.map Z) 0 = 1 := by simp [charFun_zero]
  have hev : ∀ᶠ s in 𝓝[≠] (0 : ℝ), charFun (P.map Z) s ≠ 0 :=
    nhdsWithin_le_nhds ((continuous_charFun (μ := P.map Z)).continuousAt.eventually_ne
      (by rw [h1]; exact one_ne_zero))
  obtain ⟨t₀, ht₀, ht₀0⟩ := (hev.and eventually_mem_nhdsWithin).exists
  have ht₀0' : t₀ ≠ 0 := Set.mem_compl_singleton_iff.mp ht₀0
  have ht2 : t₀ ^ 2 ≠ 0 := pow_ne_zero 2 ht₀0'
  -- the variances converge, via the modulus of `φ_N(t₀)`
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
  -- the characteristic function of the limit is Gaussian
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

/-- The MA(∞) solution of the VAR with i.i.d. Gaussian innovations is Gaussian. -/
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
  -- the partial sums are Gaussian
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
  -- a.s. and L² convergence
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

/-- The stationary solution is jointly Gaussian at finitely many times, i.e. it is a Gaussian
process. -/
theorem ma_jointly_hasGaussianLaw {κ : Type*} [Finite κ] {F : Matrix n n ℝ}
    (hF : VAR.GeomDecay F) {ε : ℤ → Ω → (n → ℝ)} (hmeas : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hident : ∀ t, IdentDistrib (ε t) (ε 0) P P)
    (hG : HasGaussianLaw (ε 0) P) (τ : κ → ℤ) :
    HasGaussianLaw (fun ω i => maSum F ε (τ i) ω) P := by
  classical
  have := Fintype.ofFinite κ
  have hmv : ∀ M : Matrix n n ℝ, Measurable (fun v : n → ℝ => M *ᵥ v) := fun M =>
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  have hGs : ∀ s, HasGaussianLaw (ε s) P := fun s =>
    ⟨(hmeas s).aemeasurable, by rw [(hident s).map_eq]; exact hG.isGaussian_map⟩
  have hXm : ∀ t, Measurable (maSum F ε t) := fun t => by
    unfold maSum
    exact Measurable.tsum fun ℓ => (hmv _).comp (hmeas _)
  set S : ℕ → ℤ → Ω → (n → ℝ) := fun N t ω => ∑ ℓ ∈ range N, F ^ ℓ *ᵥ ε (t - ℓ) ω with hS
  have hSm : ∀ N t, Measurable (S N t) := fun N t =>
    Finset.measurable_sum _ fun ℓ _ => (hmv _).comp (hmeas _)
  -- the joint partial sums are a linear image of finitely many innovations
  have hSG : ∀ N, HasGaussianLaw (fun ω i => S N (τ i) ω) P := by
    intro N
    set s : Finset ℤ := (Finset.univ ×ˢ range N).image fun q : κ × ℕ => τ q.1 - (q.2 : ℤ)
      with hs
    have hmem : ∀ (i : κ) (ℓ : Fin N), τ i - ((ℓ : ℕ) : ℤ) ∈ s := fun i ℓ =>
      Finset.mem_image.mpr ⟨(i, ℓ), Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_range.mpr ℓ.isLt⟩, rfl⟩
    have hjoint : HasGaussianLaw (fun ω (u : s) => ε u ω) P :=
      iIndepFun.hasGaussianLaw (fun u : s => hGs u) (hind.precomp Subtype.val_injective)
    let A : (s → n → ℝ) →ₗ[ℝ] (κ → n → ℝ) :=
      { toFun := fun v i => ∑ ℓ : Fin N, F ^ (ℓ : ℕ) *ᵥ v ⟨_, hmem i ℓ⟩
        map_add' := fun v w => by
          funext i
          simp only [Pi.add_apply, Matrix.mulVec_add, Finset.sum_add_distrib]
        map_smul' := fun c v => by
          funext i
          simp only [Pi.smul_apply, Matrix.mulVec_smul, Finset.smul_sum, RingHom.id_apply] }
    refine (hjoint.map_fun A.toContinuousLinearMap).congr (ae_of_all _ fun ω => ?_)
    funext i
    exact (Finset.sum_range (fun ℓ => F ^ ℓ *ᵥ ε (τ i - ℓ) ω)).symm
  have hZm : Measurable (fun ω i => maSum F ε (τ i) ω) :=
    measurable_pi_iff.mpr fun i => hXm (τ i)
  have hsumm := ma_summable_ae hF hmeas hident hG.integrable
  refine ⟨hZm.aemeasurable, isGaussian_of_map_eq_gaussianReal fun L => ?_⟩
  rw [Measure.map_map L.measurable hZm]
  have hZ : HasGaussianLaw (fun ω => L (fun i => maSum F ε (τ i) ω)) P := by
    refine hasGaussianLaw_of_tendsto (Y := fun N ω => L (fun i => S N (τ i) ω))
      (fun N => (hSG N).map_fun L) (L.measurable.comp hZm).aemeasurable ?_ ?_
    · filter_upwards [hsumm] with ω hω
      exact (L.continuous.tendsto _).comp
        (tendsto_pi_nhds.mpr fun i => (hω (τ i)).hasSum.tendsto_sum_nat)
    · have h1 : ∀ i, Tendsto (fun N => ∫⁻ ω, ‖maSum F ε (τ i) ω - S N (τ i) ω‖ₑ ∂P)
          atTop (𝓝 0) := by
        intro i
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (ma_L2 hF hmeas hident hG.memLp_two (τ i)).2 (fun _ => zero_le) fun N => ?_
        rw [← eLpNorm_one_eq_lintegral_eNorm (f := fun ω => maSum F ε (τ i) ω - S N (τ i) ω)
          ((hXm _).sub (hSm N _)).aestronglyMeasurable]
        exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
      have hbound : ∀ N, ∫⁻ ω, ‖L (fun i => S N (τ i) ω) - L (fun i => maSum F ε (τ i) ω)‖ₑ ∂P ≤
          ‖L‖ₑ * ∑ i, ∫⁻ ω, ‖maSum F ε (τ i) ω - S N (τ i) ω‖ₑ ∂P := by
        intro N
        have hsum : ∑ i, ∫⁻ ω, ‖maSum F ε (τ i) ω - S N (τ i) ω‖ₑ ∂P
            = ∫⁻ ω, ∑ i, ‖maSum F ε (τ i) ω - S N (τ i) ω‖ₑ ∂P :=
          (lintegral_finsetSum _ fun i _ => ((hXm (τ i)).sub (hSm N (τ i))).eNorm).symm
        rw [hsum, ← lintegral_const_mul' _ _ eNorm_ne_top]
        refine lintegral_mono fun ω => ?_
        rw [← map_sub]
        refine (L.le_opENorm _).trans ?_
        gcongr
        rw [eNorm_sub_rev, ← ofReal_norm_eq_enorm]
        simp_rw [← ofReal_norm_eq_enorm]
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => norm_nonneg _]
        refine ENNReal.ofReal_le_ofReal ?_
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
        exact Finset.single_le_sum
          (f := fun i => ‖maSum F ε (τ i) ω - S N (τ i) ω‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
      have hup : Tendsto (fun N => ‖L‖ₑ * ∑ i, ∫⁻ ω, ‖maSum F ε (τ i) ω - S N (τ i) ω‖ₑ ∂P)
          atTop (𝓝 0) := by
        have h0 := tendsto_finsetSum Finset.univ fun i _ => h1 i
        rw [Finset.sum_const_zero] at h0
        have := ENNReal.Tendsto.const_mul h0 (a := ‖L‖ₑ) (Or.inr eNorm_ne_top)
        rwa [mul_zero] at this
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
        (fun _ => zero_le) hbound
  exact ⟨_, _, hZ.map_eq_gaussianReal⟩

end VARGaussian
end MargEVT
