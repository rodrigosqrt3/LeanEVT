/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import MargEVTFormal.PPEquivalence

/-!
# Log-likelihood of the nonhomogeneous Poisson process

The algebra of the NHPP log-likelihood derivation in the dissertation, Chapter 3.
The likelihood of a Poisson process on `[0, T] × (u, ∞)` is taken as a definition
(`ppLogLik`), with the double integral written as an iterated integral. We compute the
exceedance rate `ω_u(t) = [1 + ξ a_u]₊^{-1/ξ}` (`omega_eq`) and the log-intensity
(`log_intensity`, `log_intensity_gumbel`), show that the Riemann sum for the compensator
is exact when the parameters are constant on each step `[t_j, t_j + 1/n_y)`
(`compensator_step`), and obtain the closed form of the log-likelihood with `σ = e^φ`
(`loglik_closed_form`). The Gumbel case is the limit `ξ → 0`
(`compensator_gumbel_limit`, `exceedance_gumbel_limit`, `gpdSurv_continuous_xi`).

The time grid is `t_j = j/n_y`, `j = 0..n-1`. For `ξ_j ≥ 0` with
`1 + ξ_j a_u(t_j) ≤ 0` the integral in `y` diverges; this case is excluded by the
hypothesis `hcomp`. In the dissertation the Riemann sum is an approximation, and the
error from variation of the parameters within a step is not quantified here.
-/

open Real MeasureTheory Set Filter Topology

namespace MargEVT
namespace NHPPLikelihood

/-! ## Definitions -/

/-- Log-likelihood of a Poisson process with intensity `lam` on `[0, T] × (u, ∞)`
with points `(t_i, y_i)`. -/
noncomputable def ppLogLik (lam : ℝ → ℝ → ℝ) (T u : ℝ) {m : ℕ} (tp yp : Fin m → ℝ) : ℝ :=
  ∑ i, Real.log (lam (tp i) (yp i)) - ∫ t in (0 : ℝ)..T, ∫ y in Ioi u, lam t y

/-- NHPP intensity with time-varying parameters. -/
noncomputable def nhppIntensity (μ σ ξ : ℝ → ℝ) (t y : ℝ) : ℝ :=
  ppIntensity (μ t) (σ t) (ξ t) y

/-! ## The integral in `y` -/

/-- For each `t`, `ω_u(t) = ∫_u^∞ λ(t, y) dy = [1 + ξ(t) a_u(t)]₊^{-1/ξ(t)}`
(`exp(-a_u(t))` if `ξ(t) = 0`). -/
theorem omega_eq {μ σ ξ : ℝ → ℝ} {t u : ℝ} (hσ : 0 < σ t)
    (hu : ξ t < 0 ∨ 0 < ppBracket (μ t) (σ t) (ξ t) u) :
    ∫ y in Ioi u, nhppIntensity μ σ ξ t y = gpdSurv (ξ t) (σ t) (u - μ t) :=
  tail_integral hσ hu

/-! ## The exceedance term -/

/-- `log λ = -log σ - (1/ξ + 1) log z` with `z = 1 + ξ(y - μ)/σ > 0` and `ξ ≠ 0`. -/
theorem log_intensity {μ σ ξ y : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0)
    (hq : 0 < ppBracket μ σ ξ y) :
    Real.log (ppIntensity μ σ ξ y) =
      -Real.log σ - (1 / ξ + 1) * Real.log (ppBracket μ σ ξ y) := by
  unfold ppIntensity
  rw [if_neg hξ, if_pos hq, Real.log_mul (inv_ne_zero hσ.ne') (Real.rpow_pos_of_pos hq _).ne',
    Real.log_inv, Real.log_rpow hq]
  ring

/-- Gumbel case: `log λ = -log σ - (y - μ)/σ`. -/
theorem log_intensity_gumbel {μ σ y : ℝ} (hσ : 0 < σ) :
    Real.log (ppIntensity μ σ 0 y) = -Real.log σ - (y - μ) / σ := by
  unfold ppIntensity
  rw [if_pos rfl, Real.log_mul (inv_ne_zero hσ.ne') (Real.exp_pos _).ne', Real.log_inv,
    Real.log_exp]
  ring

/-! ## The compensator as a Riemann sum -/

/-- A function equal to `c` on `(a, b)` has integral `(b - a) c`. -/
lemma piece {ω : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (h : ∀ t ∈ Ioo a b, ω t = c) :
    IntervalIntegrable ω volume a b ∧ ∫ t in a..b, ω t = (b - a) * c := by
  have hcongr : EqOn ω (fun _ => c) (Ioo a b) := h
  have hInt : IntegrableOn ω (Ioo a b) :=
    (integrableOn_congr_fun hcongr measurableSet_Ioo).2 (integrableOn_const measure_Ioo_lt_top.ne)
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]; exact hInt
  · rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const, Real.volume_real_Ioo,
      max_eq_left (sub_nonneg.2 hab), smul_eq_mul]

/-- If `ω` equals `ω(t_j)` on each step `[t_j, t_j + 1/n_y)`, `t_j = j/n_y`, then
`∫_0^{n/n_y} ω(t) dt = (1/n_y) Σ_{j<n} ω(t_j)`. -/
theorem compensator_step {ω : ℝ → ℝ} {n : ℕ} {ny : ℝ} (hny : 0 < ny)
    (hstep : ∀ j < n, ∀ t ∈ Ico ((j : ℝ) / ny) ((j + 1) / ny), ω t = ω (j / ny)) :
    ∫ t in (0 : ℝ)..((n : ℝ) / ny), ω t = (1 / ny) * ∑ j ∈ Finset.range n, ω (j / ny) := by
  have hle : ∀ j : ℕ, (j : ℝ) / ny ≤ ((j : ℝ) + 1) / ny := fun j =>
    div_le_div_of_nonneg_right (by linarith) hny.le
  have hp : ∀ j < n, IntervalIntegrable ω volume ((j : ℝ) / ny) (((j + 1 : ℕ) : ℝ) / ny) ∧
      ∫ t in ((j : ℝ) / ny)..(((j + 1 : ℕ) : ℝ) / ny), ω t =
        ((((j + 1 : ℕ) : ℝ) / ny) - (j : ℝ) / ny) * ω (j / ny) := by
    intro j hj
    push_cast
    exact piece (hle j) (fun t ht => hstep j hj t ⟨ht.1.le, ht.2⟩)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ => (k : ℝ) / ny) (f := ω) (μ := volume) (n := n)
    (fun k hk => (hp k hk).1)
  simp only [Nat.cast_zero, zero_div] at hsum
  rw [← hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [(hp j (Finset.mem_range.1 hj)).2]
  push_cast
  ring

/-! ## The log-likelihood in closed form -/

/-- Closed form of the NHPP log-likelihood with `σ = e^φ`, for parameters constant on
each step, exceedances in the support, `ξ ≠ 0`, and a finite compensator on each step:

`ℓ(θ) = -Σ_i φ(t_i) - Σ_i (1/ξ(t_i) + 1) log(1 + ξ(t_i)(y_i - μ(t_i))/e^{φ(t_i)})
        - (1/n_y) Σ_j [1 + ξ(t_j)(u - μ(t_j))/e^{φ(t_j)}]₊^{-1/ξ(t_j)}`. -/
theorem loglik_closed_form {μ φ ξ : ℝ → ℝ} {u ny : ℝ} {n m : ℕ} (hny : 0 < ny)
    (tp yp : Fin m → ℝ)
    (hstep : ∀ j < n, ∀ t ∈ Ico ((j : ℝ) / ny) ((j + 1) / ny),
      μ t = μ (j / ny) ∧ φ t = φ (j / ny) ∧ ξ t = ξ (j / ny))
    (hξd : ∀ j < n, ξ (j / ny) ≠ 0)
    (hcomp : ∀ j < n, ξ (j / ny) < 0 ∨
      0 < 1 + ξ (j / ny) * (u - μ (j / ny)) / Real.exp (φ (j / ny)))
    (hξi : ∀ i, ξ (tp i) ≠ 0)
    (hsupp : ∀ i, 0 < 1 + ξ (tp i) * (yp i - μ (tp i)) / Real.exp (φ (tp i))) :
    ppLogLik (nhppIntensity μ (fun t => Real.exp (φ t)) ξ) ((n : ℝ) / ny) u tp yp =
      -∑ i, φ (tp i)
      - ∑ i, (1 / ξ (tp i) + 1) *
          Real.log (1 + ξ (tp i) * (yp i - μ (tp i)) / Real.exp (φ (tp i)))
      - (1 / ny) * ∑ j ∈ Finset.range n,
          (max (1 + ξ (j / ny) * (u - μ (j / ny)) / Real.exp (φ (j / ny))) 0) ^
            (-1 / ξ (j / ny)) := by
  unfold ppLogLik
  -- exceedance term
  have hexc : ∑ i, Real.log (nhppIntensity μ (fun t => Real.exp (φ t)) ξ (tp i) (yp i)) =
      -∑ i, φ (tp i) - ∑ i, (1 / ξ (tp i) + 1) *
          Real.log (1 + ξ (tp i) * (yp i - μ (tp i)) / Real.exp (φ (tp i))) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold nhppIntensity
    rw [log_intensity (Real.exp_pos _) (hξi i) (hsupp i), Real.log_exp]
    rfl
  -- compensator
  set ω : ℝ → ℝ := fun t => ∫ y in Ioi u, nhppIntensity μ (fun t => Real.exp (φ t)) ξ t y
    with hω
  have hωstep : ∀ j < n, ∀ t ∈ Ico ((j : ℝ) / ny) ((j + 1) / ny), ω t = ω (j / ny) := by
    intro j hj t ht
    obtain ⟨h1, h2, h3⟩ := hstep j hj t ht
    simp only [hω, nhppIntensity, h1, h2, h3]
  have hωj : ∀ j < n, ω (j / ny) =
      (max (1 + ξ (j / ny) * (u - μ (j / ny)) / Real.exp (φ (j / ny))) 0) ^ (-1 / ξ (j / ny)) := by
    intro j hj
    have hu : ξ (j / ny) < 0 ∨
        0 < ppBracket (μ (j / ny)) (Real.exp (φ (j / ny))) (ξ (j / ny)) u := hcomp j hj
    have := omega_eq (μ := μ) (σ := fun t => Real.exp (φ t)) (ξ := ξ) (t := (j : ℝ) / ny)
      (Real.exp_pos _) hu
    rw [hω]
    simp only at this ⊢
    rw [this, gpdSurv, if_neg (hξd j hj)]
  rw [hexc, compensator_step hny hωstep]
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  exact hωj j (Finset.mem_range.1 hj)

/-! ## The limit `ξ → 0` -/

/-- `log(1 + ξ a)/ξ → a` as `ξ → 0`. -/
lemma log_div_tendsto (a : ℝ) :
    Tendsto (fun ξ : ℝ => ξ⁻¹ * Real.log (1 + ξ * a)) (𝓝[≠] 0) (𝓝 a) := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + x * a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add 1
  have hd : HasDerivAt (fun x : ℝ => Real.log (1 + x * a)) a 0 := by
    have := h1.log (by simp)
    simpa using this
  have := hasDerivAt_iff_tendsto_slope_zero.1 hd
  simpa using this

/-- `[1 + ξ a]₊^{-1/ξ} → e^{-a}` as `ξ → 0`. -/
theorem compensator_gumbel_limit (a : ℝ) :
    Tendsto (fun ξ : ℝ => (max (1 + ξ * a) 0) ^ (-1 / ξ)) (𝓝[≠] 0) (𝓝 (Real.exp (-a))) := by
  have h1 : Tendsto (fun ξ : ℝ => Real.exp (-(ξ⁻¹ * Real.log (1 + ξ * a)))) (𝓝[≠] 0)
      (𝓝 (Real.exp (-a))) :=
    (Real.continuous_exp.tendsto _).comp (log_div_tendsto a).neg
  refine h1.congr' ?_
  have hc : Continuous (fun ξ : ℝ => 1 + ξ * a) := by fun_prop
  have h0 : Tendsto (fun ξ : ℝ => 1 + ξ * a) (𝓝 0) (𝓝 1) := by
    simpa using hc.tendsto 0
  have hpos : ∀ᶠ ξ in 𝓝[≠] (0 : ℝ), 0 < 1 + ξ * a :=
    nhdsWithin_le_nhds (h0.eventually (lt_mem_nhds one_pos))
  filter_upwards [hpos] with ξ hξ
  rw [max_eq_left hξ.le, Real.rpow_def_of_pos hξ]
  congr 1
  ring

/-- `(1/ξ + 1) log(1 + ξ w) → w` as `ξ → 0`. -/
theorem exceedance_gumbel_limit (w : ℝ) :
    Tendsto (fun ξ : ℝ => (1 / ξ + 1) * Real.log (1 + ξ * w)) (𝓝[≠] 0) (𝓝 w) := by
  have h1 := log_div_tendsto w
  have h2 : Tendsto (fun ξ : ℝ => Real.log (1 + ξ * w)) (𝓝[≠] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun ξ : ℝ => Real.log (1 + ξ * w)) 0 :=
      ContinuousAt.log (by fun_prop) (by simp)
    have := hc.tendsto
    simp only [zero_mul, add_zero, Real.log_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  have := h1.add h2
  rw [add_zero] at this
  refine this.congr' (Eventually.of_forall fun ξ => ?_)
  simp only
  ring

/-- `gpdSurv ξ σ y → gpdSurv 0 σ y = exp(-y/σ)` as `ξ → 0`. -/
theorem gpdSurv_continuous_xi (σ y : ℝ) :
    Tendsto (fun ξ => gpdSurv ξ σ y) (𝓝 0) (𝓝 (gpdSurv 0 σ y)) := by
  have hw : ContinuousWithinAt (fun ξ => gpdSurv ξ σ y) {0}ᶜ 0 := by
    show Tendsto (fun ξ => gpdSurv ξ σ y) (𝓝[≠] 0) (𝓝 (gpdSurv 0 σ y))
    have h := compensator_gumbel_limit (y / σ)
    rw [gpdSurv, if_pos rfl]
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ξ hξ
    have hξ' : ξ ≠ 0 := hξ
    rw [gpdSurv, if_neg hξ', mul_div_assoc]
  exact continuousWithinAt_compl_self.1 hw

end NHPPLikelihood
end MargEVT

#print axioms MargEVT.NHPPLikelihood.omega_eq
#print axioms MargEVT.NHPPLikelihood.log_intensity
#print axioms MargEVT.NHPPLikelihood.log_intensity_gumbel
#print axioms MargEVT.NHPPLikelihood.compensator_step
#print axioms MargEVT.NHPPLikelihood.loglik_closed_form
#print axioms MargEVT.NHPPLikelihood.compensator_gumbel_limit
#print axioms MargEVT.NHPPLikelihood.exceedance_gumbel_limit
#print axioms MargEVT.NHPPLikelihood.gpdSurv_continuous_xi
