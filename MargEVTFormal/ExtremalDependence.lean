/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import Mathlib

/-!
# Measures of extremal dependence

For uniform margins `U, V` and `p(q) = P(U > q, V > q)`, define `χ(q) = p(q)/(1 - q)` and
`χ̄(q) = 2 log(1 - q)/log p(q) - 1` (the dissertation, Chapter 3). This file computes both
under independence and perfect dependence, shows `χ̄(q) → 2η - 1` as `q → 1⁻` when
`log p(q) = log L(1-q) + η⁻¹ log(1-q)` with `log L(1-q) = o(log(1-q))` (`chibar_tendsto`;
this consequence of slow variation is taken as a hypothesis), computes `χ(q) → 2 - c` when
`C(q, q) = q^c` (logistic copula, `c = 2^α`), and checks some identities and numerical examples
for the estimators.

## Not formalized

The statements about the Gaussian copula (`χ = 0`, `χ̄ = ρ`).
-/

open Filter Topology Real

namespace MargEVT
namespace ExtremalDependence

/-- `χ(q) = p(q)/(1 - q)`. -/
noncomputable def chi (p : ℝ → ℝ) (q : ℝ) : ℝ := p q / (1 - q)

/-- `χ̄(q) = 2 log(1 - q)/log p(q) - 1`. -/
noncomputable def chibar (p : ℝ → ℝ) (q : ℝ) : ℝ := 2 * Real.log (1 - q) / Real.log (p q) - 1

/-! ## Reference cases -/

theorem chi_indep {q : ℝ} (hq : q < 1) : chi (fun q => (1 - q) ^ 2) q = 1 - q := by
  unfold chi
  have : 1 - q ≠ 0 := by linarith
  field_simp

theorem chi_indep_tendsto :
    Tendsto (fun q => chi (fun q => (1 - q) ^ 2) q) (𝓝[<] 1) (𝓝 0) := by
  have h : Tendsto (fun q : ℝ => 1 - q) (𝓝[<] 1) (𝓝 0) := by
    have h0 : Tendsto (fun q : ℝ => 1 - q) (𝓝 1) (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub tendsto_id
    rw [sub_self] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact (chi_indep hq).symm

theorem chibar_indep {q : ℝ} (hq0 : 0 < q) (hq : q < 1) :
    chibar (fun q => (1 - q) ^ 2) q = 0 := by
  unfold chibar
  have hlog : Real.log (1 - q) ≠ 0 := by
    have := Real.log_neg (by linarith) (by linarith : 1 - q < 1)
    linarith
  rw [Real.log_pow]
  field_simp
  ring

theorem chi_perfect {q : ℝ} (hq : q < 1) : chi (fun q => 1 - q) q = 1 := by
  unfold chi
  exact div_self (by linarith)

theorem chibar_perfect {q : ℝ} (hq0 : 0 < q) (hq : q < 1) :
    chibar (fun q => 1 - q) q = 1 := by
  unfold chibar
  have hlog : Real.log (1 - q) ≠ 0 := by
    have := Real.log_neg (by linarith) (by linarith : 1 - q < 1)
    linarith
  field_simp
  ring

/-! ## `χ̄ → 2η - 1` -/

/-- If `log p(q) = log L + η⁻¹ log(1 - q)` and `log L / log(1 - q) → 0`, then
`χ̄(q) → 2η - 1`. -/
theorem chibar_tendsto {p : ℝ → ℝ} {logL : ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (hp : ∀ᶠ q in 𝓝[<] 1, Real.log (p q) = logL q + η⁻¹ * Real.log (1 - q))
    (hL : Tendsto (fun q => logL q / Real.log (1 - q)) (𝓝[<] 1) (𝓝 0)) :
    Tendsto (chibar p) (𝓝[<] 1) (𝓝 (2 * η - 1)) := by
  have hden : Tendsto (fun q => logL q / Real.log (1 - q) + η⁻¹) (𝓝[<] 1) (𝓝 (0 + η⁻¹)) :=
    hL.add tendsto_const_nhds
  rw [zero_add] at hden
  have hlim : Tendsto (fun q => 2 / (logL q / Real.log (1 - q) + η⁻¹) - 1) (𝓝[<] 1)
      (𝓝 (2 / η⁻¹ - 1)) :=
    (tendsto_const_nhds.div hden (inv_ne_zero hη.ne')).sub_const 1
  rw [div_inv_eq_mul] at hlim
  refine hlim.congr' ?_
  have hnear : ∀ᶠ q in 𝓝[<] (1 : ℝ), 0 < q := by
    have : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
    filter_upwards [this] with q hq using hq.1
  filter_upwards [hp, self_mem_nhdsWithin, hnear] with q hq hq1 hq0
  have hlog : Real.log (1 - q) ≠ 0 := by
    have := Real.log_neg (by linarith [Set.mem_Iio.1 hq1]) (by linarith [hq0] : 1 - q < 1)
    linarith
  unfold chibar
  rw [hq]
  congr 1
  field_simp

/-! ## Logistic copula -/

/-- If `C(q, q) = q^c`, then `χ(q) = (1 - 2q + q^c)/(1 - q) → 2 - c` as `q → 1⁻`. For the
logistic copula `c = 2^α`, so `χ = 2 - 2^α`. -/
theorem chi_logistic_tendsto {c : ℝ} :
    Tendsto (fun q : ℝ => (1 - 2 * q + q ^ c) / (1 - q)) (𝓝[<] 1) (𝓝 (2 - c)) := by
  -- the derivative of `q ↦ q^c` at `1` is `c`.
  have hd : HasDerivAt (fun q : ℝ => q ^ c) c 1 := by
    simpa using Real.hasDerivAt_rpow_const (x := 1) (p := c) (Or.inl one_ne_zero)
  have hs := hd.tendsto_slope.mono_left (nhdsWithin_mono _
    (fun x (hx : x ∈ Set.Iio (1 : ℝ)) => Set.mem_compl_singleton_iff.2 (ne_of_lt hx)))
  have := (tendsto_const_nhds (x := (2 : ℝ))).sub hs
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hq1 : q - 1 ≠ 0 := by linarith [Set.mem_Iio.1 hq]
  have h1q : 1 - q ≠ 0 := by linarith [Set.mem_Iio.1 hq]
  rw [slope_def_field, one_rpow]
  field_simp
  ring

/-- `α = 1/2`: `χ = 2 - √2`. -/
theorem chi_logistic_half : (2 : ℝ) - 2 ^ (1 / 2 : ℝ) = 2 - Real.sqrt 2 := by
  rw [Real.sqrt_eq_rpow]

/-! ## Estimator identities -/

/-- `R = p̂_XY/(p̂_X p̂_Y) = T̂_ind/T̂_obs`. -/
theorem ratio_eq {pX pY pXY ny : ℝ} (hX : pX ≠ 0) (hY : pY ≠ 0) (hXY : pXY ≠ 0) (hny : ny ≠ 0) :
    pXY / (pX * pY) = (1 / (ny * pX * pY)) / (1 / (ny * pXY)) := by
  field_simp

/-- The calibrated version `[log p̂_X + log p̂_Y]/log p̂_XY - 1` agrees with the original one
when `p̂_X = p̂_Y = 1 - q`. -/
theorem chibar_cal_eq {q pXY : ℝ} :
    (Real.log (1 - q) + Real.log (1 - q)) / Real.log pXY - 1
      = 2 * Real.log (1 - q) / Real.log pXY - 1 := by
  ring

/-- The two branches of the semiparametric transformation agree at the threshold: the lower one is
`(1 - ζ)·1` and the upper one `1 - ζ [1 + 0]^{-1/ξ}`. -/
theorem semipar_branches_agree {ζ ξ β : ℝ} :
    (1 - ζ) * 1 = 1 - ζ * (1 + ξ * (0 : ℝ) / β) ^ (-1 / ξ) := by
  simp

/-- With `q = 0.95`, `p̂ = 0.05` and `p̂_XY = 0.005`, `χ̂ = 0.10`. -/
theorem example_chi : (0.005 : ℝ) / (1 - 0.95) = 0.10 := by norm_num

/-- `R = 2`, and `T̂_obs/T̂_ind = 1/2` with `n_y = 365`. -/
theorem example_ratio :
    (0.005 : ℝ) / (0.05 * 0.05) = 2 ∧
    (1 / (365 * (0.005 : ℝ))) / (1 / (365 * (0.05 * 0.05))) = 1 / 2 := by
  constructor <;> norm_num

end ExtremalDependence
end MargEVT
