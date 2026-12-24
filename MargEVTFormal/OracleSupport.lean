/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import Mathlib

/-!
# Observed exceedances stay inside the support of nearby parameters

With `d_θ(y) = 1 + ξ (y − μ)/σ`, the likelihood is finite only where `d_θ > 0`. We show that,
with probability tending to one, `d_θ ≥ d_{θ₀}/2` at every observed point, for all `θ` within
`r_n = n^{−1/2} log n` of `θ₀`.

* `half_of_slopes`: the case `ξ > 0`, which is deterministic.
* `mass_near_endpoint`, `two_lt_exponent`: the case `−1/2 < ξ < 0`; the expected number of points
  with `d_{θ₀} < t` is `t^{1/|ξ|}`, with `1/|ξ| > 2`.
* `tendsto_count_bound`: `n t_n^q → 0` for `q > 2` and `t_n = K r_n`.
* `tendsto_support`: the conclusion, for `ξ < 0`.

## Not formalized

Campbell's theorem for the Poisson process, which gives the hypothesis on the expected number of
points near the endpoint.
-/

open MeasureTheory Filter Topology Set Real
open scoped ENNReal

namespace MargEVT
namespace OracleSupport

/-- `ξ > 0`: it suffices that the value at the threshold and the slope are at least half of
those at `θ₀`. -/
theorem half_of_slopes {a a0 b b0 y u : ℝ} (ha : a0 / 2 ≤ a) (hb : b0 / 2 ≤ b) (hy : u ≤ y) :
    (a0 + b0 * (y - u)) / 2 ≤ a + b * (y - u) := by
  have h := mul_le_mul_of_nonneg_right hb (sub_nonneg.2 hy)
  linarith

/-- `ξ < 0`: at the level where `d = t`, the tail measure `d^{−1/ξ}` equals `t^{1/|ξ|}`. -/
theorem mass_near_endpoint {ξ μ σ t : ℝ} (hξ : ξ < 0) (hσ : 0 < σ) :
    (1 + ξ * ((μ + σ * (t - 1) / ξ - μ) / σ)) ^ (-1 / ξ) = t ^ (1 / |ξ|) := by
  have h1 : 1 + ξ * ((μ + σ * (t - 1) / ξ - μ) / σ) = t := by
    have := hξ.ne
    have := hσ.ne'
    field_simp
    ring
  rw [h1, abs_of_neg hξ]
  congr 1
  ring

/-- With `−1/2 + c ≤ ξ ≤ −c`, the exponent `1/|ξ|` is at least `2/(1 − 2c) > 2`. -/
theorem two_lt_exponent {ξ c : ℝ} (hc : 0 < c) (h1 : -(1 / 2) + c ≤ ξ) (h2 : ξ ≤ -c) :
    2 < 2 / (1 - 2 * c) ∧ 2 / (1 - 2 * c) ≤ 1 / |ξ| := by
  have h3 : 0 < 1 - 2 * c := by linarith
  have h4 : ξ < 0 := by linarith
  constructor
  · rw [lt_div_iff₀ h3]
    linarith
  · rw [abs_of_neg h4, div_le_div_iff₀ h3 (by linarith)]
    linarith

/-- `n (K n^{−1/2} log n)^q → 0` for `q > 2`. -/
theorem tendsto_count_bound {q K : ℝ} (hq : 2 < q) (hK : 0 ≤ K) :
    Tendsto (fun n : ℕ => (n : ℝ) * (K * (log n / √n)) ^ q) atTop (𝓝 0) := by
  have hq0 : 0 < q := by linarith
  have hs : 0 < (q / 2 - 1) / q := div_pos (by linarith) hq0
  have h0 : Tendsto (fun x : ℝ => log x / x ^ ((q / 2 - 1) / q)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hs).tendsto_div_nhds_zero
  have h1 := ((h0.rpow_const (p := q) (Or.inr hq0.le)).const_mul (K ^ q))
  rw [zero_rpow hq0.ne', mul_zero] at h1
  refine (h1.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hlog : 0 ≤ log n := log_nonneg (by exact_mod_cast hn.le)
  have hsqrt : (√(n : ℝ)) ^ q = (n : ℝ) ^ (q / 2) := by
    rw [sqrt_eq_rpow, ← rpow_mul hn0.le]
    congr 1
    ring
  have hpow : ((n : ℝ) ^ ((q / 2 - 1) / q)) ^ q = (n : ℝ) ^ (q / 2) / n := by
    rw [← rpow_mul hn0.le, div_mul_cancel₀ _ hq0.ne', rpow_sub hn0, rpow_one]
  have hne : (n : ℝ) ^ (q / 2) ≠ 0 := (rpow_pos_of_pos hn0 _).ne'
  simp only [Function.comp]
  rw [mul_rpow hK (div_nonneg hlog (sqrt_nonneg _)), div_rpow hlog (sqrt_nonneg _), hsqrt,
    div_rpow hlog (rpow_nonneg hn0.le _), hpow]
  field_simp

variable {Ω ι Θ : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Support lemma, `ξ < 0`.** Let `N n` count the observed points with `d0 < t_n`, where
`t_n = 2 K r_n`, with `E[N n] ≤ n t_n^q`, `q > 2`, and let `d` be `K`-Lipschitz at the observed
points. Then the probability that `d0/2 ≤ d θ` fails somewhere tends to zero. -/
theorem tendsto_support {q K : ℝ} (hq : 2 < q) (hK : 0 ≤ K)
    (pts : ℕ → Ω → Set ι) (d0 : ι → ℝ) (d : Θ → ι → ℝ) (dist0 : Θ → ℝ)
    (N : ℕ → Ω → ℝ≥0∞) (hN : ∀ n, Measurable (N n))
    (hcount : ∀ n ω, ∀ i ∈ pts n ω, d0 i < 2 * K * (log n / √n) → 1 ≤ N n ω)
    (hmean : ∀ n, ∫⁻ ω, N n ω ∂P ≤
      ENNReal.ofReal ((n : ℝ) * (2 * K * (log n / √n)) ^ q))
    (hlip : ∀ n ω, ∀ i ∈ pts n ω, ∀ θ, dist0 θ ≤ log n / √n → |d θ i - d0 i| ≤ K * dist0 θ) :
    Tendsto (fun n => P {ω | ¬ ∀ i ∈ pts n ω, ∀ θ, dist0 θ ≤ log n / √n → d0 i / 2 ≤ d θ i})
      atTop (𝓝 0) := by
  have hb : Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ) * (2 * K * (log n / √n)) ^ q))
      atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (tendsto_count_bound hq (K := 2 * K) (by positivity))
    rwa [ENNReal.ofReal_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun n => bot_le)
    fun n => ?_
  have hsub : {ω | ¬ ∀ i ∈ pts n ω, ∀ θ, dist0 θ ≤ log n / √n → d0 i / 2 ≤ d θ i} ⊆
      {ω | 1 ≤ N n ω} := by
    intro ω hω
    by_contra h
    refine hω fun i hi θ hθ => ?_
    have ht : 2 * K * (log n / √n) ≤ d0 i := not_lt.1 fun hlt => h (hcount n ω i hi hlt)
    have h1 := (abs_le.1 (hlip n ω i hi θ hθ)).1
    have h2 := mul_le_mul_of_nonneg_left hθ hK
    linarith
  refine (measure_mono hsub).trans ?_
  have hm := mul_meas_ge_le_lintegral (μ := P) (hN n) 1
  rw [one_mul] at hm
  exact hm.trans (hmean n)

end OracleSupport
end MargEVT
