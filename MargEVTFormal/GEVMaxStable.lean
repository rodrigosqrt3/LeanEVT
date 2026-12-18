/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import Mathlib

/-!
# Max-stability of the GEV and domain-of-attraction examples

The GEV distribution function satisfies `G(a_n z + b_n)^n = G(z)` with explicit
constants (`maxStable_ne`, `maxStable_gumbel`), so every GEV lies in its own domain of
attraction (`gev_mem_own_MDA`). This is the sufficiency half of the
Fisher–Tippett–Gnedenko theorem in the dissertation, Chapter 2; the necessity half is
proved in `FTGClassification`. We also prove the classical examples
`Exp(1) → Gumbel`, `Pareto(α) → Fréchet` and `Uniform(0, 1) → reversed Weibull`
(`exp_attraction`, `pareto_attraction`, `uniform_attraction`), with limits the GEV with
`(μ, σ, ξ) = (0, 1, 0)`, `(1, 1/α, 1/α)` and `(-1, 1, -1)`.

## Not formalized

The characterization of domains of attraction (von Mises conditions, regular variation).
-/

open Filter Topology Real

namespace MargEVT
namespace GEVMaxStable

/-! ## The GEV and max-stability -/

/-- The GEV distribution function. Outside the support it is `0` if `ξ > 0` and `1` if
`ξ < 0`. -/
noncomputable def gevCDF (μ σ ξ z : ℝ) : ℝ :=
  if ξ = 0 then exp (-exp (-((z - μ) / σ)))
  else if 0 < 1 + ξ * ((z - μ) / σ) then exp (-((1 + ξ * ((z - μ) / σ)) ^ (-1 / ξ)))
  else if 0 < ξ then 0 else 1

/-- Max-stability constants for `ξ ≠ 0`: `a_n = n^ξ`,
`b_n = μ(1 - n^ξ) + σ(n^ξ - 1)/ξ`. -/
noncomputable def aN (ξ : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ ξ
noncomputable def bN (μ σ ξ : ℝ) (n : ℕ) : ℝ :=
  μ * (1 - (n : ℝ) ^ ξ) + σ * ((n : ℝ) ^ ξ - 1) / ξ

/-- Max-stability for `ξ ≠ 0`: `G(a_n z + b_n)^n = G(z)`. -/
theorem maxStable_ne {μ σ ξ : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0) {n : ℕ} (hn : 1 ≤ n) (z : ℝ) :
    gevCDF μ σ ξ (aN ξ n * z + bN μ σ ξ n) ^ n = gevCDF μ σ ξ z := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set c := (n : ℝ) ^ ξ with hcdef
  have hc : 0 < c := rpow_pos_of_pos hn0 ξ
  set s := 1 + ξ * ((z - μ) / σ) with hsdef
  have key : 1 + ξ * ((aN ξ n * z + bN μ σ ξ n - μ) / σ) = c * s := by
    simp only [aN, bN, hsdef]
    rw [← hcdef]
    field_simp
    ring
  unfold gevCDF
  rw [if_neg hξ, if_neg hξ, key]
  by_cases hs : 0 < s
  · rw [if_pos (mul_pos hc hs), if_pos hs, ← exp_natCast_mul]
    congr 1
    have hcpow : c ^ (-1 / ξ) = (n : ℝ)⁻¹ := by
      rw [hcdef, ← rpow_mul hn0.le, show ξ * (-1 / ξ) = -1 by field_simp, rpow_neg_one]
    rw [mul_rpow hc.le hs.le, hcpow, mul_neg, ← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul]
  · have hcs : ¬ 0 < c * s := fun h => hs (pos_of_mul_pos_right h hc.le)
    rw [if_neg hcs, if_neg hs]
    split_ifs
    · exact zero_pow (by omega)
    · exact one_pow n

/-- Max-stability for `ξ = 0`: `G(z + σ log n)^n = G(z)`. -/
theorem maxStable_gumbel {μ σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 1 ≤ n) (z : ℝ) :
    gevCDF μ σ 0 (z + σ * log n) ^ n = gevCDF μ σ 0 z := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold gevCDF
  rw [if_pos rfl, if_pos rfl, ← exp_natCast_mul]
  congr 1
  have h : (z + σ * log n - μ) / σ = (z - μ) / σ + log n := by
    field_simp
    ring
  rw [h, neg_add, exp_add, exp_neg (log n), exp_log hn0, mul_neg, mul_comm (exp _) _,
    ← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul]

/-- A GEV lies in its own domain of attraction, with the max-stability constants. -/
theorem gev_mem_own_MDA {μ σ ξ : ℝ} (hσ : 0 < σ) (z : ℝ) :
    Tendsto (fun n : ℕ => gevCDF μ σ ξ
        ((if ξ = 0 then 1 else aN ξ n) * z + (if ξ = 0 then σ * log n else bN μ σ ξ n)) ^ n)
      atTop (𝓝 (gevCDF μ σ ξ z)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  by_cases hξ : ξ = 0
  · subst hξ
    rw [if_pos rfl, if_pos rfl, one_mul]
    exact (maxStable_gumbel hσ hn z).symm
  · rw [if_neg hξ, if_neg hξ]
    exact (maxStable_ne hσ hξ hn z).symm

/-! ## Examples of domains of attraction -/

/-- `n ↦ log n` tends to `+∞`. -/
lemma tendsto_log_nat : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- The distribution function of `Exp(1)`. -/
noncomputable def Fexp (x : ℝ) : ℝ := if 0 ≤ x then 1 - exp (-x) else 0

lemma Fexp_eq_cdf (x : ℝ) : Fexp x = ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) x := by
  rw [ProbabilityTheory.cdf_expMeasure_eq one_pos, Fexp, one_mul]

/-- `Exp(1)` is in the Gumbel domain: `F(z + log n)^n → exp(-e^{-z})`. -/
theorem exp_attraction (z : ℝ) :
    Tendsto (fun n : ℕ => Fexp (z + log n) ^ n) atTop (𝓝 (gevCDF 0 1 0 z)) := by
  have hG : gevCDF 0 1 0 z = exp (-exp (-z)) := by simp [gevCDF]
  rw [hG]
  refine (tendsto_one_add_div_pow_exp (-exp (-z))).congr' ?_
  filter_upwards [tendsto_log_nat.eventually_ge_atTop (-z), eventually_ge_atTop 1] with n hlog hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Fexp, if_pos (by linarith), neg_add, exp_add, exp_neg (log n), exp_log hn0]
  congr 1
  field_simp
  ring

/-- The Pareto distribution function with index `α`: `1 - x^{-α}` for `x ≥ 1`. -/
noncomputable def Fpareto (α x : ℝ) : ℝ := if 1 ≤ x then 1 - x ^ (-α) else 0

/-- Pareto is in the Fréchet domain: `F(n^{1/α} z)^n → G(z)`, where `G` is the GEV with
parameters `(1, 1/α, 1/α)`. -/
theorem pareto_attraction {α : ℝ} (hα : 0 < α) (z : ℝ) :
    Tendsto (fun n : ℕ => Fpareto α ((n : ℝ) ^ (1 / α) * z) ^ n) atTop
      (𝓝 (gevCDF 1 (1 / α) (1 / α) z)) := by
  have hξ : (1 / α) ≠ 0 := by positivity
  have hs : 1 + 1 / α * ((z - 1) / (1 / α)) = z := by field_simp; ring
  have hexp : -1 / (1 / α) = -α := by field_simp
  by_cases hz : 0 < z
  · have hG : gevCDF 1 (1 / α) (1 / α) z = exp (-z ^ (-α)) := by
      simp only [gevCDF, if_neg hξ, hs, if_pos hz, hexp]
    rw [hG]
    refine (tendsto_one_add_div_pow_exp (-z ^ (-α))).congr' ?_
    have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / α)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hpow.eventually_ge_atTop (1 / z), eventually_ge_atTop 1] with n hbig hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hge : 1 ≤ (n : ℝ) ^ (1 / α) * z := by
      have := mul_le_mul_of_nonneg_right hbig hz.le
      rwa [one_div_mul_cancel hz.ne'] at this
    have hrp : ((n : ℝ) ^ (1 / α)) ^ (-α) = (n : ℝ)⁻¹ := by
      rw [← rpow_mul hn0.le, show 1 / α * -α = -1 by field_simp, rpow_neg_one]
    rw [Fpareto, if_pos hge, mul_rpow (rpow_nonneg hn0.le _) hz.le, hrp]
    congr 1
    field_simp
    ring
  · have hG : gevCDF 1 (1 / α) (1 / α) z = 0 := by
      have hpos : 0 < 1 / α := by positivity
      simp only [gevCDF, if_neg hξ, hs, if_neg hz, if_pos hpos]
    rw [hG]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hle : (n : ℝ) ^ (1 / α) * z ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (rpow_nonneg hn0.le _) (not_lt.1 hz)
    rw [Fpareto, if_neg (by linarith), zero_pow (by omega)]

/-- The distribution function of `Uniform(0, 1)`. -/
noncomputable def Funif (x : ℝ) : ℝ := if x < 0 then 0 else if x ≤ 1 then x else 1

/-- `Uniform(0, 1)` is in the reversed Weibull domain: `F(1 + z/n)^n → G(z)`, where `G`
is the GEV with parameters `(-1, 1, -1)`. -/
theorem uniform_attraction (z : ℝ) :
    Tendsto (fun n : ℕ => Funif (1 + z / n) ^ n) atTop (𝓝 (gevCDF (-1) 1 (-1) z)) := by
  have hξ : (-1 : ℝ) ≠ 0 := by norm_num
  have hs : 1 + -1 * ((z - -1) / 1) = -z := by ring
  by_cases hz : z < 0
  · have hG : gevCDF (-1) 1 (-1) z = exp z := by
      simp only [gevCDF, if_neg hξ, hs, if_pos (neg_pos.2 hz)]
      norm_num
    rw [hG]
    refine (tendsto_one_add_div_pow_exp z).congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (-z)
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hnN : -z ≤ n := le_trans hN (by exact_mod_cast le_trans (le_max_left _ _) hn)
    have h1 : 0 ≤ 1 + z / n := by
      rw [← sub_nonneg]
      have : -z / n ≤ 1 := (div_le_one hn0).2 hnN
      have : z / n = -(-z / n) := by ring
      linarith
    have h2 : 1 + z / n ≤ 1 := by
      have : z / n < 0 := div_neg_of_neg_of_pos hz hn0
      linarith
    rw [Funif, if_neg (not_lt.2 h1), if_pos h2]
  · have hG : gevCDF (-1) 1 (-1) z = 1 := by
      have hz' : ¬ 0 < -z := by linarith [not_lt.1 hz]
      simp only [gevCDF, if_neg hξ, hs, if_neg hz']
      norm_num
    rw [hG]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : 1 ≤ 1 + z / n := by
      have : 0 ≤ z / n := div_nonneg (not_lt.1 hz) hn0.le
      linarith
    rw [Funif, if_neg (by linarith)]
    split_ifs with h
    · rw [le_antisymm h h1, one_pow]
    · rw [one_pow]

end GEVMaxStable
end MargEVT

#print axioms MargEVT.GEVMaxStable.maxStable_ne
#print axioms MargEVT.GEVMaxStable.maxStable_gumbel
#print axioms MargEVT.GEVMaxStable.gev_mem_own_MDA
#print axioms MargEVT.GEVMaxStable.Fexp_eq_cdf
#print axioms MargEVT.GEVMaxStable.exp_attraction
#print axioms MargEVT.GEVMaxStable.pareto_attraction
#print axioms MargEVT.GEVMaxStable.uniform_attraction
