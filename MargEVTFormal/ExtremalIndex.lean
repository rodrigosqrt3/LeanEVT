/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import MargEVTFormal.BootstrapVariance
import MargEVTFormal.GEVMaxStable

/-!
# The extremal index

Consequences of the extremal index `θ` used in the dissertation (Chapter 2 for dependence and
the extremal index, Chapter 3 for runs declustering). For `ξ ≠ 0` and `θ > 0`, `G^θ` is again
GEV with the same shape, `σ* = σ θ^ξ` and `μ* = μ - (σ/ξ)(1 - θ^ξ)` (`gev_pow_theta`); for
`ξ = 0`, `μ* = μ + σ log θ` and `σ* = σ` (`gev_pow_theta_gumbel`), and the general formulas
converge to these as `ξ → 0`. For `0 < θ ≤ 1`, `G ≤ G^θ` (`gev_le_pow_theta`). For the moving
maximum `Y_i = max(W_{i-1}, W_i)`, `θ = 1/2` (`moving_max_theta`). We also give an executable
runs declustering rule (`clusterMaxima`) and check it on a small example.

In the moving maximum example, `F_Y = F_W²` and `P(M_n ≤ u) = F_W(u)^{n+1}` (which use the
independence of the `W_i`) enter as the form of the functions; the content is the limit.

## Not formalized

Leadbetter's theorem (convergence to `G^θ` under `D(u_n)`).

## References

* S. Coles, *An Introduction to Statistical Modeling of Extreme Values*, 2001, §5.2.
-/

open Filter Topology Real

namespace MargEVT
namespace ExtremalIndex

open GEVMaxStable BootstrapVariance

variable {μ σ ξ θ : ℝ}

/-! ## `G^θ` is GEV -/

/-- Location and scale of `G^θ`, `ξ ≠ 0`. -/
noncomputable def muStar (μ σ ξ θ : ℝ) : ℝ := μ - σ / ξ * (1 - θ ^ ξ)
noncomputable def sigmaStar (σ ξ θ : ℝ) : ℝ := σ * θ ^ ξ

lemma base_star (hσ : 0 < σ) (hξ : ξ ≠ 0) (hθ : 0 < θ) (z : ℝ) :
    1 + ξ * ((z - muStar μ σ ξ θ) / sigmaStar σ ξ θ)
      = (1 + ξ * ((z - μ) / σ)) / θ ^ ξ := by
  have ht : 0 < θ ^ ξ := rpow_pos_of_pos hθ _
  unfold muStar sigmaStar
  field_simp
  ring

/-- `G^θ = GEV(μ*, σ*, ξ)` for all `z`. -/
theorem gev_pow_theta (hσ : 0 < σ) (hξ : ξ ≠ 0) (hθ : 0 < θ) (z : ℝ) :
    gevCDF μ σ ξ z ^ θ = gevCDF (muStar μ σ ξ θ) (sigmaStar σ ξ θ) ξ z := by
  have ht : 0 < θ ^ ξ := rpow_pos_of_pos hθ _
  set s := 1 + ξ * ((z - μ) / σ) with hs
  unfold gevCDF
  rw [base_star hσ hξ hθ z, ← hs]
  by_cases hs0 : 0 < s
  · have hq : 0 < s / θ ^ ξ := div_pos hs0 ht
    simp only [hξ, hs0, hq, ↓reduceIte]
    rw [← Real.exp_mul, Real.div_rpow hs0.le ht.le, ← rpow_mul hθ.le]
    have : ξ * (-1 / ξ) = -1 := by field_simp
    rw [this, rpow_neg_one]
    congr 1
    field_simp
  · have hq : ¬ 0 < s / θ ^ ξ := fun h => hs0 ((div_pos_iff_of_pos_right ht).1 h)
    simp only [hξ, hs0, hq, ↓reduceIte]
    split_ifs
    · exact zero_rpow hθ.ne'
    · exact one_rpow θ

/-- For `ξ = 0`, `G^θ` is Gumbel with `μ* = μ + σ log θ` and the same scale. -/
theorem gev_pow_theta_gumbel (hσ : 0 < σ) (hθ : 0 < θ) (z : ℝ) :
    gevCDF μ σ 0 z ^ θ = gevCDF (μ + σ * Real.log θ) σ 0 z := by
  unfold gevCDF
  simp only [↓reduceIte]
  rw [← Real.exp_mul]
  congr 1
  have : -((z - (μ + σ * Real.log θ)) / σ) = Real.log θ + -((z - μ) / σ) := by
    field_simp; ring
  rw [this, Real.exp_add, Real.exp_log hθ]
  ring

/-- As `ξ → 0`, `μ* → μ + σ log θ`. -/
theorem mu_star_tendsto (hθ : 0 < θ) :
    Tendsto (fun ξ => muStar μ σ ξ θ) (𝓝[≠] 0) (𝓝 (μ + σ * Real.log θ)) := by
  have h := (gpd_sample_tendsto_gumbel (β := σ) (inv_pos.2 hθ)).const_add μ
  have hg : gumbelSample σ θ⁻¹ = σ * Real.log θ := by
    unfold gumbelSample; rw [Real.log_inv]; ring
  rw [hg] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ξ hξ
  unfold gpdSample muStar
  rw [Real.inv_rpow hθ.le, rpow_neg hθ.le, inv_inv]
  field_simp
  ring

/-- As `ξ → 0`, `σ* → σ`. -/
theorem sigma_star_tendsto (hθ : 0 < θ) :
    Tendsto (fun ξ => sigmaStar σ ξ θ) (𝓝 0) (𝓝 σ) := by
  have h : Tendsto (fun ξ : ℝ => θ ^ ξ) (𝓝 0) (𝓝 (θ ^ (0 : ℝ))) :=
    (Real.continuousAt_const_rpow hθ.ne').tendsto
  rw [rpow_zero] at h
  simpa [sigmaStar] using h.const_mul σ

/-- For `0 < θ ≤ 1`, `G ≤ G^θ`: the maximum of the dependent series is stochastically
smaller. -/
theorem gev_le_pow_theta {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    x ≤ x ^ θ := by
  rcases hx0.eq_or_lt with h | h
  · rw [← h, zero_rpow hθ.ne']
  · calc x = x ^ (1 : ℝ) := (rpow_one x).symm
      _ ≤ x ^ θ := rpow_le_rpow_of_exponent_ge h hx1 hθ1

/-- Clusters with rate `θ Λ`: `e^{-θΛ} = (e^{-Λ})^θ`. -/
theorem cluster_rate (Λ : ℝ) : Real.exp (-(θ * Λ)) = Real.exp (-Λ) ^ θ := by
  rw [← Real.exp_mul]; ring_nf

/-! ## Moving maximum, `θ = 1/2` -/

/-- `Y_i = max(W_{i-1}, W_i)` with `F = F_W(u_n)`, `F_Y = F²` and `P(M_n ≤ u_n) = F^{n+1}`.
If `n (1 - F_Y(u_n)) → τ`, then `P(M_n ≤ u_n) → e^{-τ/2}`, so `θ = 1/2`. -/
theorem moving_max_theta {F : ℕ → ℝ} {τ : ℝ} (hF0 : ∀ n, 0 ≤ F n)
    (hτ : Tendsto (fun n : ℕ => (n : ℝ) * (1 - F n ^ 2)) atTop (𝓝 τ)) :
    Tendsto (fun n : ℕ => F n ^ (n + 1)) atTop (𝓝 (Real.exp (-(τ / 2)))) := by
  -- `1 - F² → 0`
  have h1 : Tendsto (fun n : ℕ => 1 - F n ^ 2) atTop (𝓝 0) := by
    have := hτ.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    simp only [Function.comp_apply]
    field_simp
  -- `F → 1`
  have h2 : Tendsto (fun n : ℕ => F n ^ 2) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    simpa using this
  have h3 : Tendsto F atTop (𝓝 1) := by
    have := (Real.continuous_sqrt.tendsto 1).comp h2
    simp only [Real.sqrt_one] at this
    refine this.congr ?_
    intro n
    simp [Function.comp, Real.sqrt_sq (hF0 n)]
  -- `n (1 - F) = n (1 - F²)/(1 + F) → τ/2`
  have h4 : Tendsto (fun n : ℕ => (n : ℝ) * (-(1 - F n))) atTop (𝓝 (-(τ / 2))) := by
    have := (hτ.div (tendsto_const_nhds.add h3) (by norm_num : (1 : ℝ) + 1 ≠ 0)).neg
    rw [show (1 : ℝ) + 1 = 2 by norm_num] at this
    refine this.congr ?_
    intro n
    have hpos : 0 < 1 + F n := by linarith [hF0 n]
    simp only [Pi.div_apply]
    field_simp
    ring
  have h5 := Real.tendsto_one_add_pow_exp_of_tendsto h4
  have h6 := h5.mul h3
  rw [mul_one] at h6
  refine h6.congr ?_
  intro n
  rw [pow_succ]
  ring

/-! ## Runs declustering -/

/-- One step of the runs rule with threshold `u` and run length `r`. The state is (maxima of
closed clusters, maximum of the open cluster, number of consecutive observations below `u`). -/
def runsStep (u r : ℕ) : List ℕ × Option ℕ × ℕ → ℕ → List ℕ × Option ℕ × ℕ
  | (out, cur, gap), x =>
    if u < x then (out, some (max (cur.getD 0) x), 0)
    else match cur with
      | none => (out, none, gap + 1)
      | some c => if r ≤ gap + 1 then (out ++ [c], none, 0) else (out, some c, gap + 1)

/-- Cluster maxima, one per cluster. -/
def clusterMaxima (u r : ℕ) (xs : List ℕ) : List ℕ :=
  let st := xs.foldl (runsStep u r) ([], none, 0)
  st.1 ++ st.2.1.toList

/-- Example series. -/
def exSeries : List ℕ := [25, 32, 35, 28, 31, 29, 29, 40, 41, 38, 20]

/-- `r = 1`: three clusters, maxima `35, 31, 41`. -/
theorem runs_example_r1 : clusterMaxima 30 1 exSeries = [35, 31, 41] := by decide

/-- `r = 2`: the isolated `28` does not close a cluster; two clusters, `35, 41`. -/
theorem runs_example_r2 : clusterMaxima 30 2 exSeries = [35, 41] := by decide

/-- Six exceedances, so `m/N_exc = 3/6` (`r = 1`) and `2/6` (`r = 2`). -/
theorem runs_example_exc : (exSeries.filter (fun x => 30 < x)).length = 6 := by decide

end ExtremalIndex
end MargEVT
