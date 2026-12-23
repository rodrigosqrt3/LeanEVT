/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import Mathlib

/-!
# Root finding for the marginal return level

Facts used by the root-finding algorithm for approaches B and C in the dissertation,
Chapter 3. Under the empirical measure of the observed years, the expectation is the
sample mean (`empirical_integral`). If Ĝ(u) < p < 1 and Ĝ → 1, doubling the distance from
u eventually reaches Ĝ ≥ p (`doubling_terminates`). Bisection keeps Ĝ(a_n) < p ≤ Ĝ(b_n),
halves the width at each step, and for monotone Ĝ the root inf {z : Ĝ(z) ≥ p} lies in
[a_n, b_n] (`bisect_invariant`, `bisect_width`, `bisect_brackets_root`).

## Not formalized

The interpolation steps of Brent's method, and the convergence of approach C as the
number of Monte Carlo draws grows (see `UniformMC`).
-/

open MeasureTheory Filter Topology

namespace MargEVT
namespace RootFinding

/-! ## Approach C: mean under the empirical measure -/

/-- Integral with respect to a finite sum of measures. -/
lemma integral_fsum {V ι : Type*} [MeasurableSpace V] (s : Finset ι) (μ : ι → Measure V)
    (f : V → ℝ) (h : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) ∧ ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hi, he⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have ha' := h a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨ha'.add_measure hi, by rw [integral_add_measure ha' hi, he]⟩

/-- `∫ f dΠ̂_emp = n⁻¹ Σ f(v_k)`. -/
theorem empirical_integral {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V]
    {n : ℕ} (hn : 0 < n) (v : Fin n → V) (f : V → ℝ) :
    ∫ x, f x ∂(∑ k : Fin n, ((n : ENNReal)⁻¹ • Measure.dirac (v k)))
      = (∑ k : Fin n, f (v k)) / n := by
  have hc : (n : ENNReal)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by exact_mod_cast hn.ne')
  rw [(integral_fsum Finset.univ _ f (fun k _ =>
    (integrable_dirac (by simp)).smul_measure hc)).2]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  rw [← Finset.mul_sum]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-! ## Bracketing by doubling -/

theorem doubling_terminates {G : ℝ → ℝ} {p u d : ℝ} (hG : Tendsto G atTop (𝓝 1))
    (hp : p < 1) (hd : 0 < d) : ∃ k : ℕ, p ≤ G (u + 2 ^ k * d) := by
  obtain ⟨A, hA⟩ := eventually_atTop.1 (hG.eventually (lt_mem_nhds hp))
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((A - u) / d) (by norm_num : (1 : ℝ) < 2)
  refine ⟨k, (hA _ ?_).le⟩
  have : A - u < 2 ^ k * d := by
    rwa [div_lt_iff₀ hd] at hk
  linarith

/-! ## Bisection -/

/-- One bisection step: keep the half that still brackets `p`. -/
noncomputable def step (G : ℝ → ℝ) (p : ℝ) (ab : ℝ × ℝ) : ℝ × ℝ :=
  if p ≤ G ((ab.1 + ab.2) / 2) then (ab.1, (ab.1 + ab.2) / 2) else ((ab.1 + ab.2) / 2, ab.2)

/-- `n` bisection steps. -/
noncomputable def bisect (G : ℝ → ℝ) (p : ℝ) (n : ℕ) (ab : ℝ × ℝ) : ℝ × ℝ :=
  (step G p)^[n] ab

variable {G : ℝ → ℝ} {p a b : ℝ}

/-- Invariant: `G(a_n) < p ≤ G(b_n)` and the width is `(b - a)/2ⁿ`. -/
theorem bisect_invariant (ha : G a < p) (hb : p ≤ G b) (_hab : a ≤ b) (n : ℕ) :
    G (bisect G p n (a, b)).1 < p ∧ p ≤ G (bisect G p n (a, b)).2 ∧
      (bisect G p n (a, b)).2 - (bisect G p n (a, b)).1 = (b - a) / 2 ^ n := by
  induction n with
  | zero => simp [bisect, ha, hb]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [bisect, Function.iterate_succ_apply'] at h1 h2 h3 ⊢
    set c := (step G p)^[n] (a, b)
    unfold step
    split_ifs with h
    · refine ⟨h1, h, ?_⟩
      simp only
      rw [pow_succ, ← div_div, ← h3]
      ring
    · refine ⟨not_le.1 h, h2, ?_⟩
      simp only
      rw [pow_succ, ← div_div, ← h3]
      ring

theorem bisect_width (ha : G a < p) (hb : p ≤ G b) (hab : a ≤ b) (n : ℕ) :
    (bisect G p n (a, b)).2 - (bisect G p n (a, b)).1 = (b - a) / 2 ^ n :=
  (bisect_invariant ha hb hab n).2.2

/-- For monotone `G`, every `z` with `G(z) ≥ p` is to the right of `a_n`, and
`G(b_n) ≥ p`. -/
theorem bisect_brackets_root (hG : Monotone G) (ha : G a < p) (hb : p ≤ G b) (hab : a ≤ b)
    (n : ℕ) :
    (∀ z, p ≤ G z → (bisect G p n (a, b)).1 < z) ∧ p ≤ G (bisect G p n (a, b)).2 := by
  obtain ⟨h1, h2, _⟩ := bisect_invariant ha hb hab n
  refine ⟨fun z hz => ?_, h2⟩
  by_contra hle
  exact absurd (lt_of_le_of_lt (hG (not_lt.1 hle)) h1) (not_lt.2 hz)

end RootFinding
end MargEVT
