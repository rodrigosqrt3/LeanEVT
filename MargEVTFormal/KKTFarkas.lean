/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import Mathlib

/-!
# KKT conditions for the shape block

The shape parameter with a trend is `ξ(t) = ξ_0 + ξ_1 t`, and the bound `ξ(t) ≥ b` at the two
ends `τ_1 < τ_2` of the record gives two linear constraints
`g_j = ξ_0 + τ_j ξ_1 − b ≥ 0`. Only `ξ_1` is penalized, by `c |ξ_1|` with `c ≥ 0`. We prove
that at a local minimum of `F + c |ξ_1|` on the feasible set, with `F` differentiable, there
are a subgradient `s` of `|·|` at `ξ̂_1` and multipliers `ν_1, ν_2 ≥ 0` with complementary
slackness and `d_0 − ν_1 − ν_2 = 0`, `d_1 + c s − ν_1 τ_1 − ν_2 τ_2 = 0`, where
`d_k = ∂F/∂ξ_k` (`kkt_block_necessary`). These are the hypotheses of
`LassoKKT.kkt_sufficient_linear`. This is the joint check of the shape block in the
dissertation, Chapter 3.

The multipliers are constructed explicitly, case by case on the active constraints, using
one-sided directional derivatives (`dir_nonneg`). This works because the two constraint
gradients `(1, τ_1)` and `(1, τ_2)` are linearly independent.

## Not formalized

Farkas' lemma for an arbitrary finite set of linear constraints. Mathlib has it for closed
cones (`ProperCone.hyperplane_separation_point`) but not that finitely generated cones are
closed.
-/

open Filter Topology Set

namespace MargEVT
namespace KKTFarkas

/-- The feasible set `b ≤ ξ_0 + τ_j ξ_1`, `j = 1, 2`. -/
def feasible (τ₁ τ₂ b : ℝ) : Set (ℝ × ℝ) :=
  {x | b ≤ x.1 + τ₁ * x.2 ∧ b ≤ x.1 + τ₂ * x.2}

/-- The directional derivative of `|·|` at `a` in direction `v`. -/
noncomputable def absDir (a v : ℝ) : ℝ := if 0 < a then v else if a < 0 then -v else |v|

/-- `|a + t v| - |a| ≤ t · D|a|(v)` for small `t > 0`. -/
lemma abs_incr_le (a v : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), |a + t * v| - |a| ≤ t * absDir a v := by
  have hc : Tendsto (fun t : ℝ => a + t * v) (𝓝 0) (𝓝 a) := by
    have : Continuous (fun t : ℝ => a + t * v) := by fun_prop
    simpa using this.tendsto 0
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have hev : ∀ᶠ t in 𝓝 (0 : ℝ), a + t * v < 0 := hc.eventually (eventually_lt_nhds ha)
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with t ht
    rw [absDir, if_neg (not_lt.2 ha.le), if_pos ha, abs_of_neg ht, abs_of_neg ha]
    linarith
  · subst ha
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    rw [absDir, if_neg (lt_irrefl 0), if_neg (lt_irrefl 0), zero_add, abs_zero, sub_zero,
      abs_mul, abs_of_nonneg ht0]
  · have hev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < a + t * v := hc.eventually (eventually_gt_nhds ha)
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with t ht
    rw [absDir, if_pos ha, abs_of_pos ht, abs_of_pos ha]
    linarith

/-- If `φ(0) ≤ φ(t)` for small `t > 0`, then `φ'(0) ≥ 0`. -/
lemma deriv_nonneg_of_right {φ : ℝ → ℝ} {a : ℝ} (hφ : HasDerivAt φ a 0)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ 0 ≤ φ t) : 0 ≤ a := by
  have hs := (hasDerivAt_iff_tendsto_slope_zero.1 hφ).mono_left
    (nhdsWithin_mono _ (fun t (ht : t ∈ Ioi (0 : ℝ)) => (show (0 : ℝ) < t from ht).ne'))
  refine ge_of_tendsto hs ?_
  filter_upwards [h, self_mem_nhdsWithin] with t ht htpos
  simp only [zero_add, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 (le_of_lt htpos)) (by linarith)

/-- If `σ ≥ 0` and either `K ≥ 0` or `σ > 0`, then `σ + tK ≥ 0` for small `t > 0`. -/
lemma slack_ev {σ K : ℝ} (hσ : 0 ≤ σ) (h : 0 ≤ K ∨ 0 < σ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ σ + t * K := by
  rcases h with hK | hσ'
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0 : ℝ) < t := ht
    nlinarith [mul_nonneg ht0.le hK]
  · have hc : Tendsto (fun t : ℝ => σ + t * K) (𝓝 0) (𝓝 σ) := by
      have : Continuous (fun t : ℝ => σ + t * K) := by fun_prop
      simpa using this.tendsto 0
    exact ((hc.eventually (eventually_gt_nhds hσ')).filter_mono nhdsWithin_le_nhds).mono
      fun t ht => ht.le

variable {τ₁ τ₂ b c : ℝ} {F : ℝ × ℝ → ℝ} {F' : ℝ × ℝ →L[ℝ] ℝ} {a : ℝ × ℝ}

lemma clm_pair (v : ℝ × ℝ) : F' v = v.1 * F' (1, 0) + v.2 * F' (0, 1) := by
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- A sufficient condition for `v` to be a feasible direction at `a`. -/
lemma feasible_dir (ha : a ∈ feasible τ₁ τ₂ b) (v : ℝ × ℝ)
    (h1 : 0 ≤ v.1 + τ₁ * v.2 ∨ 0 < a.1 + τ₁ * a.2 - b)
    (h2 : 0 ≤ v.1 + τ₂ * v.2 ∨ 0 < a.1 + τ₂ * a.2 - b) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), a + t • v ∈ feasible τ₁ τ₂ b := by
  filter_upwards [slack_ev (by linarith [ha.1]) h1, slack_ev (by linarith [ha.2]) h2]
    with t ht1 ht2
  simp only [feasible, mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  constructor <;> nlinarith

/-- At a local minimum, `F'(v) + c · D|â_1|(v_1) ≥ 0` for every feasible direction `v`. -/
theorem dir_nonneg (hc : 0 ≤ c) (hF : HasFDerivAt F F' a)
    (hmin : IsLocalMinOn (fun x => F x + c * |x.2|) (feasible τ₁ τ₂ b) a) (v : ℝ × ℝ)
    (hv : ∀ᶠ t in 𝓝[>] (0 : ℝ), a + t • v ∈ feasible τ₁ τ₂ b) :
    0 ≤ F' v + c * absDir a.2 v.2 := by
  set L := absDir a.2 v.2
  have hγ : HasDerivAt (fun t : ℝ => a + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
  have hFγ : HasDerivAt (fun t : ℝ => F (a + t • v)) (F' v) 0 :=
    hF.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp)
  have hφ : HasDerivAt (fun t : ℝ => F (a + t • v) + c * L * t) (F' v + c * L) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => c * L * t) (c * L) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (c * L)
    exact hFγ.add h2
  refine deriv_nonneg_of_right hφ ?_
  -- local minimum along the line
  have hcont : Tendsto (fun t : ℝ => a + t • v) (𝓝 0) (𝓝 a) := by
    have : Continuous (fun t : ℝ => a + t • v) := by fun_prop
    simpa using this.tendsto 0
  have hline := (hcont.eventually (eventually_nhdsWithin_iff.1 hmin)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  filter_upwards [hline, hv, abs_incr_le a.2 v.2, self_mem_nhdsWithin] with t hmt hvt habs htpos
  have h1 := hmt hvt
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h1
  simp only [zero_smul, add_zero, mul_zero]
  have : c * (|a.2 + t * v.2| - |a.2|) ≤ c * (t * L) := mul_le_mul_of_nonneg_left habs hc
  nlinarith

/-- If `-T + c·D|a|(1) ≥ 0` and `T + c·D|a|(-1) ≥ 0`, there is `s` with `|s| ≤ 1`,
`s a = |a|` and `c s = T`. -/
lemma choose_subgrad {a c T : ℝ} (hc : 0 ≤ c) (h1 : 0 ≤ -T + c * absDir a 1)
    (h2 : 0 ≤ T + c * absDir a (-1)) :
    ∃ s, |s| ≤ 1 ∧ s * a = |a| ∧ c * s = T := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · rw [absDir, if_neg (not_lt.2 ha.le), if_pos ha] at h1 h2
    refine ⟨-1, by norm_num, by rw [abs_of_neg ha]; ring, by linarith⟩
  · subst ha
    simp only [absDir, lt_irrefl, if_false, abs_one, abs_neg, mul_one] at h1 h2
    rcases hc.lt_or_eq with hcpos | hc0
    · refine ⟨T / c, ?_, by simp, by field_simp⟩
      rw [abs_div, abs_of_pos hcpos, div_le_one hcpos, abs_le]
      constructor <;> linarith
    · subst hc0
      refine ⟨0, by simp, by simp, by linarith⟩
  · rw [absDir, if_pos ha] at h1 h2
    refine ⟨1, by norm_num, by rw [abs_of_pos ha]; ring, by linarith⟩

/-- Necessary KKT conditions with multipliers for the shape block. -/
theorem kkt_block_necessary (hτ : τ₁ < τ₂) (hc : 0 ≤ c) (hF : HasFDerivAt F F' a)
    (ha : a ∈ feasible τ₁ τ₂ b)
    (hmin : IsLocalMinOn (fun x => F x + c * |x.2|) (feasible τ₁ τ₂ b) a) :
    ∃ s ν₁ ν₂ : ℝ, |s| ≤ 1 ∧ s * a.2 = |a.2| ∧ 0 ≤ ν₁ ∧ 0 ≤ ν₂ ∧
      ν₁ * (a.1 + τ₁ * a.2 - b) = 0 ∧ ν₂ * (a.1 + τ₂ * a.2 - b) = 0 ∧
      F' (1, 0) - ν₁ - ν₂ = 0 ∧ F' (0, 1) + c * s - ν₁ * τ₁ - ν₂ * τ₂ = 0 := by
  set d₀ := F' (1, 0)
  set d₁ := F' (0, 1)
  have hD := dir_nonneg hc hF hmin
  have hlin : ∀ v : ℝ × ℝ, F' v = v.1 * d₀ + v.2 * d₁ := clm_pair
  have hs1 : 0 ≤ a.1 + τ₁ * a.2 - b := by linarith [ha.1]
  have hs2 : 0 ≤ a.1 + τ₂ * a.2 - b := by linarith [ha.2]
  -- e_0 = (1, 0) is always feasible, so d₀ ≥ 0
  have hd0 : 0 ≤ d₀ := by
    have := hD (1, 0) (feasible_dir ha _ (Or.inl (by norm_num)) (Or.inl (by norm_num)))
    rw [hlin] at this
    simp only [absDir, mul_zero, abs_zero] at this
    split_ifs at this <;> linarith
  -- p = (-τ₁, 1) and q = (τ₂, -1) are always feasible
  have hp := hD (-τ₁, 1) (feasible_dir ha _ (Or.inl (by simp)) (Or.inl (by simp; linarith)))
  have hq := hD (τ₂, -1) (feasible_dir ha _ (Or.inl (by simp; linarith)) (Or.inl (by simp)))
  rw [hlin] at hp hq
  simp only at hp hq
  rcases hs1.lt_or_eq with h1 | h1 <;> rcases hs2.lt_or_eq with h2 | h2
  · -- no active constraint: d₀ = 0 and ν = 0
    have hm := hD (-1, 0) (feasible_dir ha _ (Or.inr h1) (Or.inr h2))
    rw [hlin] at hm
    simp only [absDir, mul_zero, abs_zero] at hm
    have hd00 : d₀ = 0 := by split_ifs at hm <;> linarith
    have hmp := hD (τ₁, -1) (feasible_dir ha _ (Or.inr h1) (Or.inr h2))
    rw [hlin] at hmp
    simp only at hmp
    obtain ⟨s, hs, hsa, hcs⟩ := choose_subgrad (T := -d₁) hc (by rw [hd00] at hp; linarith)
      (by rw [hd00] at hmp; linarith)
    exact ⟨s, 0, 0, hs, hsa, le_rfl, le_rfl, by ring, by ring, by rw [hd00]; ring,
      by rw [hcs]; ring⟩
  · -- only constraint 2 active: ν₂ = d₀, directions ±q
    have hmq := hD (-τ₂, 1) (feasible_dir ha _ (Or.inr h1) (Or.inl (by simp)))
    rw [hlin] at hmq
    simp only at hmq
    obtain ⟨s, hs, hsa, hcs⟩ := choose_subgrad (T := τ₂ * d₀ - d₁) hc (by linarith)
      (by linarith)
    exact ⟨s, 0, d₀, hs, hsa, le_rfl, hd0, by ring, by rw [← h2]; ring, by ring,
      by rw [hcs]; ring⟩
  · -- only constraint 1 active: ν₁ = d₀, directions ±p
    have hmp := hD (τ₁, -1) (feasible_dir ha _ (Or.inl (by simp)) (Or.inr h2))
    rw [hlin] at hmp
    simp only at hmp
    obtain ⟨s, hs, hsa, hcs⟩ := choose_subgrad (T := τ₁ * d₀ - d₁) hc (by linarith)
      (by linarith)
    exact ⟨s, d₀, 0, hs, hsa, hd0, le_rfl, by rw [← h1]; ring, by ring, by ring,
      by rw [hcs]; ring⟩
  · -- both active: ξ̂_1 = 0
    have ha2 : a.2 = 0 := by
      have : (τ₂ - τ₁) * a.2 = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (by linarith)
      · exact h
    rw [ha2] at hp hq
    simp only [absDir, lt_irrefl, if_false, abs_one, abs_neg] at hp hq
    obtain ⟨T, hT⟩ : ∃ T, T = max (τ₁ * d₀ - d₁) (-c) := ⟨_, rfl⟩
    have hLT : τ₁ * d₀ - d₁ ≤ T := by rw [hT]; exact le_max_left _ _
    have hcT : -c ≤ T := by rw [hT]; exact le_max_right _ _
    have hTU : T ≤ τ₂ * d₀ - d₁ := by rw [hT]; exact max_le (by nlinarith) (by linarith)
    have hTc : T ≤ c := by rw [hT]; exact max_le (by linarith) (by linarith)
    obtain ⟨s, hs, hsa, hcs⟩ := choose_subgrad (a := 0) (T := T) hc
      (by simp only [absDir, lt_irrefl, if_false, abs_one]; linarith)
      (by simp only [absDir, lt_irrefl, if_false, abs_neg, abs_one]; linarith)
    have hD' : 0 < τ₂ - τ₁ := by linarith
    have hDne : τ₂ - τ₁ ≠ 0 := hD'.ne'
    refine ⟨s, (τ₂ * d₀ - d₁ - T) / (τ₂ - τ₁), (T - (τ₁ * d₀ - d₁)) / (τ₂ - τ₁), hs,
      by rw [ha2]; exact hsa,
      div_nonneg (by linarith) hD'.le, div_nonneg (by linarith) hD'.le,
      by rw [← h1]; ring, by rw [← h2]; ring, ?_, ?_⟩
    · field_simp
      ring
    · rw [hcs]
      field_simp
      ring

end KKTFarkas
end MargEVT

#print axioms MargEVT.KKTFarkas.dir_nonneg
#print axioms MargEVT.KKTFarkas.choose_subgrad
#print axioms MargEVT.KKTFarkas.kkt_block_necessary
