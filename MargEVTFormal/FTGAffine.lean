/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic

/-!
# Uniqueness of the affine normalization

If G is a nondegenerate distribution function and G(a·x + b) = G(c·x + d) for all x,
with a, c > 0, then a = c and b = d (`affine_unique`). This is used in the proof of the
Fisher–Tippett–Gnedenko theorem (the dissertation, Chapter 2).

The proof reduces to G(a·y + b) = G(y) (`affine_invariant_trivial`). If a ≠ 1 the map
has a fixed point y₀, and iterating it or its inverse sends every y ≠ y₀ to +∞ or −∞,
so G(y) ∈ {0, 1} off y₀; right continuity handles y₀ itself. If a = 1 and b ≠ 0, G is
periodic, which is impossible.
-/

open Filter Topology

namespace MargEVTFormal.FTG

/-- `G` is a cumulative distribution function on ℝ. -/
structure IsCDF (G : ℝ → ℝ) : Prop where
  mono : Monotone G
  rcont : ∀ x, ContinuousWithinAt G (Set.Ici x) x
  bot : Tendsto G atBot (𝓝 0)
  top : Tendsto G atTop (𝓝 1)

/-- `G` is not the distribution function of a constant. -/
def Nondegenerate (G : ℝ → ℝ) : Prop := ∃ x, 0 < G x ∧ G x < 1

/-- If G is constant along a sequence tending to +∞, the constant is 1. -/
lemma eq_one_of_seq {G : ℝ → ℝ} (hG : IsCDF G) {y : ℝ} {z : ℕ → ℝ}
    (hz : Tendsto z atTop atTop) (hc : ∀ n, G (z n) = G y) : G y = 1 := by
  have h1 : Tendsto (fun n => G (z n)) atTop (𝓝 1) := hG.top.comp hz
  simp only [hc] at h1
  exact tendsto_nhds_unique tendsto_const_nhds h1

/-- If G is constant along a sequence tending to −∞, the constant is 0. -/
lemma eq_zero_of_seq {G : ℝ → ℝ} (hG : IsCDF G) {y : ℝ} {z : ℕ → ℝ}
    (hz : Tendsto z atTop atBot) (hc : ∀ n, G (z n) = G y) : G y = 0 := by
  have h1 : Tendsto (fun n => G (z n)) atTop (𝓝 0) := hG.bot.comp hz
  simp only [hc] at h1
  exact tendsto_nhds_unique tendsto_const_nhds h1

/-- For c > 1, y₀ + cⁿ·d tends to +∞ if d > 0 (and to −∞ if d < 0, see below). -/
lemma tendsto_geom_atTop {c d y₀ : ℝ} (hc : 1 < c) (hd : 0 < d) :
    Tendsto (fun n : ℕ => y₀ + c ^ n * d) atTop atTop :=
  tendsto_atTop_add_const_left _ _
    ((tendsto_pow_atTop_atTop_of_one_lt hc).atTop_mul_const hd)

lemma tendsto_geom_atBot {c d y₀ : ℝ} (hc : 1 < c) (hd : d < 0) :
    Tendsto (fun n : ℕ => y₀ + c ^ n * d) atTop atBot :=
  tendsto_atBot_add_const_left _ _
    ((tendsto_pow_atTop_atTop_of_one_lt hc).atTop_mul_const_of_neg hd)

/-- Iterating G(y₀ + a·(w − y₀)) = G(w) gives the same identity for every power of a. -/
lemma iter_pow {G : ℝ → ℝ} {a y₀ : ℝ}
    (h : ∀ w, G (y₀ + a * (w - y₀)) = G w) (y : ℝ) (n : ℕ) :
    G (y₀ + a ^ n * (y - y₀)) = G y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← ih, ← h (y₀ + a ^ n * (y - y₀))]
    congr 1; ring

lemma iter_inv_pow {G : ℝ → ℝ} {a y₀ : ℝ} (ha : a ≠ 0)
    (h : ∀ w, G (y₀ + a * (w - y₀)) = G w) (y : ℝ) (n : ℕ) :
    G (y₀ + a⁻¹ ^ n * (y - y₀)) = G y := by
  have h' : ∀ w, G (y₀ + a⁻¹ * (w - y₀)) = G w := by
    intro w
    have := h (y₀ + a⁻¹ * (w - y₀))
    rw [← this]; congr 1; field_simp; ring
  exact iter_pow h' y n

/-- If G is invariant under an affine contraction or expansion, then G is 0 or 1 off the
fixed point. -/
lemma zero_or_one_off_fixed {G : ℝ → ℝ} (hG : IsCDF G) {a y₀ : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    (h : ∀ w, G (y₀ + a * (w - y₀)) = G w) {y : ℝ} (hy : y ≠ y₀) :
    G y = 0 ∨ G y = 1 := by
  -- c is whichever of a, a⁻¹ is greater than 1
  obtain ⟨c, hc, hcit⟩ : ∃ c : ℝ, 1 < c ∧ ∀ n : ℕ, G (y₀ + c ^ n * (y - y₀)) = G y := by
    rcases lt_or_gt_of_ne ha1 with h1 | h1
    · exact ⟨a⁻¹, one_lt_inv₀ ha |>.2 h1, iter_inv_pow ha.ne' h y⟩
    · exact ⟨a, h1, iter_pow h y⟩
  rcases lt_or_gt_of_ne hy with h2 | h2
  · exact Or.inl (eq_zero_of_seq hG (tendsto_geom_atBot hc (sub_neg.2 h2)) hcit)
  · exact Or.inr (eq_one_of_seq hG (tendsto_geom_atTop hc (sub_pos.2 h2)) hcit)

/-- If G is nondegenerate, a > 0 and G(a·y + b) = G(y) for all y, then a = 1 and
b = 0. -/
theorem affine_invariant_trivial {G : ℝ → ℝ} (hG : IsCDF G) (hnd : Nondegenerate G)
    {a b : ℝ} (ha : 0 < a) (h : ∀ y, G (a * y + b) = G y) : a = 1 ∧ b = 0 := by
  obtain ⟨x, hx0, hx1⟩ := hnd
  by_cases ha1 : a = 1
  · refine ⟨ha1, ?_⟩
    subst ha1
    by_contra hb
    -- iterating y ↦ y + b, G is constant along x + n·b and x − n·b
    have hp : ∀ n : ℕ, G (x + n * b) = G x := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have e := h (x + (n : ℝ) * b)
        rw [show (1 : ℝ) * (x + (n : ℝ) * b) + b = x + ((n + 1 : ℕ) : ℝ) * b by
          push_cast; ring, ih] at e
        exact e
    have hm : ∀ n : ℕ, G (x + n * (-b)) = G x := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have e := h (x + ((n + 1 : ℕ) : ℝ) * (-b))
        rw [show (1 : ℝ) * (x + ((n + 1 : ℕ) : ℝ) * (-b)) + b = x + (n : ℝ) * (-b) by
          push_cast; ring, ih] at e
        exact e.symm
    have key : ∀ e : ℝ, 0 < e → Tendsto (fun n : ℕ => x + n * e) atTop atTop := fun e he =>
      tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const he)
    have keyb : ∀ e : ℝ, e < 0 → Tendsto (fun n : ℕ => x + n * e) atTop atBot := fun e he =>
      tendsto_atBot_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg he)
    rcases lt_or_gt_of_ne hb with hb | hb
    · have := eq_one_of_seq hG (key (-b) (neg_pos.2 hb)) hm
      linarith
    · have := eq_one_of_seq hG (key b hb) hp
      linarith
  · exfalso
    set y₀ := b / (1 - a) with hy₀
    have h1a : (1 : ℝ) - a ≠ 0 := sub_ne_zero.2 (Ne.symm ha1)
    have hfix : ∀ w, G (y₀ + a * (w - y₀)) = G w := by
      intro w
      rw [← h w]; congr 1
      rw [hy₀]; field_simp; ring
    by_cases hxy : x = y₀
    · -- at y₀: G = 1 to the right (since G ≥ G y₀ > 0), so G y₀ = 1 by right continuity
      have hright : ∀ y, y₀ < y → G y = 1 := by
        intro y hy
        rcases zero_or_one_off_fixed hG ha ha1 hfix hy.ne' with h0 | h1
        · have := hG.mono hy.le; rw [← hxy] at this; linarith
        · exact h1
      have hlim : Tendsto G (𝓝[>] y₀) (𝓝 (G y₀)) :=
        (hG.rcont y₀).mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
      have hev : G =ᶠ[𝓝[>] y₀] fun _ => 1 :=
        eventually_nhdsWithin_of_forall fun y hy => hright y hy
      have := tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds
      rw [← hxy] at this; linarith
    · rcases zero_or_one_off_fixed hG ha ha1 hfix hxy with h0 | h1 <;> linarith

/-- If G is nondegenerate, a, c > 0 and G(a·x + b) = G(c·x + d) for all x, then a = c
and b = d. -/
theorem affine_unique {G : ℝ → ℝ} (hG : IsCDF G) (hnd : Nondegenerate G)
    {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c) (h : ∀ x, G (a * x + b) = G (c * x + d)) :
    a = c ∧ b = d := by
  have h' : ∀ y, G ((a / c) * y + (b - a * d / c)) = G y := by
    intro y
    have := h ((y - d) / c)
    rw [show c * ((y - d) / c) + d = y by field_simp; ring] at this
    rw [← this]; congr 1; field_simp; ring
  obtain ⟨h1, h2⟩ := affine_invariant_trivial hG hnd (div_pos ha hc) h'
  have hac : a = c := by field_simp at h1; linarith
  refine ⟨hac, ?_⟩
  subst hac
  field_simp at h2
  linarith

end MargEVTFormal.FTG
