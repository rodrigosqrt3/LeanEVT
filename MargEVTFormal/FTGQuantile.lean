/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import MargEVTFormal.FTGFunctional
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Quantile functions and convergence of quantiles

The left pseudo-inverse H←(p) = inf {x : p ≤ H(x)} of a distribution function H, used
for the convergence of types in `FTGTypes`. We prove the Galois connection
H←(p) ≤ x ↔ p ≤ H(x) for 0 < p < 1, the formula for the pseudo-inverse of
x ↦ H(a·x + b), and that if H_n → H at the continuity points of H then H_n←(p) → H←(p)
at continuity points of H←, and H_n(y_n) → H(y) when y_n → y and H is continuous at y.

## References

* Resnick (1987), Proposition 0.1
* de Haan & Ferreira (2006), Lemma 1.1.1
-/

open Filter Topology Set

namespace MargEVTFormal.FTG

variable {H : ℝ → ℝ}

/-- A distribution function is at most 1. -/
lemma IsCDF.le_one (hH : IsCDF H) (x : ℝ) : H x ≤ 1 :=
  ge_of_tendsto hH.top (eventually_atTop.2 ⟨x, fun _ hy => hH.mono hy⟩)

/-- Precomposition with an increasing affine map gives a distribution function. -/
lemma IsCDF.comp_affine (hH : IsCDF H) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IsCDF (fun x => H (a * x + b)) where
  mono := fun x y hxy => hH.mono (by nlinarith)
  rcont := by
    intro x
    have hc : ContinuousWithinAt (fun x => a * x + b) (Ici x) x :=
      (continuous_const.mul continuous_id |>.add continuous_const).continuousWithinAt
    exact ContinuousWithinAt.comp (g := H) (f := fun x => a * x + b) (hH.rcont (a * x + b)) hc
      (fun y hy => by simp only [mem_Ici] at hy ⊢; nlinarith)
  bot := hH.bot.comp (tendsto_atBot_add_const_right _ b (tendsto_id.const_mul_atBot ha))
  top := hH.top.comp (tendsto_atTop_add_const_right _ b (tendsto_id.const_mul_atTop ha))

/-- The left pseudo-inverse (quantile function). -/
noncomputable def qinv (H : ℝ → ℝ) (p : ℝ) : ℝ := sInf {x | p ≤ H x}

lemma set_nonempty (hH : IsCDF H) {p : ℝ} (hp : p < 1) : {x | p ≤ H x}.Nonempty :=
  (hH.top.eventually (eventually_ge_nhds hp)).exists

lemma set_bdd (hH : IsCDF H) {p : ℝ} (hp : 0 < p) : BddBelow {x | p ≤ H x} := by
  obtain ⟨m, hm⟩ := eventually_atBot.1 (hH.bot.eventually (eventually_lt_nhds hp))
  refine ⟨m, fun x hx => ?_⟩
  by_contra h
  have := hm x (not_le.1 h).le
  simp only [mem_ofPred_eq] at hx
  linarith

/-- Galois connection for the pseudo-inverse. -/
theorem qinv_le_iff (hH : IsCDF H) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : ℝ) :
    qinv H p ≤ x ↔ p ≤ H x := by
  constructor
  · intro hx
    -- p ≤ H(H←(p)) by right continuity
    have hq : p ≤ H (qinv H p) := by
      have hlim : Tendsto H (𝓝[>] (qinv H p)) (𝓝 (H (qinv H p))) :=
        (hH.rcont _).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
      refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun y hy => ?_)
      obtain ⟨z, hz, hzy⟩ := exists_lt_of_csInf_lt (set_nonempty hH hp1) hy
      exact le_trans hz (hH.mono hzy.le)
    exact hq.trans (hH.mono hx)
  · intro hx
    exact csInf_le (set_bdd hH hp0) hx

lemma lt_qinv_iff (hH : IsCDF H) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : ℝ) :
    x < qinv H p ↔ H x < p := by
  rw [← not_le, qinv_le_iff hH hp0 hp1, not_le]

lemma le_at_qinv (hH : IsCDF H) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : p ≤ H (qinv H p) :=
  (qinv_le_iff hH hp0 hp1 _).1 le_rfl

lemma qinv_monotoneOn (hH : IsCDF H) : MonotoneOn (qinv H) (Ioo 0 1) := by
  intro p hp p' hp' hpp'
  rw [qinv_le_iff hH hp.1 hp.2]
  exact hpp'.trans (le_at_qinv hH hp'.1 hp'.2)

/-- The pseudo-inverse of x ↦ H(a·x + b). -/
theorem qinv_affine (hH : IsCDF H) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {a : ℝ} (ha : 0 < a)
    (b : ℝ) : qinv (fun x => H (a * x + b)) p = (qinv H p - b) / a := by
  have : {x | p ≤ H (a * x + b)} = Ici ((qinv H p - b) / a) := by
    ext x
    simp only [mem_ofPred_eq, mem_Ici]
    rw [← qinv_le_iff hH hp0 hp1, div_le_iff₀ ha]
    constructor <;> intro h <;> linarith
  change sInf {x | p ≤ H (a * x + b)} = _
  rw [this, csInf_Ici]

/-- Every open interval contains a point outside a given countable set. -/
lemma exists_good {S : Set ℝ} (hS : S.Countable) {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Ioo a b, x ∉ S := by
  obtain ⟨x, hx, hxab⟩ := (hS.dense_compl ℝ).exists_between hab
  exact ⟨x, hxab, hx⟩

/-- A distribution function has countably many discontinuities. -/
lemma disc_countable (hH : IsCDF H) : {x | ¬ContinuousAt H x}.Countable :=
  hH.mono.countable_not_continuousAt

/-- The pseudo-inverse has countably many discontinuities in (0, 1). -/
lemma qinv_disc_countable (hH : IsCDF H) :
    {p | p ∈ Ioo (0 : ℝ) 1 ∧ ¬ContinuousAt (qinv H) p}.Countable := by
  refine (qinv_monotoneOn hH).countable_not_continuousWithinAt.mono ?_
  rintro p ⟨hp, hc⟩
  refine ⟨hp, fun h => hc ?_⟩
  exact (continuousWithinAt_iff_continuousAt (Ioo_mem_nhds hp.1 hp.2)).1 h

/-- If H_n → H at the continuity points of H, then H_n←(p) → H←(p) at every
p ∈ (0, 1) where H← is continuous. -/
theorem qinv_tendsto (hH : IsCDF H) {Hn : ℕ → ℝ → ℝ} (hHn : ∀ n, IsCDF (Hn n))
    (hconv : ∀ x, ContinuousAt H x → Tendsto (fun n => Hn n x) atTop (𝓝 (H x)))
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hcont : ContinuousAt (qinv H) p) :
    Tendsto (fun n => qinv (Hn n) p) atTop (𝓝 (qinv H p)) := by
  have hD := disc_countable hH
  refine tendsto_order.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
  · -- lower bound: does not need continuity of H←
    obtain ⟨x, hx, hxD⟩ := exists_good hD hl
    have hHx : H x < p := (lt_qinv_iff hH hp0 hp1 x).1 hx.2
    have hxc : ContinuousAt H x := by simpa using hxD
    filter_upwards [(hconv x hxc).eventually (eventually_lt_nhds hHx)] with n hn
    exact hx.1.trans ((lt_qinv_iff (hHn n) hp0 hp1 x).2 hn)
  · -- upper bound: uses continuity of H← at p
    set q := qinv H p
    set m := (q + u) / 2
    have hqm : q < m := by simp only [m]; linarith
    have hev : ∀ᶠ p' in 𝓝[>] p, qinv H p' < m ∧ p' ∈ Ioo p 1 :=
      ((hcont.eventually (eventually_lt_nhds hqm)).filter_mono nhdsWithin_le_nhds).and
        (Ioo_mem_nhdsGT hp1)
    obtain ⟨p', hp'm, hp'⟩ := hev.exists
    obtain ⟨x, hx, hxD⟩ := exists_good hD (show m < u by simp only [m]; linarith)
    have hxc : ContinuousAt H x := by simpa using hxD
    have hHx : p < H x := by
      have := (qinv_le_iff hH (hp0.trans hp'.1) hp'.2 x).1 (hp'm.le.trans hx.1.le)
      linarith [hp'.1]
    filter_upwards [(hconv x hxc).eventually (eventually_gt_nhds hHx)] with n hn
    exact ((qinv_le_iff (hHn n) hp0 hp1 x).2 hn.le).trans_lt hx.2

/-- If H_n → H at the continuity points of H, y_n → y and H is continuous at y, then
H_n(y_n) → H(y). -/
theorem tendsto_moving (hH : IsCDF H) {Hn : ℕ → ℝ → ℝ} (hHn : ∀ n, IsCDF (Hn n))
    (hconv : ∀ x, ContinuousAt H x → Tendsto (fun n => Hn n x) atTop (𝓝 (H x)))
    {y : ℝ} {yn : ℕ → ℝ} (hy : Tendsto yn atTop (𝓝 y)) (hc : ContinuousAt H y) :
    Tendsto (fun n => Hn n (yn n)) atTop (𝓝 (H y)) := by
  have hD := disc_countable hH
  refine tendsto_order.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (eventually_gt_nhds hl))
    obtain ⟨z, hz, hzD⟩ := exists_good hD (show y - ε < y by linarith)
    have hzc : ContinuousAt H z := by simpa using hzD
    have hlz : l < H z :=
      hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2])
    filter_upwards [(hconv z hzc).eventually (eventually_gt_nhds hlz),
      hy.eventually (eventually_gt_nhds hz.2)] with n h1 h2
    exact h1.trans_le ((hHn n).mono h2.le)
  · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (eventually_lt_nhds hu))
    obtain ⟨z, hz, hzD⟩ := exists_good hD (show y < y + ε by linarith)
    have hzc : ContinuousAt H z := by simpa using hzD
    have huz : H z < u :=
      hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2])
    filter_upwards [(hconv z hzc).eventually (eventually_lt_nhds huz),
      hy.eventually (eventually_lt_nhds hz.1)] with n h1 h2
    exact ((hHn n).mono h2.le).trans_lt h1

end MargEVTFormal.FTG
