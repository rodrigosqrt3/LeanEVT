/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Pickands–Balkema–de Haan: excesses over a threshold

Standardized form. Let `tail ξ z = (1 + ξ z)^{-1/ξ}` (`e^{-z}` if `ξ = 0`) and suppose
`F(a_n z + b_n)^n → exp(-tail ξ z)` for every `z` with `1 + ξ z > 0`. With the scale
`s(u) = a_{⌊1/(1 - F(u))⌋}` we prove (`excess_tendsto`)

  (1 - F(u + s(u) x)) / (1 - F(u)) → tail ξ x

along any filter on which `F(u) → 1` with `F(u) < 1`, for every `x` with `1 + ξ x > 0`.
The proof passes from `p_n^n → e^{-τ}` to `n(1 - p_n) → τ` (`n_tail`), then to real
indices (`real_tail`), and shows `(u - b_{⌊T⌋})/a_{⌊T⌋} → 0` for `T(u) = 1/(1 - F(u))`.

## References

* L. de Haan, A. Ferreira, *Extreme Value Theory: An Introduction*, 2006, Theorem 1.1.6.
* A. A. Balkema, L. de Haan, *Residual life time at great age*, 1974.
-/

open Filter Topology Set Real

namespace MargEVTFormal.PBdH

/-- Survival function of the standard GPD, on the support `1 + ξ z > 0`. -/
noncomputable def tail (ξ z : ℝ) : ℝ :=
  if ξ = 0 then exp (-z) else (1 + ξ * z) ^ (-1 / ξ)

lemma tail_zero (ξ : ℝ) : tail ξ 0 = 1 := by
  unfold tail; split_ifs <;> simp

lemma tail_eq_exp {ξ z : ℝ} (hξ : ξ ≠ 0) (h : 0 < 1 + ξ * z) :
    tail ξ z = exp (-(log (1 + ξ * z) / ξ)) := by
  rw [tail, ite_eq_right hξ, rpow_def_of_pos h]
  congr 1; ring

lemma tail_pos {ξ z : ℝ} (h : 0 < 1 + ξ * z) : 0 < tail ξ z := by
  unfold tail; split_ifs
  · exact exp_pos _
  · exact rpow_pos_of_pos h _

lemma tail_continuousAt {ξ z : ℝ} (h : 0 < 1 + ξ * z) : ContinuousAt (tail ξ) z := by
  by_cases hξ : ξ = 0
  · have e : tail ξ = fun z => exp (-z) := funext fun z => by simp [tail, hξ]
    rw [e]; exact (continuous_exp.comp continuous_neg).continuousAt
  · have e : tail ξ = fun z => (1 + ξ * z) ^ (-1 / ξ) := funext fun z => by simp [tail, hξ]
    rw [e]
    exact (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).rpow_const
      (Or.inl h.ne')

/-- On the support, `log(1 + ξ z)/ξ` has the sign of `z`. -/
lemma log_div_pos {ξ z : ℝ} (hξ : ξ ≠ 0) (h : 0 < 1 + ξ * z) (hz : 0 < z) :
    0 < log (1 + ξ * z) / ξ := by
  rcases lt_or_gt_of_ne hξ with hn | hp
  · exact div_pos_of_neg_of_neg (log_neg h (by nlinarith)) hn
  · exact div_pos (log_pos (by nlinarith)) hp

lemma log_div_neg {ξ z : ℝ} (hξ : ξ ≠ 0) (h : 0 < 1 + ξ * z) (hz : z < 0) :
    log (1 + ξ * z) / ξ < 0 := by
  rcases lt_or_gt_of_ne hξ with hn | hp
  · exact div_neg_of_pos_of_neg (log_pos (by nlinarith)) hn
  · exact div_neg_of_neg_of_pos (log_neg h (by nlinarith)) hp

lemma tail_lt_one {ξ z : ℝ} (h : 0 < 1 + ξ * z) (hz : 0 < z) : tail ξ z < 1 := by
  by_cases hξ : ξ = 0
  · simp only [tail, ite_eq_left hξ, exp_lt_one_iff]; linarith
  · rw [tail_eq_exp hξ h, exp_lt_one_iff]; linarith [log_div_pos hξ h hz]

lemma one_lt_tail {ξ z : ℝ} (h : 0 < 1 + ξ * z) (hz : z < 0) : 1 < tail ξ z := by
  by_cases hξ : ξ = 0
  · simp only [tail, ite_eq_left hξ, one_lt_exp_iff]; linarith
  · rw [tail_eq_exp hξ h, one_lt_exp_iff]; linarith [log_div_neg hξ h hz]

/-! ### From `p_n^n → e^{-τ}` to `n(1 - p_n) → τ` -/

theorem n_tail {p : ℕ → ℝ} (h0 : ∀ n, 0 ≤ p n) (h1 : ∀ n, p n ≤ 1) {τ : ℝ}
    (hp : Tendsto (fun n => p n ^ n) atTop (𝓝 (exp (-τ)))) :
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - p n)) atTop (𝓝 τ) := by
  -- eventually p_n > 0
  have hpos : ∀ᶠ n in atTop, 0 < p n := by
    filter_upwards [hp.eventually (lt_mem_nhds (exp_pos _)), eventually_ge_atTop 1]
      with n hn hn1
    refine lt_of_le_of_ne (h0 n) fun h => ?_
    rw [← h, zero_pow (by omega)] at hn
    exact lt_irrefl _ hn
  -- −n log p_n → τ
  have hlog : Tendsto (fun n : ℕ => -((n : ℝ) * log (p n))) atTop (𝓝 τ) := by
    have := ((continuousAt_log (exp_pos (-τ)).ne').tendsto.comp hp).neg
    simp only [Function.comp_def, log_exp, neg_neg, log_pow] at this
    exact this
  -- −log p_n → 0, so p_n → 1
  have hlog0 : Tendsto (fun n : ℕ => -log (p n)) atTop (𝓝 0) := by
    have h := hlog.mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  have hp1 : Tendsto p atTop (𝓝 1) := by
    have h := (continuous_exp.tendsto 0).comp hlog0.neg
    simp only [neg_zero, exp_zero, Function.comp_def, neg_neg] at h
    refine h.congr' ?_
    filter_upwards [hpos] with n hn
    exact exp_log hn
  -- squeeze: p·(−n log p) ≤ n(1−p) ≤ −n log p
  have hlow := hp1.mul hlog
  rw [one_mul] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hlog ?_ ?_
  · filter_upwards [hpos] with n hn
    have hl : log (1 / p n) ≤ 1 / p n - 1 := log_le_sub_one_of_pos (by positivity)
    rw [one_div, log_inv] at hl
    have : p n * -log (p n) ≤ 1 - p n := by
      have := mul_le_mul_of_nonneg_left hl hn.le
      rw [mul_sub, mul_inv_cancel₀ hn.ne', mul_one] at this
      linarith
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  · filter_upwards [hpos] with n hn
    have hl := log_le_sub_one_of_pos hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith

/-! ### From integer `n` to real `s` -/

theorem real_tail {q : ℕ → ℝ} {τ : ℝ}
    (hq : Tendsto (fun n : ℕ => (n : ℝ) * q n) atTop (𝓝 τ)) :
    Tendsto (fun s : ℝ => s * q ⌊s⌋₊) atTop (𝓝 τ) := by
  have h1 := hq.comp (tendsto_nat_floor_atTop (α := ℝ))
  have h2 := (tendsto_nat_floor_div_atTop (R := ℝ)).inv₀ one_ne_zero
  rw [inv_one] at h2
  have h := h1.mul h2
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with s hs
  have hf : (0 : ℝ) < ⌊s⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hs
  have hs0 : (0 : ℝ) < s := by linarith
  simp only [Function.comp_def, inv_div]
  field_simp

/-! ### Location of the threshold and the moving point -/

/-- The excess scale `s(u) = a_{⌊1/(1 - F(u))⌋}`. -/
noncomputable def scale (F : ℝ → ℝ) (a : ℕ → ℝ) (u : ℝ) : ℝ := a ⌊1 / (1 - F u)⌋₊

/-- For `z` in the support, `s (1 - F(a_{⌊s⌋} z + b_{⌊s⌋})) → tail ξ z` as `s → ∞`. -/
theorem psi_tendsto {F : ℝ → ℝ} (hF0 : ∀ x, 0 ≤ F x) (hF1 : ∀ x, F x ≤ 1)
    {a b : ℕ → ℝ} {ξ : ℝ}
    (hconv : ∀ z, 0 < 1 + ξ * z →
      Tendsto (fun n => F (a n * z + b n) ^ n) atTop (𝓝 (exp (-tail ξ z))))
    {z : ℝ} (hz : 0 < 1 + ξ * z) :
    Tendsto (fun s : ℝ => s * (1 - F (a ⌊s⌋₊ * z + b ⌊s⌋₊))) atTop (𝓝 (tail ξ z)) :=
  real_tail (q := fun n => 1 - F (a n * z + b n))
    (n_tail (fun _ => hF0 _) (fun _ => hF1 _) (hconv z hz))

/-- Pickands–Balkema–de Haan, standardized form: domain of attraction implies GPD
excesses. -/
theorem excess_tendsto {F : ℝ → ℝ} (hF : Monotone F) (hF0 : ∀ x, 0 ≤ F x)
    (hF1 : ∀ x, F x ≤ 1) {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) {ξ : ℝ}
    (hconv : ∀ z, 0 < 1 + ξ * z →
      Tendsto (fun n => F (a n * z + b n) ^ n) atTop (𝓝 (exp (-tail ξ z))))
    {l : Filter ℝ} (hl1 : Tendsto F l (𝓝 1)) (hlt : ∀ᶠ u in l, F u < 1)
    {x : ℝ} (hx : 0 < 1 + ξ * x) :
    Tendsto (fun u => (1 - F (u + scale F a u * x)) / (1 - F u)) l (𝓝 (tail ξ x)) := by
  -- notation
  set T : ℝ → ℝ := fun u => 1 / (1 - F u) with hTdef
  set A : ℝ → ℝ := fun s => a ⌊s⌋₊ with hA
  set B : ℝ → ℝ := fun s => b ⌊s⌋₊ with hB
  set ψ : ℝ → ℝ → ℝ := fun s z => s * (1 - F (A s * z + B s)) with hψdef
  have hApos : ∀ s, 0 < A s := fun s => ha _
  -- T(u) → ∞
  have hT : Tendsto T l atTop := by
    have h0 : Tendsto (fun u => 1 - F u) l (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hlt.mono fun u hu => sub_pos.2 hu⟩
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub hl1
      rwa [sub_self] at this
    exact h0.inv_tendsto_nhdsGT_zero.congr fun u => by simp [hTdef, one_div]
  have hψ : ∀ z, 0 < 1 + ξ * z → Tendsto (fun u => ψ (T u) z) l (𝓝 (tail ξ z)) :=
    fun z hz => (psi_tendsto hF0 hF1 hconv hz).comp hT
  -- ψ is antitone in z
  have hanti : ∀ s, 0 ≤ s → ∀ z z', z ≤ z' → ψ s z' ≤ ψ s z := by
    intro s hs z z' hzz
    have : F (A s * z + B s) ≤ F (A s * z' + B s) :=
      hF (by nlinarith [hApos s])
    exact mul_le_mul_of_nonneg_left (by linarith) hs
  -- ψ(T u) z compared with 1 according to the position of u
  have hTpos : ∀ u, F u < 1 → 0 < T u := fun u hu => by
    simp only [hTdef]; exact one_div_pos.2 (sub_pos.2 hu)
  have hψeq : ∀ u, F u < 1 → ∀ z, ψ (T u) z = (1 - F (A (T u) * z + B (T u))) / (1 - F u) := by
    intro u hu z; simp only [hψdef, hTdef]; ring
  -- the support is open
  have hsupp : ∀ y, 0 < 1 + ξ * y → ∀ᶠ w in 𝓝 y, 0 < 1 + ξ * w := fun y hy =>
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds hy
  -- location: c(u) = (u − B)/A → 0
  have hc : Tendsto (fun u => (u - B (T u)) / A (T u)) l (𝓝 0) := by
    refine tendsto_order.2 ⟨fun e he => ?_, fun e he => ?_⟩
    · obtain ⟨w, ⟨hew, hw0⟩, hw⟩ :=
        (Filter.Eventually.and (f := 𝓝[<] (0 : ℝ)) (Ioo_mem_nhdsLT he)
          (nhdsWithin_le_nhds (hsupp 0 (by simp)))).exists
      filter_upwards [(hψ w hw).eventually (lt_mem_nhds (one_lt_tail hw hw0)), hlt]
        with u h1 hu
      rw [hψeq u hu, one_lt_div (sub_pos.2 hu)] at h1
      have hlt' : A (T u) * w + B (T u) < u := by
        by_contra hc; push_neg at hc; have := hF hc; linarith
      rw [lt_div_iff₀ (hApos _)]; nlinarith [hApos (T u)]
    · obtain ⟨w, ⟨hw0, hwe⟩, hw⟩ :=
        (Filter.Eventually.and (f := 𝓝[>] (0 : ℝ)) (Ioo_mem_nhdsGT he)
          (nhdsWithin_le_nhds (hsupp 0 (by simp)))).exists
      filter_upwards [(hψ w hw).eventually (gt_mem_nhds (tail_lt_one hw hw0)), hlt]
        with u h1 hu
      rw [hψeq u hu, div_lt_one (sub_pos.2 hu)] at h1
      have hlt' : u < A (T u) * w + B (T u) := by
        by_contra hc; push_neg at hc; have := hF hc; linarith
      rw [div_lt_iff₀ (hApos _)]; nlinarith [hApos (T u)]
  -- the ratio is ψ at the moving point x + c(u)
  have hrat : ∀ u, F u < 1 → (1 - F (u + scale F a u * x)) / (1 - F u)
      = ψ (T u) (x + (u - B (T u)) / A (T u)) := by
    intro u hu
    rw [hψeq u hu]
    congr 3
    have := (hApos (T u)).ne'
    simp only [scale, hA, hB, hTdef] at this ⊢
    field_simp; ring
  have hmain : Tendsto (fun u => ψ (T u) (x + (u - B (T u)) / A (T u))) l (𝓝 (tail ξ x)) := by
    refine tendsto_order.2 ⟨fun e he => ?_, fun e he => ?_⟩
    · -- lower bound: a point to the right of x
      obtain ⟨w, hxw, hw, hew⟩ :=
        (Filter.Eventually.and (f := 𝓝[>] x) self_mem_nhdsWithin ((nhdsWithin_le_nhds
          ((hsupp x hx).and ((tail_continuousAt hx).eventually (lt_mem_nhds he)))))).exists
      filter_upwards [(hψ w hw).eventually (lt_mem_nhds hew), hlt,
        (tendsto_order.1 hc).2 (w - x) (sub_pos.2 hxw)] with u h1 hu hcu
      exact lt_of_lt_of_le h1 (hanti _ (hTpos u hu).le _ _ (by linarith))
    · -- upper bound: a point to the left of x
      obtain ⟨w, hwx, hw, hew⟩ :=
        (Filter.Eventually.and (f := 𝓝[<] x) self_mem_nhdsWithin ((nhdsWithin_le_nhds
          ((hsupp x hx).and ((tail_continuousAt hx).eventually (gt_mem_nhds he)))))).exists
      filter_upwards [(hψ w hw).eventually (gt_mem_nhds hew), hlt,
        (tendsto_order.1 hc).1 (w - x) (sub_neg.2 hwx)] with u h1 hu hcu
      exact lt_of_le_of_lt (hanti _ (hTpos u hu).le _ _ (by linarith)) h1
  exact hmain.congr' (by filter_upwards [hlt] with u hu using (hrat u hu).symm)

end MargEVTFormal.PBdH
