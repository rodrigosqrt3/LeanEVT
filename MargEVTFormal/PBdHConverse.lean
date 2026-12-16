import MargEVTFormal.PBdHCore
import MargEVTFormal.FTGQuantile

/-!
# Pickands–Balkema–de Haan, recíproca: excessos GPD ⇒ domínio de atração

**Teorema** (`domain_of_attraction_of_excess`). Seja F uma função de distribuição que se
aproxima de 1 sem atingi-lo por salto (para todo ε > 0 há u com 1 − ε < F(u) < 1). Se existe
uma escala s(u) > 0 tal que

  (1 − F(u + s(u)·x)) / (1 − F(u)) → tail ξ x = (1 + ξ x)^{−1/ξ}

para todo x com 1 + ξ x > 0, quando F(u) ↑ 1 (filtro `comap F (𝓝[<] 1)`), então F está no
domínio de atração da GEV padrão: com b_n = F⁻(1 − 1/(n+2)) e a_n = s(b_n),

  F(a_n x + b_n)^n → exp(−tail ξ x).

Com `excess_tendsto` (`PBdHCore`), isto fecha a equivalência de Pickands–Balkema–de Haan.

Prova:
1. `pow_of_n_tail`: n(1 − p_n) → τ implica p_n^n → e^{−τ} (recíproca de `n_tail`).
2. Os b_n são quantis; F(b_n) < 1 pela hipótese de não haver salto final.
3. (n+2)(1 − F(b_n)) → 1: a cota ≤ 1 vem do quantil; a cota inferior usa a razão num x < 0
   (abaixo de b_n, 1 − F > 1/(n+2)) e tail x → 1 quando x → 0.
4. n(1 − F(a_n x + b_n)) = n/(n+2) · (n+2)(1 − F(b_n)) · razão → tail ξ x, e a etapa 1 conclui.
-/

open Filter Topology Set Real

namespace MargEVTFormal.PBdH

open MargEVTFormal.FTG

/-- Recíproca de `n_tail`: n(1 − p_n) → τ implica p_n^n → e^{−τ}. -/
theorem pow_of_n_tail {p : ℕ → ℝ} {τ : ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ) * (1 - p n)) atTop (𝓝 τ)) :
    Tendsto (fun n => p n ^ n) atTop (𝓝 (exp (-τ))) := by
  -- 1 − p_n → 0, logo p_n → 1
  have h1 : Tendsto (fun n : ℕ => 1 - p n) atTop (𝓝 0) := by
    have h' := h.mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [mul_zero] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  have hp1 : Tendsto p atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    simp only [sub_zero, sub_sub_cancel] at this
    exact this
  have hpos : ∀ᶠ n in atTop, 0 < p n := hp1.eventually (lt_mem_nhds one_pos)
  -- n log p_n → −τ, por sanduíche
  have hup : Tendsto (fun n : ℕ => -((n : ℝ) * (1 - p n))) atTop (𝓝 (-τ)) := h.neg
  have hlow : Tendsto (fun n : ℕ => -((n : ℝ) * (1 - p n)) * (p n)⁻¹) atTop (𝓝 (-τ)) := by
    have := h.neg.mul (hp1.inv₀ one_ne_zero)
    simpa using this
  have hlog : Tendsto (fun n : ℕ => (n : ℝ) * log (p n)) atTop (𝓝 (-τ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
    · filter_upwards [hpos] with n hn
      have hl : log (1 / p n) ≤ 1 / p n - 1 := log_le_sub_one_of_pos (by positivity)
      rw [one_div, log_inv] at hl
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have e : -((n : ℝ) * (1 - p n)) * (p n)⁻¹ = (n : ℝ) * -((p n)⁻¹ - 1) := by
        field_simp
      rw [e]
      nlinarith
    · filter_upwards [hpos] with n hn
      have hl := log_le_sub_one_of_pos hn
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
  have := (continuous_exp.tendsto _).comp hlog
  refine this.congr' ?_
  filter_upwards [hpos] with n hn
  simp only [Function.comp_def]
  rw [← log_pow, exp_log (pow_pos hn n)]

/-- **Pickands–Balkema–de Haan, recíproca** (excessos GPD ⇒ domínio de atração). -/
theorem domain_of_attraction_of_excess {F : ℝ → ℝ} (hF : IsCDF F) {ξ : ℝ} {s : ℝ → ℝ}
    (hs : ∀ u, 0 < s u)
    (hne : ∀ ε > 0, ∃ u, 1 - ε < F u ∧ F u < 1)
    (hexc : ∀ x, 0 < 1 + ξ * x →
      Tendsto (fun u => (1 - F (u + s u * x)) / (1 - F u)) (comap F (𝓝[<] 1)) (𝓝 (tail ξ x))) :
    ∃ a b : ℕ → ℝ, (∀ n, 0 < a n) ∧ ∀ x, 0 < 1 + ξ * x →
      Tendsto (fun n => F (a n * x + b n) ^ n) atTop (𝓝 (exp (-tail ξ x))) := by
  set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2) with hδ
  have hδpos : ∀ n, 0 < δ n := fun n => by simp only [hδ]; positivity
  have hδ1 : ∀ n, δ n < 1 := fun n => by
    simp only [hδ]; rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  set b : ℕ → ℝ := fun n => qinv F (1 - δ n) with hb
  have hp0 : ∀ n, 0 < 1 - δ n := fun n => by linarith [hδ1 n]
  have hp1 : ∀ n, 1 - δ n < 1 := fun n => by linarith [hδpos n]
  have hFb : ∀ n, 1 - δ n ≤ F (b n) := fun n => le_at_qinv hF (hp0 n) (hp1 n)
  have hFb1 : ∀ n, F (b n) < 1 := by
    intro n
    refine lt_of_le_of_ne (hF.le_one _) fun h1 => ?_
    obtain ⟨u, hu1, hu2⟩ := hne (δ n) (hδpos n)
    have hub : u < b n := by
      by_contra hc; push Not at hc; have := hF.mono hc; linarith
    have := (lt_qinv_iff hF (hp0 n) (hp1 n) u).1 hub
    linarith
  -- δ_n → 0 e F(b_n) → 1 por baixo
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hδpos n).le) fun n => ?_
    simp only [hδ]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hbl : Tendsto b atTop (comap F (𝓝[<] 1)) := by
    rw [tendsto_comap_iff]
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hFb1⟩
    have hlo : Tendsto (fun n => 1 - δ n) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub hδ0; rwa [sub_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds hFb
      fun n => hF.le_one _
  have hR : ∀ x, 0 < 1 + ξ * x → Tendsto (fun n => (1 - F (b n + s (b n) * x)) / (1 - F (b n)))
      atTop (𝓝 (tail ξ x)) := fun x hx => (hexc x hx).comp hbl
  -- c_n = (n+2)(1 − F(b_n)) → 1
  set c : ℕ → ℝ := fun n => ((n : ℝ) + 2) * (1 - F (b n)) with hc
  have hc_le : ∀ n, c n ≤ 1 := fun n => by
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have : 1 - F (b n) ≤ δ n := by linarith [hFb n]
    simp only [hc, hδ] at this ⊢
    calc ((n : ℝ) + 2) * (1 - F (b n)) ≤ ((n : ℝ) + 2) * (1 / ((n : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left this h2.le
      _ = 1 := by field_simp
  have hc_pos : ∀ n, 0 < c n := fun n => mul_pos (by positivity) (sub_pos.2 (hFb1 n))
  have hc1 : Tendsto c atTop (𝓝 1) := by
    refine tendsto_order.2 ⟨fun e he => ?_, fun e he => Eventually.of_forall fun n =>
      lt_of_le_of_lt (hc_le n) he⟩
    rcases le_or_gt e 0 with he0 | he0
    · exact Eventually.of_forall fun n => lt_of_le_of_lt he0 (hc_pos n)
    -- um x < 0 do suporte com tail ξ x < 1/e
    have hlt : tail ξ 0 < 1 / e := by rw [tail_zero, lt_div_iff₀ he0, one_mul]; exact he
    have hsupp : ∀ᶠ w in 𝓝 (0 : ℝ), 0 < 1 + ξ * w :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by simp)
    obtain ⟨x, hx0, hxs, hxt⟩ :=
      (Filter.Eventually.and (f := 𝓝[<] (0 : ℝ)) self_mem_nhdsWithin
        (nhdsWithin_le_nhds (hsupp.and
          ((tail_continuousAt (by simp)).eventually (gt_mem_nhds hlt))))).exists
    filter_upwards [(hR x hxs).eventually (gt_mem_nhds hxt)] with n hn
    -- abaixo de b_n, 1 − F > δ_n
    have hv : b n + s (b n) * x < b n := by nlinarith [hs (b n), (show x < 0 from hx0)]
    have hFv : F (b n + s (b n) * x) < 1 - δ n := (lt_qinv_iff hF (hp0 n) (hp1 n) _).1 hv
    have hden : 0 < 1 - F (b n) := sub_pos.2 (hFb1 n)
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    set r := (1 - F (b n + s (b n) * x)) / (1 - F (b n)) with hr
    have hrpos : 0 < r := div_pos (by linarith [hδpos n]) hden
    have hcr : 1 < c n * r := by
      have e1 : c n * r = ((n : ℝ) + 2) * (1 - F (b n + s (b n) * x)) := by
        simp only [hc, hr]; field_simp
      rw [e1]
      have : δ n < 1 - F (b n + s (b n) * x) := by linarith
      simp only [hδ] at this
      calc (1 : ℝ) = ((n : ℝ) + 2) * (1 / ((n : ℝ) + 2)) := by field_simp
        _ < ((n : ℝ) + 2) * (1 - F (b n + s (b n) * x)) := mul_lt_mul_of_pos_left this h2
    have her : e * r < 1 := by
      have := (lt_div_iff₀ he0).1 hn
      linarith [mul_comm r e]
    nlinarith
  refine ⟨fun n => s (b n), b, fun n => hs _, fun x hx => ?_⟩
  apply pow_of_n_tail
  have hn2 : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop (𝕜 := ℝ) 2
  have hprod := (hn2.mul hc1).mul (hR x hx)
  rw [one_mul, one_mul] at hprod
  refine hprod.congr fun n => ?_
  have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hden : 1 - F (b n) ≠ 0 := (sub_pos.2 (hFb1 n)).ne'
  simp only [hc]
  rw [show s (b n) * x + b n = b n + s (b n) * x by ring]
  field_simp

end MargEVTFormal.PBdH
