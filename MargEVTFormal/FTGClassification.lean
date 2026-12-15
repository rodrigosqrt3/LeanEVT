import MargEVTFormal.FTGRealT
import MargEVTFormal.GEVMaxStable

/-!
# Teorema de Fisher–Tippett–Gnedenko

**Teorema** (`fisher_tippett_gnedenko`). Se F(a_n·x + b_n)^n → G(x) nos pontos de
continuidade de G, com G não degenerada (`IsMaxLimit G`), então G é uma GEV: existem
μ, σ > 0 e ξ com G(x) = `gevCDF μ σ ξ x` para todo x — a mesma `gevCDF` da dissertação
(eq. `gev`, módulo `GEVMaxStable`), inclusive com a convenção fora do suporte.

Juntando as etapas (ver `FTG_PLANO.md`):

1. `maxLimit_realT` (etapas 2–4): G(x)^t = G(α(t)·x + β(t)) para todo t > 0, com
   α(eᵘ), β(eᵘ) mensuráveis;
2. `cauchy_relations` + `mult_measurable_eq_rpow` (etapa 5): α(t) = t^c;
3. `beta_of_zero` / `beta_of_ne`: β(t) = k·log t (c = 0) ou k·(t^c − 1) (c ≠ 0);
4. este módulo: resolve G(x)^t = G(t^c·x + β(t)).
   * c = 0: G(z) = G(0)^{exp(z/k)}, k < 0 — Gumbel, ξ = 0;
   * c > 0: G = 1 à direita de −k e G(−s − k) = q^{s^{1/c}} — Weibull reversa, ξ = −c < 0;
   * c < 0: G = 0 à esquerda de −k e G(s − k) = p^{s^{1/c}} — Fréchet, ξ = −c > 0.

A recíproca (toda GEV é max-estável, logo limite de máximos dela mesma) já está em
`GEVMaxStable` (`maxStable_ne`, `maxStable_gumbel`, `gev_mem_own_MDA`).

Referência: de Haan & Ferreira (2006), Teorema 1.1.3; Coles (2001), Teorema 3.1.1.
-/

open Filter Topology Set Real
open MargEVT.GEVMaxStable (gevCDF)

namespace MargEVTFormal.FTG

variable {G : ℝ → ℝ}

lemma two_values (hnd : Nondegenerate G) (h : ∀ x, G x = 0 ∨ G x = 1) : False := by
  obtain ⟨x, h0, h1⟩ := hnd
  rcases h x with h | h
  · rw [h] at h0; exact lt_irrefl _ h0
  · rw [h] at h1; exact lt_irrefl _ h1

lemma zero_or_one_of_sq {y : ℝ} (h : y ^ (2 : ℝ) = y) : y = 0 ∨ y = 1 := by
  rw [rpow_two] at h
  have : y * (y - 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-! ## Avaliação da `gevCDF` -/

lemma gev_eval_pos {μ σ ξ z : ℝ} (hξ : ξ ≠ 0) (hb : 0 < 1 + ξ * ((z - μ) / σ)) :
    gevCDF μ σ ξ z = exp (-((1 + ξ * ((z - μ) / σ)) ^ (-1 / ξ))) := by
  simp [gevCDF, hξ, hb]

lemma gev_eval_one {μ σ ξ z : ℝ} (hξ : ξ < 0) (hb : ¬ 0 < 1 + ξ * ((z - μ) / σ)) :
    gevCDF μ σ ξ z = 1 := by
  simp [gevCDF, hξ.ne, hb, not_lt.2 hξ.le]

lemma gev_eval_zero {μ σ ξ z : ℝ} (hξ : 0 < ξ) (hb : ¬ 0 < 1 + ξ * ((z - μ) / σ)) :
    gevCDF μ σ ξ z = 0 := by
  simp [gevCDF, hξ.ne', hb, hξ]

lemma pow_eval {L s c : ℝ} (hL : 0 < L) (hs : 0 ≤ s) (hc : c ≠ 0) :
    (L ^ c * s) ^ c⁻¹ = L * s ^ c⁻¹ := by
  rw [mul_rpow (rpow_nonneg hL.le _) hs, rpow_rpow_inv hL.le hc]

/-! ## A equação-chave -/

/-- Das etapas 2–5: G(x)^t = G(t^c·x + β(t)), com β mensurável em escala log e
satisfazendo β(st) = s^c·β(t) + β(s). -/
theorem key_equation (h : IsMaxLimit G) :
    ∃ c : ℝ, ∃ β : ℝ → ℝ, (∀ t, 0 < t → ∀ x, G x ^ t = G (t ^ c * x + β t)) ∧
      Measurable (fun u => β (exp u)) ∧
      ∀ s t, 0 < s → 0 < t → β (s * t) = s ^ c * β t + β s := by
  have hG := h.1
  have hnd := h.2.1
  obtain ⟨α, β, hα, hst, hmα, hmβ⟩ := maxLimit_realT h
  have rel := fun s t (hs : 0 < s) (ht : 0 < t) => cauchy_relations hG hnd hα hst hs ht
  obtain ⟨c, hc⟩ := mult_measurable_eq_rpow hα (fun s t hs ht => (rel s t hs ht).1) hmα
  refine ⟨c, β, fun t ht x => ?_, hmβ, fun s t hs ht => ?_⟩
  · rw [hst t ht x, hc t ht]
  · rw [(rel s t hs ht).2, hc s hs]

/-! ## Caso c = 0: Gumbel -/

theorem classify_zero (hG : IsCDF G) (hnd : Nondegenerate G) {k : ℝ}
    (hE : ∀ t, 0 < t → ∀ x, G x ^ t = G (x + k * log t)) :
    ∃ μ σ : ℝ, 0 < σ ∧ ∀ z, G z = gevCDF μ σ 0 z := by
  have hk : k ≠ 0 := by
    rintro rfl
    exact two_values hnd fun x => zero_or_one_of_sq (by simpa using hE 2 two_pos x)
  have hform : ∀ z, G z = G 0 ^ exp (z / k) := by
    intro z
    have := hE (exp (z / k)) (exp_pos _) 0
    rw [log_exp, zero_add, mul_div_cancel₀ _ hk] at this
    exact this.symm
  have hg0 : 0 < G 0 ∧ G 0 < 1 := by
    obtain ⟨x, h0, h1⟩ := hnd
    rw [hform x] at h0 h1
    constructor
    · rcases (hG.nonneg 0).lt_or_eq with h | h
      · exact h
      · exfalso; rw [← h, zero_rpow (exp_pos _).ne'] at h0; exact lt_irrefl _ h0
    · rcases (hG.le_one 0).lt_or_eq with h | h
      · exact h
      · exfalso; rw [h, one_rpow] at h1; exact lt_irrefl _ h1
  have hkneg : k < 0 := by
    by_contra hkp
    have hkpos : 0 < k := lt_of_le_of_ne (not_lt.1 hkp) (Ne.symm hk)
    have : G 0 ≤ 0 := by
      refine ge_of_tendsto hG.bot (eventually_atBot.2 ⟨0, fun z hz => ?_⟩)
      rw [hform z]
      have he : exp (z / k) ≤ 1 := exp_le_one_iff.2 (div_nonpos_iff.2 (Or.inr ⟨hz, hkpos.le⟩))
      calc G 0 = G 0 ^ (1 : ℝ) := (rpow_one _).symm
        _ ≤ G 0 ^ exp (z / k) := rpow_le_rpow_of_exponent_ge hg0.1 hg0.2.le he
    linarith [hg0.1]
  have hlam : 0 < -log (G 0) := neg_pos.2 (log_neg hg0.1 hg0.2)
  refine ⟨-k * log (-log (G 0)), -k, neg_pos.2 hkneg, fun z => ?_⟩
  rw [hform z, rpow_def_of_pos hg0.1]
  simp only [gevCDF, ↓reduceIte]
  congr 1
  have : -((z - -k * log (-log (G 0))) / -k) = z / k + log (-log (G 0)) := by
    field_simp; ring
  rw [this, exp_add, exp_log hlam]
  ring

/-! ## Caso c ≠ 0: Fréchet e Weibull reversa -/

theorem classify_ne (hG : IsCDF G) (hnd : Nondegenerate G) {c k : ℝ} (hc : c ≠ 0)
    (hE : ∀ t, 0 < t → ∀ x, G x ^ t = G (t ^ c * x + k * (t ^ c - 1))) :
    ∃ μ σ ξ : ℝ, 0 < σ ∧ ∀ z, G z = gevCDF μ σ ξ z := by
  -- G(s − k) = p^{s^{1/c}} e G(−s − k) = q^{s^{1/c}}
  have hP : ∀ s, 0 < s → G (s - k) = G (1 - k) ^ s ^ c⁻¹ := by
    intro s hs
    have := hE (s ^ c⁻¹) (rpow_pos_of_pos hs _) (1 - k)
    rw [rpow_inv_rpow hs.le hc] at this
    rw [this]; congr 1; ring
  have hN : ∀ s, 0 < s → G (-s - k) = G (-1 - k) ^ s ^ c⁻¹ := by
    intro s hs
    have := hE (s ^ c⁻¹) (rpow_pos_of_pos hs _) (-1 - k)
    rw [rpow_inv_rpow hs.le hc] at this
    rw [this]; congr 1; ring
  have hZ : G (-k) = 0 ∨ G (-k) = 1 := by
    have := hE 2 two_pos (-k)
    rw [show (2 : ℝ) ^ c * -k + k * (2 ^ c - 1) = -k by ring] at this
    exact zero_or_one_of_sq this
  have hepos : ∀ s : ℝ, 0 < s → 0 < s ^ c⁻¹ := fun s hs => rpow_pos_of_pos hs _
  have htop : Tendsto (fun s : ℝ => G (s - k)) atTop (𝓝 1) :=
    hG.top.comp (by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-k) tendsto_id)
  have hbot : Tendsto (fun s : ℝ => G (-s - k)) atTop (𝓝 0) :=
    hG.bot.comp (by simpa [sub_eq_add_neg] using
      tendsto_atBot_add_const_right atTop (-k) tendsto_neg_atTop_atBot)
  -- qualquer z é s − k ou −s − k ou −k
  have hsplit : ∀ z, (0 < z + k ∧ z = (z + k) - k) ∨ (z + k < 0 ∧ z = -(-(z + k)) - k) ∨
      z = -k := by
    intro z
    rcases lt_trichotomy (z + k) 0 with h | h | h
    · exact Or.inr (Or.inl ⟨h, by ring⟩)
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inl ⟨h, by ring⟩
  rcases lt_or_gt_of_ne hc with hcn | hcp
  · -- c < 0: Fréchet, ξ = −c > 0
    have hci : c⁻¹ < 0 := inv_lt_zero.2 hcn
    have hq : G (-1 - k) = 0 := by
      refine le_antisymm ?_ (hG.nonneg _)
      refine ge_of_tendsto hbot (eventually_atTop.2 ⟨1, fun s hs => ?_⟩)
      rw [hN s (by linarith)]
      have he1 : s ^ c⁻¹ ≤ 1 := rpow_le_one_of_one_le_of_nonpos hs hci.le
      rcases (hG.nonneg (-1 - k)).eq_or_lt with h0 | h0
      · rw [← h0]; exact rpow_nonneg le_rfl _
      · calc G (-1 - k) = G (-1 - k) ^ (1 : ℝ) := (rpow_one _).symm
          _ ≤ G (-1 - k) ^ s ^ c⁻¹ :=
            rpow_le_rpow_of_exponent_ge h0 (hG.le_one _) he1
    have hneg : ∀ s, 0 < s → G (-s - k) = 0 := fun s hs => by
      rw [hN s hs, hq, zero_rpow (hepos s hs).ne']
    have hp0 : 0 < G (1 - k) := by
      rcases (hG.nonneg (1 - k)).eq_or_lt with h0 | h0
      · exfalso
        have : (1 : ℝ) ≤ 0 := le_of_tendsto htop (eventually_atTop.2 ⟨1, fun s hs => by
          rw [hP s (by linarith), ← h0, zero_rpow (hepos s (by linarith)).ne']⟩)
        linarith
      · exact h0
    have hp1 : G (1 - k) < 1 := by
      rcases (hG.le_one (1 - k)).lt_or_eq with h1 | h1
      · exact h1
      · exfalso
        refine two_values hnd fun z => ?_
        rcases hsplit z with ⟨hz, hze⟩ | ⟨hz, hze⟩ | hze
        · right; rw [hze, hP _ hz, h1, one_rpow]
        · left; rw [hze]; exact hneg _ (by linarith)
        · rw [hze]; exact hZ
    have hZ0 : G (-k) = 0 := by
      rcases hZ with h | h
      · exact h
      · exfalso
        have h1 : G (-k) ≤ G (1 - k) := hG.mono (by linarith)
        linarith
    set L := -log (G (1 - k)) with hLdef
    have hL : 0 < L := neg_pos.2 (log_neg hp0 hp1)
    have hLc : 0 < L ^ c := rpow_pos_of_pos hL c
    refine ⟨-k + 1 / L ^ c, -c / L ^ c, -c, div_pos (neg_pos.2 hcn) hLc, fun z => ?_⟩
    have hbase : 1 + -c * ((z - (-k + 1 / L ^ c)) / (-c / L ^ c)) = L ^ c * (z + k) := by
      field_simp; ring
    by_cases hz : 0 < z + k
    · have hb : 0 < 1 + -c * ((z - (-k + 1 / L ^ c)) / (-c / L ^ c)) := by
        rw [hbase]; exact mul_pos hLc hz
      rw [gev_eval_pos (neg_ne_zero.2 hc) hb, hbase, neg_div_neg_eq, one_div,
        pow_eval hL hz.le hc]
      have : z = (z + k) - k := by ring
      rw [this, hP _ hz, rpow_def_of_pos hp0]
      congr 1
      rw [hLdef]; ring_nf
    · have hb : ¬ 0 < 1 + -c * ((z - (-k + 1 / L ^ c)) / (-c / L ^ c)) := by
        rw [hbase, not_lt]; exact mul_nonpos_of_nonneg_of_nonpos hLc.le (not_lt.1 hz)
      rw [gev_eval_zero (neg_pos.2 hcn) hb]
      rcases (not_lt.1 hz).lt_or_eq with h | h
      · have : z = -(-(z + k)) - k := by ring
        rw [this]; exact hneg _ (by linarith)
      · have : z = -k := by linarith
        rw [this]; exact hZ0
  · -- c > 0: Weibull reversa, ξ = −c < 0
    have hci : 0 < c⁻¹ := inv_pos.2 hcp
    have hp : G (1 - k) = 1 := by
      refine le_antisymm (hG.le_one _) ?_
      refine le_of_tendsto htop (eventually_atTop.2 ⟨1, fun s hs => ?_⟩)
      rw [hP s (by linarith)]
      have he1 : 1 ≤ s ^ c⁻¹ := one_le_rpow hs hci.le
      rcases (hG.nonneg (1 - k)).eq_or_lt with h0 | h0
      · rw [← h0, zero_rpow (by linarith : s ^ c⁻¹ ≠ 0)]
      · calc G (1 - k) ^ s ^ c⁻¹ ≤ G (1 - k) ^ (1 : ℝ) :=
            rpow_le_rpow_of_exponent_ge h0 (hG.le_one _) he1
          _ = G (1 - k) := rpow_one _
    have hpos : ∀ s, 0 < s → G (s - k) = 1 := fun s hs => by rw [hP s hs, hp, one_rpow]
    have hq0 : 0 < G (-1 - k) := by
      rcases (hG.nonneg (-1 - k)).eq_or_lt with h0 | h0
      · exfalso
        refine two_values hnd fun z => ?_
        rcases hsplit z with ⟨hz, hze⟩ | ⟨hz, hze⟩ | hze
        · right; rw [hze]; exact hpos _ hz
        · left; rw [hze, hN _ (by linarith), ← h0, zero_rpow (hepos _ (by linarith)).ne']
        · rw [hze]; exact hZ
      · exact h0
    have hq1 : G (-1 - k) < 1 := by
      rcases (hG.le_one (-1 - k)).lt_or_eq with h1 | h1
      · exact h1
      · exfalso
        have : (1 : ℝ) ≤ 0 := ge_of_tendsto hbot (eventually_atTop.2 ⟨1, fun s hs => by
          rw [hN s (by linarith), h1, one_rpow]⟩)
        linarith
    have hZ1 : G (-k) = 1 := by
      rcases hZ with h | h
      · exfalso
        have h1 : G (-1 - k) ≤ G (-k) := hG.mono (by linarith)
        linarith
      · exact h
    set L := -log (G (-1 - k)) with hLdef
    have hL : 0 < L := neg_pos.2 (log_neg hq0 hq1)
    have hLc : 0 < L ^ c := rpow_pos_of_pos hL c
    refine ⟨-k - 1 / L ^ c, c / L ^ c, -c, div_pos hcp hLc, fun z => ?_⟩
    have hbase : 1 + -c * ((z - (-k - 1 / L ^ c)) / (c / L ^ c)) = L ^ c * (-(z + k)) := by
      field_simp; ring
    by_cases hz : z + k < 0
    · have hs : 0 < -(z + k) := by linarith
      have hb : 0 < 1 + -c * ((z - (-k - 1 / L ^ c)) / (c / L ^ c)) := by
        rw [hbase]; exact mul_pos hLc hs
      rw [gev_eval_pos (neg_ne_zero.2 hc) hb, hbase, neg_div_neg_eq, one_div,
        pow_eval hL hs.le hc]
      have : z = -(-(z + k)) - k := by ring
      rw [this, hN _ hs, rpow_def_of_pos hq0]
      congr 1
      rw [hLdef]; ring_nf
    · have hb : ¬ 0 < 1 + -c * ((z - (-k - 1 / L ^ c)) / (c / L ^ c)) := by
        rw [hbase, not_lt]
        exact mul_nonpos_of_nonneg_of_nonpos hLc.le (by linarith [not_lt.1 hz])
      rw [gev_eval_one (neg_neg_of_pos hcp) hb]
      rcases (not_lt.1 hz).lt_or_eq with h | h
      · have : z = (z + k) - k := by ring
        rw [this]; exact hpos _ h
      · have : z = -k := by linarith
        rw [this]; exact hZ1

/-! ## O teorema -/

/-- **Teorema de Fisher–Tippett–Gnedenko.** Todo limite não degenerado de máximos
normalizados é uma GEV. -/
theorem fisher_tippett_gnedenko (h : IsMaxLimit G) :
    ∃ μ σ ξ : ℝ, 0 < σ ∧ ∀ x, G x = gevCDF μ σ ξ x := by
  have hG := h.1
  have hnd := h.2.1
  obtain ⟨c, β, hE, hmβ, hb⟩ := key_equation h
  by_cases hc : c = 0
  · subst hc
    obtain ⟨k, hk⟩ := beta_of_zero (fun s t hs ht => by simpa using hb s t hs ht) hmβ
    obtain ⟨μ, σ, hσ, hG'⟩ := classify_zero hG hnd (k := k) fun t ht x => by
      rw [hE t ht x, rpow_zero, one_mul, hk t ht]
    exact ⟨μ, σ, 0, hσ, hG'⟩
  · obtain ⟨k, hk⟩ := beta_of_ne hc hb
    exact classify_ne hG hnd hc fun t ht x => by rw [hE t ht x, hk t ht]

end MargEVTFormal.FTG
