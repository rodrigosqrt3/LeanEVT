import MargEVTFormal.FTGQuantile

/-!
# Fisher–Tippett–Gnedenko, etapa 2b: convergência de tipos (Khintchine)

**Teorema** (`convergence_of_types`). Sejam F_n funções de distribuição, G e G*
distribuições não degeneradas, a_n, α_n > 0. Se

  F_n(a_n·x + b_n) → G(x)   nos pontos de continuidade de G, e
  F_n(α_n·x + β_n) → G*(x)  nos pontos de continuidade de G*,

então α_n/a_n → A > 0, (β_n − b_n)/a_n → B e G*(x) = G(A·x + B) para todo x.

Ou seja: duas normalizações que levam à mesma sequência a limites não degenerados
diferem assintoticamente por uma transformação afim, e os limites são do mesmo tipo.
É o que permite, nas etapas 3 e 4, comparar F^{nk} com F^n.

Prova pelos quantis (`FTGQuantile`): em dois níveis p₁ < p₂ onde as pseudo-inversas
de G e G* são contínuas e separam pontos, os quantis normalizados convergem; a razão
das diferenças dá A e um dos quantis dá B. A igualdade G* = G(A·+B) vale fora de um
conjunto enumerável e se estende a todo x pela continuidade à direita.

Referência: Resnick (1987), Prop. 0.2; de Haan & Ferreira (2006), Teorema 1.1.2;
Leadbetter, Lindgren & Rootzén (1983), Teorema 1.2.3.
-/

open Filter Topology Set

namespace MargEVTFormal.FTG

/-- Dois níveis de quantil onde as duas pseudo-inversas são contínuas e separam pontos. -/
lemma exists_two_levels {G G' : ℝ → ℝ} (hG : IsCDF G) (hG' : IsCDF G')
    (hnd : Nondegenerate G) (hnd' : Nondegenerate G') :
    ∃ p₁ p₂ : ℝ, 0 < p₁ ∧ p₁ < 1 ∧ 0 < p₂ ∧ p₂ < 1 ∧
      ContinuousAt (qinv G) p₁ ∧ ContinuousAt (qinv G) p₂ ∧
      ContinuousAt (qinv G') p₁ ∧ ContinuousAt (qinv G') p₂ ∧
      qinv G p₁ < qinv G p₂ ∧ qinv G' p₁ < qinv G' p₂ := by
  obtain ⟨x₀, h0, h1⟩ := hnd
  obtain ⟨x₁, h0', h1'⟩ := hnd'
  have hS := (qinv_disc_countable hG).union (qinv_disc_countable hG')
  have hlo : 0 < min (G x₀) (G' x₁) := lt_min h0 h0'
  have hhi : max (G x₀) (G' x₁) < 1 := max_lt h1 h1'
  obtain ⟨p₁, hp₁, hp₁S⟩ := exists_good hS hlo
  obtain ⟨p₂, hp₂, hp₂S⟩ := exists_good hS hhi
  have hp₁G : p₁ < G x₀ := hp₁.2.trans_le (min_le_left _ _)
  have hp₁G' : p₁ < G' x₁ := hp₁.2.trans_le (min_le_right _ _)
  have hGp₂ : G x₀ < p₂ := (le_max_left _ _).trans_lt hp₂.1
  have hG'p₂ : G' x₁ < p₂ := (le_max_right _ _).trans_lt hp₂.1
  have hp₁1 : p₁ < 1 := hp₁G.trans h1
  have hp₂0 : 0 < p₂ := h0.trans hGp₂
  simp only [mem_union, mem_ofPred_eq, not_or, not_and, not_not] at hp₁S hp₂S
  refine ⟨p₁, p₂, hp₁.1, hp₁1, hp₂0, hp₂.2,
    hp₁S.1 ⟨hp₁.1, hp₁1⟩, hp₂S.1 ⟨hp₂0, hp₂.2⟩,
    hp₁S.2 ⟨hp₁.1, hp₁1⟩, hp₂S.2 ⟨hp₂0, hp₂.2⟩, ?_, ?_⟩
  · calc qinv G p₁ ≤ x₀ := (qinv_le_iff hG hp₁.1 hp₁1 x₀).2 hp₁G.le
      _ < qinv G p₂ := (lt_qinv_iff hG hp₂0 hp₂.2 x₀).2 hGp₂
  · calc qinv G' p₁ ≤ x₁ := (qinv_le_iff hG' hp₁.1 hp₁1 x₁).2 hp₁G'.le
      _ < qinv G' p₂ := (lt_qinv_iff hG' hp₂0 hp₂.2 x₁).2 hG'p₂

/-- **Convergência de tipos** (Khintchine). -/
theorem convergence_of_types {F : ℕ → ℝ → ℝ} (hF : ∀ n, IsCDF (F n))
    {G G' : ℝ → ℝ} (hG : IsCDF G) (hG' : IsCDF G')
    (hnd : Nondegenerate G) (hnd' : Nondegenerate G')
    {a b α β : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hα : ∀ n, 0 < α n)
    (h1 : ∀ x, ContinuousAt G x → Tendsto (fun n => F n (a n * x + b n)) atTop (𝓝 (G x)))
    (h2 : ∀ x, ContinuousAt G' x → Tendsto (fun n => F n (α n * x + β n)) atTop (𝓝 (G' x))) :
    ∃ A B : ℝ, 0 < A ∧ Tendsto (fun n => α n / a n) atTop (𝓝 A) ∧
      Tendsto (fun n => (β n - b n) / a n) atTop (𝓝 B) ∧ ∀ x, G' x = G (A * x + B) := by
  obtain ⟨p₁, p₂, h10, h11, h20, h21, c1, c2, c1', c2', hlt, hlt'⟩ :=
    exists_two_levels hG hG' hnd hnd'
  have hH : ∀ n, IsCDF (fun x => F n (a n * x + b n)) := fun n => (hF n).comp_affine (ha n) _
  have hK : ∀ n, IsCDF (fun x => F n (α n * x + β n)) := fun n => (hF n).comp_affine (hα n) _
  -- quantis normalizados convergem
  have q : ∀ p, 0 < p → p < 1 → ContinuousAt (qinv G) p →
      Tendsto (fun n => (qinv (F n) p - b n) / a n) atTop (𝓝 (qinv G p)) := by
    intro p hp0 hp1 hc
    refine (qinv_tendsto hG hH h1 hp0 hp1 hc).congr fun n => ?_
    exact qinv_affine (hF n) hp0 hp1 (ha n) (b n)
  have r : ∀ p, 0 < p → p < 1 → ContinuousAt (qinv G') p →
      Tendsto (fun n => (qinv (F n) p - β n) / α n) atTop (𝓝 (qinv G' p)) := by
    intro p hp0 hp1 hc
    refine (qinv_tendsto hG' hK h2 hp0 hp1 hc).congr fun n => ?_
    exact qinv_affine (hF n) hp0 hp1 (hα n) (β n)
  have q1 := q p₁ h10 h11 c1
  have q2 := q p₂ h20 h21 c2
  have r1 := r p₁ h10 h11 c1'
  have r2 := r p₂ h20 h21 c2'
  set Δ := qinv G p₂ - qinv G p₁ with hΔdef
  set Δ' := qinv G' p₂ - qinv G' p₁ with hΔ'def
  have hΔ : 0 < Δ := sub_pos.2 hlt
  have hΔ' : 0 < Δ' := sub_pos.2 hlt'
  have hd : Tendsto (fun n => (qinv (F n) p₂ - qinv (F n) p₁) / a n) atTop (𝓝 Δ) :=
    (q2.sub q1).congr fun n => by ring
  have hd' : Tendsto (fun n => (qinv (F n) p₂ - qinv (F n) p₁) / α n) atTop (𝓝 Δ') :=
    (r2.sub r1).congr fun n => by ring
  set A := Δ / Δ' with hAdef
  have hA0 : 0 < A := div_pos hΔ hΔ'
  have hA : Tendsto (fun n => α n / a n) atTop (𝓝 A) := by
    refine (hd.div hd' hΔ'.ne').congr' ?_
    filter_upwards [hd.eventually (eventually_gt_nhds hΔ)] with n hn
    have hne : qinv (F n) p₂ - qinv (F n) p₁ ≠ 0 := by
      intro h; rw [h, zero_div] at hn; exact lt_irrefl _ hn
    have := (ha n).ne'
    have := (hα n).ne'
    simp only [Pi.div_apply]
    field_simp
  set B := qinv G p₁ - A * qinv G' p₁ with hBdef
  have hB : Tendsto (fun n => (β n - b n) / a n) atTop (𝓝 B) := by
    refine (q1.sub (hA.mul r1)).congr fun n => ?_
    have := (ha n).ne'
    have := (hα n).ne'
    field_simp
    ring
  refine ⟨A, B, hA0, hA, hB, ?_⟩
  -- igualdade nos pontos bons
  have heq : ∀ x, ContinuousAt G' x → ContinuousAt G (A * x + B) → G' x = G (A * x + B) := by
    intro x hx hx'
    have t2 := tendsto_moving hG hH h1 ((hA.mul_const x).add hB) hx'
    refine tendsto_nhds_unique (h2 x hx) (t2.congr fun n => ?_)
    congr 1
    have := (ha n).ne'
    field_simp
    ring
  -- extensão a todo x pela continuidade à direita
  have hinj : Function.Injective (fun x : ℝ => A * x + B) := fun x y h =>
    mul_left_cancel₀ hA0.ne' (add_right_cancel h)
  set E := {x | ¬ContinuousAt G' x} ∪ (fun x => A * x + B) ⁻¹' {y | ¬ContinuousAt G y}
  have hE : E.Countable := (disc_countable hG').union ((disc_countable hG).preimage hinj)
  intro x
  have hcl : x ∈ closure (Ioi x ∩ Eᶜ) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨y, hy, hyE⟩ := exists_good hE (show x < x + ε by linarith)
    exact ⟨y, ⟨hy.1, hyE⟩, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]⟩
  have := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hsub : Ioi x ∩ Eᶜ ⊆ Ici x := fun y hy => mem_Ici.2 (le_of_lt hy.1)
  have l1 : Tendsto G' (𝓝[Ioi x ∩ Eᶜ] x) (𝓝 (G' x)) :=
    (hG'.rcont x).mono_left (nhdsWithin_mono _ hsub)
  have l2 : Tendsto (fun y => G (A * y + B)) (𝓝[Ioi x ∩ Eᶜ] x) (𝓝 (G (A * x + B))) :=
    ((hG.comp_affine hA0 B).rcont x).mono_left (nhdsWithin_mono _ hsub)
  have hev : G' =ᶠ[𝓝[Ioi x ∩ Eᶜ] x] fun y => G (A * y + B) := by
    refine eventually_nhdsWithin_of_forall fun y hy => ?_
    have hyE := hy.2
    simp only [E, mem_compl_iff, mem_union, mem_preimage, mem_ofPred_eq, not_or, not_not] at hyE
    exact heq y hyE.1 hyE.2
  exact tendsto_nhds_unique (l1.congr' hev) l2

end MargEVTFormal.FTG
