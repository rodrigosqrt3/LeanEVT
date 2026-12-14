import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic

/-!
# Fisher–Tippett–Gnedenko, etapa 1: unicidade do tipo afim

Primeira peça da prova independente do teorema de Fisher–Tippett–Gnedenko
(dissertação, cap. 2). Toda a prova trabalha "a menos de transformação afim":
G e G(a·x + b) são do mesmo tipo. Para essa noção fazer sentido, a transformação
que leva um tipo ao outro tem de ser única quando G é não degenerada.

Resultado principal (`affine_unique`): se G é uma função de distribuição não
degenerada e G(a·x + b) = G(c·x + d) para todo x, com a, c > 0, então a = c e b = d.

A prova reduz ao caso G(a·y + b) = G(y) (`affine_invariant_trivial`). Se a ≠ 1, a
transformação tem um ponto fixo y₀ e, iterando-a ou a sua inversa, todo y ≠ y₀ é
levado a +∞ ou −∞; logo G(y) ∈ {0, 1} fora de y₀, e a continuidade à direita
elimina o próprio y₀. Se a = 1 e b ≠ 0, G seria periódica e teria de valer 0 e 1
ao mesmo tempo.
-/

open Filter Topology

namespace MargEVTFormal.FTG

/-- Função de distribuição acumulada em ℝ, como predicado sobre uma função real. -/
structure IsCDF (G : ℝ → ℝ) : Prop where
  mono : Monotone G
  rcont : ∀ x, ContinuousWithinAt G (Set.Ici x) x
  bot : Tendsto G atBot (𝓝 0)
  top : Tendsto G atTop (𝓝 1)

/-- Não degenerada: não é a distribuição de uma constante. -/
def Nondegenerate (G : ℝ → ℝ) : Prop := ∃ x, 0 < G x ∧ G x < 1

/-- Se G é constante ao longo de uma sequência que vai a +∞, o valor é 1. -/
lemma eq_one_of_seq {G : ℝ → ℝ} (hG : IsCDF G) {y : ℝ} {z : ℕ → ℝ}
    (hz : Tendsto z atTop atTop) (hc : ∀ n, G (z n) = G y) : G y = 1 := by
  have h1 : Tendsto (fun n => G (z n)) atTop (𝓝 1) := hG.top.comp hz
  simp only [hc] at h1
  exact tendsto_nhds_unique tendsto_const_nhds h1

/-- Se G é constante ao longo de uma sequência que vai a −∞, o valor é 0. -/
lemma eq_zero_of_seq {G : ℝ → ℝ} (hG : IsCDF G) {y : ℝ} {z : ℕ → ℝ}
    (hz : Tendsto z atTop atBot) (hc : ∀ n, G (z n) = G y) : G y = 0 := by
  have h1 : Tendsto (fun n => G (z n)) atTop (𝓝 0) := hG.bot.comp hz
  simp only [hc] at h1
  exact tendsto_nhds_unique tendsto_const_nhds h1

/-- y₀ + cⁿ·d vai a +∞ (d > 0) ou a −∞ (d < 0) quando c > 1. -/
lemma tendsto_geom_atTop {c d y₀ : ℝ} (hc : 1 < c) (hd : 0 < d) :
    Tendsto (fun n : ℕ => y₀ + c ^ n * d) atTop atTop :=
  tendsto_atTop_add_const_left _ _
    ((tendsto_pow_atTop_atTop_of_one_lt hc).atTop_mul_const hd)

lemma tendsto_geom_atBot {c d y₀ : ℝ} (hc : 1 < c) (hd : d < 0) :
    Tendsto (fun n : ℕ => y₀ + c ^ n * d) atTop atBot :=
  tendsto_atBot_add_const_left _ _
    ((tendsto_pow_atTop_atTop_of_one_lt hc).atTop_mul_const_of_neg hd)

/-- Iterando a identidade G(y₀ + a·(w − y₀)) = G(w), para qualquer potência de a. -/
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

/-- Fora do ponto fixo, uma G invariante por uma contração/expansão afim vale 0 ou 1. -/
lemma zero_or_one_off_fixed {G : ℝ → ℝ} (hG : IsCDF G) {a y₀ : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    (h : ∀ w, G (y₀ + a * (w - y₀)) = G w) {y : ℝ} (hy : y ≠ y₀) :
    G y = 0 ∨ G y = 1 := by
  -- c é a ou a⁻¹, o que for maior que 1
  obtain ⟨c, hc, hcit⟩ : ∃ c : ℝ, 1 < c ∧ ∀ n : ℕ, G (y₀ + c ^ n * (y - y₀)) = G y := by
    rcases lt_or_gt_of_ne ha1 with h1 | h1
    · exact ⟨a⁻¹, one_lt_inv₀ ha |>.2 h1, iter_inv_pow ha.ne' h y⟩
    · exact ⟨a, h1, iter_pow h y⟩
  rcases lt_or_gt_of_ne hy with h2 | h2
  · exact Or.inl (eq_zero_of_seq hG (tendsto_geom_atBot hc (sub_neg.2 h2)) hcit)
  · exact Or.inr (eq_one_of_seq hG (tendsto_geom_atTop hc (sub_pos.2 h2)) hcit)

/-- **Lema central.** Uma distribuição não degenerada só é invariante pela
transformação afim identidade: G(a·y + b) = G(y) para todo y, com a > 0, força
a = 1 e b = 0. -/
theorem affine_invariant_trivial {G : ℝ → ℝ} (hG : IsCDF G) (hnd : Nondegenerate G)
    {a b : ℝ} (ha : 0 < a) (h : ∀ y, G (a * y + b) = G y) : a = 1 ∧ b = 0 := by
  obtain ⟨x, hx0, hx1⟩ := hnd
  by_cases ha1 : a = 1
  · refine ⟨ha1, ?_⟩
    subst ha1
    by_contra hb
    -- iterando y ↦ y + b, G é constante ao longo de x + n·b e de x − n·b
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
    · -- em y₀: à direita G vale 1 (≥ G y₀ > 0), e a continuidade à direita força G y₀ = 1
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

/-- **Unicidade do tipo afim.** Se G(a·x + b) = G(c·x + d) para todo x, com G não
degenerada e a, c > 0, então a = c e b = d. -/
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
