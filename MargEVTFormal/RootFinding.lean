/-
Formalização das abordagens B e C (dissertação, cap. 3, Algoritmo
`root_finding_marginal`; guia de provas, parte 3, seção "Abordagens B e C").

## Como ler este arquivo (para a defesa)

* **Abordagem C**: a esperança sob a medida empírica dos anos observados,
  `Π̂_emp = n⁻¹ Σ_k δ_{v_k}`, é a média simples:
  `G_{Π̂_emp}(z) = n⁻¹ Σ_k G(z | v_k)`. → `empirical_integral`.
* **Busca do intervalo**: se `Ĝ(u) < p_T < 1` e `Ĝ → 1`, dobrar a distância
  até `u` termina: existe `k` com `Ĝ(u + 2^k d) ≥ p_T`.
  → `doubling_terminates`.
* **Convergência da busca da raiz**: a bisseção (a parte do método de Brent
  que garante a convergência) mantém o intervalo de busca
  `Ĝ(a_n) < p ≤ Ĝ(b_n)`, reduz a largura pela metade a cada passo e, com
  `Ĝ` monótona, todo `z` com `Ĝ(z) ≥ p` fica à direita de `a_n`: a raiz
  `inf{z : Ĝ(z) ≥ p}` está em `[a_n, b_n]`, de largura `(b - a)/2ⁿ`.
  → `bisect_invariant`, `bisect_width`, `bisect_brackets_root`.

## Hipóteses explícitas

1. `Ĝ` monótona (é uma média de funções de distribuição).
2. A convergência de C para o valor exato quando `n_mc → ∞` (lei forte) e a
   interpolação do Brent não são formalizadas aqui; a primeira é o assunto
   de `UniformMC.lean`.
-/
import Mathlib

open MeasureTheory Filter Topology

namespace MargEVT
namespace RootFinding

/-! ## Abordagem C: média sob a medida empírica -/

/-- Integral numa soma finita de medidas (com integrabilidade). -/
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

/-! ## Busca do intervalo por duplicação -/

theorem doubling_terminates {G : ℝ → ℝ} {p u d : ℝ} (hG : Tendsto G atTop (𝓝 1))
    (hp : p < 1) (hd : 0 < d) : ∃ k : ℕ, p ≤ G (u + 2 ^ k * d) := by
  obtain ⟨A, hA⟩ := eventually_atTop.1 (hG.eventually (lt_mem_nhds hp))
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((A - u) / d) (by norm_num : (1 : ℝ) < 2)
  refine ⟨k, (hA _ ?_).le⟩
  have : A - u < 2 ^ k * d := by
    rwa [div_lt_iff₀ hd] at hk
  linarith

/-! ## Bisseção -/

/-- Um passo: fica com a metade em que a troca de sinal continua. -/
noncomputable def step (G : ℝ → ℝ) (p : ℝ) (ab : ℝ × ℝ) : ℝ × ℝ :=
  if p ≤ G ((ab.1 + ab.2) / 2) then (ab.1, (ab.1 + ab.2) / 2) else ((ab.1 + ab.2) / 2, ab.2)

/-- `n` passos de bisseção. -/
noncomputable def bisect (G : ℝ → ℝ) (p : ℝ) (n : ℕ) (ab : ℝ × ℝ) : ℝ × ℝ :=
  (step G p)^[n] ab

variable {G : ℝ → ℝ} {p a b : ℝ}

/-- Invariante: troca de sinal e largura `(b - a)/2ⁿ`. -/
theorem bisect_invariant (ha : G a < p) (hb : p ≤ G b) (hab : a ≤ b) (n : ℕ) :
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

/-- Com `G` monótona, o intervalo `[a_n, b_n]` contém a raiz: todo `z` com
`G(z) ≥ p` está à direita de `a_n`, e `G(b_n) ≥ p`. -/
theorem bisect_brackets_root (hG : Monotone G) (ha : G a < p) (hb : p ≤ G b) (hab : a ≤ b)
    (n : ℕ) :
    (∀ z, p ≤ G z → (bisect G p n (a, b)).1 < z) ∧ p ≤ G (bisect G p n (a, b)).2 := by
  obtain ⟨h1, h2, _⟩ := bisect_invariant ha hb hab n
  refine ⟨fun z hz => ?_, h2⟩
  by_contra hle
  exact absurd (lt_of_le_of_lt (hG (not_lt.1 hle)) h1) (not_lt.2 hz)

end RootFinding
end MargEVT
