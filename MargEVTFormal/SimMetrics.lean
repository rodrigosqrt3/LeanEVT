/-
Formalização das métricas dos estudos de simulação (dissertação, cap. 3,
eq. (3.69) e Tabela 3.1; seção `sec:sim_rl`; guia de provas, parte 2,
"Métricas do estudo de simulação I", e parte 3, "Estudo de simulação dos
níveis de retorno").

## Como ler este arquivo (para a defesa)

* **Métricas de seleção** (eq. 3.69): `TPR = |Â ∩ A|/|A|`,
  `FPR = |Â ∩ Aᶜ|/(|𝒫| - |A|)`, `PCS = 𝟙{Â = A}`. Provamos que o acerto
  exato equivale a `TPR = 1` e `FPR = 0` (`pcs_iff`), e o exemplo do DGP 3
  (`|𝒫| = 16`, `|A| = 3`, dois verdadeiros e um falso: `TPR = 2/3`,
  `FPR = 1/13`, `PCS = 0`) é verificado por cálculo (`example_dgp3`).
* **PCS sob independência** (guia): `TPR² (1 - FPR)⁶` com os números do
  DGP 2 dá `≈ 0,81` e `≈ 0,21`, como observado. → `pcs_indep_approx`.
* **Erro de Monte Carlo da cobertura**: `√(0,95 · 0,05/500) ≈ 0,0097`, e
  coberturas de `0,88` ou menos ficam mais de 6 erros padrão abaixo de `0,95`.
  → `coverage_se`, `coverage_below`.
* **Decomposição do erro com alvo errado** (abordagem A):
  `ẑ_A - z^Π = (ẑ_A - z_A) + (z_A - z^Π)`, e o mesmo para o viés médio.
  → `error_decomp`, `bias_decomp`.
* **REQM² = viés² + variância** (identidade amostral exata sobre as réplicas).
  → `mse_decomp`.

## Hipóteses explícitas

`A ⊆ 𝒫`, `Â ⊆ 𝒫`, `A` não vazio e `A ≠ 𝒫` (no DGP 1, `A = ∅`, o TPR não
é definido, como diz o texto).
-/
import Mathlib

open Finset

namespace MargEVT
namespace SimMetrics

variable {ι : Type*} [DecidableEq ι]

/-- `TPR = |Â ∩ A|/|A|`. -/
def tpr (A Ahat : Finset ι) : ℚ := ((Ahat ∩ A).card : ℚ) / A.card

/-- `FPR = |Â ∩ Aᶜ|/(|𝒫| - |A|)` (as nulas são `𝒫 \ A`). -/
def fpr (P A Ahat : Finset ι) : ℚ := ((Ahat ∩ (P \ A)).card : ℚ) / (P \ A).card

/-- `PCS = 𝟙{Â = A}`. -/
def pcs (A Ahat : Finset ι) : ℚ := if Ahat = A then 1 else 0

/-- Acerto exato ⇔ `TPR = 1` e `FPR = 0`. -/
theorem pcs_iff {P A Ahat : Finset ι} (hA : A ⊆ P) (hAh : Ahat ⊆ P) (hne : A.Nonempty)
    (hnull : (P \ A).Nonempty) :
    pcs A Ahat = 1 ↔ tpr A Ahat = 1 ∧ fpr P A Ahat = 0 := by
  have hAc : (A.card : ℚ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  have hNc : ((P \ A).card : ℚ) ≠ 0 := by exact_mod_cast hnull.card_pos.ne'
  unfold pcs tpr fpr
  rw [div_eq_one_iff_eq hAc, div_eq_zero_iff]
  simp only [hNc, or_false, Nat.cast_inj, Nat.cast_eq_zero, card_eq_zero]
  constructor
  · intro h
    split_ifs at h with heq
    · subst heq
      refine ⟨by rw [inter_self], ?_⟩
      ext x; simp
    · norm_num at h
  · rintro ⟨h1, h2⟩
    have hsub : A ⊆ Ahat := by
      have : Ahat ∩ A = A := eq_of_subset_of_card_le inter_subset_right (le_of_eq h1.symm)
      rw [← this]; exact inter_subset_left
    have hsub' : Ahat ⊆ A := by
      intro x hx
      by_contra hxA
      have : x ∈ Ahat ∩ (P \ A) := mem_inter.2 ⟨hx, mem_sdiff.2 ⟨hAh hx, hxA⟩⟩
      rw [h2] at this
      exact absurd this (Finset.notMem_empty x)
    simp only [Subset.antisymm hsub' hsub, ↓reduceIte]

/-- Exemplo do DGP 3: `𝒫 = {0, …, 15}`, `A = {0, 1, 2}`, `Â = {0, 1, 5}`. -/
theorem example_dgp3 :
    tpr ({0, 1, 2} : Finset ℕ) {0, 1, 5} = 2 / 3 ∧
    fpr (range 16) {0, 1, 2} {0, 1, 5} = 1 / 13 ∧
    pcs ({0, 1, 2} : Finset ℕ) {0, 1, 5} = 0 := by
  have c1 : (({0, 1, 5} : Finset ℕ) ∩ {0, 1, 2}).card = 2 := by decide
  have c2 : ({0, 1, 2} : Finset ℕ).card = 3 := by decide
  have c3 : (({0, 1, 5} : Finset ℕ) ∩ (range 16 \ {0, 1, 2})).card = 1 := by decide
  have c4 : (range 16 \ ({0, 1, 2} : Finset ℕ)).card = 13 := by decide
  have c5 : ({0, 1, 5} : Finset ℕ) ≠ {0, 1, 2} := by decide
  refine ⟨?_, ?_, ?_⟩
  · unfold tpr; rw [c1, c2]; norm_num
  · unfold fpr; rw [c3, c4]; norm_num
  · unfold pcs; simp only [c5, ↓reduceIte]

/-- PCS sob seleção independente, DGP 2 (`2` ativas, `6` nulas):
`0,993² · 0,967⁶ ≈ 0,81` e `0,502² · 0,967⁶ ≈ 0,21`. -/
theorem pcs_indep_approx :
    (0.80 : ℚ) < 0.993 ^ 2 * (1 - 0.033) ^ 6 ∧ (0.993 : ℚ) ^ 2 * (1 - 0.033) ^ 6 < 0.82 ∧
    (0.20 : ℚ) < 0.502 ^ 2 * (1 - 0.033) ^ 6 ∧ (0.502 : ℚ) ^ 2 * (1 - 0.033) ^ 6 < 0.21 := by
  norm_num

/-- Erro padrão de Monte Carlo de uma cobertura `0,95` com `500` réplicas:
`√(0,95 · 0,05/500) ∈ (0,0097; 0,0098)`. -/
theorem coverage_se :
    0.0097 < Real.sqrt (0.95 * 0.05 / 500) ∧ Real.sqrt (0.95 * 0.05 / 500) < 0.0098 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Coberturas de `0,88` ou menos ficam mais de 6 erros padrão abaixo de `0,95`. -/
theorem coverage_below {c : ℝ} (hc : c ≤ 0.88) :
    c < 0.95 - 6 * Real.sqrt (0.95 * 0.05 / 500) := by
  have := coverage_se.2
  linarith

/-! ## Viés com alvo errado e REQM -/

/-- `ẑ_A - z^Π = (ẑ_A - z_A) + (z_A - z^Π)`. -/
theorem error_decomp (zhat zA zPi : ℝ) : zhat - zPi = (zhat - zA) + (zA - zPi) := by ring

/-- O mesmo para o viés médio sobre `R` réplicas. -/
theorem bias_decomp {R : ℕ} (hR : 0 < R) (zhat : Fin R → ℝ) (zA zPi : ℝ) :
    (∑ b, (zhat b - zPi)) / R = (∑ b, (zhat b - zA)) / R + (zA - zPi) := by
  have hR' : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- **REQM² = viés² + variância** (identidade exata nas réplicas):
`(1/R) Σ (ẑ_b - z)² = (z̄ - z)² + (1/R) Σ (ẑ_b - z̄)²`. -/
theorem mse_decomp {R : ℕ} (hR : 0 < R) (zhat : Fin R → ℝ) (z : ℝ) :
    (∑ b, (zhat b - z) ^ 2) / R
      = ((∑ b, zhat b) / R - z) ^ 2 + (∑ b, (zhat b - (∑ b, zhat b) / R) ^ 2) / R := by
  have hR' : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  set m := (∑ b, zhat b) / R with hm
  have hsum : ∑ b, zhat b = R * m := by rw [hm]; field_simp
  have e1 : ∑ b, (zhat b - z) ^ 2
      = ∑ b, (zhat b - m) ^ 2 + 2 * (m - z) * ∑ b, (zhat b - m) + R * (m - z) ^ 2 := by
    have hb : ∀ b, (zhat b - z) ^ 2
        = (zhat b - m) ^ 2 + 2 * (m - z) * (zhat b - m) + (m - z) ^ 2 := fun b => by ring
    rw [sum_congr rfl (fun b _ => hb b), sum_add_distrib, sum_add_distrib, ← mul_sum,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e2 : ∑ b, (zhat b - m) = 0 := by
    rw [sum_sub_distrib, hsum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [e1, e2]
  field_simp
  ring

end SimMetrics
end MargEVT
