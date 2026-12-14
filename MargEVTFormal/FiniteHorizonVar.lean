/-
Formalização da Equação `finite_horizon_acf_variance` (dissertação, cap. 3,
03_methodology.tex, linhas 3233 a 3241): a variância exata da média de `J`
termos de uma série estacionária,

  Var((1/J) Σ_{k=1}^J f_k) = (σ_f²/J) [1 + 2 Σ_{h=1}^{J-1} (1 - h/J) ρ_f(h)].

## Como ler este arquivo (para a defesa)

São dois passos, e só o primeiro usa probabilidade.

1. **Variância de uma soma = soma de todas as covariâncias**:
   `Var(Σ_k f_k) = Σ_j Σ_k Cov(f_j, f_k)` (lema `variance_fun_sum'` do
   Mathlib, para variáveis com segundo momento finito). Com
   estacionariedade, `Cov(f_j, f_k) = σ² ρ(|j - k|)`.
2. **Contagem** (`double_sum_toeplitz`, pura álgebra de somas finitas): numa
   matriz `J × J` cujas entradas só dependem da distância `|j - k|`, a
   diagonal (`h = 0`) tem `J` entradas e cada uma das duas diagonais à
   distância `h ≥ 1` tem `J - h`:

     `Σ_{j,k} c(|j-k|) = J c(0) + 2 Σ_{h=1}^{J-1} (J - h) c(h)`.

   Dividindo por `J²` e usando `c(h) = σ² ρ(h)`, `ρ(0) = 1`, sai a fórmula.

## Mapa (texto → Lean)

* `f_k = f(V_k)` (linha 3234) → `f : ℕ → Ω → ℝ` (anos/passos `0, ..., J-1`
  no Lean; `1, ..., J` no texto: só muda o nome do índice).
* "stationary scalar summary with variance σ_f² and autocorrelation ρ_f(h)"
  → hipóteses `hcov : Cov(f_j, f_k) = σ² ρ(|j - k|)` e `hρ0 : ρ(0) = 1`.
  É exatamente estacionariedade de segunda ordem (a lei completa não
  importa).
* Eq. `finite_horizon_acf_variance` → `var_mean_stationary`.

## Hipóteses explícitas

1. `f_k ∈ L²` (variância finita), implícito no texto ao falar de σ_f².
2. `J ≥ 1`.
3. Só se usa estacionariedade de SEGUNDA ORDEM (covariância depende só da
   distância); não se usa que `f_k = f(V_k)` venha do VAR. A fórmula vale
   para qualquer série com essa estrutura de covariância.

Nada é falso no texto.
-/
import Mathlib

open MeasureTheory ProbabilityTheory Finset

namespace MargEVT
namespace FiniteHorizonVar

/-- Reflexão: `Σ_{j<J} c(J - j) = Σ_{h=1}^{J} c(h)`. -/
lemma sum_reflect (c : ℕ → ℝ) (J : ℕ) :
    ∑ j ∈ range J, c (J - j) = ∑ h ∈ Ico 1 (J + 1), c h := by
  refine Finset.sum_nbij' (fun j => J - j) (fun h => J - h) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_coe, Finset.coe_range, Finset.coe_Ico, Set.mem_Iio, Set.mem_Ico, mem_range, mem_Ico] at *
    omega
  · intro h hh
    simp only [Finset.mem_coe, Finset.coe_range, Finset.coe_Ico, Set.mem_Iio, Set.mem_Ico, mem_range, mem_Ico] at *
    omega
  · intro j hj
    simp only [Finset.mem_coe, Finset.coe_range, Finset.coe_Ico, Set.mem_Iio, Set.mem_Ico, mem_range, mem_Ico] at *
    omega
  · intro h hh
    simp only [Finset.mem_coe, Finset.coe_range, Finset.coe_Ico, Set.mem_Iio, Set.mem_Ico, mem_range, mem_Ico] at *
    omega
  · intro j _
    rfl

/-- **Contagem das diagonais** (passo 2):
`Σ_{j,k<J} c(|j-k|) = J c(0) + 2 Σ_{h=1}^{J-1} (J - h) c(h)`. -/
theorem double_sum_toeplitz (c : ℕ → ℝ) (J : ℕ) :
    ∑ j ∈ range J, ∑ k ∈ range J, c (Nat.dist j k) =
      J * c 0 + 2 * ∑ h ∈ Ico 1 J, ((J : ℝ) - h) * c h := by
  induction J with
  | zero => simp
  | succ J ih =>
    rcases Nat.eq_zero_or_pos J with rfl | hJ
    · simp [Nat.dist]
    -- separa a última linha e a última coluna
    have hcol : ∀ j ∈ range J, c (Nat.dist j J) = c (J - j) := by
      intro j hj
      simp only [Finset.mem_coe, Finset.coe_range, Finset.coe_Ico, Set.mem_Iio, Set.mem_Ico, mem_range, mem_Ico] at *
      congr 1
      unfold Nat.dist
      omega
    have hrow : ∀ k ∈ range J, c (Nat.dist J k) = c (J - k) := by
      intro k hk
      simp only [mem_range] at hk
      congr 1
      unfold Nat.dist
      omega
    have hsplit : ∑ j ∈ range (J + 1), ∑ k ∈ range (J + 1), c (Nat.dist j k) =
        (∑ j ∈ range J, ∑ k ∈ range J, c (Nat.dist j k)) +
          2 * (∑ j ∈ range J, c (J - j)) + c 0 := by
      rw [sum_range_succ]
      simp only [sum_range_succ]
      rw [sum_add_distrib, sum_congr rfl hcol, sum_congr rfl hrow]
      simp [Nat.dist]
      ring
    rw [hsplit, ih, sum_reflect, sum_Ico_succ_top (by omega : 1 ≤ J),
      sum_Ico_succ_top (by omega : 1 ≤ J)]
    have hw : ∑ h ∈ Ico 1 J, (((J + 1 : ℕ) : ℝ) - h) * c h =
        ∑ h ∈ Ico 1 J, ((J : ℝ) - h) * c h + ∑ h ∈ Ico 1 J, c h := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun h _ => ?_
      push_cast
      ring
    rw [hw]
    push_cast
    ring

/-- **Eq. `finite_horizon_acf_variance`.** Se `f_0, ..., f_{J-1}` têm
segundo momento finito e covariância estacionária
`Cov(f_j, f_k) = σ² ρ(|j - k|)` com `ρ(0) = 1`, então
`Var((1/J) Σ f_k) = (σ²/J) [1 + 2 Σ_{h=1}^{J-1} (1 - h/J) ρ(h)]`. -/
theorem var_mean_stationary {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (f : ℕ → Ω → ℝ) (J : ℕ) (hJ : 0 < J)
    (hf : ∀ k, MemLp (f k) 2 P) (σ2 : ℝ) (ρ : ℕ → ℝ)
    (hcov : ∀ j k, cov[f j, f k; P] = σ2 * ρ (Nat.dist j k)) (hρ0 : ρ 0 = 1) :
    Var[fun ω => (1 / (J : ℝ)) * ∑ k ∈ range J, f k ω; P] =
      σ2 / J * (1 + 2 * ∑ h ∈ Ico 1 J, (1 - (h : ℝ) / J) * ρ h) := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  rw [variance_const_mul, variance_fun_sum' (fun k _ => hf k)]
  simp only [hcov]
  rw [double_sum_toeplitz (fun h => σ2 * ρ h) J, hρ0]
  have hs : ∑ h ∈ Ico 1 J, ((J : ℝ) - h) * (σ2 * ρ h) =
      σ2 * J * ∑ h ∈ Ico 1 J, (1 - (h : ℝ) / J) * ρ h := by
    rw [mul_sum]
    refine sum_congr rfl fun h _ => ?_
    field_simp
  rw [hs]
  field_simp

end FiniteHorizonVar
end MargEVT

#print axioms MargEVT.FiniteHorizonVar.double_sum_toeplitz
#print axioms MargEVT.FiniteHorizonVar.var_mean_stationary
