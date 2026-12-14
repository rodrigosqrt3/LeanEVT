/-
Formalização da álgebra da derivação da log-verossimilhança do NHPP
(dissertação, cap. 3, 03_methodology.tex, subseção "Derivation of the NHPP
Log-Likelihood", linhas 755 a 985: eqs. `lik_nhpp_geral`,
`loglik_nhpp_geral`, `taxa_excedancia`, `taxa_resultado`,
`taxa_resultado_xi0`, `log_intensidade`, `primeiro_termo`, `integral_t`,
`segundo_termo`, `loglik_nhpp`, o caso limite `ξ → 0` e `loglik_phi`; guia de
provas, parte 2, seção "Derivação da log-verossimilhança do NHPP").

## Como ler este arquivo (para a defesa)

* **Passo 2 (definição).** A verossimilhança de um processo de Poisson,
  `L = exp(-Λ(janela)) Π λ(t_i, y_i)` (eq. `lik_nhpp_geral`), é tomada como
  DEFINIÇÃO, como em `PPEquivalence.lean`: `ppLogLik` é
  `Σ log λ(t_i, y_i) - ∫_0^T ∫_u^∞ λ(t, y) dy dt` (eq. `loglik_nhpp_geral`).
  A integral dupla é escrita como integral iterada (Tonelli, pois `λ ≥ 0`);
  `∫_u^{y_+(t)}` e `∫_u^∞` coincidem porque `λ = 0` acima de `y_+(t)`.
* **Passo 3.** `ω_u(t) = ∫_u^∞ λ(t, y) dy = [1 + ξ a_u]₊^{-1/ξ}`
  (`exp(-a_u)` se `ξ = 0`) é o `tail_integral` de `PPEquivalence.lean`,
  aplicado em cada `t` (`omega_eq`).
* **Passo 4.** `log λ = -log σ - (1/ξ + 1) log z` (`log_intensity`) e, na
  forma de Gumbel, `-log σ - (y - μ)/σ` (`log_intensity_gumbel`).
* **Passos 5 e 6.** O texto APROXIMA a integral em `t` pela soma de Riemann
  à esquerda (eq. `segundo_termo`, "≈"). Aqui se prova que a soma é EXATA
  quando os parâmetros são constantes em cada passo `[t_j, t_j + 1/n_y)`
  (`compensator_step`), que é a frase do guia ("se os parâmetros fossem
  constantes dentro de cada dia, a soma seria exata").
* **Passo 7 + `loglik_phi`.** Juntando tudo, com `σ = e^φ`:
  `loglik_closed_form` é a eq. `loglik_phi` (e a `loglik_nhpp`), igualdade
  exata, termo a termo.
* **Limite `ξ → 0`** (linhas 937 a 952). `[1 + ξ a]^{-1/ξ} → e^{-a}`
  (`compensator_gumbel_limit`), `(1/ξ + 1) log(1 + ξ w) → w`
  (`exceedance_gumbel_limit`), e a sobrevivência `gpdSurv` é contínua em
  `ξ = 0` (`gpdSurv_continuous_xi`): é o "interpreted by continuity at
  ξ(t) = 0" das linhas 843 a 844 e 924.

## Mapa (texto → Lean)

* `λ(t, y)` (eq. `intensidade_pp` com parâmetros variando no tempo) →
  `nhppIntensity μ σ ξ t y = ppIntensity (μ t) (σ t) (ξ t) y`.
* `ω_u(t)` (eq. `taxa_excedancia`) → `∫ y in Ioi u, nhppIntensity μ σ ξ t y`.
* `ℓ(θ)` geral (eq. `loglik_nhpp_geral`) → `ppLogLik`.
* `t_j = (j - 1)/n_y`, `j = 1..n` (linha 762) → `j/n_y`, `j = 0..n-1`
  (índice deslocado de 1).
* `(t_i, y_i)`, `i = 1..m` → `tp i`, `yp i`, `i : Fin m`.

## Hipóteses (comparação com o texto)

1. `σ = e^φ > 0` (linha 967).
2. Suporte das excedências: `1 + ξ(t_i)(y_i - μ(t_i))/σ(t_i) > 0` (linhas
   925 a 927, condição de admissibilidade do texto).
3. Em cada passo `j`, `ξ_j < 0` ou `1 + ξ_j a_u(t_j) > 0`. Para `ξ_j < 0` não
   há restrição (o `[·]₊` dá zero quando `y_+ < u`, linhas 928 a 935,
   provado). Para `ξ_j ≥ 0` com o colchete `≤ 0` a integral em `y` DIVERGE
   (o limiar está abaixo do ponto final inferior); o texto supõe
   implicitamente que isso não ocorre (linha 804: "`v_u(t) > 0`").
4. Em `loglik_closed_form`, `ξ ≠ 0` nos instantes usados (a forma de
   Gumbel é obtida por continuidade, como no texto).
5. Parâmetros constantes em cada passo `[t_j, t_j + 1/n_y)` (para a soma de
   Riemann ser exata). No texto é uma aproximação; o erro vem só da variação
   dentro do passo (harmônicos), e não é quantificado nem aqui nem lá.

Nada é falso no texto.
-/
import MargEVTFormal.PPEquivalence

open Real MeasureTheory Set Filter Topology

namespace MargEVT
namespace NHPPLikelihood

/-! ## Definições -/

/-- **Log-verossimilhança de um processo de Poisson** na janela
`[0, T] × (u, ∞)` com pontos `(t_i, y_i)` (eq. `loglik_nhpp_geral`; tomada
como definição, ver o cabeçalho). -/
noncomputable def ppLogLik (lam : ℝ → ℝ → ℝ) (T u : ℝ) {m : ℕ} (tp yp : Fin m → ℝ) : ℝ :=
  ∑ i, Real.log (lam (tp i) (yp i)) - ∫ t in (0 : ℝ)..T, ∫ y in Ioi u, lam t y

/-- Intensidade do NHPP com parâmetros variando no tempo. -/
noncomputable def nhppIntensity (μ σ ξ : ℝ → ℝ) (t y : ℝ) : ℝ :=
  ppIntensity (μ t) (σ t) (ξ t) y

/-! ## Passo 3: a integral em `y` -/

/-- **Eqs. `taxa_resultado` e `taxa_resultado_xi0`**: para cada `t`,
`ω_u(t) = ∫_u^∞ λ(t, y) dy = [1 + ξ(t) a_u(t)]₊^{-1/ξ(t)}` (Gumbel se
`ξ(t) = 0`), escrito como `gpdSurv (ξ t) (σ t) (u - μ t)`. -/
theorem omega_eq {μ σ ξ : ℝ → ℝ} {t u : ℝ} (hσ : 0 < σ t)
    (hu : ξ t < 0 ∨ 0 < ppBracket (μ t) (σ t) (ξ t) u) :
    ∫ y in Ioi u, nhppIntensity μ σ ξ t y = gpdSurv (ξ t) (σ t) (u - μ t) :=
  tail_integral hσ hu

/-! ## Passo 4: o termo das excedências -/

/-- **Eq. `log_intensidade`**: `log λ = -log σ - (1/ξ + 1) log z`, com
`z = 1 + ξ(y - μ)/σ > 0`, `ξ ≠ 0`. -/
theorem log_intensity {μ σ ξ y : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0)
    (hq : 0 < ppBracket μ σ ξ y) :
    Real.log (ppIntensity μ σ ξ y) =
      -Real.log σ - (1 / ξ + 1) * Real.log (ppBracket μ σ ξ y) := by
  unfold ppIntensity
  rw [if_neg hξ, if_pos hq, Real.log_mul (inv_ne_zero hσ.ne') (Real.rpow_pos_of_pos hq _).ne',
    Real.log_inv, Real.log_rpow hq]
  ring

/-- Forma de Gumbel: `log λ = -log σ - (y - μ)/σ`. -/
theorem log_intensity_gumbel {μ σ y : ℝ} (hσ : 0 < σ) :
    Real.log (ppIntensity μ σ 0 y) = -Real.log σ - (y - μ) / σ := by
  unfold ppIntensity
  rw [if_pos rfl, Real.log_mul (inv_ne_zero hσ.ne') (Real.exp_pos _).ne', Real.log_inv,
    Real.log_exp]
  ring

/-! ## Passos 5 e 6: o compensador e a soma de Riemann -/

/-- Uma peça: função constante (`= c`) em `(a, b)` tem integral `(b - a) c`. -/
lemma piece {ω : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (h : ∀ t ∈ Ioo a b, ω t = c) :
    IntervalIntegrable ω volume a b ∧ ∫ t in a..b, ω t = (b - a) * c := by
  have hcongr : EqOn ω (fun _ => c) (Ioo a b) := h
  have hInt : IntegrableOn ω (Ioo a b) :=
    (integrableOn_congr_fun hcongr measurableSet_Ioo).2 (integrableOn_const measure_Ioo_lt_top.ne)
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]; exact hInt
  · rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const, Real.volume_real_Ioo,
      max_eq_left (sub_nonneg.2 hab), smul_eq_mul]

/-- **Soma de Riemann exata para parâmetros constantes por passo**
(eq. `segundo_termo` com "=" no lugar de "≈"): se `ω` é constante, igual a
`ω(t_j)`, em cada passo `[t_j, t_j + 1/n_y)`, `t_j = j/n_y`, então
`∫_0^{n/n_y} ω(t) dt = (1/n_y) Σ_{j<n} ω(t_j)`. -/
theorem compensator_step {ω : ℝ → ℝ} {n : ℕ} {ny : ℝ} (hny : 0 < ny)
    (hstep : ∀ j < n, ∀ t ∈ Ico ((j : ℝ) / ny) ((j + 1) / ny), ω t = ω (j / ny)) :
    ∫ t in (0 : ℝ)..((n : ℝ) / ny), ω t = (1 / ny) * ∑ j ∈ Finset.range n, ω (j / ny) := by
  have hle : ∀ j : ℕ, (j : ℝ) / ny ≤ ((j : ℝ) + 1) / ny := fun j =>
    div_le_div_of_nonneg_right (by linarith) hny.le
  have hp : ∀ j < n, IntervalIntegrable ω volume ((j : ℝ) / ny) (((j + 1 : ℕ) : ℝ) / ny) ∧
      ∫ t in ((j : ℝ) / ny)..(((j + 1 : ℕ) : ℝ) / ny), ω t =
        ((((j + 1 : ℕ) : ℝ) / ny) - (j : ℝ) / ny) * ω (j / ny) := by
    intro j hj
    push_cast
    exact piece (hle j) (fun t ht => hstep j hj t ⟨ht.1.le, ht.2⟩)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ => (k : ℝ) / ny) (f := ω) (μ := volume) (n := n)
    (fun k hk => (hp k hk).1)
  simp only [Nat.cast_zero, zero_div] at hsum
  rw [← hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [(hp j (Finset.mem_range.1 hj)).2]
  push_cast
  ring

/-! ## Passo 7: a log-verossimilhança completa (eqs. `loglik_nhpp`, `loglik_phi`) -/

/-- **Eq. `loglik_phi`** (e `loglik_nhpp` com `σ = e^φ`). Com parâmetros
constantes em cada passo, suporte das excedências, `ξ ≠ 0` e a condição de
compensador finito em cada passo,

`ℓ(θ) = -Σ_i φ(t_i) - Σ_i (1/ξ(t_i) + 1) log(1 + ξ(t_i)(y_i - μ(t_i))/e^{φ(t_i)})
        - (1/n_y) Σ_j [1 + ξ(t_j)(u - μ(t_j))/e^{φ(t_j)}]₊^{-1/ξ(t_j)}`. -/
theorem loglik_closed_form {μ φ ξ : ℝ → ℝ} {u ny : ℝ} {n m : ℕ} (hny : 0 < ny)
    (tp yp : Fin m → ℝ)
    (hstep : ∀ j < n, ∀ t ∈ Ico ((j : ℝ) / ny) ((j + 1) / ny),
      μ t = μ (j / ny) ∧ φ t = φ (j / ny) ∧ ξ t = ξ (j / ny))
    (hξd : ∀ j < n, ξ (j / ny) ≠ 0)
    (hcomp : ∀ j < n, ξ (j / ny) < 0 ∨
      0 < 1 + ξ (j / ny) * (u - μ (j / ny)) / Real.exp (φ (j / ny)))
    (hξi : ∀ i, ξ (tp i) ≠ 0)
    (hsupp : ∀ i, 0 < 1 + ξ (tp i) * (yp i - μ (tp i)) / Real.exp (φ (tp i))) :
    ppLogLik (nhppIntensity μ (fun t => Real.exp (φ t)) ξ) ((n : ℝ) / ny) u tp yp =
      -∑ i, φ (tp i)
      - ∑ i, (1 / ξ (tp i) + 1) *
          Real.log (1 + ξ (tp i) * (yp i - μ (tp i)) / Real.exp (φ (tp i)))
      - (1 / ny) * ∑ j ∈ Finset.range n,
          (max (1 + ξ (j / ny) * (u - μ (j / ny)) / Real.exp (φ (j / ny))) 0) ^
            (-1 / ξ (j / ny)) := by
  unfold ppLogLik
  -- termo das excedências
  have hexc : ∑ i, Real.log (nhppIntensity μ (fun t => Real.exp (φ t)) ξ (tp i) (yp i)) =
      -∑ i, φ (tp i) - ∑ i, (1 / ξ (tp i) + 1) *
          Real.log (1 + ξ (tp i) * (yp i - μ (tp i)) / Real.exp (φ (tp i))) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold nhppIntensity
    rw [log_intensity (Real.exp_pos _) (hξi i) (hsupp i), Real.log_exp]
    rfl
  -- compensador
  set ω : ℝ → ℝ := fun t => ∫ y in Ioi u, nhppIntensity μ (fun t => Real.exp (φ t)) ξ t y
    with hω
  have hωstep : ∀ j < n, ∀ t ∈ Ico ((j : ℝ) / ny) ((j + 1) / ny), ω t = ω (j / ny) := by
    intro j hj t ht
    obtain ⟨h1, h2, h3⟩ := hstep j hj t ht
    simp only [hω, nhppIntensity, h1, h2, h3]
  have hωj : ∀ j < n, ω (j / ny) =
      (max (1 + ξ (j / ny) * (u - μ (j / ny)) / Real.exp (φ (j / ny))) 0) ^ (-1 / ξ (j / ny)) := by
    intro j hj
    have hu : ξ (j / ny) < 0 ∨
        0 < ppBracket (μ (j / ny)) (Real.exp (φ (j / ny))) (ξ (j / ny)) u := hcomp j hj
    have := omega_eq (μ := μ) (σ := fun t => Real.exp (φ t)) (ξ := ξ) (t := (j : ℝ) / ny)
      (Real.exp_pos _) hu
    rw [hω]
    simp only at this ⊢
    rw [this, gpdSurv, if_neg (hξd j hj)]
  rw [hexc, compensator_step hny hωstep]
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  exact hωj j (Finset.mem_range.1 hj)

/-! ## O caso limite `ξ → 0` -/

/-- `log(1 + ξ a)/ξ → a` quando `ξ → 0`. -/
lemma log_div_tendsto (a : ℝ) :
    Tendsto (fun ξ : ℝ => ξ⁻¹ * Real.log (1 + ξ * a)) (𝓝[≠] 0) (𝓝 a) := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + x * a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add 1
  have hd : HasDerivAt (fun x : ℝ => Real.log (1 + x * a)) a 0 := by
    have := h1.log (by simp)
    simpa using this
  have := hasDerivAt_iff_tendsto_slope_zero.1 hd
  simpa using this

/-- **Compensador no limite de Gumbel** (linhas 938 a 945):
`[1 + ξ a]₊^{-1/ξ} → e^{-a}` quando `ξ → 0`. -/
theorem compensator_gumbel_limit (a : ℝ) :
    Tendsto (fun ξ : ℝ => (max (1 + ξ * a) 0) ^ (-1 / ξ)) (𝓝[≠] 0) (𝓝 (Real.exp (-a))) := by
  have h1 : Tendsto (fun ξ : ℝ => Real.exp (-(ξ⁻¹ * Real.log (1 + ξ * a)))) (𝓝[≠] 0)
      (𝓝 (Real.exp (-a))) :=
    (Real.continuous_exp.tendsto _).comp (log_div_tendsto a).neg
  refine h1.congr' ?_
  have hc : Continuous (fun ξ : ℝ => 1 + ξ * a) := by fun_prop
  have h0 : Tendsto (fun ξ : ℝ => 1 + ξ * a) (𝓝 0) (𝓝 1) := by
    simpa using hc.tendsto 0
  have hpos : ∀ᶠ ξ in 𝓝[≠] (0 : ℝ), 0 < 1 + ξ * a :=
    nhdsWithin_le_nhds (h0.eventually (lt_mem_nhds one_pos))
  filter_upwards [hpos] with ξ hξ
  rw [max_eq_left hξ.le, Real.rpow_def_of_pos hξ]
  congr 1
  ring

/-- **Termo das excedências no limite de Gumbel** (linhas 946 a 952):
`(1/ξ + 1) log(1 + ξ w) → w` quando `ξ → 0`. -/
theorem exceedance_gumbel_limit (w : ℝ) :
    Tendsto (fun ξ : ℝ => (1 / ξ + 1) * Real.log (1 + ξ * w)) (𝓝[≠] 0) (𝓝 w) := by
  have h1 := log_div_tendsto w
  have h2 : Tendsto (fun ξ : ℝ => Real.log (1 + ξ * w)) (𝓝[≠] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun ξ : ℝ => Real.log (1 + ξ * w)) 0 :=
      ContinuousAt.log (by fun_prop) (by simp)
    have := hc.tendsto
    simp only [zero_mul, add_zero, Real.log_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  have := h1.add h2
  rw [add_zero] at this
  refine this.congr' (Eventually.of_forall fun ξ => ?_)
  simp only
  ring

/-- **Continuidade em `ξ = 0`** ("interpreted by continuity", linhas 843 a 844):
`gpdSurv ξ σ y → gpdSurv 0 σ y = exp(-y/σ)` quando `ξ → 0`. -/
theorem gpdSurv_continuous_xi (σ y : ℝ) :
    Tendsto (fun ξ => gpdSurv ξ σ y) (𝓝 0) (𝓝 (gpdSurv 0 σ y)) := by
  have hw : ContinuousWithinAt (fun ξ => gpdSurv ξ σ y) {0}ᶜ 0 := by
    show Tendsto (fun ξ => gpdSurv ξ σ y) (𝓝[≠] 0) (𝓝 (gpdSurv 0 σ y))
    have h := compensator_gumbel_limit (y / σ)
    rw [gpdSurv, if_pos rfl]
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ξ hξ
    have hξ' : ξ ≠ 0 := hξ
    rw [gpdSurv, if_neg hξ', mul_div_assoc]
  exact continuousWithinAt_compl_self.1 hw

end NHPPLikelihood
end MargEVT

#print axioms MargEVT.NHPPLikelihood.omega_eq
#print axioms MargEVT.NHPPLikelihood.log_intensity
#print axioms MargEVT.NHPPLikelihood.log_intensity_gumbel
#print axioms MargEVT.NHPPLikelihood.compensator_step
#print axioms MargEVT.NHPPLikelihood.loglik_closed_form
#print axioms MargEVT.NHPPLikelihood.compensator_gumbel_limit
#print axioms MargEVT.NHPPLikelihood.exceedance_gumbel_limit
#print axioms MargEVT.NHPPLikelihood.gpdSurv_continuous_xi
