/-
Formalização (parcial) da Proposição "Properties of the residuals Z_k"
(dissertação, cap. 3, 03_methodology.tex, linhas 1826 a 1853), com a
definição eq. `zk` (linhas 1774 a 1780).

## Como ler este arquivo (para a defesa)

A proposição diz: com a intensidade verdadeira, os resíduos
`Z_k = Λ_g(t_k) - Λ_g(t_{k-1})` são i.i.d. `Exp(1)`, logo `E Z_k = 1` e
`Var Z_k = 1`. A prova do texto usa o **teorema da mudança de tempo**
(mapping theorem): `t ↦ Λ_g(t)` leva um processo de Poisson não homogêneo
num processo de Poisson de taxa 1. O Mathlib não tem processos de Poisson,
então formalizamos o que dá para formalizar sem eles:

1. **O compensador** `Λ_g(t) = ∫_0^t r(s) ds`, com taxa `r ≥ 0`
   (`r(s) = ∫_u^∞ λ(s, y) dy`): é contínuo e não decrescente, os resíduos são
   `Z_k = ∫_{t_{k-1}}^{t_k} r ≥ 0` e somam `Λ_g(t_n) - Λ_g(t_0)`
   (telescópica). → `compensator_continuous`, `compensator_monotone`,
   `residual_eq_integral`, `residual_nonneg`, `sum_residuals`.
2. **O coração da mudança de tempo, para um intervalo entre eventos.** Num
   processo de Poisson com compensador `Λ`, dado um evento em `s`, o próximo
   evento `τ` satisfaz `P(τ > t) = exp(-(Λ(t) - Λ(s)))` para `t ≥ s` (é a
   probabilidade de nenhum evento em `(s, t]`). Daí, com `Λ` contínuo e não
   decrescente (mesmo com trechos planos!), `Z = Λ(τ) - Λ(s)` tem
   `P(Z > x) = e^{-x}`, isto é, `Z ~ Exp(1)`. → `timeChange_tail`,
   `timeChange_law`. É a mesma conta da "transformação integral de
   probabilidade": se `F = 1 - exp(-(Λ - Λ(s)))`, então `-log(1 - F(τ)) ~ Exp(1)`.
3. **Média e variância de `Exp(1)`**: `∫_0^∞ x e^{-x} dx = 1` e
   `∫_0^∞ (x - 1)² e^{-x} dx = 1` (via a função Gama: Γ(1) = 1, Γ(2) = 1,
   Γ(3) = 2). → `exp_mean_one`, `exp_var_one`.

## Lacuna declarada

A afirmação de que os `Z_k` são **independentes** e todos `Exp(1)` exige o
processo de Poisson (incrementos independentes, ou a propriedade de Markov
forte nos tempos de evento), que o Mathlib não tem. O item 2 dá `Exp(1)` para
cada `Z_k` sob a lei condicional dado `t_{k-1} = s` (aplicando `timeChange_law`
com `P` = essa lei condicional); a independência e a passagem da lei
condicional para a conjunta (que é imediata porque a lei condicional não
depende de `s`) não estão formalizadas. Também não está o comentário sobre o
efeito de borda (estatísticas de ordem uniformes numa janela finita), que o
próprio texto declara ignorar.

## Hipóteses explícitas

* `r ≥ 0` integrável em todo intervalo limitado (taxa de excedência; o texto pede
  "continuous cumulative ground-process intensity", que é o item 1).
* No item 2: `Λ` contínuo, não decrescente e `Λ(t) → ∞` (com `τ` real, isto
  é forçado: `P(τ > t) → 0`); a fórmula de sobrevivência é a hipótese que
  resume "o processo é Poisson com compensador `Λ`".

Nada é falso no texto.
-/
import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal

namespace MargEVT
namespace Residuals

/-! ## 1. O compensador e os resíduos -/

/-- Compensador `Λ_g(t) = ∫_0^t r(s) ds`. -/
noncomputable def compensator (r : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, r s

/-- Resíduo `Z_k = Λ_g(t_k) - Λ_g(t_{k-1})` (eq. `zk`); `tk` são os tempos dos
eventos, `k ≥ 1`. -/
noncomputable def residual (r : ℝ → ℝ) (tk : ℕ → ℝ) (k : ℕ) : ℝ :=
  compensator r (tk k) - compensator r (tk (k - 1))

variable {r : ℝ → ℝ}

theorem compensator_continuous (hr : ∀ a b, IntervalIntegrable r volume a b) : Continuous (compensator r) :=
  intervalIntegral.continuous_primitive hr 0

/-- `Z_k = ∫_{t_{k-1}}^{t_k} r(s) ds` (forma integral da eq. `zk`). -/
theorem residual_eq_integral (hr : ∀ a b, IntervalIntegrable r volume a b) (tk : ℕ → ℝ) (k : ℕ) :
    residual r tk k = ∫ s in tk (k - 1)..tk k, r s := by
  unfold residual compensator
  rw [intervalIntegral.integral_interval_sub_left (hr _ _) (hr _ _)]

theorem compensator_monotone (hr : ∀ a b, IntervalIntegrable r volume a b) (hpos : ∀ s, 0 ≤ r s) :
    Monotone (compensator r) := by
  intro a b hab
  have h : compensator r b - compensator r a = ∫ s in a..b, r s := by
    unfold compensator
    rw [intervalIntegral.integral_interval_sub_left (hr _ _) (hr _ _)]
  have : 0 ≤ ∫ s in a..b, r s := intervalIntegral.integral_nonneg hab fun s _ => hpos s
  linarith

/-- Com eventos ordenados, `Z_k ≥ 0`. -/
theorem residual_nonneg (hr : ∀ a b, IntervalIntegrable r volume a b) (hpos : ∀ s, 0 ≤ r s) {tk : ℕ → ℝ}
    (hmono : Monotone tk) (k : ℕ) : 0 ≤ residual r tk k := by
  unfold residual
  have := compensator_monotone hr hpos (hmono (Nat.sub_le k 1))
  linarith

/-- Telescópica: `Σ_{k=1}^n Z_k = Λ_g(t_n) - Λ_g(t_0)`. -/
theorem sum_residuals (tk : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, residual r tk (k + 1) = compensator r (tk n) - compensator r (tk 0) := by
  unfold residual
  simp only [Nat.add_sub_cancel]
  exact Finset.sum_range_sub (fun k => compensator r (tk k)) n

/-! ## 2. Mudança de tempo para um intervalo entre eventos -/

section TimeChange

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Λ : ℝ → ℝ} {s : ℝ} {τ : Ω → ℝ}

/-- Ponto de corte: o último `t ≥ s` com `Λ(t) - Λ(s) ≤ x`. -/
lemma exists_cut (hc : Continuous Λ) (hm : Monotone Λ) (hlim : Tendsto Λ atTop atTop)
    {x : ℝ} (hx : 0 ≤ x) :
    ∃ c, s ≤ c ∧ Λ c - Λ s = x ∧ ∀ t, c < t → x < Λ t - Λ s := by
  set S := {t | s ≤ t ∧ Λ t - Λ s ≤ x} with hS
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually_gt_atTop (Λ s + x))
  have hTs : s ≤ max T s := le_max_right _ _
  have hne : S.Nonempty := ⟨s, le_rfl, by simp [hx]⟩
  have hbdd : BddAbove S := by
    refine ⟨max T s, fun t ht => ?_⟩
    by_contra hlt
    push Not at hlt
    have := hT t (le_trans (le_max_left _ _) hlt.le)
    linarith [ht.2]
  have hclosed : IsClosed S :=
    isClosed_Ici.inter (isClosed_le (hc.sub continuous_const) continuous_const)
  set c := sSup S with hcdef
  have hcS : c ∈ S := hclosed.csSup_mem hne hbdd
  -- valor intermediário: algum ponto atinge exatamente Λ s + x
  have hTx : x < Λ (max T s) - Λ s := by
    have := hT (max T s) (le_max_left _ _)
    linarith
  obtain ⟨d, hd, hdx⟩ := intermediate_value_Icc hTs (hc.sub continuous_const).continuousOn
    ⟨by simp [hx], hTx.le⟩
  have hdS : d ∈ S := ⟨hd.1, hdx.le⟩
  have hdc : d ≤ c := le_csSup hbdd hdS
  refine ⟨c, hcS.1, le_antisymm hcS.2 ?_, fun t ht => ?_⟩
  · have := hm hdc
    have hdx' : Λ d - Λ s = x := hdx
    linarith
  · by_contra hle
    push Not at hle
    have htS : t ∈ S := ⟨le_trans hcS.1 ht.le, hle⟩
    exact absurd (le_csSup hbdd htS) (not_le.2 ht)

/-- **Mudança de tempo (cauda).** Se `P(τ > t) = exp(-(Λ(t) - Λ(s)))` para
`t ≥ s`, com `Λ` contínuo, não decrescente e ilimitado, então
`P(Λ(τ) - Λ(s) > x) = e^{-x}` para `x ≥ 0`. -/
theorem timeChange_tail (hc : Continuous Λ) (hm : Monotone Λ) (hlim : Tendsto Λ atTop atTop)
    (hsurv : ∀ t, s ≤ t → P {ω | t < τ ω} = ENNReal.ofReal (exp (-(Λ t - Λ s))))
    {x : ℝ} (hx : 0 ≤ x) :
    P {ω | x < Λ (τ ω) - Λ s} = ENNReal.ofReal (exp (-x)) := by
  obtain ⟨c, hsc, hcx, hafter⟩ := exists_cut hc hm hlim (s := s) hx
  have hset : {ω | x < Λ (τ ω) - Λ s} = {ω | c < τ ω} := by
    ext ω
    simp only [mem_setOf_eq]
    constructor
    · intro h
      by_contra hle
      push Not at hle
      have := hm hle
      linarith
    · exact hafter _
  rw [hset, hsurv c hsc, hcx]

/-- **Mudança de tempo (lei).** Nas mesmas hipóteses, com `τ` mensurável,
`Z = Λ(τ) - Λ(s)` tem lei `Exp(1)` (`expMeasure 1` do Mathlib). -/
theorem timeChange_law (hc : Continuous Λ) (hm : Monotone Λ) (hlim : Tendsto Λ atTop atTop)
    (hτ : Measurable τ)
    (hsurv : ∀ t, s ≤ t → P {ω | t < τ ω} = ENNReal.ofReal (exp (-(Λ t - Λ s)))) :
    P.map (fun ω => Λ (τ ω) - Λ s) = expMeasure 1 := by
  have hZ : Measurable (fun ω => Λ (τ ω) - Λ s) :=
    (hc.measurable.comp hτ).sub measurable_const
  haveI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [Measure.map_apply hZ measurableSet_Iic, ← ofReal_cdf, cdf_expMeasure_eq one_pos]
  split_ifs with hx
  · -- P(Z ≤ x) = 1 - P(Z > x) = 1 - e^{-x}
    have hcompl : (fun ω => Λ (τ ω) - Λ s) ⁻¹' Iic x = {ω | x < Λ (τ ω) - Λ s}ᶜ := by
      ext ω
      simp
    rw [hcompl, prob_compl_eq_one_sub (measurableSet_lt measurable_const hZ),
      timeChange_tail hc hm hlim hsurv hx, one_mul, ← ENNReal.ofReal_one,
      ENNReal.ofReal_sub _ (exp_nonneg _)]
  · -- x < 0: Z ≤ x < 0 força τ < s, que tem probabilidade zero
    push Not at hx
    rw [ENNReal.ofReal_zero]
    have hnull : P {ω | τ ω ≤ s} = 0 := by
      have h1 := hsurv s le_rfl
      simp only [sub_self, neg_zero, exp_zero, ENNReal.ofReal_one] at h1
      have h2 := prob_compl_eq_one_sub (μ := P) (measurableSet_lt (f := fun _ => s) measurable_const hτ)
      rw [h1, tsub_self] at h2
      have : {ω | τ ω ≤ s} = {ω | s < τ ω}ᶜ := by ext ω; simp
      rw [this, h2]
    refine measure_mono_null (fun ω hω => ?_) hnull
    simp only [mem_preimage, mem_Iic] at hω
    simp only [mem_setOf_eq]
    by_contra hlt
    push Not at hlt
    have := hm hlt.le
    linarith

end TimeChange

/-! ## 3. Média e variância de `Exp(1)` -/

/-- `∫_0^∞ x e^{-x} dx = Γ(2) = 1`: a média de `Exp(1)` é 1. -/
theorem exp_mean_one : ∫ x in Ioi (0 : ℝ), x * exp (-x) = 1 := by
  have h := Gamma_eq_integral (s := 2) (by norm_num)
  have h2 : Gamma 2 = 1 := by
    have h := Gamma_nat_eq_factorial 1
    rw [show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num] at h
    rw [h]
    norm_num
  rw [← h2, h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  norm_num [mul_comm]

/-- `∫_0^∞ (x - 1)² e^{-x} dx = Γ(3) - 2Γ(2) + Γ(1) = 1`: a variância de
`Exp(1)` é 1. -/
theorem exp_var_one : ∫ x in Ioi (0 : ℝ), (x - 1) ^ 2 * exp (-x) = 1 := by
  have i1 := GammaIntegral_convergent (s := 1) one_pos
  have i2 := GammaIntegral_convergent (s := 2) (by norm_num)
  have i3 := GammaIntegral_convergent (s := 3) (by norm_num)
  have g1 := Gamma_eq_integral (s := 1) one_pos
  have g2 := Gamma_eq_integral (s := 2) (by norm_num)
  have g3 := Gamma_eq_integral (s := 3) (by norm_num)
  have v2 : Gamma 2 = 1 := by
    have h := Gamma_nat_eq_factorial 1
    rw [show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num] at h
    rw [h]
    norm_num
  have v3 : Gamma 3 = 2 := by
    have h := Gamma_nat_eq_factorial 2
    rw [show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num] at h
    rw [h]
    norm_num [Nat.factorial]
  -- reescreve as potências reais como potências inteiras em (0, ∞)
  have e1 : ∀ x ∈ Ioi (0 : ℝ), exp (-x) * x ^ ((1 : ℝ) - 1) = exp (-x) := by
    intro x _; norm_num
  have e2 : ∀ x ∈ Ioi (0 : ℝ), exp (-x) * x ^ ((2 : ℝ) - 1) = x * exp (-x) := by
    intro x _; norm_num; ring
  have e3 : ∀ x ∈ Ioi (0 : ℝ), exp (-x) * x ^ ((3 : ℝ) - 1) = x ^ 2 * exp (-x) := by
    intro x hx
    have : (3 : ℝ) - 1 = (2 : ℕ) := by norm_num
    rw [this, rpow_natCast]
    ring
  rw [integrableOn_congr_fun e1 measurableSet_Ioi] at i1
  rw [integrableOn_congr_fun e2 measurableSet_Ioi] at i2
  rw [integrableOn_congr_fun e3 measurableSet_Ioi] at i3
  rw [setIntegral_congr_fun measurableSet_Ioi e1, Gamma_one] at g1
  rw [setIntegral_congr_fun measurableSet_Ioi e2, v2] at g2
  rw [setIntegral_congr_fun measurableSet_Ioi e3, v3] at g3
  have hexp : ∀ x : ℝ, (x - 1) ^ 2 * exp (-x) =
      x ^ 2 * exp (-x) - 2 * (x * exp (-x)) + exp (-x) := fun x => by ring
  simp_rw [hexp]
  have hA := integral_add (i3.sub (i2.const_mul 2)) i1
  have hB := integral_sub i3 (i2.const_mul 2)
  simp only [Pi.sub_apply] at hA hB
  rw [hA, hB, integral_const_mul, ← g1, ← g2, ← g3]
  norm_num

end Residuals
end MargEVT

#print axioms MargEVT.Residuals.compensator_continuous
#print axioms MargEVT.Residuals.residual_eq_integral
#print axioms MargEVT.Residuals.residual_nonneg
#print axioms MargEVT.Residuals.sum_residuals
#print axioms MargEVT.Residuals.timeChange_tail
#print axioms MargEVT.Residuals.timeChange_law
#print axioms MargEVT.Residuals.exp_mean_one
#print axioms MargEVT.Residuals.exp_var_one
