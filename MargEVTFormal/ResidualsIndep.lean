/-
Fechamento da lacuna de `Residuals.lean`: INDEPENDÊNCIA e lei `Exp(1)` dos
resíduos `Z_k` da Proposição "Properties of the residuals Z_k"
(dissertação, cap. 3, 03_methodology.tex, linhas 1826 a 1853; definição
eq. `zk`, linhas 1774 a 1780).

## Como ler este arquivo (para a defesa)

O Mathlib não tem processos de Poisson. Por isso usamos a **construção
padrão** (representação por mudança de tempo; Çinlar, "Probability and
Stochastics", cap. 6; Kingman, "Poisson Processes", §4.1 e o teorema da
aplicação, §2.3):

1. **Processo de Poisson homogêneo de taxa 1**: tempos entre chegadas
   `E_1, E_2, …` i.i.d. `Exp(1)`; chegadas `S_k = E_1 + ⋯ + E_k`.
   (Aqui indexado a partir de 0: `E 0, E 1, …` e `S_k = Σ_{i<k} E_i`.)
2. **NHPP no eixo do tempo**: com o compensador `Λ` (contínuo, não
   decrescente, `Λ(0) = 0`, `Λ(t) → ∞`), os tempos dos eventos são
   `t_k = Λ⁻¹(S_k)`, com a inversa generalizada
   `Λ⁻¹(y) = inf {t ≥ 0 : Λ(t) ≥ y}` (funciona mesmo com trechos planos de
   `Λ`, isto é, períodos sem chance de excedência).

**Esta é a DEFINIÇÃO de NHPP adotada aqui.** Por que ela equivale à usual
(contagens de Poisson com média `Λ(b) - Λ(a)` em `(a, b]`, independentes em
intervalos disjuntos)? (i) A construção por intervalos i.i.d. `Exp(1)` é a
definição clássica do processo de Poisson homogêneo de taxa 1 (Kingman §4.1;
Çinlar, cap. 6: "um processo de contagem é Poisson de taxa 1 se e só se
os intervalos entre chegadas são i.i.d. Exp(1)"). (ii) Pelo teorema da
aplicação (Kingman §2.3), a imagem de um processo de Poisson por uma função
mensurável é Poisson com a medida média transportada; aqui provamos a parte
determinística disso, `t_k ≤ t ⇔ S_k ≤ Λ(t)` (`eventTime_le_iff`), de modo
que a contagem do NHPP é `N(t) = N_hom(Λ(t))`, e portanto
`N(b) - N(a) = N_hom(Λ(b)) - N_hom(Λ(a)) ~ Poisson(Λ(b) - Λ(a))`, com
independência em intervalos disjuntos herdada do processo homogêneo.
(iii) Reciprocamente, todo NHPP com `Λ` contínuo e ilimitado tem, EM LEI,
essa representação (é a própria proposição do texto, lida ao contrário).
Como a proposição só fala da LEI dos `Z_k`, que depende só da lei do
processo pontual, provar o resultado para esta construção basta. A parte
(ii) não está provada no Lean (o Mathlib não tem a lei de `N_hom(s)`);
provamos a consequência mais simples, a probabilidade de vazio
`P(t_1 > t) = e^{-Λ(t)}` (`void_prob`), que é a hipótese de sobrevivência
usada em `Residuals.timeChange_tail` com `s = 0`.

O resultado principal é então quase uma identidade:
`Z_{k+1} = Λ(t_{k+1}) - Λ(t_k) = S_{k+1} - S_k = E_k` (quase certamente,
porque `Λ(Λ⁻¹(y)) = y` para `y ≥ 0` e `S_k ≥ 0` q.c.). Logo os `Z_k` são
i.i.d. `Exp(1)`, com média 1 e variância 1.

## Mapa (texto → Lean)

* `Λ_g` (linha 1840) → `Λ`, com as hipóteses `IsCompensator`.
* `t_1 < t_2 < ⋯` (linha 1768) → `eventTime Λ E k` (`k ≥ 1`; `t_0 = 0` é o
  início da janela).
* `Z_k = Λ_g(t_k) - Λ_g(t_{k-1})` (eq. `zk`, linhas 1774 a 1780) →
  `residualZ Λ E k = Λ(t_{k+1}) - Λ(t_k)` (deslocado de 1: `residualZ k` é o
  `Z_{k+1}` do texto). O texto começa em `k = 2` (sem o intervalo
  `(0, t_1]`); aqui incluímos também `Z_1 = Λ(t_1) - Λ(0)`, que tem a mesma
  lei. Qualquer subfamília de uma família i.i.d. é i.i.d.
* "i.i.d. Exp(1)" (linhas 1832 a 1833) → `residualZ_iIndep` +
  `residualZ_law`; "`E Z_k = 1`, `Var Z_k = 1`" (linha 1837) →
  `residualZ_mean`, `residualZ_variance`.

## Hipóteses explícitas

* `Λ` contínuo (o texto: "continuous cumulative ground-process intensity",
  linha 1828), não decrescente (taxa `≥ 0`), `Λ(0) = 0` (definição da linha
  1840) e `Λ(t) → ∞` (acrescentada: garante infinitos eventos; numa janela
  finita é irrelevante, pois `Λ` pode ser estendida além da janela).
* `E_i` mensuráveis, independentes (`iIndepFun`) e cada uma com lei
  `expMeasure 1` (é a construção, não uma hipótese sobre os dados).
* A intensidade é a VERDADEIRA (linhas 1831 e 1832), como no texto.

## Lacunas declaradas

* A equivalência com a definição usual de NHPP (item (ii) e (iii) acima) é
  argumentada, não provada por inteiro (falta processo de Poisson no
  Mathlib). Provados aqui a identidade de contagem e a probabilidade de vazio;
  as contagens marginais `Poisson(Λ(t))` estão em
  `PoissonCount.nhpp_count_poisson`. Falta a independência dos incrementos.
* O efeito de borda numa janela finita (estatísticas de ordem uniformes,
  linhas 1849 a 1853) continua fora, como o próprio texto declara.
* A proposição não fala de resíduos de TAMANHO (excessos transformados pela
  GPD condicional); eles não são tratados aqui.

Nada é falso no texto.
-/
import Mathlib
import MargEVTFormal.Residuals

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal

namespace MargEVT
namespace ResidualsIndep

/-! ## 1. O compensador e sua inversa generalizada -/

/-- Hipóteses sobre o compensador `Λ_g`. -/
structure IsCompensator (Λ : ℝ → ℝ) : Prop where
  cont : Continuous Λ
  mono : Monotone Λ
  zero : Λ 0 = 0
  unbdd : Tendsto Λ atTop atTop

/-- Inversa generalizada `Λ⁻¹(y) = inf {t ≥ 0 : y ≤ Λ(t)}`. -/
noncomputable def ginv (Λ : ℝ → ℝ) (y : ℝ) : ℝ := sInf {t | 0 ≤ t ∧ y ≤ Λ t}

variable {Λ : ℝ → ℝ}

lemma ginv_set_nonempty (hΛ : IsCompensator Λ) (y : ℝ) :
    {t | 0 ≤ t ∧ y ≤ Λ t}.Nonempty := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hΛ.unbdd.eventually_ge_atTop y)
  exact ⟨max T 0, le_max_right _ _, hT _ (le_max_left _ _)⟩

lemma ginv_set_bdd (y : ℝ) : BddBelow {t | 0 ≤ t ∧ y ≤ Λ t} :=
  ⟨0, fun _ ht => ht.1⟩

lemma ginv_mem (hΛ : IsCompensator Λ) (y : ℝ) : ginv Λ y ∈ {t | 0 ≤ t ∧ y ≤ Λ t} := by
  have hclosed : IsClosed {t | 0 ≤ t ∧ y ≤ Λ t} :=
    isClosed_Ici.inter (isClosed_le continuous_const hΛ.cont)
  exact hclosed.csInf_mem (ginv_set_nonempty hΛ y) (ginv_set_bdd y)

/-- `Λ⁻¹(y) ≤ t ⇔ y ≤ Λ(t)` para `t ≥ 0` (a propriedade de Galois da inversa
generalizada). -/
lemma ginv_le_iff (hΛ : IsCompensator Λ) {y t : ℝ} (ht : 0 ≤ t) :
    ginv Λ y ≤ t ↔ y ≤ Λ t := by
  constructor
  · intro h
    exact le_trans (ginv_mem hΛ y).2 (hΛ.mono h)
  · intro h
    exact csInf_le (ginv_set_bdd y) ⟨ht, h⟩

/-- `Λ(Λ⁻¹(y)) = y` para `y ≥ 0` (usa a continuidade de `Λ`). -/
lemma comp_ginv (hΛ : IsCompensator Λ) {y : ℝ} (hy : 0 ≤ y) : Λ (ginv Λ y) = y := by
  have hm := ginv_mem hΛ y
  refine le_antisymm ?_ hm.2
  by_contra hlt
  push Not at hlt
  obtain ⟨d, hd, hdy⟩ := intermediate_value_Icc hm.1 hΛ.cont.continuousOn
    ⟨by rw [hΛ.zero]; exact hy, hlt.le⟩
  have hcd : ginv Λ y ≤ d := csInf_le (ginv_set_bdd y) ⟨hd.1, hdy.ge⟩
  have hdc : d = ginv Λ y := le_antisymm hd.2 hcd
  rw [hdc] at hdy
  linarith

/-! ## 2. A construção: chegadas, tempos dos eventos e resíduos -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Chegadas do processo homogêneo de taxa 1: `S_k = Σ_{i<k} E_i` (`S_0 = 0`). -/
def arrival (E : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ := ∑ i ∈ Finset.range k, E i ω

/-- Tempos dos eventos do NHPP: `t_k = Λ⁻¹(S_k)` (`t_0 = 0`). -/
noncomputable def eventTime (Λ : ℝ → ℝ) (E : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ginv Λ (arrival E k ω)

/-- Resíduo `Z_{k+1} = Λ(t_{k+1}) - Λ(t_k)` (eq. `zk`, com o índice deslocado). -/
noncomputable def residualZ (Λ : ℝ → ℝ) (E : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  Λ (eventTime Λ E (k + 1) ω) - Λ (eventTime Λ E k ω)

variable {E : ℕ → Ω → ℝ}

/-- **Identidade de contagem** (mudança de tempo, parte determinística):
para `t ≥ 0`, `t_k ≤ t ⇔ S_k ≤ Λ(t)`. Logo a contagem do NHPP até `t` é a
contagem do processo homogêneo até `Λ(t)`: `N(t) = N_hom(Λ(t))`. -/
theorem eventTime_le_iff (hΛ : IsCompensator Λ) (k : ℕ) (ω : Ω) {t : ℝ} (ht : 0 ≤ t) :
    eventTime Λ E k ω ≤ t ↔ arrival E k ω ≤ Λ t :=
  ginv_le_iff hΛ ht

/-- A mesma identidade como igualdade de conjuntos de índices:
`{k ≥ 1 : t_k ≤ t} = {k ≥ 1 : S_k ≤ Λ(t)}`. -/
theorem counting_eq (hΛ : IsCompensator Λ) (ω : Ω) {t : ℝ} (ht : 0 ≤ t) :
    {k : ℕ | 1 ≤ k ∧ eventTime Λ E k ω ≤ t} = {k : ℕ | 1 ≤ k ∧ arrival E k ω ≤ Λ t} := by
  ext k
  simp only [mem_setOf_eq, eventTime_le_iff hΛ k ω ht]

/-- Os tempos dos eventos são ordenados: `t_k ≤ t_{k+1}` quando `E_k ≥ 0`. -/
theorem eventTime_mono (hΛ : IsCompensator Λ) {ω : Ω} (hE : ∀ i, 0 ≤ E i ω) (k : ℕ) :
    eventTime Λ E k ω ≤ eventTime Λ E (k + 1) ω := by
  refine (eventTime_le_iff hΛ k ω (t := eventTime Λ E (k + 1) ω) (ginv_mem hΛ _).1).2 ?_
  have h1 : arrival E (k + 1) ω ≤ Λ (eventTime Λ E (k + 1) ω) := (ginv_mem hΛ _).2
  have h2 : arrival E k ω ≤ arrival E (k + 1) ω := by
    unfold arrival
    rw [Finset.sum_range_succ]
    linarith [hE k]
  linarith

/-- **O coração da prova**: com `E_i ≥ 0`, `Z_{k+1} = E_k` exatamente. -/
theorem residualZ_eq (hΛ : IsCompensator Λ) {ω : Ω} (hE : ∀ i, 0 ≤ E i ω) (k : ℕ) :
    residualZ Λ E k ω = E k ω := by
  have hS : ∀ j, 0 ≤ arrival E j ω := fun j => Finset.sum_nonneg fun i _ => hE i
  unfold residualZ eventTime
  rw [comp_ginv hΛ (hS _), comp_ginv hΛ (hS _)]
  unfold arrival
  rw [Finset.sum_range_succ]
  ring

/-! ## 3. Lei: i.i.d. `Exp(1)`, média 1, variância 1 -/

/-- `∫ g dExp(1) = ∫_0^∞ e^{-x} g(x) dx`. -/
lemma integral_expMeasure_one (g : ℝ → ℝ) :
    ∫ x, g x ∂(expMeasure 1) = ∫ x in Ioi (0 : ℝ), exp (-x) * g x := by
  unfold expMeasure gammaMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (f := gammaPDF 1 1)
    (measurable_gammaPDFReal 1 1).ennreal_ofReal
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  have hpt : ∀ x, (gammaPDF 1 1 x).toReal • g x =
      (Ici (0 : ℝ)).indicator (fun x => exp (-x) * g x) x := by
    intro x
    rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg one_pos one_pos x), gammaPDFReal,
      smul_eq_mul]
    by_cases hx : 0 ≤ x
    · simp [hx]
    · simp [hx]
  simp_rw [hpt]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]

/-- Média de `Exp(1)`: `∫ x dExp(1) = 1`. -/
lemma expMeasure_mean : ∫ x, x ∂(expMeasure 1) = 1 := by
  rw [integral_expMeasure_one (fun x => x)]
  calc ∫ x in Ioi (0 : ℝ), exp (-x) * x = ∫ x in Ioi (0 : ℝ), x * exp (-x) :=
        setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
    _ = 1 := Residuals.exp_mean_one

variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- `E_i > 0` quase certamente (a lei `Exp(1)` não dá massa a `(-∞, 0]`). -/
lemma ae_nonneg (hmeas : ∀ i, Measurable (E i)) (hlaw : ∀ i, P.map (E i) = expMeasure 1) :
    ∀ᵐ ω ∂P, ∀ i, 0 ≤ E i ω := by
  rw [ae_all_iff]
  intro i
  haveI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have h0 : expMeasure 1 (Iic 0) = 0 := by
    rw [← ofReal_cdf, cdf_expMeasure_eq one_pos]
    simp
  have hP : P (E i ⁻¹' Iic 0) = 0 := by
    rw [← Measure.map_apply (hmeas i) measurableSet_Iic, hlaw i, h0]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hP] with ω hω
  simp only [mem_preimage, mem_Iic, not_le] at hω
  exact hω.le

/-- `Z_{k+1} = E_k` quase certamente. -/
theorem residualZ_ae_eq (hΛ : IsCompensator Λ) (hmeas : ∀ i, Measurable (E i))
    (hlaw : ∀ i, P.map (E i) = expMeasure 1) (k : ℕ) :
    residualZ Λ E k =ᵐ[P] E k := by
  filter_upwards [ae_nonneg hmeas hlaw] with ω hω
  exact residualZ_eq hΛ hω k

/-- **Independência** (a lacuna de `Residuals.lean`): os resíduos
`Z_1, Z_2, …` são mutuamente independentes. -/
theorem residualZ_iIndep (hΛ : IsCompensator Λ) (hmeas : ∀ i, Measurable (E i))
    (hlaw : ∀ i, P.map (E i) = expMeasure 1) (hind : iIndepFun E P) :
    iIndepFun (residualZ Λ E) P :=
  (iIndepFun_congr fun k => residualZ_ae_eq hΛ hmeas hlaw k).2 hind

/-- **Lei**: cada `Z_{k+1}` tem lei `Exp(1)`. Com `residualZ_iIndep`:
`Z_k` i.i.d. `Exp(1)`. -/
theorem residualZ_law (hΛ : IsCompensator Λ) (hmeas : ∀ i, Measurable (E i))
    (hlaw : ∀ i, P.map (E i) = expMeasure 1) (k : ℕ) :
    P.map (residualZ Λ E k) = expMeasure 1 := by
  rw [Measure.map_congr (residualZ_ae_eq hΛ hmeas hlaw k), hlaw]

/-- **Média**: `E Z_k = 1`. -/
theorem residualZ_mean (hΛ : IsCompensator Λ) (hmeas : ∀ i, Measurable (E i))
    (hlaw : ∀ i, P.map (E i) = expMeasure 1) (k : ℕ) :
    ∫ ω, residualZ Λ E k ω ∂P = 1 := by
  rw [integral_congr_ae (residualZ_ae_eq hΛ hmeas hlaw k)]
  have h := integral_map (μ := P) (hmeas k).aemeasurable
    (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable
  rw [← h, hlaw k, expMeasure_mean]

/-- **Variância**: `Var Z_k = 1`. -/
theorem residualZ_variance (hΛ : IsCompensator Λ) (hmeas : ∀ i, Measurable (E i))
    (hlaw : ∀ i, P.map (E i) = expMeasure 1) (k : ℕ) :
    Var[residualZ Λ E k; P] = 1 := by
  haveI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [variance_congr (residualZ_ae_eq hΛ hmeas hlaw k), ← variance_id_map (hmeas k).aemeasurable,
    hlaw k, variance_eq_integral measurable_id.aemeasurable]
  have hm : ∫ x, id x ∂(expMeasure 1) = 1 := expMeasure_mean
  rw [hm, integral_expMeasure_one (fun x => (id x - 1) ^ 2)]
  calc ∫ x in Ioi (0 : ℝ), exp (-x) * (id x - 1) ^ 2 = ∫ x in Ioi (0 : ℝ), (x - 1) ^ 2 * exp (-x) :=
        setIntegral_congr_fun measurableSet_Ioi fun x _ => by simp only [id]; ring
    _ = 1 := Residuals.exp_var_one

/-- **Probabilidade de vazio**: `P(t_1 > t) = P(N(t) = 0) = e^{-Λ(t)}` para
`t ≥ 0`, como num NHPP de compensador `Λ`. É a hipótese `hsurv` de
`Residuals.timeChange_tail` com `s = 0`. -/
theorem void_prob (hΛ : IsCompensator Λ) (hmeas : ∀ i, Measurable (E i))
    (hlaw : ∀ i, P.map (E i) = expMeasure 1) {t : ℝ} (ht : 0 ≤ t) :
    P {ω | t < eventTime Λ E 1 ω} = ENNReal.ofReal (exp (-Λ t)) := by
  haveI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hΛt : 0 ≤ Λ t := by have := hΛ.mono ht; rw [hΛ.zero] at this; exact this
  have hset : {ω | t < eventTime Λ E 1 ω} = (E 0 ⁻¹' Iic (Λ t))ᶜ := by
    ext ω
    simp only [mem_setOf_eq, mem_compl_iff, mem_preimage, mem_Iic, not_le]
    rw [← not_le, eventTime_le_iff hΛ 1 ω ht, not_le]
    simp [arrival]
  rw [hset, prob_compl_eq_one_sub ((hmeas 0) measurableSet_Iic),
    ← Measure.map_apply (hmeas 0) measurableSet_Iic, hlaw 0, ← ofReal_cdf,
    cdf_expMeasure_eq one_pos, if_pos hΛt, one_mul, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (q := 1 - exp (-Λ t))
      (by linarith [exp_le_one_iff.2 (neg_nonpos.2 hΛt)])]
  congr 1
  ring

end ResidualsIndep
end MargEVT

#print axioms MargEVT.ResidualsIndep.comp_ginv
#print axioms MargEVT.ResidualsIndep.counting_eq
#print axioms MargEVT.ResidualsIndep.eventTime_mono
#print axioms MargEVT.ResidualsIndep.residualZ_eq
#print axioms MargEVT.ResidualsIndep.residualZ_iIndep
#print axioms MargEVT.ResidualsIndep.residualZ_law
#print axioms MargEVT.ResidualsIndep.residualZ_mean
#print axioms MargEVT.ResidualsIndep.residualZ_variance
#print axioms MargEVT.ResidualsIndep.void_prob
