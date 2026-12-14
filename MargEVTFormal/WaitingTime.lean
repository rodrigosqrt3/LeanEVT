/-
Formalização da Proposição "Annual frequency and waiting-time interpretation"
(dissertação, cap. 3, `prop:return_period_interpretation`, 03_methodology.tex,
linhas 2828 a 2862).

## Como ler este arquivo (para a defesa)

A proposição tem duas metades, com hipóteses de força bem diferente.

* **Sem nenhuma hipótese de dependência** entre os anos: se cada máximo anual
  `M_k` tem a mesma lei marginal e `z` resolve `G_Π(z) = 1 - 1/T`, então
  `P(M_k > z) = 1/T` (complemento) e o número esperado de anos com excedência
  em `h` anos é `h/T` (linearidade da esperança: a esperança de uma soma de
  indicadoras é a soma das probabilidades, dependentes ou não).
  → `prob_exceed`, `expected_count`.
* **Com indicadoras independentes**: "o primeiro ano com excedência é o ano
  `k`" quer dizer `k - 1` anos sem excedência seguidos de um com excedência;
  a independência transforma a probabilidade dessa interseção no produto
  `(1 - 1/T)^{k-1} (1/T)`. Somando a série, `E(W) = T`.
  → `waitTime_pmf`, `failures_law` (a lei de `W - 1` é a geométrica do
  Mathlib), `exceedance_eventually` (`W` é finito quase certamente) e
  `waitTime_mean` (`E(W) = T`).

## Mapa (texto → Lean)

* `M_1, M_2, ...` (linha 2830) → `M : ℕ → Ω → ℝ`. **Indexação:** no Lean os
  anos começam em `0`: `M 0` é o `M_1` do texto, `M (k-1)` é o `M_k`.
* "every `M_k` has marginal distribution `G_Π`" e `G_Π(z_T^Π) = 1 - 1/T`
  (eq. `root_marg`, linha 2821) → uma única hipótese
  `hG : ∀ k, P(M_k ≤ z) = 1 - 1/T`, com `z` no papel de `z_T^Π`.
* `I_k = 𝟙{M_k > z_T^Π}` (linha 2832) → `ind M z k`.
* Eq. `return_period_expected_count` (linhas 2833 a 2838) → `prob_exceed`
  e `expected_count` (a soma `Σ_{k=1}^h I_k` do texto é a soma sobre os
  anos `0, ..., h-1` do Lean).
* "the indicators `I_1, I_2, ...` are independent" (linha 2840) →
  `iIndepFun (ind M z) P` (independência mútua da família de indicadoras).
* `W = inf {k ≥ 1 : I_k = 1}` (linha 2844) → `waitTime M z = failures M z + 1`,
  onde `failures` é o número de anos sem excedência antes da primeira.
* Eq. `return_period_geometric` (linhas 2846 a 2849) → `waitTime_pmf`.
* `E(W) = T` (linha 2851) → `waitTime_mean`.

## Hipóteses explícitas (além das do texto)

1. `1 ≤ T` (para `1/T` ser uma probabilidade; no texto `T > 1` implícito
   em "período de retorno").
2. Os `M_k` são variáveis aleatórias (mensuráveis).
3. `P(M_k ≤ z) = 1 - 1/T` como IGUALDADE: isso exige que `z` resolva
   exatamente `G_Π(z) = 1 - 1/T` (por exemplo, `G_Π` contínua, que é o caso
   da Proposição `prop:marginal_rl_existence`, formalizada em
   `ReturnLevel.lean`). Com um quantil generalizado num salto de `G_Π`,
   `P(I_k = 1)` seria apenas `≤ 1/T`.
4. Detalhe de definição: com probabilidade zero pode não haver excedência
   nenhuma; nesse evento o ínfimo do texto é `+∞` e o do Lean (ínfimo em `ℕ`
   de um conjunto vazio) é `0`. Como o evento tem probabilidade zero
   (`exceedance_eventually`), nenhuma conclusão muda.

Nada é falso no texto; a única imprecisão é a hipótese 3 (`P(I_k = 1) = 1/T`
pede que `z_T^Π` seja raiz exata de `eq:root_marg`, o que o texto já supõe
ao escrever `G_Π(z_T^Π) = 1 - 1/T`).
-/
import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace MargEVT
namespace WaitingTime

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Evento de excedência no ano `k`: `{M_k > z}`. -/
def exc (M : ℕ → Ω → ℝ) (z : ℝ) (k : ℕ) : Set Ω := {ω | z < M k ω}

/-- Indicadora de excedência `I_k = 𝟙{M_k > z}` (linha 2832). -/
noncomputable def ind (M : ℕ → Ω → ℝ) (z : ℝ) (k : ℕ) : Ω → ℝ :=
  (exc M z k).indicator (fun _ => 1)

variable {M : ℕ → Ω → ℝ} {z : ℝ}

lemma measurableSet_exc (hM : ∀ k, Measurable (M k)) (k : ℕ) : MeasurableSet (exc M z k) :=
  measurableSet_lt measurable_const (hM k)

lemma compl_exc (k : ℕ) : (exc M z k)ᶜ = {ω | M k ω ≤ z} := by
  ext ω
  simp [exc]

variable {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ}

/-! ## Parte 1: sem hipótese de dependência -/

/-- **`P(I_k = 1) = 1/T`** (primeira igualdade de `return_period_expected_count`). -/
theorem prob_exceed (hM : ∀ k, Measurable (M k))
    (hG : ∀ k, P.real {ω | M k ω ≤ z} = 1 - 1 / T) (k : ℕ) :
    P.real (exc M z k) = 1 / T := by
  have h := probReal_compl_eq_one_sub (μ := P) (measurableSet_exc (z := z) hM k)
  rw [compl_exc, hG k] at h
  linarith

/-- **Número esperado de excedências em `h` anos: `E(Σ I_k) = h/T`**, sem
nenhuma hipótese sobre a dependência entre os anos (só linearidade da
esperança). -/
theorem expected_count (hM : ∀ k, Measurable (M k))
    (hG : ∀ k, P.real {ω | M k ω ≤ z} = 1 - 1 / T) (h : ℕ) :
    ∫ ω, ∑ k ∈ Finset.range h, ind M z k ω ∂P = h / T := by
  have hint : ∀ k ∈ Finset.range h, Integrable (ind M z k) P := fun k _ =>
    (integrable_const (1 : ℝ)).indicator (measurableSet_exc hM k)
  rw [integral_finsetSum _ hint]
  have h1 : ∀ k, ∫ ω, ind M z k ω ∂P = 1 / T := fun k => by
    rw [ind, integral_indicator (measurableSet_exc hM k), setIntegral_const, smul_eq_mul,
      mul_one, prob_exceed hM hG k]
  simp only [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-! ## Parte 2: indicadoras independentes, tempo de espera geométrico -/

/-- Número de anos sem excedência antes da primeira excedência
(`inf {k : M_k > z}`, anos contados a partir de `0`). -/
noncomputable def failures (M : ℕ → Ω → ℝ) (z : ℝ) (ω : Ω) : ℕ := sInf {k | z < M k ω}

/-- **Tempo de espera** `W = inf {k ≥ 1 : I_k = 1}` do texto (linha 2844):
o ano da primeira excedência, contando o primeiro ano como `1`. -/
noncomputable def waitTime (M : ℕ → Ω → ℝ) (z : ℝ) (ω : Ω) : ℕ := failures M z ω + 1

/-- Evento "nunca há excedência". -/
def never (M : ℕ → Ω → ℝ) (z : ℝ) : Set Ω := ⋂ k, (exc M z k)ᶜ

/-- Evento "os anos `0, ..., k-1` não têm excedência e o ano `k` tem". -/
def firstAt (M : ℕ → Ω → ℝ) (z : ℝ) (k : ℕ) : Set Ω :=
  (⋂ j ∈ Finset.range k, (exc M z j)ᶜ) ∩ exc M z k

lemma failures_eq_iff (ω : Ω) (k : ℕ) :
    failures M z ω = k ↔ ω ∈ firstAt M z k ∨ (k = 0 ∧ ω ∈ never M z) := by
  simp only [failures, firstAt, never, exc, mem_inter_iff, mem_iInter, mem_compl_iff,
    mem_setOf_eq, Finset.mem_range, not_lt]
  by_cases h : ∃ j, z < M j ω
  · have hne : ({k | z < M k ω} : Set ℕ).Nonempty := h
    have hmem : z < M (sInf {k | z < M k ω}) ω := Nat.sInf_mem hne
    obtain ⟨j, hj⟩ := h
    constructor
    · rintro rfl
      exact Or.inl ⟨fun i hi => not_lt.1 (Nat.notMem_of_lt_sInf hi), hmem⟩
    · rintro (⟨hlt, hk⟩ | ⟨-, hnev⟩)
      · apply le_antisymm (Nat.sInf_le hk)
        by_contra hc
        push Not at hc
        exact absurd hmem (not_lt.2 (hlt _ hc))
      · exact absurd (hnev j) (not_le.2 hj)
  · push Not at h
    have hempty : ({k | z < M k ω} : Set ℕ) = ∅ := by
      ext i
      simp [h i]
    rw [hempty, Nat.sInf_empty]
    constructor
    · rintro rfl
      exact Or.inr ⟨rfl, h⟩
    · rintro (⟨-, hk⟩ | ⟨rfl, -⟩)
      · exact absurd hk (not_lt.2 (h k))
      · rfl

lemma failures_preimage (k : ℕ) :
    failures M z ⁻¹' {k} = firstAt M z k ∪ ({_ω | k = 0} ∩ never M z) := by
  ext ω
  simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_setOf_eq]
  exact failures_eq_iff ω k

lemma measurableSet_never (hM : ∀ k, Measurable (M k)) : MeasurableSet (never M z) :=
  MeasurableSet.iInter fun k => (measurableSet_exc hM k).compl

lemma measurableSet_firstAt (hM : ∀ k, Measurable (M k)) (k : ℕ) :
    MeasurableSet (firstAt M z k) :=
  (Finset.measurableSet_biInter _ fun j _ => (measurableSet_exc hM j).compl).inter
    (measurableSet_exc hM k)

lemma measurable_failures (hM : ∀ k, Measurable (M k)) : Measurable (failures M z) :=
  measurable_to_countable' fun k => by
    rw [failures_preimage]
    exact (measurableSet_firstAt hM k).union
      ((MeasurableSet.const _).inter (measurableSet_never hM))

/-- O evento de excedência no ano `k` é mensurável em relação à σ-álgebra
gerada pela indicadora `I_k` (é `I_k⁻¹{1}`). -/
lemma exc_measurable_comap (k : ℕ) :
    MeasurableSet[MeasurableSpace.comap (ind M z k) inferInstance] (exc M z k) := by
  refine ⟨{1}, measurableSet_singleton 1, ?_⟩
  ext ω
  by_cases h : ω ∈ exc M z k <;> simp [ind, h]

/-- O parâmetro `1/T` como elemento de `[0, 1]`. -/
noncomputable def qT (T : ℝ) (hT : 1 ≤ T) : unitInterval :=
  ⟨1 / T, by
    have : 0 < T := by linarith
    positivity, (div_le_one (by linarith)).2 hT⟩

lemma qT_ne_zero (hT : 1 ≤ T) : qT T hT ≠ 0 := by
  intro h
  have h1 : (1 / T : ℝ) = 0 := congrArg Subtype.val h
  have : 0 < T := by linarith
  have : 0 < 1 / T := by positivity
  linarith

section Indep

variable (hM : ∀ k, Measurable (M k))
  (hG : ∀ k, P.real {ω | M k ω ≤ z} = 1 - 1 / T)
  (hT : 1 ≤ T)
  (hind : iIndepFun (ind M z) P)
include hM hG hT hind

lemma measure_compl_exc (k : ℕ) :
    P (exc M z k)ᶜ = ENNReal.ofReal (1 - 1 / T) := by
  rw [← hG k, ← compl_exc, ofReal_measureReal]

lemma measure_exc (k : ℕ) :
    P (exc M z k) = ENNReal.ofReal (1 / T) := by
  rw [← prob_exceed hM hG k, ofReal_measureReal]

/-- Independência: `P(nenhuma excedência nos anos 0, ..., n-1) = (1 - 1/T)^n`. -/
lemma measure_noExc (n : ℕ) :
    P (⋂ j ∈ Finset.range n, (exc M z j)ᶜ) = ENNReal.ofReal (1 - 1 / T) ^ n := by
  rw [hind.meas_biInter (fun j _ => (exc_measurable_comap j).compl)]
  simp only [measure_compl_exc hM hG hT hind, Finset.prod_const, Finset.card_range]

/-- **Independência: `P(primeira excedência no ano k) = (1 - 1/T)^k (1/T)`**
(anos contados a partir de `0`). -/
lemma measure_firstAt (k : ℕ) :
    P (firstAt M z k) = ENNReal.ofReal ((1 - 1 / T) ^ k * (1 / T)) := by
  have hq : 0 ≤ 1 - 1 / T := by
    have : 1 / T ≤ 1 := (div_le_one (by linarith)).2 hT
    linarith
  set s : ℕ → Set Ω := fun j => if j < k then (exc M z j)ᶜ else exc M z j with hs
  have hset : firstAt M z k = ⋂ j ∈ Finset.range (k + 1), s j := by
    ext ω
    simp only [firstAt, mem_inter_iff, mem_iInter, Finset.mem_range, hs]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      split_ifs with hjk
      · exact h1 j hjk
      · have : j = k := by omega
        rw [this]
        exact h2
    · intro h
      refine ⟨fun j hj => ?_, ?_⟩
      · have := h j (by omega)
        rwa [if_pos hj] at this
      · have := h k (by omega)
        rwa [if_neg (lt_irrefl k)] at this
  have hmeas : ∀ j, j ∈ Finset.range (k + 1) →
      MeasurableSet[MeasurableSpace.comap (ind M z j) inferInstance] (s j) := by
    intro j _
    simp only [hs]
    split_ifs
    · exact (exc_measurable_comap j).compl
    · exact exc_measurable_comap j
  rw [hset, hind.meas_biInter hmeas, Finset.prod_range_succ]
  have hlast : s k = exc M z k := by simp [hs]
  have hrest : ∀ j ∈ Finset.range k, P (s j) = ENNReal.ofReal (1 - 1 / T) := by
    intro j hj
    have : j < k := Finset.mem_range.1 hj
    simp only [hs, if_pos this]
    exact measure_compl_exc hM hG hT hind j
  rw [Finset.prod_congr rfl hrest, hlast, measure_exc hM hG hT hind, Finset.prod_const,
    Finset.card_range, ENNReal.ofReal_mul (pow_nonneg hq k), ENNReal.ofReal_pow hq]

/-- **`W < ∞` quase certamente**: a probabilidade de nunca haver excedência
é zero (é `≤ (1 - 1/T)^n` para todo `n`). -/
theorem exceedance_eventually (hTfin : 0 < 1 / T) : P (never M z) = 0 := by
  have hq1 : ENNReal.ofReal (1 - 1 / T) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    linarith
  have hle : ∀ n : ℕ, P (never M z) ≤ ENNReal.ofReal (1 - 1 / T) ^ n := by
    intro n
    rw [← measure_noExc hM hG hT hind n]
    refine measure_mono fun ω hω => ?_
    simp only [never, mem_iInter] at hω
    simp only [mem_iInter]
    exact fun j _ => hω j
  have hlim := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq1
  exact le_antisymm (ge_of_tendsto' hlim hle) bot_le

/-- `P(failures = k) = P(primeira excedência no ano k)`: os dois eventos
diferem só dentro de "nunca há excedência", que tem probabilidade zero. -/
lemma measure_failures_eq (k : ℕ) :
    P (failures M z ⁻¹' {k}) = ENNReal.ofReal ((1 - 1 / T) ^ k * (1 / T)) := by
  have hT0 : 0 < 1 / T := by
    have : 0 < T := by linarith
    positivity
  have h0 := exceedance_eventually hM hG hT hind hT0
  rw [← measure_firstAt hM hG hT hind k, failures_preimage]
  refine le_antisymm ?_ (measure_mono subset_union_left)
  calc P (firstAt M z k ∪ ({_ω | k = 0} ∩ never M z))
      ≤ P (firstAt M z k) + P ({_ω | k = 0} ∩ never M z) := measure_union_le _ _
    _ = P (firstAt M z k) := by
      rw [measure_mono_null inter_subset_right h0, add_zero]

/-- **A lei do número de anos sem excedência antes da primeira é a
geométrica de parâmetro `1/T`** (`geometricMeasure` do Mathlib:
`{n} ↦ (1 - p)^n p`). -/
theorem failures_law : P.map (failures M z) = geometricMeasure (qT T hT) := by
  refine Measure.ext_of_singleton fun k => ?_
  rw [Measure.map_apply (measurable_failures hM) (measurableSet_singleton k),
    geometricMeasure_singleton (qT_ne_zero hT), measure_failures_eq hM hG hT hind k]
  rfl

/-- **Eq. `return_period_geometric`**: para `k = 1, 2, ...`,
`P(W = k) = (1 - 1/T)^{k-1} (1/T)`. -/
theorem waitTime_pmf (k : ℕ) (hk : 1 ≤ k) :
    P.real {ω | waitTime M z ω = k} = (1 - 1 / T) ^ (k - 1) * (1 / T) := by
  have hset : {ω | waitTime M z ω = k} = failures M z ⁻¹' {k - 1} := by
    ext ω
    simp only [waitTime, mem_setOf_eq, mem_preimage, mem_singleton_iff]
    omega
  have hq : 0 ≤ (1 - 1 / T) ^ (k - 1) * (1 / T) := by
    have : 0 < T := by linarith
    have : 1 / T ≤ 1 := (div_le_one this).2 hT
    have : 0 ≤ 1 - 1 / T := by linarith
    positivity
  rw [hset, measureReal_def, measure_failures_eq hM hG hT hind, ENNReal.toReal_ofReal hq]

/-- **`E(W) = T`** (fim da proposição, linha 2851). -/
theorem waitTime_mean : ∫ ω, (waitTime M z ω : ℝ) ∂P = T := by
  have hTpos : 0 < T := by linarith
  set q : ℝ := 1 / T with hqdef
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := (div_le_one hTpos).2 hT
  -- passa a integral para a lei de `failures`, que é geométrica
  have hmap : ∫ ω, (waitTime M z ω : ℝ) ∂P =
      ∫ n, ((n : ℝ) + 1) ∂(P.map (failures M z)) := by
    rw [integral_map (measurable_failures hM).aemeasurable
      (Measurable.of_discrete).aestronglyMeasurable]
    simp [waitTime]
  rw [hmap, failures_law hM hG hT hind, integral_geometricMeasure (qT_ne_zero hT)]
  -- a série `Σ (1-q)^n q (n + 1)`
  have hr : ‖(1 - q : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have h1 : HasSum (fun n : ℕ => q * ((n : ℝ) * (1 - q) ^ n)) (q * ((1 - q) / (1 - (1 - q)) ^ 2)) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_left q
  have h2 : HasSum (fun n : ℕ => (1 - q) ^ n * q) 1 := by
    have := hasSum_one_geometricMeasure (qT_ne_zero hT)
    simpa [qT, hqdef] using this
  have h3 := h1.add h2
  have hfun : (fun n : ℕ => ((1 - (qT T hT : ℝ)) ^ n * (qT T hT : ℝ)) • ((n : ℝ) + 1)) =
      fun n : ℕ => q * ((n : ℝ) * (1 - q) ^ n) + (1 - q) ^ n * q := by
    funext n
    simp only [qT, smul_eq_mul, hqdef]
    ring
  rw [hfun, h3.tsum_eq, hqdef]
  field_simp
  ring

end Indep

end WaitingTime
end MargEVT

#print axioms MargEVT.WaitingTime.prob_exceed
#print axioms MargEVT.WaitingTime.expected_count
#print axioms MargEVT.WaitingTime.exceedance_eventually
#print axioms MargEVT.WaitingTime.failures_law
#print axioms MargEVT.WaitingTime.waitTime_pmf
#print axioms MargEVT.WaitingTime.waitTime_mean
