import MargEVTFormal.ResidualsIndep

/-!
# A contagem do processo de Poisson é Poisson

Fecha a parte marginal da lacuna (ii) de `ResidualsIndep.lean`. Com intervalos entre chegadas
`E_0, E_1, …` i.i.d. `Exp(1)` e chegadas `S_k = E_0 + ⋯ + E_{k−1}`:

* `S_k` tem a f.d.a. da Gama(k, 1) (`arrival_cdf`):
  `P(S_k ≤ x) = 1 − Σ_{i<k} e^{−x} xⁱ / i!` para `x ≥ 0` (e `0` para `x < 0`).
  Prova por indução: `S_{k+1} = S_k + E_k` com `S_k` independente de `E_k`, logo
  `P(S_{k+1} ≤ x) = ∫ P(S_k ≤ x − y) dExp(1)(y)` (`prob_add_le`), e a integral se calcula
  explicitamente (`erlangCDF_succ`).
* Logo `P(S_k ≤ s < S_{k+1}) = e^{−s} s^k / k!` (`homogeneous_count_poisson`): a contagem
  `N_hom(s)` do processo homogêneo tem lei Poisson(s).
* Para o NHPP construído por mudança de tempo, `t_k = Λ⁻¹(S_k)`:
  `P(t_k ≤ t < t_{k+1}) = e^{−Λ(t)} Λ(t)^k / k!` (`nhpp_count_poisson`), isto é,
  `N(t) ~ Poisson(Λ(t))`, a definição usual de NHPP para as contagens marginais.

**Não formalizado:** a independência das contagens em intervalos disjuntos para esta
construção (no esquema de excedências ela está em `PoissonBlocks.lean`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal

namespace MargEVT
namespace ResidualsIndep

/-! ### A f.d.a. candidata e a identidade integral -/

/-- `erlangCDF k x = 1 − Σ_{i<k} e^{−x} xⁱ/i!` para `x ≥ 0`, e `0` para `x < 0`. -/
noncomputable def erlangCDF (k : ℕ) (x : ℝ) : ℝ :=
  if x < 0 then 0 else 1 - ∑ i ∈ Finset.range k, exp (-x) * x ^ i / i.factorial

lemma erlangCDF_of_nonneg (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    erlangCDF k x = 1 - ∑ i ∈ Finset.range k, exp (-x) * x ^ i / i.factorial := by
  simp [erlangCDF, not_lt.mpr hx]

lemma erlangCDF_of_neg (k : ℕ) {x : ℝ} (hx : x < 0) : erlangCDF k x = 0 := by simp [erlangCDF, hx]

lemma continuousOn_erlangCDF_shift (k : ℕ) (s : ℝ) :
    ContinuousOn (fun y => exp (-y) * erlangCDF k (s - y)) (Icc 0 s) := by
  have : EqOn (fun y => exp (-y) * erlangCDF k (s - y))
      (fun y => exp (-y) * (1 - ∑ i ∈ Finset.range k,
        exp (-(s - y)) * (s - y) ^ i / i.factorial)) (Icc 0 s) := by
    intro y hy
    show exp (-y) * erlangCDF k (s - y) = _
    rw [erlangCDF_of_nonneg k (by linarith [hy.2])]
  refine ContinuousOn.congr ?_ this
  exact Continuous.continuousOn (by fun_prop)

/-- **Passo da convolução**: `∫_{(0,∞)} e^{−y} erlangCDF_k(s − y) dy = erlangCDF_{k+1}(s)`. -/
lemma erlangCDF_succ (k : ℕ) (s : ℝ) :
    ∫ y in Ioi (0 : ℝ), exp (-y) * erlangCDF k (s - y) = erlangCDF (k + 1) s := by
  rcases lt_or_ge s 0 with hs | hs
  · rw [erlangCDF_of_neg _ hs]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y (hy : 0 < y) => ?_
    rw [erlangCDF_of_neg k (by linarith), mul_zero]
  -- partição `(0, ∞) = (0, s] ∪ (s, ∞)`
  have hzero : ∀ y ∈ Ioi s, exp (-y) * erlangCDF k (s - y) = 0 := fun y (hy : s < y) => by
    rw [erlangCDF_of_neg k (by linarith), mul_zero]
  have hint1 : IntegrableOn (fun y => exp (-y) * erlangCDF k (s - y)) (Ioc 0 s) :=
    ((continuousOn_erlangCDF_shift k s).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hint2 : IntegrableOn (fun y => exp (-y) * erlangCDF k (s - y)) (Ioi s) :=
    (integrableOn_zero).congr_fun (fun y hy => (hzero y hy).symm) measurableSet_Ioi
  have hdisj : Disjoint (Ioc (0 : ℝ) s) (Ioi s) := Set.disjoint_left.mpr fun y hy1 hy2 =>
    absurd (Set.mem_Ioc.mp hy1).2 (not_le.mpr (Set.mem_Ioi.mp hy2))
  rw [← Ioc_union_Ioi_eq_Ioi hs, setIntegral_union hdisj measurableSet_Ioi
    hint1 hint2, setIntegral_eq_zero_of_forall_eq_zero hzero, add_zero,
    ← intervalIntegral.integral_of_le hs]
  -- no intervalo `[0, s]`, o integrando é explícito
  have hcongr : EqOn (fun y => exp (-y) * erlangCDF k (s - y))
      (fun y => exp (-y) - ∑ i ∈ Finset.range k,
        (exp (-s) / i.factorial) * (s - y) ^ i) (uIcc 0 s) := by
    intro y hy
    rw [uIcc_of_le hs] at hy
    show exp (-y) * erlangCDF k (s - y) = _
    rw [erlangCDF_of_nonneg k (by linarith [hy.2]), mul_sub, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have : exp (-y) * exp (-(s - y)) = exp (-s) := by rw [← Real.exp_add]; congr 1; ring
    rw [← this]
    ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub,
    intervalIntegral.integral_finsetSum]
  · have hexp : ∫ y in (0 : ℝ)..s, exp (-y) = 1 - exp (-s) := by
      rw [intervalIntegral.integral_comp_neg Real.exp, integral_exp, neg_zero, exp_zero]
    have hpow : ∀ i : ℕ, ∫ y in (0 : ℝ)..s, (exp (-s) / i.factorial) * (s - y) ^ i =
        (exp (-s) / i.factorial) * (s ^ (i + 1) / (i + 1)) := by
      intro i
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun y => y ^ i), integral_pow, sub_self,
        sub_zero, zero_pow (Nat.succ_ne_zero i), sub_zero]
    rw [hexp, Finset.sum_congr rfl fun i _ => hpow i, erlangCDF_of_nonneg _ hs,
      Finset.sum_range_succ']
    have hterm : ∀ i ∈ Finset.range k, (exp (-s) / i.factorial) * (s ^ (i + 1) / (i + 1)) =
        exp (-s) * s ^ (i + 1) / ((i + 1).factorial : ℕ) := by
      intro i _
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, div_mul_div_comm,
        mul_comm (i.factorial : ℝ)]
    rw [Finset.sum_congr rfl hterm, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
    ring
  all_goals (try intro i _)
  all_goals (refine Continuous.intervalIntegrable ?_ _ _; fun_prop)

/-! ### Soma de variáveis independentes -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `P(X + Y ≤ s) = ∫ P(X ≤ s − y) d(lei de Y)(y)` para `X`, `Y` independentes. -/
lemma prob_add_le {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y P)
    (s : ℝ) :
    P.real {ω | X ω + Y ω ≤ s} = ∫ y, P.real {ω | X ω ≤ s - y} ∂(P.map Y) := by
  have hprod : P.map (fun ω => (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 hXY
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ≤ s} :=
    measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  have h1 : P {ω | X ω + Y ω ≤ s} = ∫⁻ y, P {ω | X ω ≤ s - y} ∂(P.map Y) := by
    calc P {ω | X ω + Y ω ≤ s}
        = P.map (fun ω => (X ω, Y ω)) {p | p.1 + p.2 ≤ s} :=
          (Measure.map_apply (hX.prodMk hY) hS).symm
      _ = ((P.map X).prod (P.map Y)) {p | p.1 + p.2 ≤ s} := by rw [hprod]
      _ = ∫⁻ y, (P.map X) ((fun x => (x, y)) ⁻¹' {p | p.1 + p.2 ≤ s}) ∂(P.map Y) :=
          Measure.prod_apply_symm hS
      _ = ∫⁻ y, P {ω | X ω ≤ s - y} ∂(P.map Y) := by
          refine lintegral_congr fun y => ?_
          rw [Measure.map_apply hX (hS.preimage measurable_prodMk_right)]
          congr 1
          ext ω
          show X ω + y ≤ s ↔ X ω ≤ s - y
          constructor <;> intro h <;> linarith
  have hanti : Antitone fun y => P.real {ω | X ω ≤ s - y} := fun y₁ y₂ h =>
    measureReal_mono fun ω (hω : X ω ≤ s - y₂) => show X ω ≤ s - y₁ by linarith
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => measureReal_nonneg)
    hanti.measurable.aestronglyMeasurable,
    show P.real {ω | X ω + Y ω ≤ s} = (P {ω | X ω + Y ω ≤ s}).toReal from rfl, h1]
  congr 1
  refine lintegral_congr fun y => ?_
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-! ### A f.d.a. das chegadas e a lei de Poisson da contagem -/

variable {E : ℕ → Ω → ℝ}

/-- **As chegadas têm f.d.a. Gama**: `P(S_k ≤ x) = erlangCDF_k(x)`. -/
theorem arrival_cdf (hmeas : ∀ i, Measurable (E i)) (hind : iIndepFun E P)
    (hlaw : ∀ i, P.map (E i) = expMeasure 1) (k : ℕ) (x : ℝ) :
    P.real {ω | arrival E k ω ≤ x} = erlangCDF k x := by
  induction k generalizing x with
  | zero =>
    rcases lt_or_ge x 0 with hx | hx
    · rw [erlangCDF_of_neg 0 hx]
      have : {ω | arrival E 0 ω ≤ x} = ∅ := by
        ext ω
        simp only [arrival, Finset.range_zero, Finset.sum_empty, mem_ofPred_eq,
          mem_empty_iff_false, iff_false, not_le]
        exact hx
      rw [this, measureReal_empty]
    · rw [erlangCDF_of_nonneg 0 hx]
      have : {ω | arrival E 0 ω ≤ x} = univ := by
        ext ω
        simp only [arrival, Finset.range_zero, Finset.sum_empty, mem_ofPred_eq, mem_univ,
          iff_true]
        exact hx
      rw [this, probReal_univ]
      simp
  | succ k ih =>
    have hsum : arrival E k = ∑ j ∈ Finset.range k, E j := by
      funext ω
      simp [arrival, Finset.sum_apply]
    have hindep : IndepFun (arrival E k) (E k) P := by
      rw [hsum]
      exact hind.indepFun_sum_range_succ hmeas k
    have hmS : Measurable (arrival E k) := by
      unfold arrival
      exact Finset.measurable_sum _ fun i _ => hmeas i
    have hset : {ω | arrival E (k + 1) ω ≤ x} = {ω | arrival E k ω + E k ω ≤ x} := by
      ext ω
      simp only [arrival, Finset.sum_range_succ, mem_ofPred_eq]
    rw [hset, prob_add_le hmS (hmeas k) hindep x, hlaw k]
    simp_rw [ih]
    rw [integral_expMeasure_one, erlangCDF_succ]

/-- **A contagem do processo homogêneo é Poisson**:
`P(S_k ≤ s < S_{k+1}) = e^{−s} s^k / k!` para `s ≥ 0`. -/
theorem homogeneous_count_poisson (hmeas : ∀ i, Measurable (E i)) (hind : iIndepFun E P)
    (hlaw : ∀ i, P.map (E i) = expMeasure 1) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | arrival E k ω ≤ s ∧ s < arrival E (k + 1) ω} =
      exp (-s) * s ^ k / k.factorial := by
  have hmS : ∀ j, Measurable (arrival E j) := fun j => by
    unfold arrival
    exact Finset.measurable_sum _ fun i _ => hmeas i
  -- `{S_k ≤ s} = {S_k ≤ s < S_{k+1}} ⊔ {S_{k+1} ≤ s}` quase certamente
  have hsplit : P.real {ω | arrival E k ω ≤ s} =
      P.real {ω | arrival E k ω ≤ s ∧ s < arrival E (k + 1) ω} +
        P.real {ω | arrival E (k + 1) ω ≤ s} := by
    rw [← measureReal_union]
    · refine measureReal_congr ?_
      filter_upwards [ae_nonneg hmeas hlaw] with ω hω
      have hstep : arrival E (k + 1) ω = arrival E k ω + E k ω := by
        simp only [arrival, Finset.sum_range_succ]
      change arrival E k ω ≤ s ↔
        (arrival E k ω ≤ s ∧ s < arrival E (k + 1) ω) ∨ arrival E (k + 1) ω ≤ s
      constructor
      · intro h
        by_cases h' : s < arrival E (k + 1) ω
        · exact Or.inl ⟨h, h'⟩
        · exact Or.inr (not_lt.mp h')
      · rintro (⟨h, _⟩ | h)
        · exact h
        · linarith [hω k]
    · exact Set.disjoint_left.mpr fun ω (h1 : arrival E k ω ≤ s ∧ s < arrival E (k + 1) ω)
        (h2 : arrival E (k + 1) ω ≤ s) => absurd h2 (not_le.mpr h1.2)
    · exact measurableSet_le (hmS _) measurable_const
  have hk := arrival_cdf hmeas hind hlaw k s
  have hk1 := arrival_cdf hmeas hind hlaw (k + 1) s
  rw [erlangCDF_of_nonneg _ hs] at hk hk1
  rw [Finset.sum_range_succ] at hk1
  linarith

/-- **A contagem do NHPP é Poisson de média `Λ(t)`**: com `t_k = Λ⁻¹(S_k)`,
`P(t_k ≤ t < t_{k+1}) = e^{−Λ(t)} Λ(t)^k / k!` para `t ≥ 0`. -/
theorem nhpp_count_poisson {Λ : ℝ → ℝ} (hΛ : IsCompensator Λ) (hmeas : ∀ i, Measurable (E i))
    (hind : iIndepFun E P) (hlaw : ∀ i, P.map (E i) = expMeasure 1) (k : ℕ) {t : ℝ}
    (ht : 0 ≤ t) :
    P.real {ω | eventTime Λ E k ω ≤ t ∧ t < eventTime Λ E (k + 1) ω} =
      exp (-Λ t) * Λ t ^ k / k.factorial := by
  have hΛt : 0 ≤ Λ t := by have := hΛ.mono ht; rw [hΛ.zero] at this; exact this
  have hset : {ω | eventTime Λ E k ω ≤ t ∧ t < eventTime Λ E (k + 1) ω} =
      {ω | arrival E k ω ≤ Λ t ∧ Λ t < arrival E (k + 1) ω} := by
    ext ω
    simp only [mem_ofPred_eq]
    rw [eventTime_le_iff hΛ k ω ht, ← not_le, eventTime_le_iff hΛ (k + 1) ω ht, not_le]
  rw [hset, homogeneous_count_poisson hmeas hind hlaw k hΛt]

end ResidualsIndep
end MargEVT
