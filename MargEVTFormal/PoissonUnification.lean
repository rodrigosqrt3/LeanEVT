import MargEVTFormal.PBdHCore
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import Mathlib.Probability.Independence.Basic

/-!
# O processo de Poisson das excedências unifica GEV, GPD e r maiores

A dissertação usa a verossimilhança de processo de Poisson (cap. 3, Step 2, eq.
`lik_nhpp_geral`, Smith 1989, Coles 2001) e as parametrizações GEV e GPD como faces do mesmo
modelo. Este módulo prova o fato probabilístico que está por trás disso, para uma amostra
i.i.d. `X_0, X_1, …` com função de distribuição `F` no domínio de atração de uma GEV
(`F(aₙz + bₙ)ⁿ → exp(−Λ(z))`, com `Λ(z) = (1 + ξz)^(−1/ξ)` = `tail ξ z`):

**O número de excedências do nível `uₙ = aₙz + bₙ` entre as `n` primeiras observações
converge em lei para Poisson(Λ(z))** (`exceedances_poisson`):

  `P(Nₙ(z) = k) → e^{−Λ(z)} Λ(z)^k / k!`.

Desta única afirmação saem, como casos particulares:

1. **GEV** (`k = 0`): `{Nₙ(z) = 0} = {max_{i<n} X_i ≤ uₙ}` (`exceed_eq_zero_iff`), logo
   `P(Mₙ ≤ uₙ) → exp(−Λ(z))` (`max_from_poisson`).
2. **r maiores estatísticas de ordem**: `{X_(r) ≤ uₙ} = {Nₙ(z) < r}`, logo
   `P(Nₙ(z) < r) → Σ_{j<r} e^{−Λ} Λ^j / j!` (`fewer_than_r_exceedances`).
3. **GPD** (Pickands–Balkema–de Haan na linguagem de processo pontual): a intensidade
   satisfaz `Λ(z + (1 + ξz)x) = Λ(z) Λ(x)` (`tail_mul`); a razão entre os números esperados
   de excedências dos níveis `aₙ(z + (1 + ξz)x) + bₙ` e `aₙz + bₙ` converge para
   `Λ(x) = (1 + ξx)^(−1/ξ)`, a sobrevivência GPD (`intensity_ratio`).

Passos da prova: (i) a contagem de excedências de um nível fixo é binomial (`exceed_law`, por
indução, usando que `(X_0, …, X_{n−1})` é independente de `X_n`); (ii) `n(1 − F(uₙ)) → Λ(z)`
(`PBdHCore.n_tail`); (iii) a lei dos eventos raros do Mathlib
(`tendsto_choose_mul_pow_of_tendsto_mul_atTop`).

**Complementos e lacunas:** a independência assintótica das contagens em blocos de tempo
disjuntos está em `PoissonBlocks`, e em retângulos (blocos de tempo × faixas de nível) em
`PoissonLevels`. O teorema de mudança de tempo usado nos resíduos está em `ResidualsIndep`, com
as contagens marginais de Poisson em `PoissonCount`. Não se constrói o processo de Poisson como
medida aleatória em `[0,1] × ℝ`, nem se prova a convergência do processo pontual na topologia
vaga (regiões gerais).
-/

open MeasureTheory ProbabilityTheory Filter Topology Real Finset
open MargEVTFormal.PBdH

namespace MargEVT
namespace PoissonUnification

/-! ### Probabilidades binomiais -/

/-- Probabilidade binomial `C(n,k) p^k (1 − p)^(n−k)`. -/
noncomputable def binom (p : ℝ) (n k : ℕ) : ℝ := n.choose k * p ^ k * (1 - p) ^ (n - k)

lemma binom_zero_zero (p : ℝ) : binom p 0 0 = 1 := by simp [binom]

lemma binom_zero_succ (p : ℝ) (k : ℕ) : binom p 0 (k + 1) = 0 := by simp [binom]

lemma binom_succ_zero (p : ℝ) (n : ℕ) : binom p (n + 1) 0 = binom p n 0 * (1 - p) := by
  simp [binom, pow_succ]

/-- Relação de Pascal para as probabilidades binomiais. -/
lemma binom_succ_succ (p : ℝ) (n j : ℕ) :
    binom p (n + 1) (j + 1) = binom p n (j + 1) * (1 - p) + binom p n j * p := by
  unfold binom
  rcases lt_trichotomy j n with h | rfl | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [Nat.choose_succ_succ]
    have e1 : j + m + 1 + 1 - (j + 1) = m + 1 := by omega
    have e2 : j + m + 1 - (j + 1) = m := by omega
    have e3 : j + m + 1 - j = m + 1 := by omega
    rw [e1, e2, e3]
    push_cast
    ring
  · rw [Nat.choose_self, Nat.choose_self, Nat.choose_succ_self, Nat.sub_self, Nat.sub_self]
    push_cast
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : n + 1 < j + 1),
      Nat.choose_eq_zero_of_lt (by omega : n < j + 1), Nat.choose_eq_zero_of_lt h]
    simp

/-! ### A contagem de excedências é binomial -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Número de excedências do nível `u` entre `X_0, …, X_{n−1}` (como número real). -/
noncomputable def exceed (X : ℕ → Ω → ℝ) (u : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ range n, if u < X i ω then 1 else 0

lemma exceed_nonneg (X : ℕ → Ω → ℝ) (u : ℝ) (n : ℕ) (ω : Ω) : 0 ≤ exceed X u n ω :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num

lemma exceed_succ (X : ℕ → Ω → ℝ) (u : ℝ) (n : ℕ) (ω : Ω) :
    exceed X u (n + 1) ω = exceed X u n ω + if u < X n ω then 1 else 0 := by
  simp only [exceed, Finset.sum_range_succ]

lemma exceed_natCast (X : ℕ → Ω → ℝ) (u : ℝ) (n : ℕ) (ω : Ω) :
    exceed X u n ω = ((∑ i ∈ range n, if u < X i ω then 1 else 0 : ℕ) : ℝ) := by
  simp only [exceed, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

lemma measurable_exceed {X : ℕ → Ω → ℝ} (hmeas : ∀ i, Measurable (X i)) (u : ℝ) (n : ℕ) :
    Measurable (exceed X u n) :=
  Finset.measurable_sum _ fun i _ =>
    Measurable.ite (measurableSet_lt measurable_const (hmeas i)) measurable_const measurable_const

lemma probReal_univ' : P.real Set.univ = 1 := by
  rw [measureReal_def, measure_univ, ENNReal.toReal_one]

/-- **A contagem de excedências de um nível fixo é binomial**: se `X_0, X_1, …` são
independentes e `P(X_i > u) = p` para todo `i`, então `P(Nₙ = k) = C(n,k) p^k (1−p)^(n−k)`. -/
theorem exceed_law {X : ℕ → Ω → ℝ} (hmeas : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    {u p : ℝ} (hp : ∀ i, P.real {ω | u < X i ω} = p) (n k : ℕ) :
    P.real {ω | exceed X u n ω = k} = binom p n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [exceed, binom_zero_zero, probReal_univ']
    | succ k =>
      rw [binom_zero_succ]
      have : {ω | exceed X u 0 ω = ((k + 1 : ℕ) : ℝ)} = ∅ := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, exceed,
          Finset.range_zero, Finset.sum_empty]
        push_cast
        intro h
        linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      rw [this, measureReal_empty]
  | succ n ih =>
    -- independência entre (X_0, …, X_{n−1}) e X_n
    have hYZ := hind.indepFun_finset (range n) {n} (by simp) hmeas
    set Y : Ω → (range n → ℝ) := fun ω i => X i ω with hY
    set Z : Ω → (({n} : Finset ℕ) → ℝ) := fun ω j => X j ω with hZ
    have indep_real : ∀ (S : Set (range n → ℝ)) (T : Set (({n} : Finset ℕ) → ℝ)),
        MeasurableSet S → MeasurableSet T →
        P.real (Y ⁻¹' S ∩ Z ⁻¹' T) = P.real (Y ⁻¹' S) * P.real (Z ⁻¹' T) := by
      intro S T hS hT
      rw [measureReal_def, measureReal_def, measureReal_def,
        (indepFun_iff_measure_inter_preimage_eq_mul.1 hYZ) S T hS hT, ENNReal.toReal_mul]
    -- o evento {N_n = c} é função de Y
    let cnt : (range n → ℝ) → ℝ := fun y => ∑ i : range n, if u < y i then 1 else 0
    have hcnt : Measurable cnt := Finset.measurable_sum _ fun i _ =>
      Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply i))
        measurable_const measurable_const
    have hE : ∀ c : ℝ, {ω | exceed X u n ω = c} = Y ⁻¹' {y | cnt y = c} := by
      intro c
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_preimage, exceed, cnt, hY]
      rw [Finset.sum_coe_sort (range n) (fun i => if u < X i ω then (1 : ℝ) else 0)]
    have hEm : ∀ c : ℝ, MeasurableSet {y : range n → ℝ | cnt y = c} := fun c =>
      measurableSet_eq_fun hcnt measurable_const
    -- o evento {X_n > u} é função de Z
    let T : Set (({n} : Finset ℕ) → ℝ) := {z | u < z ⟨n, Finset.mem_singleton_self n⟩}
    have hT : MeasurableSet T := measurableSet_lt measurable_const (measurable_pi_apply _)
    have hA : {ω | u < X n ω} = Z ⁻¹' T := rfl
    have hAc : {ω | u < X n ω}ᶜ = Z ⁻¹' Tᶜ := rfl
    have hpA : P.real (Z ⁻¹' T) = p := by rw [← hA]; exact hp n
    have hpAc : P.real (Z ⁻¹' Tᶜ) = 1 - p := by
      rw [← hAc, measureReal_compl (measurableSet_lt measurable_const (hmeas n)), hp n,
        probReal_univ']
    -- decomposição de {N_{n+1} = k}
    have hsplit : ∀ c : ℝ, {ω | exceed X u (n + 1) ω = c} =
        ({ω | exceed X u n ω = c} ∩ {ω | u < X n ω}ᶜ) ∪
          ({ω | exceed X u n ω = c - 1} ∩ {ω | u < X n ω}) := by
      intro c
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
        exceed_succ]
      by_cases h : u < X n ω
      · have e1 : (if u < X n ω then (1 : ℝ) else 0) = 1 := if_pos h
        rw [e1]
        constructor
        · intro e; exact Or.inr ⟨by linarith, h⟩
        · rintro (⟨_, h'⟩ | ⟨e, _⟩)
          · exact absurd h h'
          · linarith
      · have e1 : (if u < X n ω then (1 : ℝ) else 0) = 0 := if_neg h
        rw [e1, add_zero]
        constructor
        · intro e; exact Or.inl ⟨e, h⟩
        · rintro (⟨e, _⟩ | ⟨_, h'⟩)
          · exact e
          · exact absurd h' h
    have step : ∀ c : ℝ, P.real {ω | exceed X u (n + 1) ω = c} =
        P.real {ω | exceed X u n ω = c} * (1 - p) +
          P.real {ω | exceed X u n ω = c - 1} * p := by
      intro c
      rw [hsplit c, measureReal_union]
      · rw [hE c, hE (c - 1), hAc, hA, indep_real _ _ (hEm c) hT.compl,
          indep_real _ _ (hEm (c - 1)) hT, hpA, hpAc]
      · exact Disjoint.mono Set.inter_subset_right Set.inter_subset_right disjoint_compl_left
      · exact (measurableSet_eq_fun (measurable_exceed hmeas u n) measurable_const).inter
          (measurableSet_lt measurable_const (hmeas n))
    rw [step]
    cases k with
    | zero =>
      have hempty : {ω | exceed X u n ω = ((0 : ℕ) : ℝ) - 1} = ∅ := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, Nat.cast_zero]
        intro h
        linarith [exceed_nonneg X u n ω]
      rw [hempty, measureReal_empty, ih 0, binom_succ_zero]
      ring
    | succ j =>
      have hj : ((j + 1 : ℕ) : ℝ) - 1 = (j : ℝ) := by push_cast; ring
      rw [hj, ih (j + 1), ih j, binom_succ_succ]

/-! ### Limite de Poisson das excedências -/

/-- **Excedências de um domínio de atração formam, no limite, uma contagem de Poisson**:
`P(Nₙ(z) = k) → e^{−Λ(z)} Λ(z)^k / k!`, com `Λ(z) = (1 + ξz)^(−1/ξ)`. -/
theorem exceedances_poisson {X : ℕ → Ω → ℝ} (hmeas : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) {F : ℝ → ℝ} (hF : ∀ i x, P.real {ω | X i ω ≤ x} = F x)
    {a b : ℕ → ℝ} {ξ z : ℝ}
    (hconv : Tendsto (fun n => F (a n * z + b n) ^ n) atTop (𝓝 (exp (-tail ξ z)))) (k : ℕ) :
    Tendsto (fun n => P.real {ω | exceed X (a n * z + b n) n ω = k}) atTop
      (𝓝 (exp (-tail ξ z) * tail ξ z ^ k / k.factorial)) := by
  have hF0 : ∀ x, 0 ≤ F x := fun x => by rw [← hF 0 x]; exact measureReal_nonneg
  have hF1 : ∀ x, F x ≤ 1 := fun x => by
    rw [← hF 0 x, ← probReal_univ' (P := P)]
    exact measureReal_mono (Set.subset_univ _)
  have hexc : ∀ i u, P.real {ω | u < X i ω} = 1 - F u := by
    intro i u
    have e : {ω | u < X i ω} = {ω | X i ω ≤ u}ᶜ := by ext ω; simp
    rw [e, measureReal_compl (measurableSet_le (hmeas i) measurable_const), hF i u,
      probReal_univ']
  have hlaw : ∀ n, P.real {ω | exceed X (a n * z + b n) n ω = k} =
      binom (1 - F (a n * z + b n)) n k := fun n =>
    exceed_law hmeas hind (hexc · _) n k
  simp_rw [hlaw]
  have hr := n_tail (p := fun n => F (a n * z + b n)) (fun n => hF0 _) (fun n => hF1 _) hconv
  exact tendsto_choose_mul_pow_of_tendsto_mul_atTop (p := fun n => 1 - F (a n * z + b n)) k hr

/-! ### Caso `k = 0`: a GEV -/

lemma exceed_eq_zero_iff (X : ℕ → Ω → ℝ) (u : ℝ) (n : ℕ) (ω : Ω) :
    exceed X u n ω = 0 ↔ ∀ i < n, X i ω ≤ u := by
  unfold exceed
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by split_ifs <;> norm_num)]
  simp only [Finset.mem_range, ite_eq_right_iff, one_ne_zero, imp_false, not_lt]

/-- **A GEV como probabilidade de nenhuma excedência**: `P(max_{i<n} X_i ≤ uₙ) → e^{−Λ(z)}`. -/
theorem max_from_poisson {X : ℕ → Ω → ℝ} (hmeas : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) {F : ℝ → ℝ} (hF : ∀ i x, P.real {ω | X i ω ≤ x} = F x)
    {a b : ℕ → ℝ} {ξ z : ℝ}
    (hconv : Tendsto (fun n => F (a n * z + b n) ^ n) atTop (𝓝 (exp (-tail ξ z)))) :
    Tendsto (fun n => P.real {ω | ∀ i < n, X i ω ≤ a n * z + b n}) atTop
      (𝓝 (exp (-tail ξ z))) := by
  have h := exceedances_poisson hmeas hind hF hconv 0
  simp only [Nat.cast_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one] at h
  refine h.congr fun n => ?_
  congr 1
  ext ω
  exact exceed_eq_zero_iff X _ n ω

/-! ### Menos de `r` excedências: as r maiores estatísticas de ordem -/

/-- **Lei-limite da r-ésima maior observação**: `{X_(r) ≤ uₙ} = {Nₙ(z) < r}` e
`P(Nₙ(z) < r) → Σ_{j<r} e^{−Λ(z)} Λ(z)^j / j!`. -/
theorem fewer_than_r_exceedances {X : ℕ → Ω → ℝ} (hmeas : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) {F : ℝ → ℝ} (hF : ∀ i x, P.real {ω | X i ω ≤ x} = F x)
    {a b : ℕ → ℝ} {ξ z : ℝ}
    (hconv : Tendsto (fun n => F (a n * z + b n) ^ n) atTop (𝓝 (exp (-tail ξ z)))) (r : ℕ) :
    Tendsto (fun n => P.real {ω | exceed X (a n * z + b n) n ω < r}) atTop
      (𝓝 (∑ j ∈ range r, exp (-tail ξ z) * tail ξ z ^ j / j.factorial)) := by
  have hset : ∀ n, {ω | exceed X (a n * z + b n) n ω < r} =
      ⋃ j ∈ range r, {ω | exceed X (a n * z + b n) n ω = j} := by
    intro n
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · intro h
      rw [exceed_natCast] at h ⊢
      exact ⟨_, by exact_mod_cast h, rfl⟩
    · rintro ⟨j, hj, e⟩
      rw [e]
      exact_mod_cast hj
  have hsum : ∀ n, P.real {ω | exceed X (a n * z + b n) n ω < r} =
      ∑ j ∈ range r, P.real {ω | exceed X (a n * z + b n) n ω = j} := by
    intro n
    rw [hset n, measureReal_biUnion_finset]
    · intro i _ j _ hij
      refine Set.disjoint_left.2 fun ω h1 h2 => hij ?_
      have e1 : exceed X (a n * z + b n) n ω = i := h1
      have e2 : exceed X (a n * z + b n) n ω = j := h2
      exact_mod_cast e1.symm.trans e2
    · exact fun j _ => measurableSet_eq_fun (measurable_exceed hmeas _ n) measurable_const
  simp_rw [hsum]
  exact tendsto_finsetSum _ fun j _ => exceedances_poisson hmeas hind hF hconv j

/-! ### A GPD como propriedade da intensidade -/

/-- **Estabilidade da intensidade** `Λ(z) = (1 + ξz)^(−1/ξ)`:
`Λ(z + (1 + ξz)x) = Λ(z) Λ(x)`. Os pontos acima de `z`, reescalados por `1 + ξz`, têm de novo
intensidade `Λ`: é a GPD. -/
theorem tail_mul {ξ z x : ℝ} (hz : 0 < 1 + ξ * z) (hx : 0 < 1 + ξ * x) :
    tail ξ (z + (1 + ξ * z) * x) = tail ξ z * tail ξ x := by
  by_cases hξ : ξ = 0
  · simp only [tail, if_pos hξ]
    subst hξ
    rw [← exp_add]
    congr 1
    ring
  · simp only [tail, if_neg hξ]
    rw [show 1 + ξ * (z + (1 + ξ * z) * x) = (1 + ξ * z) * (1 + ξ * x) by ring,
      Real.mul_rpow hz.le hx.le]

/-- **Pickands–Balkema–de Haan na linguagem do processo de Poisson**: a razão entre os números
esperados de excedências dos níveis `aₙ(z + (1 + ξz)x) + bₙ` e `aₙz + bₙ` converge para a
sobrevivência GPD `(1 + ξx)^(−1/ξ)`. -/
theorem intensity_ratio {F : ℝ → ℝ} (hF0 : ∀ x, 0 ≤ F x) (hF1 : ∀ x, F x ≤ 1)
    {a b : ℕ → ℝ} {ξ : ℝ}
    (hconv : ∀ z, 0 < 1 + ξ * z →
      Tendsto (fun n => F (a n * z + b n) ^ n) atTop (𝓝 (exp (-tail ξ z))))
    {z x : ℝ} (hz : 0 < 1 + ξ * z) (hx : 0 < 1 + ξ * x) :
    Tendsto (fun n : ℕ => ((n : ℝ) * (1 - F (a n * (z + (1 + ξ * z) * x) + b n))) /
      ((n : ℝ) * (1 - F (a n * z + b n)))) atTop (𝓝 (tail ξ x)) := by
  have hz' : 0 < 1 + ξ * (z + (1 + ξ * z) * x) := by
    rw [show 1 + ξ * (z + (1 + ξ * z) * x) = (1 + ξ * z) * (1 + ξ * x) by ring]
    positivity
  have h1 := n_tail (p := fun n => F (a n * (z + (1 + ξ * z) * x) + b n))
    (fun n => hF0 _) (fun n => hF1 _) (hconv _ hz')
  have h2 := n_tail (p := fun n => F (a n * z + b n)) (fun n => hF0 _) (fun n => hF1 _)
    (hconv _ hz)
  have h := h1.div h2 (tail_pos hz).ne'
  rwa [tail_mul hz hx, mul_div_cancel_left₀ _ (tail_pos hz).ne'] at h

end PoissonUnification
end MargEVT
