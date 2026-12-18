import MargEVTFormal.PoissonBlocks

/-!
# Excedências em faixas de nível disjuntas: Poisson independentes no limite

Complementa `PoissonBlocks.lean` (blocos de tempo disjuntos) com a outra direção do plano
tempo × nível. Para dois conjuntos disjuntos de valores `A`, `B` (por exemplo, as faixas
`(u₂, ∞)` e `(u₁, u₂]`), as contagens `(N_A, N_B)` entre `n` observações i.i.d. têm **lei
trinomial** (`joint_law`), e, se `n·P(X ∈ A) → α` e `n·P(X ∈ B) → β`, convergem conjuntamente
para duas Poisson **independentes** de médias `α` e `β` (`tri_tendsto`).

Aplicado aos níveis `uᵢ = aₙzᵢ + bₙ` de um domínio de atração (`levels_poisson`): as excedências
acima de `u₂` e entre `u₁` e `u₂` convergem para Poisson independentes de médias `Λ(z₂)` e
`Λ(z₁) − Λ(z₂)`, com `Λ(z) = (1 + ξz)^(−1/ξ)` — a medida de intensidade do processo pontual
limite. Junto com `blocks_poisson`, isso dá a estrutura de Poisson em retângulos do plano.

**Não formalizado:** a convergência como medida aleatória e regiões gerais.
-/

open Filter Topology MeasureTheory ProbabilityTheory Finset Real
open MargEVTFormal.PBdH

namespace MargEVT
namespace PoissonUnification

/-! ### Binomial generalizado e trinomial -/

/-- `C(n,k) p^k r^(n−k)`. -/
noncomputable def gbinom (p r : ℝ) (n k : ℕ) : ℝ := n.choose k * p ^ k * r ^ (n - k)

lemma gbinom_succ_succ (p r : ℝ) (n j : ℕ) :
    gbinom p r (n + 1) (j + 1) = gbinom p r n (j + 1) * r + gbinom p r n j * p := by
  unfold gbinom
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

/-- Probabilidade trinomial `n!/(j! k! (n−j−k)!) p^j q^k (1−p−q)^(n−j−k)`. -/
noncomputable def tri (p q : ℝ) (n j k : ℕ) : ℝ :=
  n.choose j * p ^ j * gbinom q (1 - p - q) (n - j) k

lemma tri_zero_left (p q : ℝ) (n k : ℕ) : tri p q n 0 k = gbinom q (1 - p - q) n k := by
  simp [tri]

lemma tri_zero_right (p q : ℝ) (n j : ℕ) : tri p q n j 0 = gbinom p (1 - p - q) n j := by
  simp [tri, gbinom]

lemma tri_succ_zero_zero (p q : ℝ) (n : ℕ) :
    tri p q (n + 1) 0 0 = tri p q n 0 0 * (1 - p - q) := by
  simp [tri, gbinom, pow_succ]

lemma tri_succ_succ_zero (p q : ℝ) (n j : ℕ) :
    tri p q (n + 1) (j + 1) 0 = tri p q n (j + 1) 0 * (1 - p - q) + tri p q n j 0 * p := by
  rw [tri_zero_right, tri_zero_right, tri_zero_right, gbinom_succ_succ]

lemma tri_succ_zero_succ (p q : ℝ) (n k : ℕ) :
    tri p q (n + 1) 0 (k + 1) = tri p q n 0 (k + 1) * (1 - p - q) + tri p q n 0 k * q := by
  rw [tri_zero_left, tri_zero_left, tri_zero_left, gbinom_succ_succ]

lemma tri_succ_succ_succ (p q : ℝ) (n j k : ℕ) :
    tri p q (n + 1) (j + 1) (k + 1) = tri p q n (j + 1) (k + 1) * (1 - p - q) +
      tri p q n j (k + 1) * p + tri p q n (j + 1) k * q := by
  unfold tri
  rcases lt_or_ge j n with h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
    have e1 : j + m + 1 + 1 - (j + 1) = m + 1 := by omega
    have e2 : j + m + 1 - (j + 1) = m := by omega
    have e3 : j + m + 1 - j = m + 1 := by omega
    rw [e1, e2, e3, Nat.choose_succ_succ (j + m + 1) j, gbinom_succ_succ q (1 - p - q) m k]
    push_cast
    ring
  · have e1 : n + 1 - (j + 1) = 0 := by omega
    have e3 : n - j = 0 := by omega
    rw [e1, e3, Nat.choose_eq_zero_of_lt (by omega : n < j + 1)]
    simp [gbinom]

/-! ### Lei conjunta das contagens em dois conjuntos disjuntos -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Número de `i < n` com `X_i ∈ s` (como número real). -/
noncomputable def countIn (X : ℕ → Ω → ℝ) (s : Set ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ range n, s.indicator (fun _ => (1 : ℝ)) (X i ω)

/-- O evento `{N_A = c, N_B = d}`. -/
def ev (X : ℕ → Ω → ℝ) (A B : Set ℝ) (n : ℕ) (c d : ℝ) : Set Ω :=
  {ω | countIn X A n ω = c ∧ countIn X B n ω = d}

lemma countIn_succ (X : ℕ → Ω → ℝ) (s : Set ℝ) (n : ℕ) (ω : Ω) :
    countIn X s (n + 1) ω = countIn X s n ω + s.indicator (fun _ => (1 : ℝ)) (X n ω) := by
  simp only [countIn, Finset.sum_range_succ]

lemma countIn_nonneg (X : ℕ → Ω → ℝ) (s : Set ℝ) (n : ℕ) (ω : Ω) : 0 ≤ countIn X s n ω :=
  Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

omit [IsProbabilityMeasure P] in
lemma measurable_countIn_sig {X : ℕ → Ω → ℝ} {s : Set ℝ} (hs : MeasurableSet s) (n : ℕ) :
    Measurable[sig X {i | i < n}] (countIn X s n) := by
  unfold countIn
  exact Finset.measurable_sum _ fun i hi =>
    (measurable_const.indicator hs).comp
      (measurable_of_mem_sig (show i < n from Finset.mem_range.mp hi))

omit [IsProbabilityMeasure P] in
lemma sig_le {X : ℕ → Ω → ℝ} (hmeas : ∀ i, Measurable (X i)) (S : Set ℕ) :
    sig X S ≤ ‹MeasurableSpace Ω› :=
  iSup₂_le fun i _ => (hmeas i).comap_le

omit [IsProbabilityMeasure P] in
lemma measurableSet_ev_sig {X : ℕ → Ω → ℝ} {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (n : ℕ) (c d : ℝ) :
    MeasurableSet[sig X {i | i < n}] (ev X A B n c d) :=
  (measurableSet_eq_fun (measurable_countIn_sig hA n) measurable_const).inter
    (measurableSet_eq_fun (measurable_countIn_sig hB n) measurable_const)

/-- **Lei trinomial** das contagens em dois conjuntos disjuntos. -/
theorem joint_law {X : ℕ → Ω → ℝ} (hmeas : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B)
    {p q : ℝ} (hp : ∀ i, P.real (X i ⁻¹' A) = p) (hq : ∀ i, P.real (X i ⁻¹' B) = q)
    (n j k : ℕ) :
    P.real (ev X A B n j k) = tri p q n j k := by
  induction n generalizing j k with
  | zero =>
    have h0 : ∀ ω, countIn X A 0 ω = 0 ∧ countIn X B 0 ω = 0 := fun ω => by simp [countIn]
    rcases j with _ | j
    · rcases k with _ | k
      · have : ev X A B 0 ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) = Set.univ := by
          ext ω; simp [ev, h0 ω]
        rw [this, probReal_univ']
        simp [tri, gbinom]
      · have : ev X A B 0 ((0 : ℕ) : ℝ) ((k + 1 : ℕ) : ℝ) = ∅ := by
          ext ω
          simp only [ev, h0 ω, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro _ h
          exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k) h.symm
        rw [this, measureReal_empty]
        simp [tri, gbinom]
    · have : ev X A B 0 ((j + 1 : ℕ) : ℝ) (k : ℝ) = ∅ := by
        ext ω
        simp only [ev, h0 ω, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro h
        exact absurd h.symm (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))
      rw [this, measureReal_empty]
      simp [tri]
  | succ n ih =>
    have hdisj : Disjoint {i : ℕ | i < n} {n} :=
      Set.disjoint_left.mpr fun i (h1 : i < n) h2 => by
        rw [Set.mem_singleton_iff] at h2
        omega
    have hXn : Measurable[sig X {n}] (X n) := measurable_of_mem_sig (Set.mem_singleton n)
    have hsA : MeasurableSet[sig X {n}] (X n ⁻¹' A) := hXn hA
    have hsB : MeasurableSet[sig X {n}] (X n ⁻¹' B) := hXn hB
    have hsC : MeasurableSet[sig X {n}] (X n ⁻¹' (A ∪ B)ᶜ) := hXn (hA.union hB).compl
    have hpC : P.real (X n ⁻¹' (A ∪ B)ᶜ) = 1 - p - q := by
      rw [Set.preimage_compl, measureReal_compl ((hmeas n) (hA.union hB)), probReal_univ',
        Set.preimage_union, measureReal_union (hAB.preimage (X n)) ((hmeas n) hB), hp, hq]
      ring
    have step : ∀ c d : ℝ, P.real (ev X A B (n + 1) c d) =
        P.real (ev X A B n c d) * (1 - p - q) + P.real (ev X A B n (c - 1) d) * p +
          P.real (ev X A B n c (d - 1)) * q := by
      intro c d
      have hset : ev X A B (n + 1) c d =
          (ev X A B n c d ∩ X n ⁻¹' (A ∪ B)ᶜ ∪ ev X A B n (c - 1) d ∩ X n ⁻¹' A) ∪
            ev X A B n c (d - 1) ∩ X n ⁻¹' B := by
        ext ω
        simp only [ev, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_compl_iff, countIn_succ]
        by_cases ha : X n ω ∈ A
        · have hb : X n ω ∉ B := Set.disjoint_left.mp hAB ha
          rw [Set.indicator_of_mem ha, Set.indicator_of_notMem hb]
          constructor
          · rintro ⟨h1, h2⟩
            exact Or.inl (Or.inr ⟨⟨by linarith, by linarith⟩, ha⟩)
          · rintro ((⟨_, h⟩ | ⟨⟨h1, h2⟩, _⟩) | ⟨_, h⟩)
            · exact absurd (Or.inl ha) h
            · exact ⟨by linarith, by linarith⟩
            · exact absurd h hb
        · by_cases hb : X n ω ∈ B
          · rw [Set.indicator_of_notMem ha, Set.indicator_of_mem hb]
            constructor
            · rintro ⟨h1, h2⟩
              exact Or.inr ⟨⟨by linarith, by linarith⟩, hb⟩
            · rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨⟨h1, h2⟩, _⟩)
              · exact absurd (Or.inr hb) h
              · exact absurd h ha
              · exact ⟨by linarith, by linarith⟩
          · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem hb]
            constructor
            · rintro ⟨h1, h2⟩
              exact Or.inl (Or.inl ⟨⟨by linarith, by linarith⟩, fun h => h.elim ha hb⟩)
            · rintro ((⟨⟨h1, h2⟩, _⟩ | ⟨_, h⟩) | ⟨_, h⟩)
              · exact ⟨by linarith, by linarith⟩
              · exact absurd h ha
              · exact absurd h hb
      have dCA : Disjoint (X n ⁻¹' (A ∪ B)ᶜ) (X n ⁻¹' A) :=
        ((disjoint_compl_left (a := A ∪ B)).mono_right Set.subset_union_left).preimage (X n)
      have dCB : Disjoint (X n ⁻¹' (A ∪ B)ᶜ) (X n ⁻¹' B) :=
        ((disjoint_compl_left (a := A ∪ B)).mono_right Set.subset_union_right).preimage (X n)
      have dAB : Disjoint (X n ⁻¹' A) (X n ⁻¹' B) := hAB.preimage (X n)
      have d12 : Disjoint (ev X A B n c d ∩ X n ⁻¹' (A ∪ B)ᶜ)
          (ev X A B n (c - 1) d ∩ X n ⁻¹' A) :=
        dCA.mono Set.inter_subset_right Set.inter_subset_right
      have d123 : Disjoint (ev X A B n c d ∩ X n ⁻¹' (A ∪ B)ᶜ ∪ ev X A B n (c - 1) d ∩ X n ⁻¹' A)
          (ev X A B n c (d - 1) ∩ X n ⁻¹' B) :=
        Disjoint.union_left (dCB.mono Set.inter_subset_right Set.inter_subset_right)
          (dAB.mono Set.inter_subset_right Set.inter_subset_right)
      have hS2 : MeasurableSet (ev X A B n (c - 1) d ∩ X n ⁻¹' A) :=
        (sig_le hmeas _ _ (measurableSet_ev_sig hA hB n _ _)).inter ((hmeas n) hA)
      have hS3 : MeasurableSet (ev X A B n c (d - 1) ∩ X n ⁻¹' B) :=
        (sig_le hmeas _ _ (measurableSet_ev_sig hA hB n _ _)).inter ((hmeas n) hB)
      rw [hset, measureReal_union d123 hS3, measureReal_union d12 hS2,
        indep_sig hmeas hind hdisj (measurableSet_ev_sig hA hB n _ _) hsC,
        indep_sig hmeas hind hdisj (measurableSet_ev_sig hA hB n _ _) hsA,
        indep_sig hmeas hind hdisj (measurableSet_ev_sig hA hB n _ _) hsB, hpC, hp, hq]
    have hempty1 : ∀ d, P.real (ev X A B n (((0 : ℕ) : ℝ) - 1) d) = 0 := by
      intro d
      have : ev X A B n (((0 : ℕ) : ℝ) - 1) d = ∅ := by
        ext ω
        simp only [ev, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
          Nat.cast_zero]
        intro h
        linarith [countIn_nonneg X A n ω]
      rw [this, measureReal_empty]
    have hempty2 : ∀ c, P.real (ev X A B n c (((0 : ℕ) : ℝ) - 1)) = 0 := by
      intro c
      have : ev X A B n c (((0 : ℕ) : ℝ) - 1) = ∅ := by
        ext ω
        simp only [ev, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
          Nat.cast_zero]
        intro _ h
        linarith [countIn_nonneg X B n ω]
      rw [this, measureReal_empty]
    rw [step]
    rcases j with _ | j <;> rcases k with _ | k
    · rw [hempty1, hempty2, ih 0 0, tri_succ_zero_zero]
      ring
    · have hk : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
      rw [hempty1, hk, ih 0 (k + 1), ih 0 k, tri_succ_zero_succ]
      ring
    · have hj : ((j + 1 : ℕ) : ℝ) - 1 = (j : ℝ) := by push_cast; ring
      rw [hempty2, hj, ih (j + 1) 0, ih j 0, tri_succ_succ_zero]
      ring
    · have hj : ((j + 1 : ℕ) : ℝ) - 1 = (j : ℝ) := by push_cast; ring
      have hk : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
      rw [hj, hk, ih (j + 1) (k + 1), ih j (k + 1), ih (j + 1) k, tri_succ_succ_succ]

/-! ### Limite: duas Poisson independentes -/

/-- **Limite trinomial → Poisson ⊗ Poisson**: se `n pₙ → α` e `n qₙ → β`, então
`tri(pₙ, qₙ, n, j, k) → (e^{−α} α^j / j!) (e^{−β} β^k / k!)`. -/
theorem tri_tendsto {p q : ℕ → ℝ} {α β : ℝ} (hp : Tendsto (fun n => n * p n) atTop (𝓝 α))
    (hq : Tendsto (fun n => n * q n) atTop (𝓝 β)) (j k : ℕ) :
    Tendsto (fun n => tri (p n) (q n) n j k) atTop
      (𝓝 ((exp (-α) * α ^ j / j.factorial) * (exp (-β) * β ^ k / k.factorial))) := by
  have h1 : Tendsto (fun n : ℕ => (n.choose j : ℝ) * p n ^ j) atTop
      (𝓝 (α ^ j / j.factorial)) := tendsto_choose_mul_pow_atTop j hp
  have hp0 : Tendsto p atTop (𝓝 0) := tendsto_zero_of_tendsto_mul_atTop hp
  have hq0 : Tendsto q atTop (𝓝 0) := tendsto_zero_of_tendsto_mul_atTop hq
  have hq' : Tendsto (fun m : ℕ => (m : ℝ) * q (m + j)) atTop (𝓝 β) := by
    have hcomp : Tendsto (fun m : ℕ => ((m + j : ℕ) : ℝ) * q (m + j)) atTop (𝓝 β) :=
      hq.comp (tendsto_add_atTop_nat j)
    have hsmall : Tendsto (fun m : ℕ => (j : ℝ) * q (m + j)) atTop (𝓝 0) := by
      have := (hq0.comp (tendsto_add_atTop_nat j)).const_mul (j : ℝ)
      rwa [mul_zero] at this
    have := hcomp.sub hsmall
    rw [sub_zero] at this
    refine this.congr fun m => ?_
    push_cast
    ring
  have h2' : Tendsto (fun m : ℕ => (m.choose k : ℝ) * q (m + j) ^ k) atTop
      (𝓝 (β ^ k / k.factorial)) := tendsto_choose_mul_pow_atTop (p := fun m => q (m + j)) k hq'
  have h2 : Tendsto (fun n : ℕ => ((n - j).choose k : ℝ) * q n ^ k) atTop
      (𝓝 (β ^ k / k.factorial)) := by
    have := h2'.comp (tendsto_sub_atTop_nat j)
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop j] with n hn
    simp only [Function.comp_apply, Nat.sub_add_cancel hn]
  have hs : Tendsto (fun n : ℕ => (n : ℝ) * (p n + q n)) atTop (𝓝 (α + β)) := by
    refine (hp.add hq).congr fun n => ?_
    ring
  have h3a : Tendsto (fun n : ℕ => (1 - (p n + q n)) ^ n) atTop (𝓝 (exp (-(α + β)))) := by
    have := tendsto_choose_mul_pow_of_tendsto_mul_atTop (p := fun n => p n + q n) 0 hs
    simpa using this
  have hs0 : Tendsto (fun n => p n + q n) atTop (𝓝 0) := by
    have := hp0.add hq0
    rwa [add_zero] at this
  have h3b : Tendsto (fun n : ℕ => (1 - (p n + q n)) ^ (j + k)) atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => (1 - (p n + q n)) ^ (j + k)) atTop (𝓝 ((1 - 0) ^ (j + k))) :=
      (tendsto_const_nhds.sub hs0).pow (j + k)
    simpa using this
  have h3 : Tendsto (fun n : ℕ => (1 - p n - q n) ^ (n - j - k)) atTop
      (𝓝 (exp (-(α + β)))) := by
    have := h3a.div h3b one_ne_zero
    rw [div_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop (j + k), h3b.eventually_ne one_ne_zero] with n hn hne
    rw [Pi.div_apply, div_eq_iff hne, sub_sub, ← pow_add, show n - j - k + (j + k) = n by omega]
  have hlim : α ^ j / j.factorial * (β ^ k / k.factorial) * exp (-(α + β)) =
      (exp (-α) * α ^ j / j.factorial) * (exp (-β) * β ^ k / k.factorial) := by
    rw [neg_add, Real.exp_add]
    ring
  rw [← hlim]
  refine ((h1.mul h2).mul h3).congr fun n => ?_
  simp only [tri, gbinom]
  ring

/-- **Faixas de nível de um domínio de atração**: as excedências acima de `u₂ = aₙz₂ + bₙ` e
entre `u₁ = aₙz₁ + bₙ` e `u₂` convergem conjuntamente para Poisson independentes de médias
`Λ(z₂)` e `Λ(z₁) − Λ(z₂)`. -/
theorem levels_poisson {X : ℕ → Ω → ℝ} (hmeas : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) {F : ℝ → ℝ} (hF : ∀ i x, P.real {ω | X i ω ≤ x} = F x)
    {a b : ℕ → ℝ} {ξ z₁ z₂ : ℝ} (hle : ∀ n, a n * z₁ + b n ≤ a n * z₂ + b n)
    (hconv₁ : Tendsto (fun n => F (a n * z₁ + b n) ^ n) atTop (𝓝 (exp (-tail ξ z₁))))
    (hconv₂ : Tendsto (fun n => F (a n * z₂ + b n) ^ n) atTop (𝓝 (exp (-tail ξ z₂))))
    (j k : ℕ) :
    Tendsto (fun n => P.real (ev X (Set.Ioi (a n * z₂ + b n))
        (Set.Ioc (a n * z₁ + b n) (a n * z₂ + b n)) n j k)) atTop
      (𝓝 ((exp (-tail ξ z₂) * tail ξ z₂ ^ j / j.factorial) *
        (exp (-(tail ξ z₁ - tail ξ z₂)) * (tail ξ z₁ - tail ξ z₂) ^ k / k.factorial))) := by
  have hF0 : ∀ x, 0 ≤ F x := fun x => by rw [← hF 0 x]; exact measureReal_nonneg
  have hF1 : ∀ x, F x ≤ 1 := fun x => by
    rw [← hF 0 x, ← probReal_univ' (P := P)]
    exact measureReal_mono (Set.subset_univ _)
  have hpA : ∀ i u, P.real (X i ⁻¹' Set.Ioi u) = 1 - F u := by
    intro i u
    have e : X i ⁻¹' Set.Ioi u = {ω | X i ω ≤ u}ᶜ := by ext ω; simp
    rw [e, measureReal_compl (measurableSet_le (hmeas i) measurable_const), hF i u,
      probReal_univ']
  have hpB : ∀ i u v, u ≤ v → P.real (X i ⁻¹' Set.Ioc u v) = F v - F u := by
    intro i u v huv
    have e : X i ⁻¹' Set.Ioc u v = {ω | X i ω ≤ v} \ {ω | X i ω ≤ u} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_sdiff, Set.mem_ofPred_eq, not_le]
      tauto
    have hsub : {ω | X i ω ≤ u} ⊆ {ω | X i ω ≤ v} := fun ω (h : X i ω ≤ u) =>
      show X i ω ≤ v from h.trans huv
    rw [e, measureReal_sdiff hsub (measurableSet_le (hmeas i) measurable_const)
      (measure_ne_top _ _), hF i v, hF i u]
  have hlaw : ∀ n, P.real (ev X (Set.Ioi (a n * z₂ + b n))
      (Set.Ioc (a n * z₁ + b n) (a n * z₂ + b n)) n j k) =
      tri (1 - F (a n * z₂ + b n)) (F (a n * z₂ + b n) - F (a n * z₁ + b n)) n j k := fun n =>
    joint_law hmeas hind measurableSet_Ioi measurableSet_Ioc
      (Set.disjoint_left.mpr fun x (hx : _ < x) (hx' : x ∈ Set.Ioc _ _) =>
        absurd hx'.2 (not_le.mpr hx))
      (fun i => hpA i _) (fun i => hpB i _ _ (hle n)) n j k
  simp_rw [hlaw]
  have h1 := n_tail (p := fun n => F (a n * z₁ + b n)) (fun n => hF0 _) (fun n => hF1 _) hconv₁
  have h2 := n_tail (p := fun n => F (a n * z₂ + b n)) (fun n => hF0 _) (fun n => hF1 _) hconv₂
  have hq : Tendsto (fun n : ℕ => (n : ℝ) * (F (a n * z₂ + b n) - F (a n * z₁ + b n))) atTop
      (𝓝 (tail ξ z₁ - tail ξ z₂)) := by
    refine (h1.sub h2).congr fun n => ?_
    ring
  exact tri_tendsto h2 hq j k

/-! ### Retângulos do plano tempo × nível -/

omit [IsProbabilityMeasure P] in
lemma measurable_countIn_shift_sig {X : ℕ → Ω → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (t n : ℕ) {S : Set ℕ} (hS : ∀ i < n, t + i ∈ S) :
    Measurable[sig X S] (countIn (fun i => X (t + i)) s n) := by
  unfold countIn
  exact Finset.measurable_sum _ fun i hi =>
    (measurable_const.indicator hs).comp (measurable_of_mem_sig (hS i (Finset.mem_range.mp hi)))

/-- **Grade de retângulos**: para `K` blocos de tempo `{jn, …, jn + n − 1}` e duas faixas de
valores disjuntas `Aₙ`, `Bₙ` com `n P(X ∈ Aₙ) → α` e `n P(X ∈ Bₙ) → β`, as `2K` contagens
convergem conjuntamente para `2K` variáveis de Poisson independentes (médias `α` e `β`). São as
leis finito-dimensionais do processo de Poisson limite sobre a grade. -/
theorem rectangles_poisson {X : ℕ → Ω → ℝ} (hmeas : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) {A B : ℕ → Set ℝ} (hA : ∀ n, MeasurableSet (A n))
    (hB : ∀ n, MeasurableSet (B n)) (hAB : ∀ n, Disjoint (A n) (B n)) {p q : ℕ → ℝ}
    (hpA : ∀ n i, P.real (X i ⁻¹' A n) = p n) (hqB : ∀ n i, P.real (X i ⁻¹' B n) = q n)
    {α β : ℝ} (hp : Tendsto (fun n => n * p n) atTop (𝓝 α))
    (hq : Tendsto (fun n => n * q n) atTop (𝓝 β)) (K : ℕ) (ks ls : ℕ → ℕ) :
    Tendsto (fun n => P.real {ω | ∀ j < K,
        countIn (fun i => X (j * n + i)) (A n) n ω = ks j ∧
          countIn (fun i => X (j * n + i)) (B n) n ω = ls j}) atTop
      (𝓝 (∏ j ∈ range K, (exp (-α) * α ^ ks j / (ks j).factorial) *
        (exp (-β) * β ^ ls j / (ls j).factorial))) := by
  have hlaw : ∀ s n k l : ℕ,
      P.real (ev (fun i => X (s + i)) (A n) (B n) n k l) = tri (p n) (q n) n k l :=
    fun s n k l => joint_law (fun i => hmeas (s + i)) (hind.precomp (add_right_injective s))
      (hA n) (hB n) (hAB n) (fun i => hpA n (s + i)) (fun i => hqB n (s + i)) n k l
  induction K with
  | zero =>
    have huniv : ∀ n : ℕ, {ω | ∀ j < 0,
        countIn (fun i => X (j * n + i)) (A n) n ω = ks j ∧
          countIn (fun i => X (j * n + i)) (B n) n ω = ls j} = Set.univ := fun n => by
      ext ω; simp
    simp_rw [huniv, probReal_univ', Finset.range_zero, Finset.prod_empty]
    exact tendsto_const_nhds
  | succ K ih =>
    have hsplit : ∀ n : ℕ, P.real {ω | ∀ j < K + 1,
        countIn (fun i => X (j * n + i)) (A n) n ω = ks j ∧
          countIn (fun i => X (j * n + i)) (B n) n ω = ls j} =
        P.real {ω | ∀ j < K, countIn (fun i => X (j * n + i)) (A n) n ω = ks j ∧
          countIn (fun i => X (j * n + i)) (B n) n ω = ls j} *
          tri (p n) (q n) n (ks K) (ls K) := by
      intro n
      have hset : {ω | ∀ j < K + 1,
          countIn (fun i => X (j * n + i)) (A n) n ω = ks j ∧
            countIn (fun i => X (j * n + i)) (B n) n ω = ls j} =
          {ω | ∀ j < K, countIn (fun i => X (j * n + i)) (A n) n ω = ks j ∧
            countIn (fun i => X (j * n + i)) (B n) n ω = ls j} ∩
            ev (fun i => X (K * n + i)) (A n) (B n) n (ks K) (ls K) := by
        ext ω
        simp only [ev, Set.mem_ofPred_eq, Set.mem_inter_iff]
        constructor
        · intro h
          exact ⟨fun j hj => h j (by omega), h K (by omega)⟩
        · rintro ⟨h1, h2⟩ j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
          · exact h1 j h
          · exact h2
      have hdisj : Disjoint {i : ℕ | i < K * n} {i : ℕ | K * n ≤ i} :=
        Set.disjoint_left.mpr fun i (h1 : i < K * n) (h2 : K * n ≤ i) =>
          absurd h1 (not_lt.mpr h2)
      have hA' : MeasurableSet[sig X {i : ℕ | i < K * n}]
          {ω | ∀ j < K, countIn (fun i => X (j * n + i)) (A n) n ω = ks j ∧
            countIn (fun i => X (j * n + i)) (B n) n ω = ls j} := by
        have e : {ω | ∀ j < K, countIn (fun i => X (j * n + i)) (A n) n ω = ks j ∧
            countIn (fun i => X (j * n + i)) (B n) n ω = ls j} =
            ⋂ j ∈ Finset.range K, ev (fun i => X (j * n + i)) (A n) (B n) n (ks j) (ls j) := by
          ext ω; simp [ev]
        rw [e]
        refine Finset.measurableSet_biInter _ fun j hj => ?_
        have hidx : ∀ i < n, j * n + i ∈ {i : ℕ | i < K * n} := by
          intro i hi
          have hj' : j + 1 ≤ K := Finset.mem_range.mp hj
          have h1 : (j + 1) * n ≤ K * n := Nat.mul_le_mul hj' le_rfl
          show j * n + i < K * n
          nlinarith
        exact (measurableSet_eq_fun (measurable_countIn_shift_sig (hA n) _ _ hidx)
          measurable_const).inter
          (measurableSet_eq_fun (measurable_countIn_shift_sig (hB n) _ _ hidx) measurable_const)
      have hidxK : ∀ i < n, K * n + i ∈ {i : ℕ | K * n ≤ i} := fun i _ =>
        show K * n ≤ K * n + i from Nat.le_add_right _ _
      have hB' : MeasurableSet[sig X {i : ℕ | K * n ≤ i}]
          (ev (fun i => X (K * n + i)) (A n) (B n) n (ks K) (ls K)) :=
        (measurableSet_eq_fun (measurable_countIn_shift_sig (hA n) _ _ hidxK)
          measurable_const).inter
          (measurableSet_eq_fun (measurable_countIn_shift_sig (hB n) _ _ hidxK) measurable_const)
      rw [hset, indep_sig hmeas hind hdisj hA' hB', hlaw]
    simp_rw [hsplit, Finset.prod_range_succ]
    exact ih.mul (tri_tendsto hp hq (ks K) (ls K))

end PoissonUnification
end MargEVT
