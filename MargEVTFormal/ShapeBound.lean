/-
Formalização da parte analítica da justificativa da cota de forma
`ξ(t) ≥ -1/2` (dissertação, cap. 3, 03_methodology.tex, parágrafo "Lower
bound on the shape parameter", linhas 1023 a 1054, eq. `shape_bound`; guia de
provas, parte 2, seção "A cota ξ ≥ -1/2 e a reparametrização em caixa",
Passos 1 a 5).

## Como ler este arquivo (para a defesa)

Os resultados de Smith (1985) e de Drees, Ferreira e de Haan (2004) citados
no texto (regularidade do EMV para `ξ > -1/2`, comportamento não padrão em
`-1 < ξ ≤ -1/2`, não existência em geral para `ξ < -1`) são teoremas de
estatística assintótica e NÃO são formalizados aqui. O que se verifica são
as contas de expoente que os explicam, no guia e na linha 1034 do texto:

1. **Perto do extremo superior** (`ξ < 0`, `e = μ - σ/ξ`), o colchete é
   `1 + ξ(y - μ)/σ = (|ξ|/σ)(e - y)` (`bracket_eq_dist`) e a intensidade é
   `σ⁻¹ [(|ξ|/σ)(e - y)]^{1/|ξ| - 1}` (`intensity_near_end`).
2. **Os três regimes do expoente `1/|ξ| - 1`** (Passo 1 do guia):
   `-1 < ξ < 0` ⇒ a intensidade vai a `0` no extremo (`intensity_tendsto_zero`);
   `ξ = -1` ⇒ é constante `σ⁻¹` até o extremo (`intensity_const`);
   `ξ < -1` ⇒ vai a `+∞` (`intensity_tendsto_atTop`). Resumo
   (`intensity_bdd_iff`): a intensidade é limitada perto do extremo ⇔
   `ξ ≥ -1`. É a frase da linha 1034 ("for ξ < -1 the density at the fitted
   upper endpoint is unbounded").
3. **A integral da informação** (Passo 3 do guia): o escore em `μ` do termo
   de uma excedência é `(1 + ξ)/(σ z)` (`score_mu`), e
   escore² × intensidade = `(1 + ξ)²/σ³ · z^{1/|ξ| - 3}` (`fisher_integrand_eq`).
   `∫_0^1 z^{1/|ξ| - 3} dz < ∞ ⇔ ξ > -1/2` (`fisher_integrable_iff`,
   `fisher_mu_integrable_iff`); para `ξ > -1/2` o valor é
   `|ξ|/(1 - 2|ξ|)` (`fisher_integral_value`); em `ξ = -1/2` a integral
   truncada `∫_ε^1` vale `-log ε` e vai a `+∞` como um logaritmo
   (`fisher_log_divergence`).
4. **A caixa** (Passos 4 e 5 do guia, linhas 1044 a 1054): `ξ_0 + ξ_1 τ ≥ c`
   em todos os `τ` observados ⇔ vale no menor e no maior
   (`affine_bound_iff_ends`); `(ξ_0, ξ_1) ↦ ζ` é invertível com inversa
   explícita quando `τ_min < τ_max` (`zeta_inverse`); com a cota ativa só no
   início, a forma vale `-1/2` só em `τ_min` (`active_at_start_only`).

## Mapa (texto → Lean)

* `z = 1 + ξ(y - μ)/σ` → `ppBracket μ σ ξ y` (de `PPEquivalence.lean`).
* intensidade do processo pontual → `ppIntensity μ σ ξ y` (idem).
* extremo superior `e = μ - σ/ξ` → `upperEnd μ σ ξ`.
* `∫_0 z^{1/|ξ| - 3} dz` (guia, Passo 3) → integral em `(0, 1)`; a escolha do
  limite superior `1` é irrelevante para a finitude.
* `ξ(t) = ξ_0 + ξ_1 τ_t ≥ -1/2` (eq. `shape_bound`) → `affine_bound_iff_ends`;
  `ζ = C_ξ β_ξ` (linhas 1046 a 1048) → `zeta_inverse`.

## Hipóteses e escolhas

1. A conta da informação é a do guia (esboço "perto do extremo"): ela usa
   o escore do termo de excedência `-log σ - (1/ξ + 1) log z` da
   log-verossimilhança do processo pontual e a intensidade como peso. Para a
   densidade GEV completa o escore em `μ` tem um termo a mais,
   `-σ⁻¹ z^{1/|ξ| - 1}`, que é limitado perto do extremo quando `ξ ≥ -1`, e
   portanto não muda a fronteira `-1/2`; isso não foi formalizado.
2. Em `ξ = -1` o fator `(1 + ξ)` do escore se anula e o argumento do guia
   degenera (`fisher_mu_integrable_iff` pede `ξ ≠ -1`). Não há conflito: em
   `ξ = -1` já se está na região irregular, e a cota exclui essa região.
3. A integral é feita na variável `z`; a mudança de variável `y ↦ z`, afim,
   não muda a finitude.

Nada é falso no texto. Observação: a linha 1034 diz "the density at the
fitted upper endpoint is unbounded" para `ξ < -1`; a rigor a densidade
(ou intensidade) não está definida NO extremo, ela é ilimitada PERTO dele
(tende a `+∞`), que é o que se prova.
-/
import MargEVTFormal.PPEquivalence

open Real MeasureTheory Set Filter Topology

namespace MargEVT
namespace ShapeBound

/-- Extremo superior `e = μ - σ/ξ` (para `ξ < 0`). -/
noncomputable def upperEnd (μ σ ξ : ℝ) : ℝ := μ - σ / ξ

variable {μ σ ξ : ℝ}

/-! ## 1. O colchete e a intensidade perto do extremo -/

/-- `1 + ξ(y - μ)/σ = (|ξ|/σ)(e - y)` quando `ξ < 0`. -/
lemma bracket_eq_dist (hσ : 0 < σ) (hξ : ξ < 0) (y : ℝ) :
    ppBracket μ σ ξ y = (|ξ| / σ) * (upperEnd μ σ ξ - y) := by
  have hξ0 : ξ ≠ 0 := hξ.ne
  have hσ0 : σ ≠ 0 := hσ.ne'
  rw [abs_of_neg hξ]
  unfold ppBracket upperEnd
  field_simp
  ring

/-- O expoente `-1/ξ - 1` é `1/|ξ| - 1` quando `ξ < 0`. -/
lemma exponent_eq (hξ : ξ < 0) : -1 / ξ - 1 = 1 / |ξ| - 1 := by
  rw [abs_of_neg hξ, div_neg, neg_div]

/-- Abaixo do extremo, `z > 0`. -/
lemma dist_pos (hσ : 0 < σ) (hξ : ξ < 0) {y : ℝ} (hy : y < upperEnd μ σ ξ) :
    0 < (|ξ| / σ) * (upperEnd μ σ ξ - y) :=
  mul_pos (div_pos (abs_pos.2 hξ.ne) hσ) (by linarith)

/-- **Intensidade perto do extremo** (Passo 1 do guia):
`λ(y) = σ⁻¹ [(|ξ|/σ)(e - y)]^{1/|ξ| - 1}` para `y < e`. -/
theorem intensity_near_end (hσ : 0 < σ) (hξ : ξ < 0) {y : ℝ} (hy : y < upperEnd μ σ ξ) :
    ppIntensity μ σ ξ y = σ⁻¹ * ((|ξ| / σ) * (upperEnd μ σ ξ - y)) ^ (1 / |ξ| - 1) := by
  have hq : 0 < ppBracket μ σ ξ y := by rw [bracket_eq_dist hσ hξ]; exact dist_pos hσ hξ hy
  unfold ppIntensity
  rw [if_neg hξ.ne, if_pos hq, bracket_eq_dist hσ hξ, exponent_eq hξ]

/-- `z(y) = (|ξ|/σ)(e - y) → 0⁺` quando `y → e⁻`. -/
lemma dist_tendsto (hσ : 0 < σ) (hξ : ξ < 0) :
    Tendsto (fun y => (|ξ| / σ) * (upperEnd μ σ ξ - y)) (𝓝[<] (upperEnd μ σ ξ)) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have hc : Continuous (fun y => (|ξ| / σ) * (upperEnd μ σ ξ - y)) := by fun_prop
    have := hc.tendsto (upperEnd μ σ ξ)
    simp only [sub_self, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact dist_pos hσ hξ hy

/-- Na vizinhança esquerda do extremo, a intensidade é a função de `z`. -/
lemma intensity_eventually (hσ : 0 < σ) (hξ : ξ < 0) :
    (fun y => σ⁻¹ * ((|ξ| / σ) * (upperEnd μ σ ξ - y)) ^ (1 / |ξ| - 1))
      =ᶠ[𝓝[<] (upperEnd μ σ ξ)] ppIntensity μ σ ξ := by
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (intensity_near_end hσ hξ hy).symm

/-! ## 2. Os três regimes -/

/-- `-1 < ξ < 0`: a intensidade vai a `0` no extremo superior. -/
theorem intensity_tendsto_zero (hσ : 0 < σ) (hξ : ξ < 0) (hξ1 : -1 < ξ) :
    Tendsto (ppIntensity μ σ ξ) (𝓝[<] (upperEnd μ σ ξ)) (𝓝 0) := by
  have hp : 0 < 1 / |ξ| - 1 := by
    rw [abs_of_neg hξ, sub_pos, lt_div_iff₀ (by linarith)]; linarith
  have hz : Tendsto (fun z : ℝ => z ^ (1 / |ξ| - 1)) (𝓝[>] 0) (𝓝 0) := by
    have hc := Real.continuousAt_rpow_const 0 (1 / |ξ| - 1) (Or.inr hp.le)
    have := hc.tendsto
    simp only [Real.zero_rpow hp.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have := (hz.comp (dist_tendsto (μ := μ) hσ hξ)).const_mul σ⁻¹
  rw [mul_zero] at this
  exact this.congr' (intensity_eventually hσ hξ)

/-- `ξ = -1`: a intensidade é constante `σ⁻¹` até o extremo. -/
theorem intensity_const (hσ : 0 < σ) {y : ℝ} (hy : y < upperEnd μ σ (-1)) :
    ppIntensity μ σ (-1) y = σ⁻¹ := by
  rw [intensity_near_end hσ (by norm_num) hy]
  norm_num

/-- `ξ < -1`: a intensidade vai a `+∞` no extremo superior. -/
theorem intensity_tendsto_atTop (hσ : 0 < σ) (hξ1 : ξ < -1) :
    Tendsto (ppIntensity μ σ ξ) (𝓝[<] (upperEnd μ σ ξ)) atTop := by
  have hξ : ξ < 0 := by linarith
  have hp : 1 / |ξ| - 1 < 0 := by
    rw [abs_of_neg hξ, sub_neg, div_lt_iff₀ (by linarith)]; linarith
  have h := ((tendsto_rpow_neg_nhdsGT_zero hp).comp (dist_tendsto (μ := μ) hσ hξ)).const_mul_atTop
    (inv_pos.2 hσ)
  exact h.congr' (intensity_eventually hσ hξ)

/-- **Resumo dos regimes**: para `ξ < 0`, a intensidade é limitada numa
vizinhança esquerda do extremo superior ⇔ `ξ ≥ -1`. -/
theorem intensity_bdd_iff (hσ : 0 < σ) (hξ : ξ < 0) :
    (∃ C, ∀ y ∈ Ioo (upperEnd μ σ ξ - 1) (upperEnd μ σ ξ), ppIntensity μ σ ξ y ≤ C) ↔
      -1 ≤ ξ := by
  constructor
  · rintro ⟨C, hC⟩
    by_contra h
    push Not at h
    have ht := intensity_tendsto_atTop (μ := μ) hσ h
    have hev : ∀ᶠ y in 𝓝[<] (upperEnd μ σ ξ), C + 1 ≤ ppIntensity μ σ ξ y :=
      ht.eventually (eventually_ge_atTop (C + 1))
    have hin : ∀ᶠ y in 𝓝[<] (upperEnd μ σ ξ), y ∈ Ioo (upperEnd μ σ ξ - 1) (upperEnd μ σ ξ) :=
      Ioo_mem_nhdsLT (by linarith)
    obtain ⟨y, hy1, hy2⟩ := (hev.and hin).exists
    have := hC y hy2
    linarith
  · intro h1
    have hp : 0 ≤ 1 / |ξ| - 1 := by
      rw [abs_of_neg hξ, sub_nonneg, le_div_iff₀ (by linarith)]; linarith
    refine ⟨σ⁻¹ * (|ξ| / σ) ^ (1 / |ξ| - 1), fun y hy => ?_⟩
    rw [intensity_near_end hσ hξ hy.2]
    have hz0 : 0 ≤ (|ξ| / σ) * (upperEnd μ σ ξ - y) := (dist_pos hσ hξ hy.2).le
    have hz1 : (|ξ| / σ) * (upperEnd μ σ ξ - y) ≤ |ξ| / σ := by
      have : upperEnd μ σ ξ - y ≤ 1 := by linarith [hy.1]
      have hc : 0 ≤ |ξ| / σ := div_nonneg (abs_nonneg _) hσ.le
      nlinarith
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz0 hz1 hp) (inv_nonneg.2 hσ.le)

/-! ## 3. A integral da informação de Fisher -/

/-- **Escore em `μ`** do termo de uma excedência,
`-log σ - (1/ξ + 1) log z`: vale `(1 + ξ)/(σ z)` (guia, Passo 3). -/
theorem score_mu (hσ : 0 < σ) (hξ : ξ ≠ 0) {y : ℝ} (hq : 0 < ppBracket μ σ ξ y) :
    HasDerivAt (fun m => -Real.log σ - (1 / ξ + 1) * Real.log (ppBracket m σ ξ y))
      ((1 + ξ) / (σ * ppBracket μ σ ξ y)) μ := by
  have hb : HasDerivAt (fun m => ppBracket m σ ξ y) (-(ξ / σ)) μ := by
    have h := (((hasDerivAt_id' μ).const_sub y).const_mul ξ).div_const σ |>.const_add 1
    unfold ppBracket
    convert h using 1
    ring
  have hl := (hb.log hq.ne').const_mul (1 / ξ + 1) |>.const_sub (-Real.log σ)
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hq0 : ppBracket μ σ ξ y ≠ 0 := hq.ne'
  convert hl using 1
  field_simp

/-- Escore² × intensidade, na variável `z > 0`:
`((1 + ξ)/(σ z))² · σ⁻¹ z^{1/|ξ| - 1} = (1 + ξ)²/σ³ · z^{1/|ξ| - 3}`. -/
theorem fisher_integrand_eq (hσ : 0 < σ) {z : ℝ} (hz : 0 < z) :
    ((1 + ξ) / (σ * z)) ^ 2 * (σ⁻¹ * z ^ (1 / |ξ| - 1)) =
      (1 + ξ) ^ 2 / σ ^ 3 * z ^ (1 / |ξ| - 3) := by
  have e : z ^ (1 / |ξ| - 3) = z ^ (1 / |ξ| - 1) / z ^ 2 := by
    rw [show 1 / |ξ| - 3 = (1 / |ξ| - 1) - 2 by ring, Real.rpow_sub hz, Real.rpow_two]
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hz0 : z ≠ 0 := hz.ne'
  rw [e]
  field_simp

/-- **Finitude da integral da informação** (guia, Passo 3): para `ξ < 0`,
`∫_0^1 z^{1/|ξ| - 3} dz < ∞ ⇔ ξ > -1/2`. -/
theorem fisher_integrable_iff (hξ : ξ < 0) :
    IntegrableOn (fun z : ℝ => z ^ (1 / |ξ| - 3)) (Ioo 0 1) ↔ -1 / 2 < ξ := by
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one, abs_of_neg hξ]
  have hpos : 0 < -ξ := by linarith
  constructor
  · intro h
    have h2 : 2 < 1 / -ξ := by linarith
    rw [lt_div_iff₀ hpos] at h2
    linarith
  · intro h
    have h2 : 2 < 1 / -ξ := by rw [lt_div_iff₀ hpos]; linarith
    linarith

/-- A mesma equivalência para o integrando completo escore² × intensidade
(com `ξ ≠ -1`, para o fator `(1 + ξ)²` não se anular). -/
theorem fisher_mu_integrable_iff (hσ : 0 < σ) (hξ : ξ < 0) (hξ1 : ξ ≠ -1) :
    IntegrableOn (fun z : ℝ => ((1 + ξ) / (σ * z)) ^ 2 * (σ⁻¹ * z ^ (1 / |ξ| - 1)))
      (Ioo 0 1) ↔ -1 / 2 < ξ := by
  rw [← fisher_integrable_iff hξ]
  have hcongr : EqOn (fun z : ℝ => ((1 + ξ) / (σ * z)) ^ 2 * (σ⁻¹ * z ^ (1 / |ξ| - 1)))
      (fun z => (1 + ξ) ^ 2 / σ ^ 3 * z ^ (1 / |ξ| - 3)) (Ioo 0 1) :=
    fun z hz => fisher_integrand_eq hσ hz.1
  rw [integrableOn_congr_fun hcongr measurableSet_Ioo]
  have hc : (1 + ξ) ^ 2 / σ ^ 3 ≠ 0 := by
    have : 1 + ξ ≠ 0 := fun h => hξ1 (by linarith)
    exact div_ne_zero (pow_ne_zero _ this) (pow_ne_zero _ hσ.ne')
  exact integrable_const_mul_iff (IsUnit.mk0 _ hc) _

/-- Valor da integral quando `-1/2 < ξ < 0`: `∫_0^1 z^{1/|ξ| - 3} dz = |ξ|/(1 - 2|ξ|)`. -/
theorem fisher_integral_value (hξ : ξ < 0) (h : -1 / 2 < ξ) :
    ∫ z in (0 : ℝ)..1, z ^ (1 / |ξ| - 3) = |ξ| / (1 - 2 * |ξ|) := by
  have hr : -1 < 1 / |ξ| - 3 := by
    rw [abs_of_neg hξ]
    have hpos : 0 < -ξ := by linarith
    have h2 : 2 < 1 / -ξ := by rw [lt_div_iff₀ hpos]; linarith
    linarith
  rw [integral_rpow (Or.inl hr)]
  have hne : 1 / |ξ| - 3 + 1 ≠ 0 := by linarith
  rw [Real.one_rpow, Real.zero_rpow hne]
  have ha : 0 < |ξ| := abs_pos.2 hξ.ne
  have key : 1 / |ξ| - 3 + 1 = (1 - 2 * |ξ|) / |ξ| := by
    field_simp
    ring
  rw [key, sub_zero, one_div_div]

/-- **Divergência logarítmica em `ξ = -1/2`**: o expoente é `-1` e
`∫_ε^1 z^{-1} dz = -log ε → +∞` quando `ε → 0⁺`. -/
theorem fisher_log_divergence :
    (∀ ε, 0 < ε → ∫ z in ε..1, z ^ (1 / |(-1 / 2 : ℝ)| - 3) = -Real.log ε) ∧
    Tendsto (fun ε => -Real.log ε) (𝓝[>] 0) atTop := by
  have he : (1 / |(-1 / 2 : ℝ)| - 3) = -1 := by norm_num [abs_of_neg]
  refine ⟨fun ε hε => ?_, ?_⟩
  · rw [he]
    have : ∫ z in ε..1, z ^ (-1 : ℝ) = ∫ z in ε..1, z⁻¹ := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      have hz0 : 0 < z := by
        rcases Set.mem_uIcc.1 hz with h | h <;> linarith [h.1]
      exact Real.rpow_neg_one z
    rw [this, integral_inv_of_pos hε zero_lt_one, Real.log_div one_ne_zero hε.ne',
      Real.log_one, zero_sub]
  · exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

/-! ## 4. A caixa -/

/-- Uma função afim num intervalo é `≥ c` em todo ponto ⇔ é `≥ c` nas duas
pontas (guia, Passo 4). -/
theorem affine_bound_iff_Icc {ξ0 ξ1 a b c : ℝ} :
    (∀ τ ∈ Icc a b, c ≤ ξ0 + ξ1 * τ) ↔
      (a ≤ b → c ≤ ξ0 + ξ1 * a ∧ c ≤ ξ0 + ξ1 * b) := by
  constructor
  · intro h hab
    exact ⟨h a ⟨le_rfl, hab⟩, h b ⟨hab, le_rfl⟩⟩
  · intro h τ hτ
    obtain ⟨ha, hb⟩ := h (hτ.1.trans hτ.2)
    rcases le_total 0 ξ1 with h1 | h1
    · nlinarith [mul_nonneg h1 (sub_nonneg.2 hτ.1)]
    · nlinarith [mul_nonneg (neg_nonneg.2 h1) (sub_nonneg.2 hτ.2)]

/-- **Linhas 1044 a 1046**: `ξ_0 + ξ_1 τ_t ≥ c` em todos os valores
observados `τ_t` ⇔ vale no menor e no maior deles. -/
theorem affine_bound_iff_ends (T : Finset ℝ) (hT : T.Nonempty) {ξ0 ξ1 c : ℝ} :
    (∀ τ ∈ T, c ≤ ξ0 + ξ1 * τ) ↔
      (c ≤ ξ0 + ξ1 * T.min' hT ∧ c ≤ ξ0 + ξ1 * T.max' hT) := by
  constructor
  · intro h
    exact ⟨h _ (T.min'_mem hT), h _ (T.max'_mem hT)⟩
  · intro h τ hτ
    exact (affine_bound_iff_Icc.2 (fun _ => h)) τ ⟨T.min'_le τ hτ, T.le_max' τ hτ⟩

/-- **Reparametrização em caixa invertível** (linhas 1046 a 1049; guia,
Passo 5): com `τ_min < τ_max`, `ζ_1 = ξ_0 + ξ_1 τ_min`,
`ζ_2 = ξ_0 + ξ_1 τ_max` se e só se
`ξ_1 = (ζ_2 - ζ_1)/(τ_max - τ_min)` e `ξ_0 = ζ_1 - ξ_1 τ_min`. -/
theorem zeta_inverse {τmin τmax ξ0 ξ1 ζ1 ζ2 : ℝ} (h : τmin < τmax) :
    (ζ1 = ξ0 + ξ1 * τmin ∧ ζ2 = ξ0 + ξ1 * τmax) ↔
      (ξ1 = (ζ2 - ζ1) / (τmax - τmin) ∧ ξ0 = ζ1 - ξ1 * τmin) := by
  have hd : τmax - τmin ≠ 0 := sub_ne_zero.2 h.ne'
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, by rw [h1]; ring⟩
    rw [eq_div_iff hd, h1, h2]; ring
  · rintro ⟨h1, h2⟩
    have h1' : ξ1 * (τmax - τmin) = ζ2 - ζ1 := by rw [h1]; field_simp
    constructor
    · rw [h2]; ring
    · rw [h2]; linarith

/-- **Cota ativa numa ponta** (linhas 1050 a 1052; exemplo do guia): se
`ζ_1 = -1/2 < ζ_2`, a forma vale `-1/2` em `τ_min` e é `> -1/2` em todo
`τ ∈ (τ_min, τ_max]`. -/
theorem active_at_start_only {τmin τmax ξ0 ξ1 : ℝ} (h : τmin < τmax)
    (h1 : ξ0 + ξ1 * τmin = -1 / 2) (h2 : -1 / 2 < ξ0 + ξ1 * τmax) :
    ∀ τ ∈ Ioc τmin τmax, -1 / 2 < ξ0 + ξ1 * τ := by
  intro τ hτ
  have hξ1 : 0 < ξ1 := by
    by_contra hc
    push Not at hc
    nlinarith
  nlinarith [mul_pos hξ1 (sub_pos.2 hτ.1)]

/-- O exemplo do guia: `τ ∈ [0, 1]`, `ζ = (-0,5; -0,3)` dá
`ξ_0 = -0,5` e `ξ_1 = 0,2`. -/
example : ((-0.3 : ℝ) - (-0.5)) / (1 - 0) = 0.2 ∧ (-0.5 : ℝ) - 0.2 * 0 = -0.5 := by
  norm_num

end ShapeBound
end MargEVT

#print axioms MargEVT.ShapeBound.intensity_near_end
#print axioms MargEVT.ShapeBound.intensity_tendsto_zero
#print axioms MargEVT.ShapeBound.intensity_const
#print axioms MargEVT.ShapeBound.intensity_tendsto_atTop
#print axioms MargEVT.ShapeBound.intensity_bdd_iff
#print axioms MargEVT.ShapeBound.score_mu
#print axioms MargEVT.ShapeBound.fisher_integrand_eq
#print axioms MargEVT.ShapeBound.fisher_integrable_iff
#print axioms MargEVT.ShapeBound.fisher_mu_integrable_iff
#print axioms MargEVT.ShapeBound.fisher_integral_value
#print axioms MargEVT.ShapeBound.fisher_log_divergence
#print axioms MargEVT.ShapeBound.affine_bound_iff_ends
#print axioms MargEVT.ShapeBound.zeta_inverse
#print axioms MargEVT.ShapeBound.active_at_start_only
