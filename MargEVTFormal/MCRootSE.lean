/-
Consistência do estimador do erro-padrão de Monte Carlo (dissertação,
cap. 3, 03_methodology.tex, `prop:mc_root_clt`: estimadores
eq. `mc_path_variance_estimator` e `mc_root_slope_estimator`, linhas 3533 a
3543, e erro-padrão eq. `mc_root_se`, linhas 3547 a 3553; a frase final da
prova, linhas 3588 a 3590). Fecha a parte "Não formalizado" de
`MCRootCLT.lean`.

## Como ler este arquivo (para a defesa)

O texto diz que `ŝe = ŝ_T / (√n ĝ_z)` é "a consistent first-order estimate"
do erro-padrão de Monte Carlo `s_T / (√n g_z)`. Como os dois tendem a zero,
o enunciado preciso é sobre a RAZÃO, ou, equivalentemente, sobre
`√n · ŝe → s_T / g_z` (`se_consistent`, item 3). Provamos, quase certamente:

1. `ŝ_T² → s_T² = Var_Π{G(z_T | v)}`;
2. `ĝ_z → g_z`;
3. `√n · ŝe_n → s_T / g_z`.

O ponto delicado é que `ŝ_T²` e `ĝ_z` são calculados no nível ESTIMADO
`ẑ_n`, não no verdadeiro `z_T` (linhas 3540 a 3542: `G_r = G(ẑ | v^{(r)})`).
Por isso não basta a lei forte pontual: usamos a lei UNIFORME
(`UniformLLNDeriv.ulln_Icc`, Newey e McFadden, Lemma 2.4) para três
sequências de funções i.i.d. em `C(I_T)`:
`G(· | v^{(r)})`, o seu quadrado `G(· | v^{(r)})²` e a derivada
`∂G(· | v^{(r)})/∂z`. Com convergência uniforme, limite contínuo e
`ẑ_n → z_T`, as médias avaliadas em `ẑ_n` convergem para os valores em `z_T`
(`TendstoUniformly.tendsto_comp`). Depois é álgebra:
`ŝ² = n/(n-1) · (média dos quadrados - quadrado da média)` (`sum_sq_dev`)
e `Var X = E X² - (E X)²`.

## Mapa (texto → Lean)

* `I_T = [a, b]`, lido em `ℝ` por `projIcc` (como em `UniformLLNDeriv`).
* `G(· | v^{(r)})` em `I_T` → `W r ω : C(Icc a b, ℝ)`;
  `∂G(· | v^{(r)})/∂z = G a_z` (eq. `rl_path_slope`) → `Wd r ω`.
* `G_r = G(ẑ | v^{(r)})` → `W r ω (projIcc a b hab (zhat n ω))`.
* `ŝ_T²` (eq. `mc_path_variance_estimator`) → `sHat2`; `ĝ_z`
  (eq. `mc_root_slope_estimator`, `G_r a_{z,r}` = derivada no ponto) →
  `gHat`; `ŝe` (eq. `mc_root_se`) → `seHat`.
* `s_T²` (eq. `mc_path_variance`) → `Var[fun ω => W 0 ω (projIcc z); P]`.

## Hipóteses

* As de `UniformLLNDeriv` para `W` e `Wd`: i.i.d. (dois a dois) em `C(I_T)`
  com σ-álgebra de Borel, integráveis (envelope).
* `‖G(· | v)‖_∞ ≤ 1` quase certamente: `G` é uma probabilidade (linha 3506,
  "path map"); garante a integrabilidade do quadrado. A independência e a
  identidade de distribuição do quadrado são PROVADAS (função contínua de
  `W_r`).
* `ẑ_n → z_T` q.c. (`prop:uniform_mc_inversion`, `UniformMC.lean`) e
  `E ∂G(z_T | v)/∂z = g_z > 0` (linha 3508).
* `z_T ∈ I_T` não é necessário com a leitura por `projIcc`.

## Lacunas

Nenhuma no enunciado da eq. `mc_root_se`. O texto não diz em que sentido é
"consistent"; aqui é quase certo (mais forte que em probabilidade). Nada é
falso no texto.
-/
import MargEVTFormal.UniformLLNDeriv

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace MargEVT
namespace MCRootSE

open MCRootCLT UniformLLNDeriv

/-! ## 1. Álgebra da variância amostral -/

/-- `Σ_{r<n} (x_r - x̄)² = n (média de x² - x̄²)`. -/
lemma sum_sq_dev (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    ∑ r ∈ Finset.range n, (x r - (1 / (n : ℝ)) * ∑ j ∈ Finset.range n, x j) ^ 2 =
      n * ((1 / (n : ℝ)) * ∑ r ∈ Finset.range n, x r ^ 2 -
        ((1 / (n : ℝ)) * ∑ r ∈ Finset.range n, x r) ^ 2) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set m := (1 / (n : ℝ)) * ∑ j ∈ Finset.range n, x j with hm
  have hS : ∑ j ∈ Finset.range n, x j = n * m := by
    rw [hm, ← mul_assoc, mul_one_div_cancel hn', one_mul]
  have hexp : ∀ r, (x r - m) ^ 2 = x r ^ 2 - 2 * m * x r + m ^ 2 := fun r => by ring
  rw [Finset.sum_congr rfl (fun r _ => hexp r), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hS, mul_sub,
    show (n : ℝ) * (1 / n * ∑ r ∈ Finset.range n, x r ^ 2) = ∑ r ∈ Finset.range n, x r ^ 2 by
      field_simp]
  ring

/-! ## 2. Os estimadores -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {a b : ℝ} (hab : a ≤ b)

/-- `G_r = G(ẑ_n | v^{(r)})`. -/
noncomputable def Gr (W : ℕ → Ω → C(Icc a b, ℝ)) (zhat : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (r : ℕ) : ℝ :=
  W r ω (projIcc a b hab (zhat n ω))

/-- `ŝ_T² = (n-1)⁻¹ Σ_r (G_r - Ḡ)²` (eq. `mc_path_variance_estimator`). -/
noncomputable def sHat2 (W : ℕ → Ω → C(Icc a b, ℝ)) (zhat : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (1 / ((n : ℝ) - 1)) * ∑ r ∈ Finset.range n,
    (Gr hab W zhat n ω r - (1 / (n : ℝ)) * ∑ j ∈ Finset.range n, Gr hab W zhat n ω j) ^ 2

/-- `ĝ_z = n⁻¹ Σ_r ∂G(ẑ_n | v^{(r)})/∂z` (eq. `mc_root_slope_estimator`). -/
noncomputable def gHat (Wd : ℕ → Ω → C(Icc a b, ℝ)) (zhat : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (1 / (n : ℝ)) * ∑ r ∈ Finset.range n, Wd r ω (projIcc a b hab (zhat n ω))

/-- `ŝe = ŝ_T / (√n ĝ_z)` (eq. `mc_root_se`). -/
noncomputable def seHat (W Wd : ℕ → Ω → C(Icc a b, ℝ)) (zhat : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt (sHat2 hab W zhat n ω) / (Real.sqrt n * gHat hab Wd zhat n ω)

/-! ## 3. Consistência -/

/-- **Consistência do erro-padrão de Monte Carlo** (eq. `mc_root_se`).
Quase certamente: `ŝ_T² → s_T²`, `ĝ_z → g_z` e `√n · ŝe_n → s_T / g_z`. -/
theorem se_consistent [MeasurableSpace C(Icc a b, ℝ)] [BorelSpace C(Icc a b, ℝ)]
    {W Wd : ℕ → Ω → C(Icc a b, ℝ)} {zhat : ℕ → Ω → ℝ} {z g : ℝ} (hg : 0 < g)
    (hWint : Integrable (W 0) P) (hWbd : ∀ᵐ ω ∂P, ‖W 0 ω‖ ≤ 1)
    (hWindep : Pairwise (fun i j => IndepFun (W i) (W j) P))
    (hWident : ∀ i, IdentDistrib (W i) (W 0) P P)
    (hDint : Integrable (Wd 0) P)
    (hDindep : Pairwise (fun i j => IndepFun (Wd i) (Wd j) P))
    (hDident : ∀ i, IdentDistrib (Wd i) (Wd 0) P P)
    (hDg : ∫ ω, Wd 0 ω (projIcc a b hab z) ∂P = g)
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun n => zhat n ω) atTop (𝓝 z)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n => sHat2 hab W zhat n ω) atTop
          (𝓝 (Var[fun ω => W 0 ω (projIcc a b hab z); P])) ∧
      Tendsto (fun n => gHat hab Wd zhat n ω) atTop (𝓝 g) ∧
      Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * seHat hab W Wd zhat n ω) atTop
          (𝓝 (Real.sqrt (Var[fun ω => W 0 ω (projIcc a b hab z); P]) / g)) := by
  -- o quadrado `V_r = W_r²`, função contínua de `W_r`
  set u : C(Icc a b, ℝ) → C(Icc a b, ℝ) := fun f => f * f with hu_def
  have hu : Measurable u := (continuous_id.mul continuous_id).measurable
  set V : ℕ → Ω → C(Icc a b, ℝ) := fun r => u ∘ W r with hV_def
  have hVint : Integrable (V 0) P := by
    refine Integrable.of_bound (hWint.aestronglyMeasurable.mul hWint.aestronglyMeasurable) 1 ?_
    filter_upwards [hWbd] with ω h
    calc ‖W 0 ω * W 0 ω‖ ≤ ‖W 0 ω‖ * ‖W 0 ω‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul h h (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hVindep : Pairwise (fun i j => IndepFun (V i) (V j) P) :=
    fun i j hij => (hWindep hij).comp hu hu
  have hVident : ∀ i, IdentDistrib (V i) (V 0) P P := fun i => (hWident i).comp hu
  -- a variável `X = G(z_T | v)` e a sua variância
  set X : Ω → ℝ := fun ω => W 0 ω (projIcc a b hab z) with hX_def
  have hXm : AEStronglyMeasurable X P :=
    (continuous_eval_const _).comp_aestronglyMeasurable hWint.aestronglyMeasurable
  have hX2 : MemLp X 2 P := by
    refine MemLp.of_bound hXm 1 ?_
    filter_upwards [hWbd] with ω h
    exact le_trans (ContinuousMap.norm_coe_le_norm _ _) h
  have hVar : Var[X; P] = (∫ ω, V 0 ω (projIcc a b hab z) ∂P) -
      (∫ ω, W 0 ω (projIcc a b hab z) ∂P) ^ 2 := by
    rw [variance_eq_sub hX2]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp [hX_def, hV_def, hu_def, pow_two]
  -- as três leis uniformes
  filter_upwards [ulln_Icc hab W hWint hWindep hWident, ulln_Icc hab V hVint hVindep hVident,
    ulln_Icc hab Wd hDint hDindep hDident, hconv] with ω h1 h2 h3 hz
  have t1 := h1.tendsto_comp (mean_continuous hab W hWint).continuousAt hz
  have t2 := h2.tendsto_comp (mean_continuous hab V hVint).continuousAt hz
  have t3 := h3.tendsto_comp (mean_continuous hab Wd hDint).continuousAt hz
  rw [hDg] at t3
  -- ŝ² = n/(n-1) · (m₂ - m₁²) a partir de n = 1
  have hs : Tendsto (fun n => sHat2 hab W zhat n ω) atTop (𝓝 (Var[X; P])) := by
    have hlim : Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) + (-1))) *
        (mcMean (fun r ω => V r ω (projIcc a b hab (zhat n ω))) n ω -
          (mcMean (fun r ω => W r ω (projIcc a b hab (zhat n ω))) n ω) ^ 2))
        atTop (𝓝 (1 * ((∫ ω, V 0 ω (projIcc a b hab z) ∂P) -
          (∫ ω, W 0 ω (projIcc a b hab z) ∂P) ^ 2))) :=
      (tendsto_natCast_div_add_atTop (-1 : ℝ)).mul (t2.sub (t1.pow 2))
    rw [one_mul, ← hVar] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : 0 < n := hn
    unfold sHat2
    rw [sum_sq_dev _ hn0]
    simp only [mcMean, Gr, hV_def, hu_def, Function.comp, ContinuousMap.mul_apply, pow_two]
    ring
  refine ⟨hs, t3, ?_⟩
  have hse : Tendsto (fun n => Real.sqrt (sHat2 hab W zhat n ω) / gHat hab Wd zhat n ω) atTop
      (𝓝 (Real.sqrt (Var[X; P]) / g)) :=
    (Real.continuous_sqrt.tendsto _ |>.comp hs).div t3 hg.ne'
  refine hse.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsq : Real.sqrt (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact (Real.sqrt_pos.2 this).ne'
  unfold seHat
  by_cases hgn : gHat hab Wd zhat n ω = 0
  · simp [hgn]
  · field_simp

end MCRootSE
end MargEVT

#print axioms MargEVT.MCRootSE.sum_sq_dev
#print axioms MargEVT.MCRootSE.se_consistent
