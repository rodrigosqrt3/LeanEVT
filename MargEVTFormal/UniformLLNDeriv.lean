/-
Fecha a lacuna declarada em `MCRootCLT.lean` (hipótese 3): a **lei uniforme
dos grandes números** para as derivadas de Monte Carlo (dissertação, cap. 3,
03_methodology.tex, prova de `prop:mc_root_clt`, linhas 3576 a 3580, que cita
Newey e McFadden 1994, Lemma 2.4).

## Como ler este arquivo (para a defesa)

O Lemma 2.4 de Newey e McFadden diz: se `a(v, z)` é contínua em `z` num
compacto `I_T`, os `v^{(r)}` são i.i.d. e `E sup_{z ∈ I_T} |a(v, z)| < ∞`,
então `sup_{z ∈ I_T} |n⁻¹ Σ_r a(v^{(r)}, z) - E a(v, z)| → 0` e `E a(·, z)` é
contínua.

A prova aqui é curta porque usa uma ideia só: **uma função contínua de `z`
num compacto é UM ponto do espaço de Banach `C(I_T)`**, com a norma do
supremo. Os `W_r = a(v^{(r)}, ·)` viram variáveis aleatórias i.i.d. com
valores em `C(I_T)`, e a hipótese de envelope, `E sup_z |a(v, z)| < ∞`, é
exatamente `E ‖W_0‖_∞ < ∞`, isto é, `W_0` integrável (Bochner). A lei forte
dos grandes números do Mathlib vale em qualquer espaço de Banach
(`ProbabilityTheory.strong_law_ae`, versão de Etemadi): a média
`n⁻¹ Σ W_r` converge q.c. para `E W_0` NA NORMA DO SUPREMO, que é a
convergência uniforme em `z` (`ulln`). Avaliar em `z` comuta com a integral
(`ContinuousMap.integral_apply`), então o limite é `z ↦ E a(v, z)`, que é
contínua por ser um elemento de `C(I_T)`.

Com isso, `mc_root_clt_ulln` é a `mc_root_clt` de `MCRootCLT.lean` SEM a
hipótese de ULLN (`hULLN`) e SEM a hipótese de continuidade de
`∂G_Π/∂z` (`hDc`): as duas passam a ser provadas a partir das derivadas
`∂G(z | v^{(r)})/∂z` serem i.i.d. em `C(I_T)` com envelope integrável.

## Mapa (texto → Lean)

* `I_T = [a, b]` → `Icc a b` (o compacto do texto); funções em `ℝ` são lidas
  em `I_T` pela projeção `projIcc` (fora de `[a, b]` não importa).
* `∂G(z | v^{(r)})/∂z`, `z ∈ I_T` → `W r ω : C(Icc a b, ℝ)`.
* `Ď_n(z)` (linha 3569) → `mcMean (fun r ω => W r ω (projIcc a b hab z)) n ω`.
* `∂G_Π/∂z(z) = E ∂G(z | v)/∂z` → `∫ ω, W 0 ω (projIcc a b hab z) ∂P`.
* Lemma 2.4 de Newey e McFadden → `ulln`, `ulln_Icc`.

## Hipóteses (comparação com o texto)

1. `W_r` i.i.d. (independência dois a dois basta) como variáveis aleatórias
   com valores em `C(I_T)`, com uma σ-álgebra qualquer em `C(I_T)` (a de
   Borel, na prática). Na dissertação, `v^{(r)}` são i.i.d. de `Π` e
   `W_r = ∂G(· | v^{(r)})/∂z` é uma função fixa de `v^{(r)}`; a passagem
   "função mensurável de i.i.d. é i.i.d." não está aqui (é `IndepFun.comp`
   do Mathlib, mas pede a mensurabilidade de `v ↦ ∂G(· | v)/∂z` como
   aplicação em `C(I_T)`, que é uma hipótese de regularidade do modelo).
2. `W_0` integrável no sentido de Bochner = fortemente mensurável +
   `E ‖W_0‖_∞ < ∞` (o envelope do Lemma 2.4).
3. A σ-álgebra de `C(I_T)` é a de Borel (`BorelSpace`), exigência da lei
   forte do Mathlib para variáveis com valores num espaço de Banach.
4. A conclusão é QUASE CERTA (o texto pede só em probabilidade, linha 3579,
   que é mais fraco).

Nada é falso no texto.
-/
import MargEVTFormal.MCRootCLT

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace MargEVT
namespace UniformLLNDeriv

open MCRootCLT

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

/-- **Lei uniforme dos grandes números** (Newey e McFadden 1994, Lemma 2.4,
versão quase certa). `K` compacto, `W_r` i.i.d. com valores em `C(K, ℝ)` e
`E ‖W_0‖_∞ < ∞`. Então, quase certamente,
`n⁻¹ Σ_{r<n} W_r(·) → E W_0(·)` uniformemente em `K`. -/
theorem ulln {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace C(K, ℝ)] [BorelSpace C(K, ℝ)]
    (W : ℕ → Ω → C(K, ℝ)) (hint : Integrable (W 0) P)
    (hindep : Pairwise (fun i j => IndepFun (W i) (W j) P))
    (hident : ∀ i, IdentDistrib (W i) (W 0) P P) :
    ∀ᵐ ω ∂P, TendstoUniformly (fun (n : ℕ) z => (n : ℝ)⁻¹ * ∑ r ∈ Finset.range n, W r ω z)
      (fun z => ∫ ω', W 0 ω' z ∂P) atTop := by
  filter_upwards [strong_law_ae W hint hindep hident] with ω hω
  have hu := ContinuousMap.tendsto_iff_tendstoUniformly.1 hω
  have e1 : (fun (n : ℕ) (z : K) => (n : ℝ)⁻¹ * ∑ r ∈ Finset.range n, W r ω z) =
      fun (n : ℕ) => ⇑((n : ℝ)⁻¹ • ∑ r ∈ Finset.range n, W r ω) := by
    funext n z
    simp [ContinuousMap.smul_apply, ContinuousMap.coe_sum, Finset.sum_apply]
  have e2 : (fun z => ∫ ω', W 0 ω' z ∂P) = ⇑(∫ ω', W 0 ω' ∂P) := by
    funext z
    exact (ContinuousMap.integral_apply hint z).symm
  rw [e1, e2]
  exact hu

/-- A mesma lei em `I_T = [a, b]`, lida em `ℝ` pela projeção `projIcc`,
com a média de Monte Carlo `mcMean` de `MCRootCLT.lean`. -/
theorem ulln_Icc {a b : ℝ} (hab : a ≤ b) [MeasurableSpace C(Icc a b, ℝ)] [BorelSpace C(Icc a b, ℝ)]
    (W : ℕ → Ω → C(Icc a b, ℝ)) (hint : Integrable (W 0) P)
    (hindep : Pairwise (fun i j => IndepFun (W i) (W j) P))
    (hident : ∀ i, IdentDistrib (W i) (W 0) P P) :
    ∀ᵐ ω ∂P, TendstoUniformly
      (fun (n : ℕ) x => mcMean (fun r ω => W r ω (projIcc a b hab x)) n ω)
      (fun x => ∫ ω', W 0 ω' (projIcc a b hab x) ∂P) atTop := by
  filter_upwards [ulln W hint hindep hident] with ω hω
  have h := hω.comp (projIcc a b hab)
  have e : (fun (n : ℕ) x => mcMean (fun r ω => W r ω (projIcc a b hab x)) n ω) =
      fun (n : ℕ) => (fun z => (n : ℝ)⁻¹ * ∑ r ∈ Finset.range n, W r ω z) ∘ projIcc a b hab := by
    funext n x
    simp [mcMean, Function.comp, one_div]
  rw [e]
  exact h

/-- O limite `z ↦ E W_0(z)` é contínuo (a outra metade do Lemma 2.4). -/
theorem mean_continuous {a b : ℝ} (hab : a ≤ b) [MeasurableSpace C(Icc a b, ℝ)] [BorelSpace C(Icc a b, ℝ)]
    (W : ℕ → Ω → C(Icc a b, ℝ)) (hint : Integrable (W 0) P) :
    Continuous (fun x => ∫ ω', W 0 ω' (projIcc a b hab x) ∂P) := by
  have e : (fun x => ∫ ω', W 0 ω' (projIcc a b hab x) ∂P) =
      fun x => (∫ ω', W 0 ω' ∂P) (projIcc a b hab x) := by
    funext x
    exact (ContinuousMap.integral_apply hint _).symm
  rw [e]
  exact (ContinuousMap.continuous _).comp continuous_projIcc

/-- **`mc_root_clt` sem as hipóteses `hULLN` e `hDc`.** As mesmas hipóteses
de `MCRootCLT.mc_root_clt`, exceto que as derivadas de Monte Carlo são
`Ď_n(x) = n⁻¹ Σ_r W_r(x)` com `W_r = ∂G(· | v^{(r)})/∂z` i.i.d. em
`C([a, b])` e integráveis (envelope), e `g_z = E W_0(z_T)`. Conclusão:
`√n (ẑ_n - z_T) →d N(0, s_T²/g_z²)` (escrito, como em `MCRootCLT`, como a lei
de `Y · (-1/g_z)` com `Y ~ N(0, s_T²)`). -/
theorem mc_root_clt_ulln {Gc : ℝ → ℕ → Ω → ℝ} {a b : ℝ} (hab : a ≤ b)
    [MeasurableSpace C(Icc a b, ℝ)] [BorelSpace C(Icc a b, ℝ)] {W : ℕ → Ω → C(Icc a b, ℝ)}
    {zhat : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {z p g : ℝ}
    (hz : z ∈ Ioo a b) (hg : 0 < g)
    (hDg : ∫ ω, W 0 ω (projIcc a b hab z) ∂P = g)
    (hXm : ∀ r, Measurable (Gc z r)) (hX2 : MemLp (Gc z 0) 2 P)
    (hindep : iIndepFun (Gc z) P) (hident : ∀ i, IdentDistrib (Gc z i) (Gc z 0) P P)
    (hp : P[Gc z 0] = p)
    (hY : HasLaw Y (gaussianReal 0 Var[Gc z 0; P].toNNReal) P')
    (hzm : ∀ n, Measurable (zhat n))
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun n => zhat n ω) atTop (𝓝 z))
    (hroot : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, mcMean (fun r => Gc (zhat n ω) r) n ω = p)
    (hder : ∀ᵐ ω ∂P, ∀ n, ∀ x ∈ Ioo a b,
      HasDerivAt (fun y => mcMean (Gc y) n ω)
        (mcMean (fun r ω => W r ω (projIcc a b hab x)) n ω) x)
    (hWint : Integrable (W 0) P)
    (hWindep : Pairwise (fun i j => IndepFun (W i) (W j) P))
    (hWident : ∀ i, IdentDistrib (W i) (W 0) P P) :
    TendstoInDistribution (fun (n : ℕ) ω => √n * (zhat n ω - z)) atTop
      (fun ω' => Y ω' * (-g⁻¹)) (fun _ => P) P' := by
  refine mc_root_clt (Dn := fun n x ω => mcMean (fun r ω => W r ω (projIcc a b hab x)) n ω)
    (D := fun x => ∫ ω', W 0 ω' (projIcc a b hab x) ∂P) hz hg
    ((mean_continuous hab W hWint).continuousAt) hDg hXm hX2 hindep hident hp hY hzm hconv
    hroot hder ?_
  filter_upwards [ulln_Icc hab W hWint hWindep hWident] with ω hω
  exact hω.tendstoUniformlyOn

end UniformLLNDeriv
end MargEVT

#print axioms MargEVT.UniformLLNDeriv.ulln
#print axioms MargEVT.UniformLLNDeriv.ulln_Icc
#print axioms MargEVT.UniformLLNDeriv.mean_continuous
#print axioms MargEVT.UniformLLNDeriv.mc_root_clt_ulln
