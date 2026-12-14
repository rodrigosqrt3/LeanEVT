/-
Formalização das condições de Karush-Kuhn-Tucker (KKT) do LASSO
(adaptativo) penalizado com cota de forma (dissertação, cap. 3,
03_methodology.tex: objetivo `eq:penalized_nllh`, linhas 1080 a 1087;
penalidade `eq:elnet_pen`, linhas 1094 a 1106, com `α = 1`; estimador
`eq:elnet_estimator`, linhas 1121 a 1132; partição `𝒫`, linhas 1134 a 1146;
verificação KKT `eq:kkt`, linhas 1685 a 1711) e do exemplo do limiar suave
do guia de provas (parte 1, seção "Condições KKT e subgradiente de |x|").

## Como ler este arquivo (para a defesa)

O problema exato (sem a suavização `√(θ² + ε)`) é

  minimizar  `Q(θ) = f(θ) + η Σ_{k ∈ 𝒫} w_k |θ_k|`  sujeito a  `θ ∈ Θ`,

com `f = -ℓ` (log-verossimilhança negativa), `η ≥ 0`, `w_k ≥ 0`. Escrevendo
`d_k = ∂f/∂θ_k = -∂ℓ/∂θ_k` (a mesma notação do texto, linha 1688), as
condições de KKT da eq. `kkt` com o subgradiente exato de `|θ_k|` são:

* `k ∈ 𝒫`, `θ_k > 0`:  `d_k + η w_k = 0`;  `θ_k < 0`:  `d_k - η w_k = 0`;
* `k ∈ 𝒫`, `θ_k = 0`:  `|d_k| ≤ η w_k`;
* `k ∉ 𝒫`, livre:  `d_k = 0`;
* coordenada com cota inferior `θ_k ≥ b_k` (a caixa `ζ ≥ -1/2`):
  `d_k ≥ 0` se `θ_k = b_k` (multiplicador não negativo) e `d_k = 0` se
  `θ_k > b_k`.

Provamos três coisas.

1. **Necessidade, sem convexidade** (`kkt_necessary`). Se `θ̂` é mínimo
   LOCAL de `Q` na caixa e `f` é diferenciável em `θ̂`, então `θ̂` satisfaz as
   condições acima. A prova anda em cada eixo coordenado: na direção
   `+e_k` e na `-e_k`, `Q` não pode descer; dividindo por `t` e fazendo
   `t → 0` sai a desigualdade de cada lado (é o "bico" de `|x|`: as
   derivadas laterais de `η w_k |θ_k|` em `0` são `+η w_k` e `-η w_k`). Esta é
   a direção que vale para a log-verossimilhança do NHPP, que NÃO é convexa
   (linha 1130): passar no KKT é condição necessária de mínimo local.
2. **Suficiência, com convexidade** (`kkt_sufficient`). Se, além disso, `f`
   é convexa na caixa, KKT ⇒ `θ̂` é mínimo GLOBAL de `Q` na caixa. A prova
   soma a desigualdade da reta tangente, `f(θ) ≥ f(θ̂) + Σ d_k (θ_k - θ̂_k)`
   (`first_order_of_convex`), com a desigualdade de subgradiente de cada
   `|θ_k|`. A versão com restrições lineares gerais e multiplicadores,
   `kkt_sufficient_linear`, cobre o bloco de forma "checado em conjunto"
   (linhas 1702 a 1704): a cota `ξ(t) ≥ -1/2` nas duas pontas do registro é
   um par de restrições lineares em `(ξ_0, ξ_1)`.
3. **Sem convexidade, KKT não basta** (`kkt_not_sufficient_nonconvex`):
   `f(x) = -x²` satisfaz KKT em `0` e `0` não é mínimo local. É a resposta
   formal a "O KKT garante o mínimo global? Não" (guia, parte 2).

Por fim, o **limiar suave** (`softThr`): para `η ≥ 0`, o único minimizador
de `½(x - a)² + η|x|` é `sinal(a)[|a| - η]₊`, e vale até a desigualdade
quadrática `F(x) ≥ F(x*) + ½(x - x*)²` (`softThr_strong`).

## Mapa (texto → Lean)

* `θ` (linha 996) → `θ : ι → ℝ`, coordenadas indexadas por um tipo finito `ι`.
* `𝒫` (linha 1118) → `P : Finset ι`; `w_k` (eq. `adaptive_weights`) → `w`.
* `P_{η,1}(θ)` sem suavização (eq. `elnet_pen` com `α = 1`, `ε = 0`) →
  `η * l1pen P w θ`; `Q` (eq. `penalized_nllh`) → `Qobj f η P w`.
* Caixa da forma (linhas 1046 a 1050, 1699 a 1702) → `box B b`
  (`θ_k ≥ b_k` para `k ∈ B`).
* `d_k` (linha 1688) → `f' (ek k)`, a derivada de `f` na direção `e_k`.
* Eq. `kkt` + cota → `KKT`.
* Limiar suave (guia, parte 1) → `softThr`, `lasso1`.

## Hipóteses e escolhas (comparação com o texto)

1. **Penalidade exata, não suavizada.** O otimizador usa
   `√(θ_k² + ε)` (linhas 1101 e 1111 a 1117) e o texto confere a solução com
   o subgradiente EXATO (linhas 1686 a 1687). Formalizamos o problema exato
   (`ε = 0`, `α = 1`). A regra numérica `|θ_k| < δ_act` ⇒ "zero" e a
   tolerância `5·10⁻⁴ m` (linhas 1704 a 1706) são critérios numéricos de
   aceitação, não teoremas, e ficam fora.
2. **Imprecisão menor na eq. `kkt`** (linha 1691): a primeira linha usa
   `∂P_{η,α}/∂θ_k`, a derivada da penalidade SUAVIZADA,
   `η w_k θ_k/√(θ_k² + ε)`, e não `η w_k sinal(θ_k)`. Para
   `|θ_k| ≥ δ_act = 10⁻²` e `ε = 10⁻¹⁰` a diferença relativa é menor que
   `10⁻⁶`, então não afeta o critério; mas, a rigor, a "condição de KKT com o
   subgradiente exato" é a deste arquivo.
3. **Separabilidade** em `kkt_necessary`/`kkt_sufficient`: as coordenadas com
   cota não são penalizadas (`Disjoint P B`). É o caso sem tendência na forma
   (`ζ = ξ_0`, intercepto não penalizado, linha 1050). Com tendência
   penalizada na forma, a penalidade `w|ξ_1|` não é separável nas
   coordenadas `ζ`, e o texto checa o bloco em conjunto: para isso há a
   suficiência em forma de multiplicadores (`kkt_sufficient_linear`). A
   NECESSIDADE no caso conjunto (existência dos multiplicadores, lema de
   Farkas) não foi formalizada: lacuna declarada.
4. **Θ.** O texto define `Θ` também pela condição de suporte das
   excedências (linha 1128). Essa condição é aberta (desigualdades estritas),
   logo perto de `θ̂` só a caixa importa: por isso o mínimo local é tomado
   relativo à caixa.
5. Para a necessidade basta `f` diferenciável (Fréchet) em `θ̂`; para a
   suficiência, `f` convexa na caixa e diferenciável em `θ̂`. Pesos `w_k ≥ 0`
   e `η ≥ 0` (o texto tem `w_k > 0`, `η ≥ 0`).

Nada é falso no texto: a linha 1130 ("the objective is non-convex, ... not
claimed to locate a unique global minimizer") é exatamente o que
`kkt_necessary` + `kkt_not_sufficient_nonconvex` dizem.
-/
import Mathlib

open Filter Topology Set

namespace MargEVT
namespace LassoKKT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Definições -/

/-- Vetor canônico `e_k`. -/
def ek (k : ι) : ι → ℝ := fun j => if k = j then 1 else 0

/-- Penalidade ℓ₁ ponderada exata: `Σ_{k ∈ 𝒫} w_k |θ_k|`. -/
noncomputable def l1pen (P : Finset ι) (w : ι → ℝ) (θ : ι → ℝ) : ℝ :=
  ∑ k, if k ∈ P then w k * |θ k| else 0

/-- Objetivo penalizado `Q(θ) = f(θ) + η Σ_{k ∈ 𝒫} w_k |θ_k|`
(eq. `penalized_nllh` com `α = 1`, sem suavização). -/
noncomputable def Qobj (f : (ι → ℝ) → ℝ) (η : ℝ) (P : Finset ι) (w : ι → ℝ)
    (θ : ι → ℝ) : ℝ :=
  f θ + η * l1pen P w θ

/-- Caixa: `θ_k ≥ b_k` para `k ∈ B` (a cota `ζ ≥ -1/2`). -/
def box (B : Finset ι) (b : ι → ℝ) : Set (ι → ℝ) := {θ | ∀ k ∈ B, b k ≤ θ k}

/-- **Condições de KKT** (eq. `kkt` com o subgradiente exato, mais a cota),
com `g k = d_k = ∂f/∂θ_k`. -/
structure KKT (g : ι → ℝ) (η : ℝ) (P B : Finset ι) (w b θ : ι → ℝ) : Prop where
  pos : ∀ k ∈ P, 0 < θ k → g k + η * w k = 0
  neg : ∀ k ∈ P, θ k < 0 → g k - η * w k = 0
  zero : ∀ k ∈ P, θ k = 0 → |g k| ≤ η * w k
  atBound : ∀ k ∈ B, θ k = b k → 0 ≤ g k
  freeBox : ∀ k ∈ B, b k < θ k → g k = 0
  unpen : ∀ k, k ∉ P → k ∉ B → g k = 0

/-! ## Ferramentas -/

/-- Um funcional linear em `ℝ^ι` é `L v = Σ_k v_k L(e_k)`. -/
lemma clm_apply_eq_sum (L : (ι → ℝ) →L[ℝ] ℝ) (v : ι → ℝ) :
    L v = ∑ k, v k * L (ek k) := by
  exact L.toLinearMap.pi_apply_eq_sum_univ v

/-- Derivada de `f` ao longo da reta `t ↦ x + t v`. -/
lemma hasDerivAt_line {f : (ι → ℝ) → ℝ} {f' : (ι → ℝ) →L[ℝ] ℝ} {x : ι → ℝ}
    (hf : HasFDerivAt f f' x) (v : ι → ℝ) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (f' v) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hf0 : HasFDerivAt f f' (x + (0 : ℝ) • v) := by simpa using hf
  exact hf0.comp_hasDerivAt 0 h1

/-- **Desigualdade da reta tangente** para `f` convexa:
`f(y) ≥ f(x) + f'(x)(y - x)`. -/
theorem first_order_of_convex {S : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ}
    {f' : (ι → ℝ) →L[ℝ] ℝ} {x y : ι → ℝ}
    (hconv : ConvexOn ℝ S f) (hx : x ∈ S) (hy : y ∈ S) (hf : HasFDerivAt f f' x) :
    f x + f' (y - x) ≤ f y := by
  have hline := hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_line hf (y - x))
  have hlim := hline.mono_left
    (nhdsWithin_mono _ (fun t (ht : t ∈ Ioi (0 : ℝ)) => (show (0 : ℝ) < t from ht).ne'))
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t⁻¹ • (f (x + (0 + t) • (y - x)) - f (x + (0 : ℝ) • (y - x))) ≤ f y - f x := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    have hc := hconv.2 hx hy (by linarith [ht.2] : 0 ≤ 1 - t) ht.1.le
      (by ring : (1 - t) + t = 1)
    have he : (1 - t) • x + t • y = x + t • (y - x) := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [he] at hc
    simp only [smul_eq_mul] at hc
    rw [inv_mul_le_iff₀ ht.1]
    nlinarith
  have := le_of_tendsto hlim hev
  linarith

/-- Mínimo local na caixa ⇒ mínimo ao longo de cada reta, perto de `t = 0`. -/
lemma line_min {F : (ι → ℝ) → ℝ} {S : Set (ι → ℝ)} {x : ι → ℝ}
    (hmin : IsLocalMinOn F S x) (v : ι → ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), x + t • v ∈ S → F x ≤ F (x + t • v) := by
  have hc : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    have : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    simpa using this.tendsto 0
  exact hc.eventually (eventually_nhdsWithin_iff.1 hmin)

/-- Derivada lateral direita: se `φ(0) ≤ φ(t)` para `t > 0` pequeno, então
`φ'(0) ≥ 0`. -/
lemma deriv_nonneg_of_right {φ : ℝ → ℝ} {a : ℝ} (hφ : HasDerivAt φ a 0)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ 0 ≤ φ t) : 0 ≤ a := by
  have hs := (hasDerivAt_iff_tendsto_slope_zero.1 hφ).mono_left
    (nhdsWithin_mono _ (fun t (ht : t ∈ Ioi (0 : ℝ)) => (show (0 : ℝ) < t from ht).ne'))
  refine ge_of_tendsto hs ?_
  filter_upwards [h, self_mem_nhdsWithin] with t ht htpos
  simp only [zero_add, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 (le_of_lt htpos)) (by linarith)

/-- Derivada lateral esquerda: se `φ(0) ≤ φ(t)` para `t < 0` pequeno, então
`φ'(0) ≤ 0`. -/
lemma deriv_nonpos_of_left {φ : ℝ → ℝ} {a : ℝ} (hφ : HasDerivAt φ a 0)
    (h : ∀ᶠ t in 𝓝[<] (0 : ℝ), φ 0 ≤ φ t) : a ≤ 0 := by
  have hs := (hasDerivAt_iff_tendsto_slope_zero.1 hφ).mono_left
    (nhdsWithin_mono _ (fun t (ht : t ∈ Iio (0 : ℝ)) => (show t < 0 from ht).ne))
  refine le_of_tendsto hs ?_
  filter_upwards [h, self_mem_nhdsWithin] with t ht htneg
  simp only [zero_add, smul_eq_mul]
  have hinv : t⁻¹ < 0 := inv_lt_zero.2 htneg
  nlinarith

lemma ek_apply (k j : ι) : ek k j = if k = j then 1 else 0 := rfl

/-- A penalidade ao longo do eixo `k`. -/
lemma l1pen_line (P : Finset ι) (w θ : ι → ℝ) (k : ι) (t : ℝ) :
    l1pen P w (θ + t • ek k) =
      l1pen P w θ + (if k ∈ P then w k * (|θ k + t| - |θ k|) else 0) := by
  unfold l1pen
  have hpt : ∀ j, (if j ∈ P then w j * |(θ + t • ek k) j| else 0) =
      (if j ∈ P then w j * |θ j| else 0) +
        (if j = k then (if k ∈ P then w k * (|θ k + t| - |θ k|) else 0) else 0) := by
    intro j
    by_cases hjk : j = k
    · subst hjk
      simp only [Pi.add_apply, Pi.smul_apply, ek_apply, if_true, smul_eq_mul, mul_one]
      split_ifs <;> ring
    · have hkj : k ≠ j := fun h => hjk h.symm
      simp [ek_apply, hkj, hjk]
  rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- A reta `θ + t e_k` fica na caixa se a coordenada `k` respeita a cota. -/
lemma mem_box_line {B : Finset ι} {b θ : ι → ℝ} (hθ : θ ∈ box B b) (k : ι) (t : ℝ)
    (h : k ∈ B → b k ≤ θ k + t) : θ + t • ek k ∈ box B b := by
  intro j hj
  by_cases hjk : j = k
  · subst hjk
    simpa [ek_apply] using h hj
  · have hkj : k ≠ j := fun h => hjk h.symm
    simpa [ek_apply, hkj] using hθ j hj

/-! ## 1. Necessidade (sem convexidade) -/

/-- **KKT é necessário para mínimo local** (sem convexidade). Se `f` é
diferenciável em `θ̂` e `θ̂` é mínimo local de `Q` na caixa, com as coordenadas
de cota não penalizadas, então `θ̂` satisfaz a eq. `kkt` exata e as condições
de multiplicador da cota, com `d_k = f'(θ̂) e_k`. -/
theorem kkt_necessary {f : (ι → ℝ) → ℝ} {f' : (ι → ℝ) →L[ℝ] ℝ} {η : ℝ}
    {P B : Finset ι} {w b θh : ι → ℝ}
    (hdisj : Disjoint P B) (hf : HasFDerivAt f f' θh) (hθ : θh ∈ box B b)
    (hmin : IsLocalMinOn (Qobj f η P w) (box B b) θh) :
    KKT (fun k => f' (ek k)) η P B w b θh := by
  -- ao longo do eixo k: Q(θ̂ + t e_k) - Q(θ̂) = f(θ̂ + t e_k) - f(θ̂) + η·(variação da penalidade)
  have hQ : ∀ k t, Qobj f η P w (θh + t • ek k) =
      f (θh + t • ek k) + η * l1pen P w θh +
        η * (if k ∈ P then w k * (|θh k + t| - |θh k|) else 0) := by
    intro k t; unfold Qobj; rw [l1pen_line]; ring
  have hQ0 : Qobj f η P w θh = f θh + η * l1pen P w θh := rfl
  have hmink : ∀ k, ∀ᶠ t in 𝓝 (0 : ℝ),
      θh + t • ek k ∈ box B b → Qobj f η P w θh ≤ Qobj f η P w (θh + t • ek k) :=
    fun k => line_min hmin (ek k)
  -- funções auxiliares ao longo do eixo
  have hd : ∀ k, HasDerivAt (fun t : ℝ => f (θh + t • ek k)) (f' (ek k)) 0 :=
    fun k => hasDerivAt_line hf (ek k)
  have hf0 : ∀ k, f (θh + (0 : ℝ) • ek k) = f θh := fun k => by simp
  -- coordenada penalizada: nunca tem cota
  have hPB : ∀ k ∈ P, k ∉ B := fun k hk hkB =>
    Finset.disjoint_left.1 hdisj hk hkB
  -- ψ_c(t) = f(θ̂ + t e_k) + c t
  have hψ : ∀ k (c : ℝ), HasDerivAt (fun t : ℝ => f (θh + t • ek k) + c * t)
      (f' (ek k) + c) 0 := by
    intro k c
    have h2 : HasDerivAt (fun t : ℝ => c * t) c 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul c
    exact (hd k).add h2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- θ̂_k > 0: |θ̂_k + t| - |θ̂_k| = t perto de 0, mínimo local de ψ_{ηw}
    intro k hk hpos
    have hloc : IsLocalMin (fun t : ℝ => f (θh + t • ek k) + η * w k * t) 0 := by
      have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), -θh k < t :=
        lt_mem_nhds (by linarith)
      filter_upwards [hmink k, hnear] with t ht hnt
      have hmem := mem_box_line hθ k t (fun hkB => absurd hkB (hPB k hk))
      have h1 := ht hmem
      rw [hQ, hQ0, if_pos hk, abs_of_pos hpos, abs_of_pos (by linarith : 0 < θh k + t)] at h1
      simp only [zero_smul, add_zero, mul_zero]
      nlinarith
    exact hloc.hasDerivAt_eq_zero (hψ k (η * w k))
  · intro k hk hneg
    have hloc : IsLocalMin (fun t : ℝ => f (θh + t • ek k) + (-(η * w k)) * t) 0 := by
      have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), t < -θh k :=
        gt_mem_nhds (by linarith)
      filter_upwards [hmink k, hnear] with t ht hnt
      have hmem := mem_box_line hθ k t (fun hkB => absurd hkB (hPB k hk))
      have h1 := ht hmem
      rw [hQ, hQ0, if_pos hk, abs_of_neg hneg, abs_of_neg (by linarith : θh k + t < 0)] at h1
      simp only [zero_smul, add_zero, mul_zero]
      nlinarith
    have := hloc.hasDerivAt_eq_zero (hψ k (-(η * w k)))
    show f' (ek k) - η * w k = 0
    linarith
  · -- θ̂_k = 0: derivadas laterais
    intro k hk hz
    have hr : 0 ≤ f' (ek k) + η * w k := by
      refine deriv_nonneg_of_right (hψ k (η * w k)) ?_
      filter_upwards [nhdsWithin_le_nhds (hmink k), self_mem_nhdsWithin] with t ht htpos
      have htp : (0 : ℝ) < t := htpos
      have hmem := mem_box_line hθ k t (fun hkB => absurd hkB (hPB k hk))
      have h1 := ht hmem
      rw [hQ, hQ0, if_pos hk, hz, zero_add, abs_zero, abs_of_pos htp] at h1
      simp only [zero_smul, add_zero, mul_zero]
      nlinarith
    have hl : f' (ek k) + (-(η * w k)) ≤ 0 := by
      refine deriv_nonpos_of_left (hψ k (-(η * w k))) ?_
      filter_upwards [nhdsWithin_le_nhds (hmink k), self_mem_nhdsWithin] with t ht htneg
      have htn : t < 0 := htneg
      have hmem := mem_box_line hθ k t (fun hkB => absurd hkB (hPB k hk))
      have h1 := ht hmem
      rw [hQ, hQ0, if_pos hk, hz, zero_add, abs_zero, abs_of_neg htn] at h1
      simp only [zero_smul, add_zero, mul_zero]
      nlinarith
    show |f' (ek k)| ≤ η * w k
    rw [abs_le]
    constructor <;> linarith
  · -- na cota: só t > 0 é viável
    intro k hkB hbd
    have hkP : k ∉ P := fun hkP => hPB k hkP hkB
    refine deriv_nonneg_of_right (φ := fun t => f (θh + t • ek k)) (hd k) ?_
    filter_upwards [nhdsWithin_le_nhds (hmink k), self_mem_nhdsWithin] with t ht htpos
    have htp : (0 : ℝ) < t := htpos
    have hmem := mem_box_line hθ k t (fun _ => by rw [hbd]; linarith)
    have h1 := ht hmem
    rw [hQ, hQ0, if_neg hkP] at h1
    simp only [hf0]
    linarith
  · -- acima da cota: mínimo local dos dois lados
    intro k hkB hlt
    have hkP : k ∉ P := fun hkP => hPB k hkP hkB
    have hloc : IsLocalMin (fun t : ℝ => f (θh + t • ek k)) 0 := by
      have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), b k - θh k < t := lt_mem_nhds (by linarith)
      filter_upwards [hmink k, hnear] with t ht hnt
      have hmem := mem_box_line hθ k t (fun _ => by linarith)
      have h1 := ht hmem
      rw [hQ, hQ0, if_neg hkP] at h1
      simp only [zero_smul, add_zero]
      linarith
    exact hloc.hasDerivAt_eq_zero (hd k)
  · -- não penalizada e livre
    intro k hkP hkB
    have hloc : IsLocalMin (fun t : ℝ => f (θh + t • ek k)) 0 := by
      filter_upwards [hmink k] with t ht
      have hmem := mem_box_line hθ k t (fun h => absurd h hkB)
      have h1 := ht hmem
      rw [hQ, hQ0, if_neg hkP] at h1
      simp only [zero_smul, add_zero]
      linarith
    exact hloc.hasDerivAt_eq_zero (hd k)

/-! ## 2. Suficiência (com convexidade) -/

lemma box_convex (B : Finset ι) (b : ι → ℝ) : Convex ℝ (box B b) := by
  intro x hx y hy s t hs ht hst k hk
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 := hx k hk
  have h2 := hy k hk
  have e : b k = s * b k + t * b k := by rw [← add_mul, hst, one_mul]
  nlinarith [mul_nonneg hs (sub_nonneg.2 h1), mul_nonneg ht (sub_nonneg.2 h2)]

/-- **KKT é suficiente no caso convexo.** Se `f` é convexa na caixa,
diferenciável em `θ̂ ∈ caixa`, `η ≥ 0`, `w ≥ 0` e `θ̂` satisfaz KKT, então
`θ̂` é mínimo global de `Q` na caixa. -/
theorem kkt_sufficient {f : (ι → ℝ) → ℝ} {f' : (ι → ℝ) →L[ℝ] ℝ} {η : ℝ}
    {P B : Finset ι} {w b θh : ι → ℝ}
    (hdisj : Disjoint P B) (hη : 0 ≤ η) (hw : ∀ k, 0 ≤ w k)
    (hconv : ConvexOn ℝ (box B b) f) (hf : HasFDerivAt f f' θh) (hθ : θh ∈ box B b)
    (hK : KKT (fun k => f' (ek k)) η P B w b θh) :
    ∀ θ ∈ box B b, Qobj f η P w θh ≤ Qobj f η P w θ := by
  have Kpos : ∀ k ∈ P, 0 < θh k → f' (ek k) + η * w k = 0 := hK.pos
  have Kneg : ∀ k ∈ P, θh k < 0 → f' (ek k) - η * w k = 0 := hK.neg
  have Kzero : ∀ k ∈ P, θh k = 0 → |f' (ek k)| ≤ η * w k := hK.zero
  have Kat : ∀ k ∈ B, θh k = b k → 0 ≤ f' (ek k) := hK.atBound
  have Kfree : ∀ k ∈ B, b k < θh k → f' (ek k) = 0 := hK.freeBox
  have Kun : ∀ k, k ∉ P → k ∉ B → f' (ek k) = 0 := hK.unpen
  intro θ hθ'
  have h1 := first_order_of_convex hconv hθ hθ' hf
  rw [clm_apply_eq_sum] at h1
  have hterm : ∀ k, 0 ≤ (θ - θh) k * f' (ek k) +
      η * ((if k ∈ P then w k * |θ k| else 0) - (if k ∈ P then w k * |θh k| else 0)) := by
    intro k
    simp only [Pi.sub_apply]
    have hηw : 0 ≤ η * w k := mul_nonneg hη (hw k)
    by_cases hP : k ∈ P
    · simp only [if_pos hP]
      rcases lt_trichotomy (θh k) 0 with hneg | hz | hpos
      · have hg : f' (ek k) = η * w k := by have := Kneg k hP hneg; linarith
        rw [hg, abs_of_neg hneg]
        have : 0 ≤ θ k + |θ k| := by have := neg_abs_le (θ k); linarith
        nlinarith [mul_nonneg hηw this]
      · have hg := Kzero k hP hz
        rw [hz, abs_zero]
        have h2 : -(|θ k| * |f' (ek k)|) ≤ θ k * f' (ek k) := by
          rw [← abs_mul]; exact neg_abs_le _
        have h3 : |θ k| * |f' (ek k)| ≤ |θ k| * (η * w k) :=
          mul_le_mul_of_nonneg_left hg (abs_nonneg _)
        nlinarith
      · have hg : f' (ek k) = -(η * w k) := by have := Kpos k hP hpos; linarith
        rw [hg, abs_of_pos hpos]
        have : 0 ≤ |θ k| - θ k := by have := le_abs_self (θ k); linarith
        nlinarith [mul_nonneg hηw this]
    · simp only [if_neg hP, sub_self, mul_zero, add_zero]
      by_cases hB : k ∈ B
      · rcases (hθ k hB).lt_or_eq with hlt | heq
        · rw [Kfree k hB hlt, mul_zero]
        · have hg := Kat k hB heq.symm
          have : 0 ≤ θ k - θh k := by have := hθ' k hB; linarith
          exact mul_nonneg this hg
      · rw [Kun k hP hB, mul_zero]
  have hsum := Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => hterm k)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hsum
  unfold Qobj l1pen
  linarith

/-- **Suficiência com restrições lineares gerais e multiplicadores** (o bloco
de forma checado em conjunto). Restrições `b_j ≤ Σ_k c_{jk} θ_k`
(por exemplo `ξ_0 + ξ_1 τ_min ≥ -1/2` e `ξ_0 + ξ_1 τ_max ≥ -1/2`);
subgradientes `s_k ∈ ∂|θ̂_k|` (`|s_k| ≤ 1`, `s_k θ̂_k = |θ̂_k|`);
multiplicadores `ν_j ≥ 0` com folga complementar; estacionariedade
`d_k + η w_k s_k [k ∈ 𝒫] - Σ_j ν_j c_{jk} = 0`. Com `f` convexa, `θ̂` é
mínimo global. -/
theorem kkt_sufficient_linear {J : Type*} [Fintype J]
    {f : (ι → ℝ) → ℝ} {f' : (ι → ℝ) →L[ℝ] ℝ} {η : ℝ} {P : Finset ι} {w θh : ι → ℝ}
    {c : J → ι → ℝ} {b : J → ℝ} (hη : 0 ≤ η) (hw : ∀ k, 0 ≤ w k)
    (hconv : ConvexOn ℝ {θ | ∀ j, b j ≤ ∑ k, c j k * θ k} f) (hf : HasFDerivAt f f' θh)
    (hθ : ∀ j, b j ≤ ∑ k, c j k * θh k)
    (s : ι → ℝ) (ν : J → ℝ)
    (hs : ∀ k ∈ P, |s k| ≤ 1 ∧ s k * θh k = |θh k|) (hν : ∀ j, 0 ≤ ν j)
    (hcs : ∀ j, ν j * (∑ k, c j k * θh k - b j) = 0)
    (hstat : ∀ k, f' (ek k) + (if k ∈ P then η * w k * s k else 0) -
      ∑ j, ν j * c j k = 0) :
    ∀ θ, (∀ j, b j ≤ ∑ k, c j k * θ k) → Qobj f η P w θh ≤ Qobj f η P w θ := by
  intro θ hθ'
  have h1 := first_order_of_convex hconv hθ hθ' hf
  rw [clm_apply_eq_sum] at h1
  simp only [Pi.sub_apply] at h1
  -- d_k = Σ_j ν_j c_jk - [k ∈ P] η w_k s_k
  have hg : ∀ k, f' (ek k) = ∑ j, ν j * c j k - (if k ∈ P then η * w k * s k else 0) := by
    intro k; have := hstat k; linarith
  -- parte das restrições: Σ_k Δ_k Σ_j ν_j c_jk = Σ_j ν_j (Σ_k c_jk θ_k - b_j) ≥ 0
  have hcon : 0 ≤ ∑ k, (θ k - θh k) * ∑ j, ν j * c j k := by
    have e : ∑ k, (θ k - θh k) * ∑ j, ν j * c j k =
        ∑ j, ν j * (∑ k, c j k * θ k - ∑ k, c j k * θh k) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [e]
    refine Finset.sum_nonneg fun j _ => ?_
    have hc := hcs j
    have : ν j * (∑ k, c j k * θ k - ∑ k, c j k * θh k) =
        ν j * (∑ k, c j k * θ k - b j) - ν j * (∑ k, c j k * θh k - b j) := by ring
    rw [this, hc, sub_zero]
    exact mul_nonneg (hν j) (by linarith [hθ' j])
  -- parte da penalidade, coordenada a coordenada
  have hpen : ∀ k, 0 ≤ -((θ k - θh k) * (if k ∈ P then η * w k * s k else 0)) +
      η * ((if k ∈ P then w k * |θ k| else 0) - (if k ∈ P then w k * |θh k| else 0)) := by
    intro k
    by_cases hP : k ∈ P
    · simp only [if_pos hP]
      obtain ⟨hs1, hs2⟩ := hs k hP
      have hsθ : s k * θ k ≤ |θ k| := by
        calc s k * θ k ≤ |s k * θ k| := le_abs_self _
          _ = |s k| * |θ k| := abs_mul _ _
          _ ≤ 1 * |θ k| := mul_le_mul_of_nonneg_right hs1 (abs_nonneg _)
          _ = |θ k| := one_mul _
      have hηw : 0 ≤ η * w k := mul_nonneg hη (hw k)
      have : -((θ k - θh k) * (η * w k * s k)) + η * (w k * |θ k| - w k * |θh k|) =
          (η * w k) * (|θ k| - s k * θ k) + (η * w k) * (s k * θh k - |θh k|) := by ring
      rw [this, hs2, sub_self, mul_zero, add_zero]
      exact mul_nonneg hηw (by linarith)
    · simp [hP]
  have hsum := Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => hpen k)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hsum
  have hexp : ∑ k, (θ k - θh k) * f' (ek k) =
      ∑ k, (θ k - θh k) * ∑ j, ν j * c j k -
        ∑ k, (θ k - θh k) * (if k ∈ P then η * w k * s k else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hg k]; ring
  have hneg : ∑ k, -((θ k - θh k) * (if k ∈ P then η * w k * s k else 0)) =
      -∑ k, (θ k - θh k) * (if k ∈ P then η * w k * s k else 0) := by
    rw [Finset.sum_neg_distrib]
  rw [hneg] at hsum
  unfold Qobj l1pen
  linarith

/-! ## 3. Sem convexidade, KKT não basta -/

/-- `f(x) = -x²`: em `x = 0` a derivada é `0` (KKT de uma coordenada não
penalizada e livre), mas `0` não é mínimo local. -/
theorem kkt_not_sufficient_nonconvex :
    HasDerivAt (fun x : ℝ => -x ^ 2) 0 0 ∧ ¬ IsLocalMin (fun x : ℝ => -x ^ 2) 0 := by
  constructor
  · have h := (hasDerivAt_pow 2 (0 : ℝ)).neg
    convert h using 1
    simp
  · intro h
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h
    have hx : dist (δ / 2) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
    have := hball hx
    simp only at this
    nlinarith

/-! ## 4. O limiar suave (LASSO escalar) -/

/-- Objetivo escalar `½(x - a)² + η|x|`. -/
noncomputable def lasso1 (a η x : ℝ) : ℝ := (x - a) ^ 2 / 2 + η * |x|

/-- Limiar suave `sinal(a)[|a| - η]₊`, escrito por casos. -/
noncomputable def softThr (a η : ℝ) : ℝ :=
  if η < a then a - η else if a < -η then a + η else 0

/-- **O limiar suave é o minimizador, com folga quadrática**:
`F(x) ≥ F(x*) + ½(x - x*)²` para todo `x`, onde `x* = softThr a η`. -/
theorem softThr_strong {a η : ℝ} (hη : 0 ≤ η) (x : ℝ) :
    lasso1 a η (softThr a η) + (x - softThr a η) ^ 2 / 2 ≤ lasso1 a η x := by
  unfold lasso1 softThr
  have h1 : η * x ≤ η * |x| := mul_le_mul_of_nonneg_left (le_abs_self x) hη
  have h2 : -(η * x) ≤ η * |x| := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le x) hη; linarith
  split_ifs with ha hb
  · rw [abs_of_pos (by linarith : 0 < a - η)]; nlinarith
  · rw [abs_of_neg (by linarith : a + η < 0)]; nlinarith
  · push Not at ha hb
    rw [abs_zero]
    rcases abs_cases x with ⟨hx, hx0⟩ | ⟨hx, hx0⟩ <;> rw [hx] <;> nlinarith

/-- O limiar suave é o ÚNICO minimizador. -/
theorem softThr_unique {a η x : ℝ} (hη : 0 ≤ η)
    (hx : lasso1 a η x ≤ lasso1 a η (softThr a η)) : x = softThr a η := by
  have := softThr_strong (a := a) hη x
  have hsq : (x - softThr a η) ^ 2 ≤ 0 := by linarith
  have : (x - softThr a η) ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
  exact sub_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)

/-- Igual à fórmula do guia: `x* = sinal(a)·max(|a| - η, 0)`. -/
theorem softThr_eq_sign {a η : ℝ} (hη : 0 ≤ η) :
    softThr a η = Real.sign a * max (|a| - η) 0 := by
  unfold softThr
  split_ifs with ha hb
  · have hapos : 0 < a := by linarith
    rw [Real.sign_of_pos hapos, abs_of_pos hapos, max_eq_left (by linarith)]; ring
  · have haneg : a < 0 := by linarith
    rw [Real.sign_of_neg haneg, abs_of_neg haneg, max_eq_left (by linarith)]; ring
  · push Not at ha hb
    have habs : |a| ≤ η := abs_le.2 ⟨hb, ha⟩
    rw [max_eq_right (by linarith)]
    ring

/-- Os três exemplos do guia (`η = 1`): `2,5 ↦ 1,5`, `0,7 ↦ 0`, `-3 ↦ -2`. -/
example : softThr 2.5 1 = 1.5 ∧ softThr 0.7 1 = 0 ∧ softThr (-3) 1 = -2 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [softThr]

end LassoKKT
end MargEVT

#print axioms MargEVT.LassoKKT.first_order_of_convex
#print axioms MargEVT.LassoKKT.kkt_necessary
#print axioms MargEVT.LassoKKT.kkt_sufficient
#print axioms MargEVT.LassoKKT.kkt_sufficient_linear
#print axioms MargEVT.LassoKKT.kkt_not_sufficient_nonconvex
#print axioms MargEVT.LassoKKT.softThr_strong
#print axioms MargEVT.LassoKKT.softThr_unique
#print axioms MargEVT.LassoKKT.softThr_eq_sign
