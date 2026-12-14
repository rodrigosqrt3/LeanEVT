/-
Fecha duas lacunas declaradas em `VARStable.lean` (item 1 das hipóteses):

(a) a passagem do VAR(p) (eq. `var_generator`, 03_methodology.tex, linhas
    3157 a 3160) para a forma companheira `S_k = F S_{k-1} + E_k` (linhas
    3199 a 3200 da prova de `prop:var_stationary_law`);
(b) a equivalência das linhas 3166 a 3177: todas as raízes de
    `det(I - Σ_{i=1}^p Φ_i z^i) = 0` (eq. `var_stability_det`) ficam fora do
    círculo unitário ⇔ todos os autovalores da companheira `F` ficam dentro
    ⇔ `ρ(F) < 1`.

## Como ler este arquivo (para a defesa)

**A matriz companheira.** Empilhando `p` defasagens, o estado é
`S_k = (V_k, V_{k-1}, ..., V_{k-p+1})`. O primeiro bloco da recursão é o
próprio VAR; os outros só "empurram" cada defasagem uma posição para baixo:

      ⎡ Φ_1  Φ_2  ...  Φ_{p-1}  Φ_p ⎤
  F = ⎢  I    0   ...    0       0  ⎥ ,     E_k = (ε_k, 0, ..., 0).
      ⎢  0    I   ...    0       0  ⎥
      ⎣  0    0   ...    I       0  ⎦

**Autovalores de F.** Se `F x = λ x` com `x = (x_0, ..., x_{p-1})`, as
linhas de baixo dizem `x_{i-1} = λ x_i`, logo `x_i = λ^{p-1-i} w` com
`w = x_{p-1}` (e `w ≠ 0`, senão `x = 0`). A primeira linha vira

  `(λ^p I - Σ_i λ^{p-i} Φ_i) w = 0`,

isto é, `λ` é autovalor de `F` ⇔ `det(λ^p I - Σ λ^{p-i} Φ_i) = 0` (o
"polinômio característico padrão" da linha 3175). Para `z ≠ 0`, pondo
`λ = 1/z`, `λ^p I - Σ λ^{p-i} Φ_i = λ^p (I - Σ z^i Φ_i)`; como `λ^p ≠ 0`, `z` é
raiz de `var_stability_det` ⇔ `1/z` é autovalor de `F`. E `z = 0` nunca é
raiz (`det I = 1`). Portanto as raízes são exatamente os inversos dos
autovalores não nulos, e "|z| > 1 para toda raiz" ⇔ "|λ| < 1 para todo
autovalor" ⇔ `ρ(F) < 1` (o espectro de uma matriz é finito, então o supremo
é um máximo).

## Mapa (texto → Lean)

* `Φ_1, ..., Φ_p` (linha 3158) → `Φ : Fin (m+1) → Matrix ι ι K`, com
  `p = m + 1` e **`Φ j` = `Φ_{j+1}` do texto** (índices do Lean começam em 0).
* Companheira `F` (linhas 3174 e 3200) → `companion Φ`; estado `S_k` →
  `state V k` (bloco `i` = `V_{k-i}`); choque `E_k` → `shock ε k`.
* (a) `S_k = F S_{k-1} + E_k` → `companion_form`.
* "polinômio característico padrão" (linha 3175) → `stdPoly Φ λ` =
  `λ^p I - Σ λ^{p-i} Φ_i`; autovalor ⇔ `det(stdPoly) = 0` → `eigen_iff`,
  `mem_spectrum_companion_iff`.
* Eq. `var_stability_det` → `revDet Φ z = det(I - Σ z^i Φ_i)`;
  `root_iff_inv_mem_spectrum`, `revDet_zero_ne`.
* Equivalência das linhas 3173 a 3177 → `roots_outside_iff_eigs_inside`
  (matrizes complexas) e `roots_outside_iff_rho_lt_one` (coeficientes reais,
  `ρ` complexo, a mesma definição `rho` de `VARStable.lean`).
* Consequência usada na prova da proposição (linhas 3200 a 3202) →
  `geomDecay_of_roots_outside`: condição de raízes ⇒ `‖F^k‖ ≤ C r^k`.

## Hipóteses e escolhas

1. `p ≥ 1` (escrito `p = m + 1`): sem defasagem nenhuma não há VAR.
2. Corpo `K` qualquer para a álgebra; `ℂ` para a afirmação sobre módulos.
   Os autovalores são COMPLEXOS mesmo com `Φ_i` reais (ver `VARStable.lean`,
   item 2).
3. Em (a), a recursão é suposta no instante `k` e indexamos o tempo por `ℤ`
   (assim `V_{k-i}` sempre existe); a igualdade é exata, instante a instante.
4. Não está aqui (não é preciso para a afirmação do texto): a identidade
   polinomial `det(I - zF) = det(I - Σ z^i Φ_i)` como igualdade de
   determinantes para todo `z`. O que se prova é que os dois lados se anulam
   nos mesmos `z ≠ 0` (via autovalores), que é exatamente a equivalência
   enunciada no texto.

Nada é falso no texto.
-/
import Mathlib
import MargEVTFormal.VARStable

open Matrix
open scoped Matrix ENNReal NNReal

namespace MargEVT
namespace VARCompanion

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-! ## A matriz companheira e as duas regras de multiplicação -/

/-- **Matriz companheira** de um VAR(m+1). Linha de blocos `0`: `Φ_1 ... Φ_p`;
linha de blocos `i ≥ 1`: identidade na coluna de blocos `i - 1`. -/
def companion (Φ : Fin (m + 1) → Matrix ι ι K) :
    Matrix (Fin (m + 1) × ι) (Fin (m + 1) × ι) K :=
  Matrix.of fun r c =>
    if r.1 = 0 then Φ c.1 r.2 c.2
    else if c.1.val + 1 = r.1.val then (1 : Matrix ι ι K) r.2 c.2 else 0

/-- Bloco `i` de um vetor de estado. -/
def blk (x : Fin (m + 1) × ι → K) (i : Fin (m + 1)) : ι → K := fun a => x (i, a)

variable {Φ : Fin (m + 1) → Matrix ι ι K}

/-- Primeira linha de blocos: `(F x)_0 = Σ_j Φ_{j+1} x_j`. -/
lemma companion_mulVec_zero (x : Fin (m + 1) × ι → K) (a : ι) :
    (companion Φ *ᵥ x) (0, a) = ∑ j, (Φ j *ᵥ blk x j) a := by
  simp [companion, mulVec, dotProduct, Fintype.sum_prod_type, blk]

/-- Linhas de baixo: `(F x)_{i+1} = x_i` (a defasagem desce uma posição). -/
lemma companion_mulVec_succ (x : Fin (m + 1) × ι → K) (i : Fin m) (a : ι) :
    (companion Φ *ᵥ x) (i.succ, a) = x (i.castSucc, a) := by
  simp only [companion, mulVec, dotProduct, of_apply, Fintype.sum_prod_type]
  simp only [Fin.succ_ne_zero, if_false]
  rw [Finset.sum_eq_single i.castSucc]
  · simp [Matrix.one_apply]
  · intro j _ hj
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg]
    · simp
    · intro h
      apply hj
      ext
      simp only [Fin.val_succ, Fin.coe_castSucc] at h ⊢
      omega
  · simp

/-! ## (a) VAR(p) → forma companheira -/

/-- Estado empilhado `S_k = (V_k, V_{k-1}, ..., V_{k-m})`. -/
def state (V : ℤ → ι → K) (k : ℤ) : Fin (m + 1) × ι → K := fun r => V (k - r.1.val) r.2

/-- Choque da forma companheira `E_k = (ε_k, 0, ..., 0)`. -/
def shock (ε : ℤ → ι → K) (k : ℤ) : Fin (m + 1) × ι → K :=
  fun r => if r.1 = 0 then ε k r.2 else 0

/-- **Forma companheira (linhas 3199 a 3200).** Se no instante `k` vale o VAR
`V_k = Σ_{i=1}^{p} Φ_i V_{k-i} + ε_k` (eq. `var_generator`), então
`S_k = F S_{k-1} + E_k`. -/
theorem companion_form (V ε : ℤ → ι → K) (k : ℤ)
    (hk : V k = ∑ j : Fin (m + 1), Φ j *ᵥ V (k - 1 - j.val) + ε k) :
    state (m := m) V k = companion Φ *ᵥ state V (k - 1) + shock ε k := by
  funext r
  obtain ⟨i, a⟩ := r
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
  · rw [Pi.add_apply, companion_mulVec_zero]
    simp only [state, shock, Fin.val_zero, Nat.cast_zero, sub_zero]
    rw [hk]
    simp only [Pi.add_apply, Finset.sum_apply]
    rfl
  · rw [Pi.add_apply, companion_mulVec_succ]
    simp only [state, shock, if_neg (Fin.succ_ne_zero i'), add_zero, Fin.val_succ,
      Fin.coe_castSucc]
    congr 1
    push_cast
    ring

/-! ## (b) Autovalores de `F` e raízes de `det(I - Σ Φ_i z^i)` -/

/-- "Polinômio característico padrão" avaliado em `λ`:
`λ^p I - Σ_{i=1}^p λ^{p-i} Φ_i` (com `p = m + 1`, `i = j + 1`). -/
def stdPoly (Φ : Fin (m + 1) → Matrix ι ι K) (t : K) : Matrix ι ι K :=
  t ^ (m + 1) • (1 : Matrix ι ι K) - ∑ j : Fin (m + 1), t ^ (m - j.val) • Φ j

/-- Lado esquerdo de `var_stability_det`: `det(I - Σ_{i=1}^p Φ_i z^i)`. -/
def revDet (Φ : Fin (m + 1) → Matrix ι ι K) (z : K) : K :=
  det ((1 : Matrix ι ι K) - ∑ j : Fin (m + 1), z ^ (j.val + 1) • Φ j)

/-- Nas linhas de baixo, um autovetor satisfaz `x_i = λ^{m-i} x_m`. -/
lemma eigvec_blocks {x : Fin (m + 1) × ι → K} {t : K} (hx : companion Φ *ᵥ x = t • x)
    (d : ℕ) (hd : d ≤ m) :
    blk x ⟨m - d, by omega⟩ = t ^ d • blk x (Fin.last m) := by
  induction d with
  | zero => simp [Fin.last]
  | succ d ih =>
    have ih' := ih (by omega)
    funext a
    -- a linha de blocos `m - d` da equação de autovalor
    have hrow := congrFun hx (Fin.succ ⟨m - d - 1, by omega⟩, a)
    rw [companion_mulVec_succ] at hrow
    have e1 : (Fin.castSucc (⟨m - d - 1, by omega⟩ : Fin m)) = ⟨m - (d + 1), by omega⟩ := by
      ext; simp; omega
    have e2 : (Fin.succ (⟨m - d - 1, by omega⟩ : Fin m)) = ⟨m - d, by omega⟩ := by
      ext; simp; omega
    rw [e1, e2] at hrow
    have h3 := congrFun ih' a
    simp only [blk, Pi.smul_apply, smul_eq_mul] at hrow h3 ⊢
    rw [hrow, h3, pow_succ]
    ring

/-- **Autovalor de `F` ⇔ núcleo não trivial do polinômio padrão.** -/
theorem eigen_iff (t : K) :
    (∃ x ≠ 0, companion Φ *ᵥ x = t • x) ↔ (∃ w ≠ 0, stdPoly Φ t *ᵥ w = 0) := by
  constructor
  · rintro ⟨x, hx0, hx⟩
    set w := blk x (Fin.last m) with hw
    have hblk : ∀ j : Fin (m + 1), blk x j = t ^ (m - j.val) • w := by
      intro j
      have := eigvec_blocks hx (m - j.val) (by omega)
      have hj : (⟨m - (m - j.val), by omega⟩ : Fin (m + 1)) = j := by ext; simp; omega
      rwa [hj] at this
    refine ⟨w, ?_, ?_⟩
    · intro hw0
      apply hx0
      funext ⟨j, a⟩
      have := congrFun (hblk j) a
      simp only [blk, hw0, smul_zero, Pi.zero_apply] at this
      simpa using this
    · -- primeira linha de blocos
      funext a
      have hrow := congrFun hx (0, a)
      rw [companion_mulVec_zero] at hrow
      have h0 := congrFun (hblk 0) a
      simp only [blk, Pi.smul_apply, smul_eq_mul, Fin.val_zero, Nat.sub_zero] at hrow h0
      simp only [stdPoly, sub_mulVec, smul_mulVec, one_mulVec, sum_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.zero_apply]
      simp only [hblk, mulVec_smul, Pi.smul_apply, smul_eq_mul] at hrow
      rw [hrow, h0, pow_succ]
      ring
  · rintro ⟨w, hw0, hw⟩
    refine ⟨fun r => t ^ (m - r.1.val) * w r.2, ?_, ?_⟩
    · intro h
      apply hw0
      funext a
      have := congrFun h (Fin.last m, a)
      simpa using this
    · funext ⟨i, a⟩
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · rw [companion_mulVec_zero]
        have hwa := congrFun hw a
        simp only [stdPoly, sub_mulVec, smul_mulVec, one_mulVec, sum_mulVec, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.zero_apply, sub_eq_zero] at hwa
        have hb : ∀ j : Fin (m + 1), blk (fun r : Fin (m + 1) × ι => t ^ (m - r.1.val) * w r.2) j =
            t ^ (m - j.val) • w := fun j => by funext b; simp [blk]
        simp only [hb, mulVec_smul, Pi.smul_apply, smul_eq_mul, Fin.val_zero, Nat.sub_zero]
        rw [← hwa, pow_succ]
        ring
      · rw [companion_mulVec_succ]
        simp only [Pi.smul_apply, smul_eq_mul, Fin.val_succ, Fin.coe_castSucc]
        have hi : m - i'.val = (m - (i'.val + 1)) + 1 := by have := i'.isLt; omega
        rw [hi, pow_succ]
        ring

/-- Espectro de uma matriz = autovalores (`F x = λ x` com `x ≠ 0`). -/
lemma mem_spectrum_iff_eig {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n K) (t : K) :
    t ∈ spectrum K A ↔ ∃ x ≠ 0, A *ᵥ x = t • x := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
  exact eq_comm

/-- **`λ` é autovalor de `F` ⇔ `det(λ^p I - Σ λ^{p-i} Φ_i) = 0`** (linha 3175:
os autovalores da companheira são as raízes do polinômio característico
padrão). -/
theorem mem_spectrum_companion_iff (t : K) :
    t ∈ spectrum K (companion Φ) ↔ det (stdPoly Φ t) = 0 := by
  rw [mem_spectrum_iff_eig, eigen_iff, Matrix.exists_mulVec_eq_zero_iff]

/-- `z = 0` nunca é raiz de `var_stability_det`. -/
lemma revDet_zero_ne : revDet Φ 0 ≠ 0 := by
  simp [revDet]

/-- Para `z ≠ 0`: `λ^p I - Σ λ^{p-i} Φ_i = λ^p (I - Σ z^i Φ_i)` com `λ = 1/z`. -/
lemma stdPoly_inv (z : K) (hz : z ≠ 0) :
    stdPoly Φ z⁻¹ = z⁻¹ ^ (m + 1) • ((1 : Matrix ι ι K) - ∑ j : Fin (m + 1), z ^ (j.val + 1) • Φ j) := by
  rw [stdPoly, smul_sub, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]
  congr 1
  have hj : z⁻¹ ^ (m + 1) = z⁻¹ ^ (m - j.val) * z⁻¹ ^ (j.val + 1) := by
    rw [← pow_add]
    congr 1
    have := j.isLt
    omega
  rw [hj, mul_assoc, ← mul_pow, inv_mul_cancel₀ hz, one_pow, mul_one]

/-- **`z ≠ 0` é raiz de `det(I - Σ Φ_i z^i) = 0` ⇔ `1/z` é autovalor de `F`.** -/
theorem root_iff_inv_mem_spectrum (z : K) (hz : z ≠ 0) :
    revDet Φ z = 0 ↔ z⁻¹ ∈ spectrum K (companion Φ) := by
  rw [mem_spectrum_companion_iff, stdPoly_inv z hz, det_smul, revDet]
  have : (z⁻¹ ^ (m + 1)) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero hz))
  constructor
  · intro h; rw [h, mul_zero]
  · intro h; exact (mul_eq_zero.1 h).resolve_left this

/-- **Equivalência das linhas 3173 a 3177 (matrizes complexas).** Todas as
raízes de `det(I - Σ Φ_i z^i) = 0` têm `|z| > 1` ⇔ todos os autovalores da
companheira têm `|λ| < 1`. -/
theorem roots_outside_iff_eigs_inside (Φ : Fin (m + 1) → Matrix ι ι ℂ) :
    (∀ z : ℂ, revDet Φ z = 0 → 1 < ‖z‖) ↔ (∀ t ∈ spectrum ℂ (companion Φ), ‖t‖ < 1) := by
  constructor
  · intro h t ht
    by_cases ht0 : t = 0
    · simp [ht0]
    · have hz : t⁻¹ ≠ 0 := inv_ne_zero ht0
      have hroot : revDet Φ t⁻¹ = 0 := by
        rw [root_iff_inv_mem_spectrum _ hz, inv_inv]
        exact ht
      have h1 := h _ hroot
      rw [norm_inv] at h1
      have hpos : 0 < ‖t‖ := norm_pos_iff.2 ht0
      exact (one_lt_inv₀ hpos).1 h1
  · intro h z hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact revDet_zero_ne hz
    have h1 := h _ ((root_iff_inv_mem_spectrum z hz0).1 hz)
    rw [norm_inv] at h1
    have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    exact (inv_lt_one₀ hpos).1 h1

/-- Raio espectral `< 1` ⇔ todo autovalor tem módulo `< 1` (o espectro de uma
matriz é finito, então o supremo é atingido). -/
theorem spectralRadius_lt_one_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    spectralRadius ℂ A < 1 ↔ ∀ t ∈ spectrum ℂ A, ‖t‖ < 1 := by
  have hs := Matrix.finite_spectrum A
  rw [spectralRadius_eq_of_unital]
  have e : (⨆ k ∈ spectrum ℂ A, ‖k‖ₑ) = hs.toFinset.sup (fun k => ‖k‖ₑ) := by
    rw [Finset.sup_eq_iSup]
    simp
  rw [e, Finset.sup_lt_iff (by simp)]
  simp only [Set.Finite.mem_toFinset]
  refine forall₂_congr fun t _ => ?_
  rw [enorm_eq_nnnorm, ENNReal.coe_lt_one_iff, ← NNReal.coe_lt_one, coe_nnnorm]

/-! ## Coeficientes reais: a condição do texto e `ρ(F) < 1` de `VARStable` -/

/-- Ver os coeficientes reais como complexos comuta com montar a companheira. -/
lemma companion_map (Φ : Fin (m + 1) → Matrix ι ι ℝ) :
    Complex.ofRealHom.mapMatrix (companion Φ) =
      companion (fun j => Complex.ofRealHom.mapMatrix (Φ j)) := by
  ext r c
  simp only [RingHom.mapMatrix_apply, map_apply, companion, of_apply]
  split_ifs <;> simp [Matrix.one_apply]

/-- **Equivalência do texto para o VAR real (linhas 3166 a 3177).** Com
`Φ_i` reais, as raízes complexas de `det(I - Σ Φ_i z^i) = 0` ficam todas
fora do círculo unitário ⇔ `ρ(F) < 1`, com `ρ` o raio espectral complexo
`VAR.rho` usado em `VARStable.lean`. -/
theorem roots_outside_iff_rho_lt_one (Φ : Fin (m + 1) → Matrix ι ι ℝ) :
    (∀ z : ℂ, revDet (fun j => Complex.ofRealHom.mapMatrix (Φ j)) z = 0 → 1 < ‖z‖) ↔
      VAR.rho (companion Φ) < 1 := by
  rw [VAR.rho, spectralRadius_lt_one_iff, companion_map, roots_outside_iff_eigs_inside]

open scoped Matrix.Norms.Operator in
/-- **Consequência usada na prova de `prop:var_stationary_law`** (linhas
3200 a 3202): sob a condição de raízes do texto, `‖F^k‖ ≤ C r^k` com `r < 1`
(e daí, por `VARStable.lean`, Neumann, esquecimento do estado inicial, média e
covariância estacionárias). -/
theorem geomDecay_of_roots_outside (Φ : Fin (m + 1) → Matrix ι ι ℝ)
    (h : ∀ z : ℂ, revDet (fun j => Complex.ofRealHom.mapMatrix (Φ j)) z = 0 → 1 < ‖z‖) :
    VAR.GeomDecay (companion Φ) :=
  VAR.geomDecay_of_rho_lt_one _ ((roots_outside_iff_rho_lt_one Φ).1 h)

end VARCompanion
end MargEVT

#print axioms MargEVT.VARCompanion.companion_form
#print axioms MargEVT.VARCompanion.eigen_iff
#print axioms MargEVT.VARCompanion.mem_spectrum_companion_iff
#print axioms MargEVT.VARCompanion.root_iff_inv_mem_spectrum
#print axioms MargEVT.VARCompanion.roots_outside_iff_eigs_inside
#print axioms MargEVT.VARCompanion.spectralRadius_lt_one_iff
#print axioms MargEVT.VARCompanion.roots_outside_iff_rho_lt_one
#print axioms MargEVT.VARCompanion.geomDecay_of_roots_outside
