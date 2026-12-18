import MargEVTFormal.PoissonUnification

/-!
# Excedências em blocos de tempo disjuntos: incrementos independentes no limite

Continua `PoissonUnification.lean`. Lá, o número de excedências de `uₙ = aₙz + bₙ` entre
`X_0, …, X_{n−1}` converge para uma Poisson de média `Λ(z) = (1 + ξz)^(−1/ξ)`. Aqui se mostra a
propriedade que faz do limite um **processo** de Poisson no tempo: as contagens em dois blocos
de tempo disjuntos, `{0, …, n−1}` e `{n, …, 2n−1}` (os intervalos `[0, 1)` e `[1, 2)` na escala
`i/n`), são independentes para cada `n` (`indep_blocks`) e convergem conjuntamente para o
produto de duas leis de Poisson (`two_blocks_poisson`):

`P(N⁽¹⁾ₙ = j, N⁽²⁾ₙ = k) → (e^{−Λ} Λ^j / j!) · (e^{−Λ} Λ^k / k!)`.

**Não formalizado:** a convergência do processo pontual como medida aleatória (topologia
vaga), regiões gerais do plano tempo × nível, e o teorema de *time-rescaling* dos resíduos.
-/

open Filter Topology MeasureTheory ProbabilityTheory Finset Real
open MargEVTFormal.PBdH

namespace MargEVT
namespace PoissonUnification

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Independência das contagens em blocos disjuntos** (para `n` fixo). -/
lemma indep_blocks {X : ℕ → Ω → ℝ} (hmeas : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (u : ℝ) (n : ℕ) (c d : ℝ) :
    P.real {ω | exceed X u n ω = c ∧ exceed (fun i => X (n + i)) u n ω = d} =
      P.real {ω | exceed X u n ω = c} *
        P.real {ω | exceed (fun i => X (n + i)) u n ω = d} := by
  have hdisj : Disjoint (range n) (Ico n (n + n)) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [Finset.mem_range, Finset.mem_Ico] at hi hi'
    omega
  have hYW := hind.indepFun_finset (range n) (Ico n (n + n)) hdisj hmeas
  set Y : Ω → (range n → ℝ) := fun ω i => X i ω with hY
  set W : Ω → (Ico n (n + n) → ℝ) := fun ω i => X i ω with hW
  let cY : (range n → ℝ) → ℝ := fun y => ∑ i : range n, if u < y i then 1 else 0
  let cW : (Ico n (n + n) → ℝ) → ℝ := fun y => ∑ i : Ico n (n + n), if u < y i then 1 else 0
  have hcY : Measurable cY := Finset.measurable_sum _ fun i _ =>
    Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply i))
      measurable_const measurable_const
  have hcW : Measurable cW := Finset.measurable_sum _ fun i _ =>
    Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply i))
      measurable_const measurable_const
  have hEY : {ω | exceed X u n ω = c} = Y ⁻¹' {y | cY y = c} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, exceed, cY, hY]
    rw [Finset.sum_coe_sort (range n) (fun i => if u < X i ω then (1 : ℝ) else 0)]
  have hEW : {ω | exceed (fun i => X (n + i)) u n ω = d} = W ⁻¹' {y | cW y = d} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, exceed, cW, hW]
    rw [Finset.sum_coe_sort (Ico n (n + n)) (fun i => if u < X i ω then (1 : ℝ) else 0),
      Finset.sum_Ico_eq_sum_range, show n + n - n = n by omega]
  have hset : {ω | exceed X u n ω = c ∧ exceed (fun i => X (n + i)) u n ω = d} =
      Y ⁻¹' {y | cY y = c} ∩ W ⁻¹' {y | cW y = d} := by
    rw [← hEY, ← hEW]
    rfl
  rw [hset, hEY, hEW, measureReal_def, measureReal_def, measureReal_def,
    (indepFun_iff_measure_inter_preimage_eq_mul.1 hYW) _ _
      (measurableSet_eq_fun hcY measurable_const) (measurableSet_eq_fun hcW measurable_const),
    ENNReal.toReal_mul]

/-- **Incrementos independentes no limite**: as contagens de excedências nos blocos
`{0, …, n−1}` e `{n, …, 2n−1}` convergem conjuntamente para duas Poisson independentes de
média `Λ(z)`. -/
theorem two_blocks_poisson {X : ℕ → Ω → ℝ} (hmeas : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) {F : ℝ → ℝ} (hF : ∀ i x, P.real {ω | X i ω ≤ x} = F x)
    {a b : ℕ → ℝ} {ξ z : ℝ}
    (hconv : Tendsto (fun n => F (a n * z + b n) ^ n) atTop (𝓝 (exp (-tail ξ z))))
    (j k : ℕ) :
    Tendsto (fun n => P.real {ω | exceed X (a n * z + b n) n ω = j ∧
        exceed (fun i => X (n + i)) (a n * z + b n) n ω = k}) atTop
      (𝓝 ((exp (-tail ξ z) * tail ξ z ^ j / j.factorial) *
        (exp (-tail ξ z) * tail ξ z ^ k / k.factorial))) := by
  have hexc : ∀ i u, P.real {ω | u < X i ω} = 1 - F u := by
    intro i u
    have e : {ω | u < X i ω} = {ω | X i ω ≤ u}ᶜ := by ext ω; simp
    rw [e, measureReal_compl (measurableSet_le (hmeas i) measurable_const), hF i u,
      probReal_univ']
  have hshift : ∀ n, P.real {ω | exceed (fun i => X (n + i)) (a n * z + b n) n ω = k} =
      P.real {ω | exceed X (a n * z + b n) n ω = k} := by
    intro n
    rw [exceed_law (fun i => hmeas (n + i)) (hind.precomp (add_right_injective n))
        (fun i => hexc (n + i) _) n k,
      exceed_law hmeas hind (fun i => hexc i _) n k]
  have heq : ∀ n, P.real {ω | exceed X (a n * z + b n) n ω = j ∧
      exceed (fun i => X (n + i)) (a n * z + b n) n ω = k} =
      P.real {ω | exceed X (a n * z + b n) n ω = j} *
        P.real {ω | exceed X (a n * z + b n) n ω = k} := fun n => by
    rw [indep_blocks hmeas hind, hshift]
  simp_rw [heq]
  exact (exceedances_poisson hmeas hind hF hconv j).mul (exceedances_poisson hmeas hind hF hconv k)

end PoissonUnification
end MargEVT
