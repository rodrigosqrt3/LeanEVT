import MargEVTFormal.PBdHCore
import MargEVTFormal.FTGClassification

/-!
# Teorema de Pickands–Balkema–de Haan (domínio de atração ⇒ excessos GPD)

Junta o Fisher–Tippett–Gnedenko (`FTGClassification`) com o núcleo `PBdHCore`.

**Teorema** (`pickands_balkema_de_haan`). Se F(a_n x + b_n)^n → G(x) nos pontos de continuidade
de G, com G não degenerada, então G = GEV(μ, σ, ξ) e, com a escala s(u) = σ·a_{⌊1/(1−F(u))⌋},

  P(X − u > s(u)·x | X > u) = (1 − F(u + s(u)·x)) / (1 − F(u)) → (1 + ξ x)^{−1/ξ}

para todo x com 1 + ξ x > 0, quando u se aproxima do extremo superior de F (qualquer filtro ao
longo do qual F(u) → 1 com F(u) < 1). O ξ dos excessos é o mesmo ξ da GEV: é a afirmação do
capítulo 2 da dissertação que liga o modelo de máximos ao modelo de excessos.

A recíproca (GPD ⇒ domínio de atração), também parte do teorema de Pickands–Balkema–de Haan,
não está formalizada aqui.
-/

open Filter Topology Set Real
open MargEVT.GEVMaxStable (gevCDF)

namespace MargEVTFormal.PBdH

open MargEVTFormal.FTG

/-- A GEV(μ, σ, ξ) no ponto μ + σ z (com 1 + ξ z > 0) vale exp(−tail ξ z). -/
lemma gevCDF_eq_tail {μ σ ξ y : ℝ} (hσ : 0 < σ) (hy : 0 < 1 + ξ * ((y - μ) / σ)) :
    gevCDF μ σ ξ y = exp (-tail ξ ((y - μ) / σ)) := by
  unfold gevCDF tail
  by_cases hξ : ξ = 0
  · simp [hξ]
  · simp [hξ, hy]

/-- Pontos interiores ao suporte são pontos de continuidade da GEV. -/
lemma gevCDF_continuousAt {μ σ ξ y : ℝ} (hσ : 0 < σ) (hy : 0 < 1 + ξ * ((y - μ) / σ)) :
    ContinuousAt (gevCDF μ σ ξ) y := by
  have hopen : ∀ᶠ w in 𝓝 y, 0 < 1 + ξ * ((w - μ) / σ) :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds hy
  have hloc : (fun w => exp (-tail ξ ((w - μ) / σ))) =ᶠ[𝓝 y] gevCDF μ σ ξ := by
    filter_upwards [hopen] with w hw
    exact (gevCDF_eq_tail hσ hw).symm
  have hlin : ContinuousAt (fun w : ℝ => (w - μ) / σ) y := by fun_prop
  have h1 : ContinuousAt (fun w => tail ξ ((w - μ) / σ)) y :=
    ContinuousAt.comp (g := tail ξ) (f := fun w => (w - μ) / σ) (tail_continuousAt hy) hlin
  have h : ContinuousAt (fun w => exp (-tail ξ ((w - μ) / σ))) y :=
    ContinuousAt.comp (g := exp) (f := fun w => -tail ξ ((w - μ) / σ))
      continuous_exp.continuousAt h1.neg
  exact h.congr hloc

/-- **Teorema de Pickands–Balkema–de Haan** (direção domínio de atração ⇒ excessos GPD). -/
theorem pickands_balkema_de_haan {F G : ℝ → ℝ} {a b : ℕ → ℝ} (hF : IsCDF F)
    (ha : ∀ n, 0 < a n) (hG : IsCDF G) (hnd : Nondegenerate G)
    (hconv : ∀ x, ContinuousAt G x → Tendsto (fun n => F (a n * x + b n) ^ n) atTop (𝓝 (G x))) :
    ∃ μ σ ξ : ℝ, 0 < σ ∧ (∀ x, G x = gevCDF μ σ ξ x) ∧
      ∀ {l : Filter ℝ}, Tendsto F l (𝓝 1) → (∀ᶠ u in l, F u < 1) →
        ∀ x, 0 < 1 + ξ * x →
          Tendsto (fun u => (1 - F (u + scale F (fun n => σ * a n) u * x)) / (1 - F u))
            l (𝓝 (tail ξ x)) := by
  obtain ⟨μ, σ, ξ, hσ, hGeq⟩ := fisher_tippett_gnedenko ⟨hG, hnd, F, a, b, hF, ha, hconv⟩
  refine ⟨μ, σ, ξ, hσ, hGeq, fun hl1 hlt x hx => ?_⟩
  have key : ∀ z, 0 < 1 + ξ * z → Tendsto (fun n => F ((σ * a n) * z + (a n * μ + b n)) ^ n)
      atTop (𝓝 (exp (-tail ξ z))) := by
    intro z hz
    have hzz : (μ + σ * z - μ) / σ = z := by field_simp; ring
    have hy : 0 < 1 + ξ * ((μ + σ * z - μ) / σ) := by rwa [hzz]
    have hcont : ContinuousAt G (μ + σ * z) := by
      have e : G = gevCDF μ σ ξ := funext hGeq
      rw [e]; exact gevCDF_continuousAt hσ hy
    have h := hconv _ hcont
    rw [hGeq, gevCDF_eq_tail hσ hy, hzz] at h
    refine h.congr fun n => ?_
    congr 2; ring
  exact excess_tendsto (a := fun n => σ * a n) (b := fun n => a n * μ + b n)
    hF.mono hF.nonneg hF.le_one (fun n => mul_pos hσ (ha n)) key hl1 hlt hx

end MargEVTFormal.PBdH

/-! Axiomas usados pelos dois teoremas centrais (devem ser só `propext`, `Classical.choice`
e `Quot.sound`, os axiomas padrão do Lean/Mathlib). -/
#print axioms MargEVTFormal.FTG.fisher_tippett_gnedenko
#print axioms MargEVTFormal.PBdH.pickands_balkema_de_haan
