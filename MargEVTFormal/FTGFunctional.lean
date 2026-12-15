import MargEVTFormal.FTGAffine
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Fisher–Tippett–Gnedenko, etapa 5: as equações funcionais

Suponha que G é max-estável no sentido contínuo: para todo t > 0 existem α(t) > 0 e β(t)
com G(x)^t = G(α(t)·x + β(t)) para todo x. (A passagem de "para todo k inteiro" para
"para todo t > 0 real" é a etapa 4 do plano, `FTG_PLANO.md`.)

Este módulo mostra que as normalizações são forçadas:

* `cauchy_relations`: pela unicidade do tipo afim (etapa 1),
  α(st) = α(s)·α(t) e β(st) = α(s)·β(t) + β(s);
* `mult_measurable_eq_rpow`: uma α positiva, multiplicativa e mensurável é uma potência,
  α(t) = t^c (via o resultado do Mathlib de que homomorfismos aditivos mensuráveis de ℝ
  são contínuos, portanto lineares);
* `beta_of_ne`: se c ≠ 0, então β(t) = k·(t^c − 1), sem precisar de mensurabilidade
  (truque da simetria s ↔ t);
* `beta_of_zero`: se c = 0, então β(t) = k·log t (β mensurável).

O expoente c corresponde a ξ da GEV (com sinal conforme a convenção), e os dois casos
de β são, respectivamente, Fréchet/Weibull e Gumbel. A identificação de G é a etapa 6.

Referência: de Haan & Ferreira (2006), prova do Teorema 1.1.3.
-/

open Real Filter Topology

namespace MargEVTFormal.FTG

/-- Uma função de distribuição é não negativa. -/
lemma IsCDF.nonneg {G : ℝ → ℝ} (hG : IsCDF G) (x : ℝ) : 0 ≤ G x :=
  le_of_tendsto hG.bot (eventually_atBot.2 ⟨x, fun _ hy => hG.mono hy⟩)

/-- **Relações de Cauchy** das constantes de normalização de uma lei max-estável. -/
theorem cauchy_relations {G : ℝ → ℝ} (hG : IsCDF G) (hnd : Nondegenerate G)
    {α β : ℝ → ℝ} (hα : ∀ t, 0 < t → 0 < α t)
    (hst : ∀ t, 0 < t → ∀ x, G x ^ t = G (α t * x + β t)) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    α (s * t) = α s * α t ∧ β (s * t) = α s * β t + β s := by
  have key : ∀ x, G (α (s * t) * x + β (s * t)) = G ((α s * α t) * x + (α s * β t + β s)) := by
    intro x
    rw [← hst (s * t) (mul_pos hs ht), mul_comm s t, rpow_mul (hG.nonneg x), hst t ht,
      hst s hs (α t * x + β t)]
    congr 1; ring
  exact affine_unique hG hnd (hα _ (mul_pos hs ht)) (mul_pos (hα s hs) (hα t ht)) key

/-- Uma função positiva e multiplicativa em (0, ∞) vale 1 em 1. -/
lemma mult_one {α : ℝ → ℝ} (hα : ∀ t, 0 < t → 0 < α t)
    (hm : ∀ s t, 0 < s → 0 < t → α (s * t) = α s * α t) : α 1 = 1 := by
  have h := hm 1 1 one_pos one_pos
  rw [one_mul] at h
  have h1 := hα 1 one_pos
  nlinarith [h1]

/-- **Equação de Cauchy multiplicativa.** Se α > 0 é multiplicativa em (0, ∞) e
mensurável (em escala log, u ↦ α(eᵘ)), então α(t) = t^c para algum c. -/
theorem mult_measurable_eq_rpow {α : ℝ → ℝ} (hα : ∀ t, 0 < t → 0 < α t)
    (hm : ∀ s t, 0 < s → 0 < t → α (s * t) = α s * α t) (hmeas : Measurable (fun u => α (exp u))) :
    ∃ c : ℝ, ∀ t, 0 < t → α t = t ^ c := by
  -- f(u) = log α(eᵘ) é aditiva
  let f : ℝ →+ ℝ :=
    { toFun := fun u => log (α (exp u))
      map_zero' := by simp [mult_one hα hm]
      map_add' := by
        intro u v
        rw [exp_add, hm _ _ (exp_pos u) (exp_pos v),
          log_mul (hα _ (exp_pos u)).ne' (hα _ (exp_pos v)).ne'] }
  have hfm : Measurable f :=
    measurable_log.comp hmeas
  have hfc : Continuous f := MeasureTheory.Measure.AddMonoidHom.continuous_of_measurable f hfm
  refine ⟨f 1, fun t ht => ?_⟩
  have hlin : f (log t) = log t * f 1 := by
    have := map_real_smul f hfc (log t) 1
    simpa [smul_eq_mul] using this
  have : log (α t) = log t * f 1 := by
    rw [← hlin]; change log (α t) = log (α (exp (log t))); rw [exp_log ht]
  rw [rpow_def_of_pos ht, ← this, exp_log (hα t ht)]

/-- **β no caso c ≠ 0.** Pelas relações de Cauchy com α(t) = t^c, a simetria s ↔ t
força β(t) = k·(t^c − 1). Não precisa de mensurabilidade. -/
theorem beta_of_ne {β : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hb : ∀ s t, 0 < s → 0 < t → β (s * t) = s ^ c * β t + β s) :
    ∃ k : ℝ, ∀ t, 0 < t → β t = k * (t ^ c - 1) := by
  -- s₀ = e: e^c ≠ 1
  have he : exp 1 ^ c - 1 ≠ 0 := by
    rw [rpow_def_of_pos (exp_pos 1), log_exp, one_mul, sub_ne_zero]
    intro h; exact hc (by simpa using h)
  refine ⟨β (exp 1) / (exp 1 ^ c - 1), fun t ht => ?_⟩
  have h1 := hb (exp 1) t (exp_pos 1) ht
  have h2 := hb t (exp 1) ht (exp_pos 1)
  rw [mul_comm t] at h2
  -- β t (e^c − 1) = β e (t^c − 1)
  have : β t * (exp 1 ^ c - 1) = β (exp 1) * (t ^ c - 1) := by linarith
  field_simp
  linarith

/-- **β no caso c = 0.** Então β(st) = β(t) + β(s); sendo mensurável, β(t) = k·log t. -/
theorem beta_of_zero {β : ℝ → ℝ}
    (hb : ∀ s t, 0 < s → 0 < t → β (s * t) = β t + β s) (hmeas : Measurable (fun u => β (exp u))) :
    ∃ k : ℝ, ∀ t, 0 < t → β t = k * log t := by
  have h0 : β 1 = 0 := by
    have := hb 1 1 one_pos one_pos; rw [one_mul] at this; linarith
  let g : ℝ →+ ℝ :=
    { toFun := fun u => β (exp u)
      map_zero' := by simp [h0]
      map_add' := by
        intro u v
        rw [exp_add, hb _ _ (exp_pos u) (exp_pos v), add_comm] }
  have hgc : Continuous g :=
    MeasureTheory.Measure.AddMonoidHom.continuous_of_measurable g hmeas
  refine ⟨g 1, fun t ht => ?_⟩
  have hlin := map_real_smul g hgc (log t) 1
  simp only [smul_eq_mul, mul_one] at hlin
  have : g (log t) = β t := by change β (exp (log t)) = β t; rw [exp_log ht]
  rw [← this, hlin, mul_comm]

end MargEVTFormal.FTG
