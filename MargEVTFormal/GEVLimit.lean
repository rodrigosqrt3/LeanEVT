/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import MargEVTFormal.PBdH
import MargEVTFormal.PBdHConverse

/-!
# GEV distributions are max-limits

The GEV distribution function is a continuous, non-degenerate distribution function which is
max-stable, so it satisfies `IsMaxLimit`. With Fisher–Tippett–Gnedenko this gives a
characterization of max-limits. The two directions of Pickands–Balkema–de Haan are also
completed: the threshold filter of the direct theorem is non-trivial, and the converse gives
convergence on the whole line.
-/

open Filter Topology Set Real

namespace MargEVTFormal.PBdH

open MargEVTFormal.FTG MargEVT.GEVMaxStable

variable {μ σ ξ : ℝ}

lemma gevCDF_nonneg (z : ℝ) : 0 ≤ gevCDF μ σ ξ z := by
  unfold gevCDF
  split_ifs <;> positivity

lemma gevCDF_le_one (z : ℝ) : gevCDF μ σ ξ z ≤ 1 := by
  unfold gevCDF
  split_ifs with h1 h2 h3
  · exact exp_le_one_iff.2 (neg_nonpos.2 (exp_pos _).le)
  · exact exp_le_one_iff.2 (neg_nonpos.2 (rpow_nonneg h2.le _))
  · exact zero_le_one
  · exact le_rfl

lemma gevCDF_of_pos {z : ℝ} (hξ : ξ ≠ 0) (h : 0 < 1 + ξ * ((z - μ) / σ)) :
    gevCDF μ σ ξ z = exp (-((1 + ξ * ((z - μ) / σ)) ^ (-1 / ξ))) := by
  rw [gevCDF, ite_eq_right hξ, ite_eq_left h]

lemma gevCDF_of_nonpos_of_pos {z : ℝ} (hξ : 0 < ξ) (h : 1 + ξ * ((z - μ) / σ) ≤ 0) :
    gevCDF μ σ ξ z = 0 := by
  rw [gevCDF, ite_eq_right hξ.ne', ite_eq_right (not_lt.2 h), ite_eq_left hξ]

lemma gevCDF_of_nonpos_of_neg {z : ℝ} (hξ : ξ < 0) (h : 1 + ξ * ((z - μ) / σ) ≤ 0) :
    gevCDF μ σ ξ z = 1 := by
  rw [gevCDF, ite_eq_right hξ.ne, ite_eq_right (not_lt.2 h), ite_eq_right (not_lt.2 hξ.le)]

lemma gevCDF_monotone (hσ : 0 < σ) : Monotone (gevCDF μ σ ξ) := by
  intro x y hxy
  have hlin : (x - μ) / σ ≤ (y - μ) / σ := by gcongr
  rcases lt_trichotomy ξ 0 with hξ | hξ | hξ
  · have hs : 1 + ξ * ((y - μ) / σ) ≤ 1 + ξ * ((x - μ) / σ) := by nlinarith
    rcases le_or_gt (1 + ξ * ((y - μ) / σ)) 0 with hy | hy
    · rw [gevCDF_of_nonpos_of_neg hξ hy]; exact gevCDF_le_one _
    · rw [gevCDF_of_pos hξ.ne hy, gevCDF_of_pos hξ.ne (hy.trans_le hs)]
      have hp : 0 ≤ -1 / ξ := div_nonneg_of_nonpos (by norm_num) hξ.le
      exact exp_le_exp.2 (neg_le_neg (rpow_le_rpow hy.le hs hp))
  · subst hξ
    simp only [gevCDF, ite_eq_left]
    exact exp_le_exp.2 (neg_le_neg (exp_le_exp.2 (neg_le_neg hlin)))
  · have hs : 1 + ξ * ((x - μ) / σ) ≤ 1 + ξ * ((y - μ) / σ) := by nlinarith
    rcases le_or_gt (1 + ξ * ((x - μ) / σ)) 0 with hx | hx
    · rw [gevCDF_of_nonpos_of_pos hξ hx]; exact gevCDF_nonneg _
    · rw [gevCDF_of_pos hξ.ne' hx, gevCDF_of_pos hξ.ne' (hx.trans_le hs)]
      have hp : -1 / ξ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hξ.le
      exact exp_le_exp.2 (neg_le_neg (rpow_le_rpow_of_nonpos hx hs hp))

/-- The GEV distribution function is continuous, including at the endpoint of the support. -/
lemma gevCDF_continuous (hσ : 0 < σ) : Continuous (gevCDF μ σ ξ) := by
  rcases eq_or_ne ξ 0 with hξ | hξ
  · subst hξ
    unfold gevCDF
    simp only [ite_eq_left]
    fun_prop
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hsc : Continuous fun z : ℝ => 1 + ξ * ((z - μ) / σ) := by fun_prop
  rcases lt_trichotomy (1 + ξ * ((x - μ) / σ)) 0 with hx | hx | hx
  · have hev : ∀ᶠ z in 𝓝 x, 1 + ξ * ((z - μ) / σ) < 0 :=
      (isOpen_lt hsc continuous_const).mem_nhds hx
    refine (continuousAt_const (y := gevCDF μ σ ξ x)).congr ?_
    filter_upwards [hev] with z hz
    unfold gevCDF
    rw [ite_eq_right hξ, ite_eq_right hξ, ite_eq_right (not_lt.2 hx.le), ite_eq_right (not_lt.2
        hz.le)]
  swap
  · exact gevCDF_continuousAt hσ hx
  -- the endpoint of the support
  have hdiff : ∀ z, 1 + ξ * ((z - μ) / σ) = ξ * (z - x) / σ := by
    intro z
    have : 1 + ξ * ((z - μ) / σ) = 1 + ξ * ((x - μ) / σ) + ξ * (z - x) / σ := by ring
    rw [this, hx, zero_add]
  rw [continuousAt_iff_continuous_left_right]
  rcases lt_or_gt_of_ne hξ with hneg | hpos
  · have hval : gevCDF μ σ ξ x = 1 := gevCDF_of_nonpos_of_neg hneg hx.le
    constructor
    · rw [← continuousWithinAt_Iio_iff_Iic]
      have hp : 0 < -1 / ξ := div_pos_of_neg_of_neg (by norm_num) hneg
      have h1 : Tendsto (fun z => exp (-((1 + ξ * ((z - μ) / σ)) ^ (-1 / ξ)))) (𝓝[<] x)
          (𝓝 (exp (-((0 : ℝ) ^ (-1 / ξ))))) := by
        have h0 : Tendsto (fun z => 1 + ξ * ((z - μ) / σ)) (𝓝[<] x) (𝓝 0) := by
          rw [← hx]; exact (hsc.tendsto x).mono_left nhdsWithin_le_nhds
        exact (continuous_exp.tendsto _).comp
          (((continuousAt_rpow_const 0 _ (Or.inr hp.le)).tendsto.comp h0).neg)
      rw [zero_rpow hp.ne', neg_zero, exp_zero] at h1
      unfold ContinuousWithinAt
      rw [hval]
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z (hz : z < x)
      refine (gevCDF_of_pos hneg.ne ?_).symm
      rw [hdiff]
      exact div_pos (mul_pos_of_neg_of_neg hneg (sub_neg.2 hz)) hσ
    · refine (continuousWithinAt_const (b := (1 : ℝ))).congr (fun z (hz : x ≤ z) => ?_) hval
      refine gevCDF_of_nonpos_of_neg hneg ?_
      rw [hdiff]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hneg.le (sub_nonneg.2 hz)) hσ.le
  · have hval : gevCDF μ σ ξ x = 0 := gevCDF_of_nonpos_of_pos hpos hx.le
    constructor
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr (fun z (hz : z ≤ x) => ?_) hval
      refine gevCDF_of_nonpos_of_pos hpos ?_
      rw [hdiff]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.2 hz)) hσ.le
    · rw [← continuousWithinAt_Ioi_iff_Ici]
      have hp : -1 / ξ < 0 := div_neg_of_neg_of_pos (by norm_num) hpos
      have h0 : Tendsto (fun z => 1 + ξ * ((z - μ) / σ)) (𝓝[>] x) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · rw [← hx]; exact (hsc.tendsto x).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with z (hz : x < z)
          rw [Set.mem_Ioi, hdiff]
          exact div_pos (mul_pos hpos (sub_pos.2 hz)) hσ
      have h1 : Tendsto (fun z => exp (-((1 + ξ * ((z - μ) / σ)) ^ (-1 / ξ)))) (𝓝[>] x)
          (𝓝 0) :=
        tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          ((tendsto_rpow_neg_nhdsGT_zero hp).comp h0))
      unfold ContinuousWithinAt
      rw [hval]
      refine h1.congr' ?_
      filter_upwards [h0.eventually self_mem_nhdsWithin] with z hz
      exact (gevCDF_of_pos hpos.ne' hz).symm

/-- The GEV distribution function is a distribution function. -/
lemma gevCDF_isCDF (hσ : 0 < σ) : IsCDF (gevCDF μ σ ξ) where
  mono := gevCDF_monotone hσ
  rcont x := (gevCDF_continuous hσ).continuousWithinAt
  bot := by
    have hlin : Tendsto (fun z : ℝ => (z - μ) / σ) atBot atBot :=
      (tendsto_atBot_add_const_right _ (-μ) tendsto_id).atBot_div_const hσ
    rcases lt_trichotomy ξ 0 with hξ | hξ | hξ
    · have hs : Tendsto (fun z => 1 + ξ * ((z - μ) / σ)) atBot atTop :=
        tendsto_atTop_add_const_left _ 1 (hlin.const_mul_atBot_of_neg hξ)
      have hp : 0 < -1 / ξ := div_pos_of_neg_of_neg (by norm_num) hξ
      have h1 := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        ((tendsto_rpow_atTop hp).comp hs))
      refine h1.congr' ?_
      filter_upwards [hs.eventually_gt_atTop 0] with z hz
      exact (gevCDF_of_pos hξ.ne hz).symm
    · subst hξ
      have h1 := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_exp_atTop.comp (tendsto_neg_atBot_atTop.comp hlin)))
      exact h1.congr fun z => by simp [gevCDF, Function.comp_def]
    · have hs : Tendsto (fun z => 1 + ξ * ((z - μ) / σ)) atBot atBot :=
        tendsto_atBot_add_const_left _ 1 (hlin.const_mul_atBot hξ)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hs.eventually_le_atBot 0] with z hz
      exact (gevCDF_of_nonpos_of_pos hξ hz).symm
  top := by
    have hlin : Tendsto (fun z : ℝ => (z - μ) / σ) atTop atTop :=
      (tendsto_atTop_add_const_right _ (-μ) tendsto_id).atTop_div_const hσ
    rcases lt_trichotomy ξ 0 with hξ | hξ | hξ
    · have hs : Tendsto (fun z => 1 + ξ * ((z - μ) / σ)) atTop atBot :=
        tendsto_atBot_add_const_left _ 1 (hlin.const_mul_atTop_of_neg hξ)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hs.eventually_le_atBot 0] with z hz
      exact (gevCDF_of_nonpos_of_neg hξ hz).symm
    · subst hξ
      have h1 := (continuous_exp.tendsto _).comp
        ((tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlin)).neg)
      rw [neg_zero, exp_zero] at h1
      exact h1.congr fun z => by simp [gevCDF, Function.comp_def]
    · have hs : Tendsto (fun z => 1 + ξ * ((z - μ) / σ)) atTop atTop :=
        tendsto_atTop_add_const_left _ 1 (hlin.const_mul_atTop hξ)
      have h0 : Tendsto (fun z => (1 + ξ * ((z - μ) / σ)) ^ (-1 / ξ)) atTop (𝓝 0) := by
        have := (tendsto_rpow_neg_atTop (y := 1 / ξ) (by positivity)).comp hs
        exact this.congr fun z => by rw [Function.comp_apply, neg_div]
      have h1 := (continuous_exp.tendsto _).comp h0.neg
      rw [neg_zero, exp_zero] at h1
      refine h1.congr' ?_
      filter_upwards [hs.eventually_gt_atTop 0] with z hz
      exact (gevCDF_of_pos hξ.ne' hz).symm

lemma gevCDF_nondegenerate (_hσ : 0 < σ) : Nondegenerate (gevCDF μ σ ξ) := by
  have h : gevCDF μ σ ξ μ = exp (-1) := by
    unfold gevCDF
    split_ifs with h1 h2 h3
    · simp
    · simp
    · exact absurd (by simp) h2
    · exact absurd (by simp) h2
  refine ⟨μ, ?_, ?_⟩ <;> rw [h]
  · exact exp_pos _
  · exact exp_lt_one_iff.2 (by norm_num)

/-- Every GEV distribution is a limit of normalized maxima. -/
theorem isMaxLimit_gevCDF (hσ : 0 < σ) : IsMaxLimit (gevCDF μ σ ξ) := by
  refine ⟨gevCDF_isCDF hσ, gevCDF_nondegenerate hσ, gevCDF μ σ ξ,
    fun n => if ξ = 0 then 1 else aN ξ (max n 1),
    fun n => if ξ = 0 then σ * log (max n 1 : ℕ) else bN μ σ ξ (max n 1),
    gevCDF_isCDF hσ, fun n => ?_, fun x _ => ?_⟩
  · dsimp only
    split_ifs
    · exact one_pos
    · exact rpow_pos_of_pos (by exact_mod_cast (show 0 < max n 1 by omega)) _
  · refine (gev_mem_own_MDA (μ := μ) (ξ := ξ) hσ x).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [max_eq_left hn]

/-- A distribution function is a limit of normalized maxima if and only if it is GEV. -/
theorem isMaxLimit_iff_gevCDF {G : ℝ → ℝ} :
    IsMaxLimit G ↔ ∃ μ σ ξ : ℝ, 0 < σ ∧ ∀ x, G x = gevCDF μ σ ξ x := by
  refine ⟨fisher_tippett_gnedenko, ?_⟩
  rintro ⟨μ, σ, ξ, hσ, h⟩
  rw [funext h]
  exact isMaxLimit_gevCDF hσ

/-- A distribution in a max-domain of attraction has no jump at its upper endpoint, so the
thresholds `u` with `1 - ε < F u < 1` exist and the direct Pickands–Balkema–de Haan theorem is
not vacuous. -/
theorem exists_lt_one_of_attraction {F : ℝ → ℝ} {a b : ℕ → ℝ} (hF : IsCDF F)
    (hσ : 0 < σ)
    (hconv : ∀ x, Tendsto (fun n => F (a n * x + b n) ^ n) atTop (𝓝 (gevCDF μ σ ξ x))) :
    ∀ ε > 0, ∃ u, 1 - ε < F u ∧ F u < 1 := by
  intro ε hε
  by_contra! hjump
  obtain ⟨x, hx0, hx1⟩ := gevCDF_nondegenerate (μ := μ) (ξ := ξ) hσ
  set δ := min ε (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min hε (by norm_num)
  have hδ1 : 0 ≤ 1 - δ := by linarith [min_le_right ε (1 / 2)]
  have hpow : Tendsto (fun n : ℕ => (1 - δ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hδ1 (by linarith)
  have hcase : ∀ u n, F u ^ n = 1 ∨ F u ^ n ≤ (1 - δ) ^ n := by
    intro u n
    rcases lt_or_eq_of_le (hF.le_one u) with h | h
    · refine Or.inr (pow_le_pow_left₀ (hF.nonneg u) ?_ n)
      by_contra! hc
      have h1 : 1 - ε < F u := by linarith [min_le_left ε (1 / 2)]
      exact absurd (hjump u h1) (not_le.2 h)
    · exact Or.inl (by rw [h, one_pow])
  obtain ⟨n, hn1, hn2, hn3⟩ := (((hconv x).eventually (lt_mem_nhds (half_lt_self hx0))).and
    (((hconv x).eventually (gt_mem_nhds hx1)).and
      (hpow.eventually (gt_mem_nhds (half_pos hx0))))).exists
  rcases hcase (a n * x + b n) n with h | h
  · rw [h] at hn2; exact lt_irrefl _ hn2
  · linarith

/-- GPD limits for the excesses imply convergence of the normalized maxima to the GEV at every
point of the line. -/
theorem attraction_of_excess {F : ℝ → ℝ} (hF : IsCDF F) {ξ : ℝ} {s : ℝ → ℝ}
    (hs : ∀ u, 0 < s u)
    (hne : ∀ ε > 0, ∃ u, 1 - ε < F u ∧ F u < 1)
    (hexc : ∀ x, 0 < 1 + ξ * x →
      Tendsto (fun u => (1 - F (u + s u * x)) / (1 - F u)) (comap F (𝓝[<] 1)) (𝓝 (tail ξ x))) :
    ∃ a b : ℕ → ℝ, (∀ n, 0 < a n) ∧
      ∀ x, Tendsto (fun n => F (a n * x + b n) ^ n) atTop (𝓝 (gevCDF 0 1 ξ x)) := by
  obtain ⟨a, b, ha, h⟩ := domain_of_attraction_of_excess hF hs hne hexc
  refine ⟨a, b, ha, fun x => ?_⟩
  have hsup : ∀ y : ℝ, (y - 0) / 1 = y := fun y => by simp
  have hin : ∀ y, 0 < 1 + ξ * y →
      Tendsto (fun n => F (a n * y + b n) ^ n) atTop (𝓝 (gevCDF 0 1 ξ y)) := by
    intro y hy
    have hy' : 0 < 1 + ξ * ((y - 0) / 1) := by rwa [hsup]
    rw [gevCDF_eq_tail one_pos hy', hsup]
    exact h y hy
  have hmono : ∀ {y z : ℝ}, y ≤ z → ∀ n, F (a n * y + b n) ^ n ≤ F (a n * z + b n) ^ n := by
    intro y z hyz n
    refine pow_le_pow_left₀ (hF.nonneg _) (hF.mono ?_) n
    have := mul_le_mul_of_nonneg_left hyz (ha n).le
    linarith
  rcases lt_or_ge 0 (1 + ξ * x) with hx | hx
  · exact hin x hx
  have hξ : ξ ≠ 0 := by rintro rfl; linarith
  set e : ℝ := -1 / ξ with he
  have he0 : 1 + ξ * e = 0 := by rw [he]; field_simp; ring
  have hGc : Continuous (gevCDF 0 1 ξ) := gevCDF_continuous one_pos
  have hxs : 1 + ξ * ((x - 0) / 1) ≤ 0 := by rwa [hsup]
  have hes : 1 + ξ * ((e - 0) / 1) ≤ 0 := by rw [hsup, he0]
  rcases lt_or_gt_of_ne hξ with hneg | hpos
  · have hGx : gevCDF 0 1 ξ x = 1 := gevCDF_of_nonpos_of_neg hneg hxs
    have hGe : gevCDF 0 1 ξ e = 1 := gevCDF_of_nonpos_of_neg hneg hes
    have hex : e ≤ x := by
      by_contra! hc
      have := mul_lt_mul_of_neg_left hc hneg
      linarith
    rw [hGx]
    refine tendsto_order.2 ⟨fun l hl => ?_, fun l hl => Eventually.of_forall fun n =>
      lt_of_le_of_lt (pow_le_one₀ (hF.nonneg _) (hF.le_one _)) hl⟩
    have hev : ∀ᶠ y in 𝓝[<] e, l < gevCDF 0 1 ξ y :=
      nhdsWithin_le_nhds ((hGc.tendsto e).eventually (lt_mem_nhds (by rw [hGe]; exact hl)))
    obtain ⟨y, hy1, hy2⟩ := (hev.and self_mem_nhdsWithin).exists
    have hye : y < e := hy2
    have hy : 0 < 1 + ξ * y := by
      have := mul_lt_mul_of_neg_left hye hneg
      linarith
    filter_upwards [(hin y hy).eventually (lt_mem_nhds hy1)] with n hn
    exact hn.trans_le (hmono (hye.le.trans hex) n)
  · have hGx : gevCDF 0 1 ξ x = 0 := gevCDF_of_nonpos_of_pos hpos hxs
    have hGe : gevCDF 0 1 ξ e = 0 := gevCDF_of_nonpos_of_pos hpos hes
    have hxe : x ≤ e := by
      by_contra! hc
      have := mul_lt_mul_of_pos_left hc hpos
      linarith
    rw [hGx]
    refine tendsto_order.2 ⟨fun l hl => Eventually.of_forall fun n =>
      lt_of_lt_of_le hl (pow_nonneg (hF.nonneg _) n), fun l hl => ?_⟩
    have hev : ∀ᶠ y in 𝓝[>] e, gevCDF 0 1 ξ y < l :=
      nhdsWithin_le_nhds ((hGc.tendsto e).eventually (gt_mem_nhds (by rw [hGe]; exact hl)))
    obtain ⟨y, hy1, hy2⟩ := (hev.and self_mem_nhdsWithin).exists
    have hey : e < y := hy2
    have hy : 0 < 1 + ξ * y := by
      have := mul_lt_mul_of_pos_left hey hpos
      linarith
    filter_upwards [(hin y hy).eventually (gt_mem_nhds hy1)] with n hn
    exact (hmono (hxe.trans hey.le) n).trans_lt hn

end MargEVTFormal.PBdH
