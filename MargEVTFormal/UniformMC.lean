/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
import MargEVTFormal.ReturnLevel

/-!
# Uniform Monte Carlo convergence and quantile inversion

Monotone functions converging pointwise to a continuous limit on `[a, b]` converge uniformly
(`uniform_of_monotone_pointwise`). Under uniform convergence, if `p` is crossed strictly at
`z* ∈ (a, b)`, the generalized quantile converges to `z*` (`quantile_tendsto`). For pairwise
independent, identically distributed trajectories, the strong law of large numbers then gives
almost sure uniform convergence of the Monte Carlo average to `G_Π` (`uniform_mc_convergence`)
and almost sure convergence of the Monte Carlo quantile (`uniform_mc_inversion`).
-/

open Filter Topology Set MeasureTheory ProbabilityTheory

namespace MargEVT

/-! ### Uniform convergence of monotone functions -/

section Polya

variable {a b : ℝ} {Gn : ℕ → ℝ → ℝ} {G : ℝ → ℝ}

/-- If each `Gn n` is monotone on `[a, b]`, `G` is continuous on `[a, b]` and `Gn n → G` at the
rationals of `[a, b]` and at the endpoints, then `Gn n → G` at every point of `[a, b]`. -/
theorem pointwise_of_rational (hGn : ∀ n, MonotoneOn (Gn n) (Icc a b))
    (hc : ContinuousOn G (Icc a b))
    (hq : ∀ q : ℚ, (q : ℝ) ∈ Icc a b → Tendsto (fun n => Gn n q) atTop (𝓝 (G q)))
    (ha : Tendsto (fun n => Gn n a) atTop (𝓝 (G a)))
    (hb : Tendsto (fun n => Gn n b) atTop (𝓝 (G b))) :
    ∀ z ∈ Icc a b, Tendsto (fun n => Gn n z) atTop (𝓝 (G z)) := by
  intro z hz
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη, hcont⟩ := Metric.continuousWithinAt_iff.1 (hc z hz) (ε / 2) (by positivity)
  -- a lower point `l ≤ z` close to `z` where the sequence converges
  obtain ⟨l, hlI, hlz, hlη, hl⟩ : ∃ l ∈ Icc a b, l ≤ z ∧ dist l z < η ∧
      Tendsto (fun n => Gn n l) atTop (𝓝 (G l)) := by
    rcases eq_or_lt_of_le hz.1 with h | h
    · exact ⟨a, ⟨le_rfl, by linarith [hz.2]⟩, h.le, by rw [h, dist_self]; exact hη, ha⟩
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt h (sub_lt_self z hη))
      have hqa : a < q := lt_of_le_of_lt (le_max_left _ _) hq1
      have hqz : z - η < q := lt_of_le_of_lt (le_max_right _ _) hq1
      refine ⟨q, ⟨hqa.le, by linarith [hz.2]⟩, hq2.le, ?_, hq _ ⟨hqa.le, by linarith [hz.2]⟩⟩
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  -- an upper point `u ≥ z`
  obtain ⟨u, huI, hzu, huη, hu⟩ : ∃ u ∈ Icc a b, z ≤ u ∧ dist u z < η ∧
      Tendsto (fun n => Gn n u) atTop (𝓝 (G u)) := by
    rcases eq_or_lt_of_le hz.2 with h | h
    · exact ⟨b, ⟨by linarith [hz.1], le_rfl⟩, h.le, by rw [← h, dist_self]; exact hη, hb⟩
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min h (lt_add_of_pos_right z hη))
      have hqb : q < b := lt_of_lt_of_le hq2 (min_le_left _ _)
      have hqz : q < z + η := lt_of_lt_of_le hq2 (min_le_right _ _)
      refine ⟨q, ⟨by linarith [hz.1], hqb.le⟩, hq1.le, ?_, hq _ ⟨by linarith [hz.1], hqb.le⟩⟩
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hGl := hcont hlI hlη
  have hGu := hcont huI huη
  rw [Real.dist_eq, abs_lt] at hGl hGu
  filter_upwards [Metric.tendsto_nhds.1 hl (ε / 2) (by positivity),
    Metric.tendsto_nhds.1 hu (ε / 2) (by positivity)] with n hnl hnu
  rw [Real.dist_eq, abs_lt] at hnl hnu ⊢
  have h1 : Gn n l ≤ Gn n z := hGn n hlI hz hlz
  have h2 : Gn n z ≤ Gn n u := hGn n hz huI hzu
  constructor <;> linarith

/-- Pólya's theorem: if each `Gn n` is monotone on `[a, b]`, `G` is continuous on `[a, b]` and
`Gn n → G` pointwise on `[a, b]`, then the convergence is uniform on `[a, b]`. -/
theorem uniform_of_monotone_pointwise (hab : a ≤ b)
    (hGn : ∀ n, MonotoneOn (Gn n) (Icc a b)) (hc : ContinuousOn G (Icc a b))
    (hlim : ∀ z ∈ Icc a b, Tendsto (fun n => Gn n z) atTop (𝓝 (G z))) :
    TendstoUniformlyOn Gn G atTop (Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have huc : UniformContinuousOn G (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hc
  obtain ⟨δ, hδ, hucδ⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 3) (by positivity)
  -- grid with step h < δ
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg (sub_nonneg.2 hab) hδ.le) hN
  set h := (b - a) / N with hh
  have hh0 : 0 ≤ h := div_nonneg (sub_nonneg.2 hab) hNpos.le
  have hNh : (N : ℝ) * h = b - a := by rw [hh]; field_simp
  have hhδ : h < δ := by
    rw [div_lt_iff₀ hδ] at hN
    by_contra hc
    push Not at hc
    have : (N : ℝ) * δ ≤ N * h := mul_le_mul_of_nonneg_left hc hNpos.le
    linarith
  set p : ℕ → ℝ := fun k => min (a + k * h) b with hp
  have hpI : ∀ k, p k ∈ Icc a b := by
    intro k
    have h1 : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh0
    show a ≤ min (a + k * h) b ∧ min (a + k * h) b ≤ b
    exact ⟨le_min (by linarith) hab, min_le_right _ _⟩
  -- convergence at all grid points
  have hev : ∀ᶠ n in atTop, ∀ k ∈ Finset.range (N + 2), dist (Gn n (p k)) (G (p k)) < ε / 3 :=
    (Filter.eventually_all_finset _).2 fun k _ =>
      Metric.tendsto_nhds.1 (hlim _ (hpI k)) _ (by positivity)
  filter_upwards [hev] with n hn z hz
  rcases eq_or_lt_of_le hh0 with h0 | hpos
  · -- zero step: a = b
    have hab' : b - a = 0 := by rw [← hNh, ← h0, mul_zero]
    have hza : z = a := by linarith [hz.1, hz.2]
    have hp0 : p 0 = a := by
      show min (a + ((0 : ℕ) : ℝ) * h) b = a
      rw [Nat.cast_zero, zero_mul, add_zero, min_eq_left hab]
    have := hn 0 (by simp)
    rw [hp0, ← hza, dist_comm] at this
    linarith
  -- index k = ⌊(z - a)/h⌋
  set k := ⌊(z - a) / h⌋₊ with hk
  have hza : 0 ≤ (z - a) / h := div_nonneg (sub_nonneg.2 hz.1) hpos.le
  have hk1 : (k : ℝ) * h ≤ z - a := by
    have := Nat.floor_le hza
    rwa [le_div_iff₀ hpos] at this
  have hk2 : z - a < (k : ℝ) * h + h := by
    have := Nat.lt_floor_add_one ((z - a) / h)
    rw [div_lt_iff₀ hpos] at this
    linarith [show ((k : ℝ) + 1) * h = k * h + h by ring]
  have hkN : k ≤ N := by
    have h1 : (z - a) / h ≤ N := by
      rw [div_le_iff₀ hpos]
      linarith [hz.2]
    have h2 : (k : ℝ) ≤ N := (Nat.floor_le hza).trans h1
    exact_mod_cast h2
  have hkmem : k ∈ Finset.range (N + 2) := Finset.mem_range.2 (by omega)
  have hk1mem : k + 1 ∈ Finset.range (N + 2) := Finset.mem_range.2 (by omega)
  -- grid points p k ≤ z ≤ p (k+1), both within δ of z
  have hpk : p k = min (a + k * h) b := rfl
  have hpk1 : p (k + 1) = min (a + (k * h + h)) b := by
    show min (a + ((k + 1 : ℕ) : ℝ) * h) b = min (a + (k * h + h)) b
    congr 1; push_cast; ring
  have hlow : p k ≤ z := by
    rw [hpk]; exact (min_le_left _ _).trans (by linarith)
  have hup : z ≤ p (k + 1) := by
    rw [hpk1]; exact le_min (by linarith) hz.2
  have hdl : dist z (p k) < δ := by
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    rw [hpk]
    rcases min_choice (a + k * h) b with hm | hm <;> rw [hm]
    · linarith
    · linarith [hz.2]
  have hdu : dist z (p (k + 1)) < δ := by
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    have : p (k + 1) ≤ a + (k * h + h) := by rw [hpk1]; exact min_le_left _ _
    linarith
  have e1 := hucδ z hz (p k) (hpI k) hdl
  have e2 := hucδ z hz (p (k + 1)) (hpI (k + 1)) hdu
  have e3 := hn k hkmem
  have e4 := hn (k + 1) hk1mem
  rw [Real.dist_eq, abs_lt] at e1 e2 e3 e4
  have m1 : Gn n (p k) ≤ Gn n z := hGn n (hpI k) hz hlow
  have m2 : Gn n z ≤ Gn n (p (k + 1)) := hGn n hz (hpI (k + 1)) hup
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Polya

/-! ### Convergence of the generalized quantile -/

section Quantile

/-- `inf {z ∈ I : G z ≥ p}`. -/
noncomputable def quantileOn (I : Set ℝ) (G : ℝ → ℝ) (p : ℝ) : ℝ :=
  sInf {z | z ∈ I ∧ p ≤ G z}

lemma sInf_window {S : Set ℝ} {lo hi : ℝ} (hhi : hi ∈ S) (hbdd : BddBelow S)
    (hlo : ∀ z ∈ S, lo ≤ z) : lo ≤ sInf S ∧ sInf S ≤ hi :=
  ⟨le_csInf ⟨hi, hhi⟩ hlo, csInf_le hbdd hhi⟩

variable {a b p zs : ℝ} {Gn : ℕ → ℝ → ℝ} {G : ℝ → ℝ}

/-- Common part of `quantile_tendsto` and `genQuantile_tendsto`, for sets `S n` containing
every `z ∈ [a, b]` with `p ≤ Gn n z` and contained in `{z | a ≤ z ∧ p ≤ Gn n z}`. -/
lemma quantile_tendsto_aux
    (hzs : zs ∈ Ioo a b) (hGn : ∀ n, MonotoneOn (Gn n) (Icc a b))
    (hunif : TendstoUniformlyOn Gn G atTop (Icc a b))
    (hcross : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → G (zs - ε) < p ∧ p < G (zs + ε))
    (S : ℕ → Set ℝ) (hSb : ∀ n, BddBelow (S n))
    (hSmem : ∀ n z, z ∈ Icc a b → p ≤ Gn n z → z ∈ S n)
    (hSsub : ∀ n z, z ∈ S n → a ≤ z ∧ p ≤ Gn n z) :
    Tendsto (fun n => sInf (S n)) atTop (𝓝 zs) := by
  obtain ⟨ε₀, hε₀, hcr⟩ := hcross
  rw [Metric.tendsto_nhds]
  intro ε hε
  set e := min (min (ε / 2) (ε₀ / 2)) (min ((zs - a) / 2) ((b - zs) / 2)) with he
  have hza : 0 < zs - a := by linarith [hzs.1]
  have hzb : 0 < b - zs := by linarith [hzs.2]
  have hepos : 0 < e := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity))
  have he1 : e ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have he2 : e < ε₀ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _))
    (by linarith)
  have he3 : e < zs - a := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
    (by linarith)
  have he4 : e < b - zs := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
    (by linarith)
  obtain ⟨hlo, hhi⟩ := hcr e hepos he2
  set δ := min (p - G (zs - e)) (G (zs + e) - p) with hδ
  have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
  have hloI : zs - e ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hhiI : zs + e ∈ Icc a b := ⟨by linarith, by linarith⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif δ hδpos] with n hn
  have h1 := hn _ hloI
  have h2 := hn _ hhiI
  rw [Real.dist_eq, abs_lt] at h1 h2
  have hδ1 : δ ≤ p - G (zs - e) := min_le_left _ _
  have hδ2 : δ ≤ G (zs + e) - p := min_le_right _ _
  have hGlo : Gn n (zs - e) < p := by linarith
  have hGhi : p ≤ Gn n (zs + e) := by linarith
  obtain ⟨w1, w2⟩ := sInf_window (hSmem n _ hhiI hGhi) (hSb n) (lo := zs - e) (by
    intro z hz
    obtain ⟨hza', hpz⟩ := hSsub n z hz
    by_contra hc
    push Not at hc
    have hzI : z ∈ Icc a b := ⟨hza', by linarith⟩
    have := hGn n hzI hloI hc.le
    linarith)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- If `Gn → G` uniformly on `I = [a, b]`, each `Gn n` is monotone on `I`, `zs ∈ (a, b)` and
`G(zs - ε) < p < G(zs + ε)` for all small `ε > 0`, then `inf {z ∈ I : Gn z ≥ p} → zs`. -/
theorem quantile_tendsto
    (hzs : zs ∈ Ioo a b) (hGn : ∀ n, MonotoneOn (Gn n) (Icc a b))
    (hunif : TendstoUniformlyOn Gn G atTop (Icc a b))
    (hcross : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → G (zs - ε) < p ∧ p < G (zs + ε)) :
    Tendsto (fun n => quantileOn (Icc a b) (Gn n) p) atTop (𝓝 zs) :=
  quantile_tendsto_aux hzs hGn hunif hcross (fun n => {z | z ∈ Icc a b ∧ p ≤ Gn n z})
    (fun _ => ⟨a, fun _ hz => hz.1.1⟩) (fun _ _ hz hp => ⟨hz, hp⟩)
    (fun _ _ hz => ⟨hz.1.1, hz.2⟩)

/-- The same for `genQuantile` from `ReturnLevel`, an infimum over `z ≥ a` with no upper
bound. -/
theorem genQuantile_tendsto
    (hzs : zs ∈ Ioo a b) (hGn : ∀ n, MonotoneOn (Gn n) (Icc a b))
    (hunif : TendstoUniformlyOn Gn G atTop (Icc a b))
    (hcross : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → G (zs - ε) < p ∧ p < G (zs + ε)) :
    Tendsto (fun n => genQuantile (Gn n) a p) atTop (𝓝 zs) :=
  quantile_tendsto_aux hzs hGn hunif hcross (fun n => {z | a ≤ z ∧ p ≤ Gn n z})
    (fun _ => genQuantile_set_bddBelow) (fun _ _ hz hp => ⟨hz.1, hp⟩) (fun _ _ hz => hz)

end Quantile

/-! ### Monte Carlo with independent trajectories -/

section MonteCarlo

variable {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {law : Measure V}

/-- The Monte Carlo estimator `Ĝ_n(z) = n⁻¹ ∑_{r<n} G(z | v^(r))`. -/
noncomputable def mcAvg (Gc : ℝ → V → ℝ) (traj : ℕ → Ω → V) (n : ℕ) (z : ℝ) (ω : Ω) : ℝ :=
  (∑ r ∈ Finset.range n, Gc z (traj r ω)) / n

/-- Hypotheses for the Monte Carlo results. Independence is only required pairwise, as in
Etemadi's strong law `strong_law_ae_real`. -/
structure MCHyp (μ : Measure Ω) (law : Measure V) (Gc : ℝ → V → ℝ) (traj : ℕ → Ω → V) :
    Prop where
  traj_meas : ∀ r, Measurable (traj r)
  indep : Pairwise fun r s => traj r ⟂ᵢ[μ] traj s
  ident : ∀ r, μ.map (traj r) = law
  meas : ∀ z, Measurable (Gc z)
  bound : ∀ z v, 0 ≤ Gc z v ∧ Gc z v ≤ 1
  mono : ∀ v, Monotone fun z => Gc z v

variable {Gc : ℝ → V → ℝ} {traj : ℕ → Ω → V}

/-- For each fixed `z`, `Ĝ_n(z) → G_Π(z)` almost surely. -/
theorem mc_slln (h : MCHyp μ law Gc traj) (z : ℝ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => mcAvg Gc traj n z ω) atTop (𝓝 (Gmarg law Gc z)) := by
  set X : ℕ → Ω → ℝ := fun r ω => Gc z (traj r ω) with hX
  have hXm : ∀ r, Measurable (X r) := fun r => (h.meas z).comp (h.traj_meas r)
  have hint : Integrable (X 0) μ :=
    (integrable_const (1 : ℝ)).mono' (hXm 0).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h.bound z _).1]; exact (h.bound z _).2)
  have hind : Pairwise (Function.onFun (fun f g => f ⟂ᵢ[μ] g) X) := fun r s hrs =>
    (h.indep hrs).comp (h.meas z) (h.meas z)
  have hid : ∀ r, IdentDistrib (X r) (X 0) μ μ := by
    intro r
    have hV : IdentDistrib (traj r) (traj 0) μ μ :=
      ⟨(h.traj_meas r).aemeasurable, (h.traj_meas 0).aemeasurable,
        by rw [h.ident r, h.ident 0]⟩
    exact hV.comp (h.meas z)
  have hslln := strong_law_ae_real X hint hind hid
  have hmean : μ[X 0] = Gmarg law Gc z := by
    unfold Gmarg
    rw [← h.ident 0, integral_map (h.traj_meas 0).aemeasurable
      (h.meas z).aestronglyMeasurable]
  rw [hmean] at hslln
  exact hslln

/-- If `G_Π` is continuous on `[a, b]`, then almost surely
`sup_{z ∈ [a,b]} |Ĝ_n(z) - G_Π(z)| → 0`. -/
theorem uniform_mc_convergence (h : MCHyp μ law Gc traj) {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn (Gmarg law Gc) (Icc a b)) :
    ∀ᵐ ω ∂μ, TendstoUniformlyOn (fun n z => mcAvg Gc traj n z ω) (Gmarg law Gc)
      atTop (Icc a b) := by
  have hq : ∀ᵐ ω ∂μ, ∀ q : ℚ,
      Tendsto (fun n => mcAvg Gc traj n q ω) atTop (𝓝 (Gmarg law Gc q)) :=
    ae_all_iff.2 fun q => mc_slln h q
  filter_upwards [hq, mc_slln h a, mc_slln h b] with ω hωq hωa hωb
  have hmono : ∀ n, MonotoneOn (fun z => mcAvg Gc traj n z ω) (Icc a b) := by
    intro n x _ y _ hxy
    unfold mcAvg
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun r _ => h.mono (traj r ω) hxy) (Nat.cast_nonneg n)
  exact uniform_of_monotone_pointwise hab hmono hc
    (pointwise_of_rational hmono hc (fun q _ => hωq q) hωa hωb)

/-- If `G_Π` is continuous on `I = [a, b]` and `p` is crossed strictly at `zT ∈ (a, b)`, the
Monte Carlo quantile `inf {z ∈ I : Ĝ_n(z) ≥ p}` converges almost surely to `zT`. -/
theorem uniform_mc_inversion (h : MCHyp μ law Gc traj) {a b p zT : ℝ}
    (hc : ContinuousOn (Gmarg law Gc) (Icc a b)) (hzT : zT ∈ Ioo a b)
    (hcross : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      Gmarg law Gc (zT - ε) < p ∧ p < Gmarg law Gc (zT + ε)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => quantileOn (Icc a b) (fun z => mcAvg Gc traj n z ω) p)
      atTop (𝓝 zT) := by
  have hab : a ≤ b := (hzT.1.trans hzT.2).le
  filter_upwards [uniform_mc_convergence h hab hc] with ω hω
  have hmono : ∀ n, MonotoneOn (fun z => mcAvg Gc traj n z ω) (Icc a b) := by
    intro n x _ y _ hxy
    unfold mcAvg
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun r _ => h.mono (traj r ω) hxy) (Nat.cast_nonneg n)
  exact quantile_tendsto hzT hmono hω hcross

end MonteCarlo

end MargEVT

#print axioms MargEVT.uniform_of_monotone_pointwise
#print axioms MargEVT.quantile_tendsto
#print axioms MargEVT.uniform_mc_convergence
#print axioms MargEVT.uniform_mc_inversion
