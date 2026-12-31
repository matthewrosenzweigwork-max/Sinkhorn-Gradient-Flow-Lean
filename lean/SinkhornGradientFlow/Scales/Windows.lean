module
public import SinkhornGradientFlow.Scales.CellMoments

/-! # Second moments on a bounded number of cells, and the distance of a mean from an end of its interval

Manuscript, lines 13066–13084: `∫_J |Y - Y_cl(s)|² ≲ μ(s) L(s)²` for `J` a bounded number of cells near `s`, and
`|ȳ_J - a| ≥ P(J)/(2D)`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace SGF

theorem integrableOn_quantile (p : PTwo ℝ) : IntegrableOn p.meas.quantile (Icc 0 1) := by
  rw [integrableOn_Icc_iff_integrableOn_Ioo]; exact (Measure.integrableOn_quantile_iff _).2 (integrable_id_PTwo p)

theorem integrableOn_quantile_sq (p : PTwo ℝ) (c : ℝ) : IntegrableOn (fun u => (p.meas.quantile u - c) ^ 2) (Icc 0 1) := by
  rw [integrableOn_Icc_iff_integrableOn_Ioo]
  have h := integrable_sq_PTwo p c
  rw [← Measure.map_quantile_volume_Ioo p.meas] at h
  exact h.comp_measurable (Measure.measurable_quantile _)

theorem intervalIntegrable_quantile (p : PTwo ℝ) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) : IntervalIntegrable p.meas.quantile volume s t :=
  ((integrableOn_quantile p).mono_set (uIcc_subset_Icc hs ht)).intervalIntegrable

theorem intervalIntegrable_quantile_sq (p : PTwo ℝ) (c : ℝ) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun u => (p.meas.quantile u - c) ^ 2) volume s t :=
  ((integrableOn_quantile_sq p c).mono_set (uIcc_subset_Icc hs ht)).intervalIntegrable

namespace IsRankTarget
variable {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsRankTarget U p)
include h

theorem quantile_mono {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) (hst : s ≤ t) : p.meas.quantile s ≤ p.meas.quantile t := by
  by_contra hlt
  have := measureReal_mono (μ := p.meas) (Iic_subset_Iic.2 (not_le.1 hlt).le)
  rw [h.real_Iic_quantile hs, h.real_Iic_quantile ht] at this
  rcases hst.eq_or_lt with rfl | h'
  · exact hlt le_rfl
  · linarith

/-- a density bounded by `D` turns ranks into distances -/
theorem rank_sub_le {s t D : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) (hst : s ≤ t) (hD : 0 < D)
    (hd : ∀ u ∈ Icc s t, lineDensity U (p.meas.quantile u) ≤ D) : (t - s) / D ≤ p.meas.quantile t - p.meas.quantile s := by
  have hsub : Icc s t ⊆ Ioo (0 : ℝ) 1 := fun u hu => ⟨hs.1.trans_le hu.1, hu.2.trans_lt ht.2⟩
  have hder (u : ℝ) (hu : u ∈ Icc s t) := h.hasDerivAt_quantile (hsub hu)
  have := (convex_Icc s t).mul_sub_le_image_sub_of_le_deriv (f := p.meas.quantile) (C := D⁻¹)
    (fun u hu => (hder u hu).continuousAt.continuousWithinAt) (fun u hu => (hder u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      rw [(hder u (interior_subset hu)).deriv]
      exact inv_anti₀ (h.density_pos _) (hd u (interior_subset hu))) s (left_mem_Icc.2 hst) t (right_mem_Icc.2 hst) hst
  rwa [mul_comm, ← div_eq_mul_inv] at this

/-- the reverse comparison -/
theorem quantile_sub_le {s t κ : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) (hst : s ≤ t) (hκ : 0 < κ)
    (hd : ∀ u ∈ Icc s t, κ ≤ lineDensity U (p.meas.quantile u)) : p.meas.quantile t - p.meas.quantile s ≤ (t - s) / κ := by
  have hsub : Icc s t ⊆ Ioo (0 : ℝ) 1 := fun u hu => ⟨hs.1.trans_le hu.1, hu.2.trans_lt ht.2⟩
  have hder (u : ℝ) (hu : u ∈ Icc s t) := h.hasDerivAt_quantile (hsub hu)
  have := (convex_Icc s t).image_sub_le_mul_sub_of_deriv_le (f := p.meas.quantile) (C := κ⁻¹)
    (fun u hu => (hder u hu).continuousAt.continuousWithinAt) (fun u hu => (hder u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      rw [(hder u (interior_subset hu)).deriv]
      exact inv_anti₀ hκ (hd u (interior_subset hu))) s (left_mem_Icc.2 hst) t (right_mem_Icc.2 hst) hst
  rwa [mul_comm, ← div_eq_mul_inv] at this

/-- lines 13069–13075: the mean of an interval of mass `t - s` where the density is at most `D` has distance at least `(t-s)/(2D)` from
the lower end -/
theorem mean_sub_ge {s t D : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hst : s < t) (ht : t ≤ 1) (hD : 0 < D)
    (hd : ∀ u ∈ Ioo s t, lineDensity U (p.meas.quantile u) ≤ D) : (t - s) / (2 * D) ≤ rankMean p.meas s t - p.meas.quantile s := by
  have hts : 0 < t - s := sub_pos.2 hst
  have key : ∫ u in s..t, (p.meas.quantile s + (u - s) / D) ≤ ∫ u in s..t, p.meas.quantile u := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hst.le (Continuous.intervalIntegrable (by fun_prop) _ _)
      (intervalIntegrable_quantile p ⟨hs.1.le, hs.2.le⟩ ⟨(hs.1.trans hst).le, ht⟩) fun u hu => ?_
    have hu1 : u ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.trans hu.1, hu.2.trans_le ht⟩
    -- the bound at the left end by continuity
    have hc : lineDensity U (p.meas.quantile s) ≤ D := by
      have : ContinuousAt (fun u => lineDensity U (p.meas.quantile u)) s :=
        (h.continuous_density.continuousAt).comp (h.hasDerivAt_quantile hs).continuousAt
      refine le_of_tendsto (this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi s))) ?_
      filter_upwards [Ioo_mem_nhdsGT hst] with v hv using hd v hv
    have := h.rank_sub_le hs hu1 hu.1.le hD fun v hv => by
      rcases hv.1.eq_or_lt with rfl | h1
      · exact hc
      · exact hd v ⟨h1, hv.2.trans_lt hu.2⟩
    linarith
  have e : ∫ u in s..t, (p.meas.quantile s + (u - s) / D) = (t - s) * (p.meas.quantile s + (t - s) / (2 * D)) := by
    rw [intervalIntegral.integral_add (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_right (fun u => u), integral_id, intervalIntegral.integral_const, smul_eq_mul]
    field_simp; ring
  rw [e] at key
  rw [rankMean]
  have : p.meas.quantile s + (t - s) / (2 * D) ≤ (t - s)⁻¹ * ∫ u in s..t, p.meas.quantile u := by
    rwa [le_inv_mul_iff₀ hts]
  linarith

/-- and from the upper end -/
theorem sub_mean_ge {s t D : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hst : s < t) (hs : 0 ≤ s) (hD : 0 < D)
    (hd : ∀ u ∈ Ioo s t, lineDensity U (p.meas.quantile u) ≤ D) : (t - s) / (2 * D) ≤ p.meas.quantile t - rankMean p.meas s t := by
  obtain ⟨p', e, h'⟩ := h.exists_neg
  have hq (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : p'.meas.quantile (1 - u) = -p.meas.quantile u := by
    rw [h.quantile_neg_target e ⟨by linarith [hu.2], by linarith [hu.1]⟩, sub_sub_cancel]
  have k := h'.mean_sub_ge (s := 1 - t) (t := 1 - s) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (by linarith) (by linarith) hD fun u hu => by
    have hu' : 1 - u ∈ Ioo s t := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have := hq (1 - u) ⟨hs.trans_lt hu'.1, hu'.2.trans ht.2⟩
    rw [sub_sub_cancel] at this
    rw [this, lineDensity_neg, neg_neg]; exact hd _ hu'
  have em : rankMean p'.meas (1 - t) (1 - s) = -rankMean p.meas s t := by
    rw [rankMean, rankMean, show 1 - s - (1 - t) = t - s by ring, ← intervalIntegral.integral_comp_sub_left (fun v => p'.meas.quantile v), ← mul_neg,
      ← intervalIntegral.integral_neg, intervalIntegral.integral_of_le hst.le, intervalIntegral.integral_of_le hst.le, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun u hu => hq u ⟨hs.trans_lt hu.1, hu.2.trans ht.2⟩
  rw [em, hq t ht, show 1 - s - (1 - t) = t - s by ring] at k
  linarith

end IsRankTarget

namespace RankData

/-- a window: ranks within `k` steps of `s` -/
theorem Near.index {S : RankData} (hS : S.Valid) {k j : ℕ} {s u : ℝ} (h : S.Near k s u) (hj : S.InCell j s) :
    ∃ i, S.InCell i u ∧ i ≤ j + (k + 1) ∧ j ≤ i + (k + 1) := by
  obtain ⟨j', i, h1, h2, h3, h4⟩ := h
  have hs := hS.inCell_mem hj
  have a := (hS.inCell_iff hj.1 hs).1 hj
  have b := (hS.inCell_iff h1.1 hs).1 h1
  have c1 : j ≤ j' + 1 := by exact_mod_cast a.1.trans b.2
  have c2 : j' ≤ j + 1 := by exact_mod_cast b.1.trans a.2
  exact ⟨i, h2, by omega, by omega⟩

/-- lines 13076–13081: `∫_J |X - X_cl(s)|² ≲ μ(s) ℓ(s)²` for `J` within `k` cells of `s` -/
theorem exists_window_sq (k : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∃ N₀ : ℕ, ∀ S : RankData, S.Valid → N₀ ≤ S.n → ∀ s u v, u ≤ v → S.Near k s u → S.Near k s v →
    ∫ y in u..v, (S.p.meas.quantile y - S.pos s) ^ 2 ≤ C * (S.mu s * S.len s ^ 2) := by
  obtain ⟨C₁, b1, N₁, -, hsc⟩ := exists_cellScales
  obtain ⟨C₂, b2, N₂, hsq⟩ := exists_cell_sq
  have C10 : 0 < C₁ := by linarith
  have C20 : 0 < C₂ := by linarith
  -- one cell at bounded distance
  set K := C₁ ^ (k + 1 + 1) with hK
  have K1 : 1 ≤ K := one_le_pow₀ b1
  set B := 2 * (C₂ * (K ^ 2 * K ^ 2)) + 2 * (((k + 1 : ℕ) + 1) * K) ^ 2 * (C₁ * K ^ 2) with hB
  have hB1 : 1 ≤ B := by
    have h1 : 1 ≤ C₂ * (K ^ 2 * K ^ 2) := one_le_mul_of_one_le_of_one_le b2 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ K1) (one_le_pow₀ K1))
    have h2 : 0 ≤ 2 * (((k + 1 : ℕ) + 1) * K) ^ 2 * (C₁ * K ^ 2) := by positivity
    linarith
  refine ⟨(2 * k + 3) * B, by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)], max N₁ N₂, fun S hS hn s u v huv hu hv => ?_⟩
  have hc := hsc S hS ((le_max_left _ _).trans hn)
  have hsq := hsq S hS ((le_max_right _ _).trans hn)
  have m0 := hS.mu_pos s
  have l0 := hc.len_pos hS s
  have hs : s ∈ Icc (0 : ℝ) 1 := by obtain ⟨i, _, h1, -⟩ := hu; exact hS.inCell_mem h1
  obtain ⟨j, hj⟩ := hS.exists_inCell hs
  obtain ⟨i₁, hi₁, a1, a2⟩ := hu.index hS hj
  obtain ⟨i₂, hi₂, a3, a4⟩ := hv.index hS hj
  -- one cell
  have one (i : ℕ) (hi : i < S.n) (h1 : i ≤ j + (k + 1)) (h2 : j ≤ i + (k + 1)) :
      ∫ y in S.cut i..S.cut (i + 1), (S.p.meas.quantile y - S.pos s) ^ 2 ≤ B * (S.mu s * S.len s ^ 2) := by
    have hcu := hS.cut_lt (Nat.lt_succ_self i) hi
    have hri : S.InCell i (S.cut i) := ⟨hi, le_rfl, hcu.le⟩
    have hnr : S.Near (k + 1) s (S.cut i) := ⟨j, i, hj, hri, h2, h1⟩
    obtain ⟨-, n1⟩ := hc.near_cells hS hnr
    have n2 := hc.near_mu hS hnr.symm
    have n3 := hc.near_len hS hnr.symm
    have k1 := hsq i _ hri
    have k2 := (hc.mass i hi _ hri.2).2
    set r := S.cut i
    have mr := hS.mu_pos r
    have lr := hc.len_pos hS r
    have cm1 := hS.cut_mem hi.le
    have cm2 := hS.cut_mem (show i + 1 ≤ S.n from hi)
    rw [← hK] at n1 n2 n3
    have k0 : 0 ≤ (((k + 1 : ℕ) : ℝ) + 1) * K := by positivity
    calc _ ≤ ∫ y in r..S.cut (i + 1), (2 * (S.p.meas.quantile y - S.pos r) ^ 2 + 2 * ((((k + 1 : ℕ) : ℝ) + 1) * K * S.len s) ^ 2) := by
          refine intervalIntegral.integral_mono_on hcu.le (intervalIntegrable_quantile_sq _ _ cm1 cm2)
            (((intervalIntegrable_quantile_sq _ _ cm1 cm2).const_mul 2).add (by simp)) fun y _ => ?_
          have : (S.pos s - S.pos r) ^ 2 ≤ ((((k + 1 : ℕ) : ℝ) + 1) * K * S.len s) ^ 2 := by rw [← sq_abs]; gcongr
          nlinarith [sq_nonneg ((S.p.meas.quantile y - S.pos r) + (S.pos s - S.pos r))]
      _ = 2 * (∫ y in r..S.cut (i + 1), (S.p.meas.quantile y - S.pos r) ^ 2) + (S.cut (i + 1) - r) * (2 * ((((k + 1 : ℕ) : ℝ) + 1) * K * S.len s) ^ 2) := by
          rw [intervalIntegral.integral_add ((intervalIntegrable_quantile_sq _ _ cm1 cm2).const_mul 2) (by simp), intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ 2 * (C₂ * ((K ^ 2 * S.mu s) * (K * S.len s) ^ 2)) + (C₁ * (K ^ 2 * S.mu s)) * (2 * ((((k + 1 : ℕ) : ℝ) + 1) * K * S.len s) ^ 2) := by
          rw [intervalIntegral.integral_of_le hcu.le, integral_Ioc_eq_integral_Ioo]
          refine add_le_add ?_ ?_
          · refine mul_le_mul_of_nonneg_left (k1.trans ?_) (by norm_num)
            gcongr
          · refine mul_le_mul_of_nonneg_right (k2.trans ?_) (by positivity)
            gcongr
      _ = _ := by rw [hB]; ring
  -- the window lies in the cells `j-(k+1), …, j+(k+1)`
  set a := j - (k + 1) with ha
  set b := min S.n (j + (k + 1) + 1) with hb
  have hbn : b ≤ S.n := min_le_left _ _
  have hjn := hj.1
  have hab : a ≤ b := le_min (by omega) (by omega)
  have w1 : S.cut a ≤ u := (hS.cut_mono (by omega) hi₁.1.le).trans hi₁.2.1
  have w2 : v ≤ S.cut b := hi₂.2.2.trans (hS.cut_mono (le_min hi₂.1 (by omega)) hbn)
  have ca := hS.cut_mem (hab.trans hbn)
  have cb := hS.cut_mem hbn
  calc _ ≤ ∫ y in S.cut a..S.cut b, (S.p.meas.quantile y - S.pos s) ^ 2 := by
        refine intervalIntegral.integral_mono_interval w1 huv w2 (ae_of_all _ fun y => sq_nonneg _) (intervalIntegrable_quantile_sq _ _ ca cb)
    _ = ∑ i ∈ Finset.Ico a b, ∫ y in S.cut i..S.cut (i + 1), (S.p.meas.quantile y - S.pos s) ^ 2 := by
        rw [intervalIntegral.sum_integral_adjacent_intervals_Ico hab]
        intro i hi
        have := hi.2
        exact intervalIntegrable_quantile_sq _ _ (hS.cut_mem (by omega)) (hS.cut_mem (by omega))
    _ ≤ ∑ i ∈ Finset.Ico a b, B * (S.mu s * S.len s ^ 2) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have := Finset.mem_Ico.1 hi
        have h4 : b ≤ j + (k + 1) + 1 := min_le_right _ _
        exact one i (by omega) (by omega) (by omega)
    _ = (b - a : ℕ) * (B * (S.mu s * S.len s ^ 2)) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ (2 * k + 3) * (B * (S.mu s * S.len s ^ 2)) := by
        have h4 : b ≤ j + (k + 1) + 1 := min_le_right _ _
        have h5 : b - a ≤ 2 * k + 3 := by omega
        have h6 : ((b - a : ℕ) : ℝ) ≤ 2 * k + 3 := by exact_mod_cast h5
        gcongr
    _ = _ := by ring

end RankData
end SGF
