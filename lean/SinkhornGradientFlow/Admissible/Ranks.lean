module
public import SinkhornGradientFlow.Admissible.Big

/-! # Ranks of positions and the two bounds of an admissible law

Manuscript, Appendix B, lines 13343–13375 and 13398–13408: the ranks of a position, and (sc:test) in terms of positions instead of the
essential diameter of the quantile. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF

/-- `s` is a rank of `x`: `Φ_q(x-) ≤ s ≤ Φ_q(x)` -/
@[expose] def IsRank (q : Measure ℝ) (x s : ℝ) : Prop := q.real (Iio x) ≤ s ∧ s ≤ q.real (Iic x)

section
variable {q : Measure ℝ} [IsProbabilityMeasure q] {x y s t : ℝ}

theorem IsRank.mem (h : IsRank q x s) : s ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg.trans h.1, h.2.trans measureReal_le_one⟩

theorem isRank_Iic (x : ℝ) : IsRank q x (q.real (Iic x)) := ⟨measureReal_mono Iio_subset_Iic_self, le_rfl⟩

theorem isRank_Iio (x : ℝ) : IsRank q x (q.real (Iio x)) := ⟨le_rfl, measureReal_mono Iio_subset_Iic_self⟩

theorem isRank_quantile (hs : s ∈ Ioo (0 : ℝ) 1) : IsRank q (q.quantile s) s := by
  constructor
  · have h := Measure.measureReal_Iio_quantile_le q hs.1
    exact h
  · have h := Measure.le_cdf_quantile q hs.2
    rwa [cdf_eq_real] at h

theorem IsRank.le_of_lt (hx : IsRank q x s) (hy : IsRank q y t) (h : x < y) : s ≤ t :=
  hx.2.trans ((measureReal_mono fun _ hz => lt_of_le_of_lt hz h).trans hy.1)

theorem IsRank.of_mem (hx : IsRank q x s) (hy : IsRank q x t) {u : ℝ} (h : u ∈ Icc s t) : IsRank q x u := ⟨hx.1.trans h.1, h.2.trans hy.2⟩

/-- a rank above a rank of `x` belongs to a position at or to the right of `x` -/
theorem IsRank.le_quantile (hx : IsRank q x s) (h : s < t) (h1 : t < 1) : x ≤ q.quantile t := by
  have h0 : 0 < t := hx.mem.1.trans_lt h
  refine not_lt.1 fun hlt => ?_
  obtain ⟨y, k1, k2⟩ := exists_between hlt
  have k3 := (Measure.quantile_le_iff q h0 h1).1 k1.le
  rw [cdf_eq_real] at k3
  have k4 : q.real (Iic y) ≤ q.real (Iio x) := measureReal_mono fun z hz => lt_of_le_of_lt hz k2
  linarith [hx.1]

theorem IsRank.quantile_le (hx : IsRank q x s) (h : t ≤ s) (h0 : 0 < t) (h1 : t < 1) : q.quantile t ≤ x := by
  rw [Measure.quantile_le_iff q h0 h1, cdf_eq_real]
  exact h.trans hx.2

/-- the ranks strictly between those of `a` and `b` belong to positions in `[a, b]` -/
theorem ediam_quantile_le {a b u v : ℝ} (hu : q.real (Iio a) ≤ u) (hv : v ≤ q.real (Iic b)) (hab : a ≤ b) :
    ∃ w : ℝ, 0 ≤ w ∧ w ≤ b - a ∧ Metric.ediam (q.quantile '' Ioo u v) = ENNReal.ofReal w := by
  have hu0 : 0 ≤ u := measureReal_nonneg.trans hu
  have hv1 : v ≤ 1 := hv.trans measureReal_le_one
  have h1 : q.quantile '' Ioo u v ⊆ Icc a b := by
    rintro _ ⟨t, ht, rfl⟩
    have ht0 : 0 < t := hu0.trans_lt ht.1
    have ht1 : t < 1 := ht.2.trans_le hv1
    refine ⟨?_, ?_⟩
    · exact (IsRank.le_quantile (isRank_Iio a) (hu.trans_lt ht.1) ht1)
    · rw [Measure.quantile_le_iff q ht0 ht1, cdf_eq_real]; exact ht.2.le.trans hv
  have h2 : Metric.ediam (q.quantile '' Ioo u v) ≤ ENNReal.ofReal (b - a) := (Metric.ediam_mono h1).trans (by rw [Real.ediam_Icc])
  have h3 := (h2.trans_lt ENNReal.ofReal_lt_top).ne
  exact ⟨_, ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 hab) h2, (ENNReal.ofReal_toReal h3).symm⟩

namespace RankData
variable {S : RankData} {b₀ R₀ : ℝ} {P₂ : ℕ} {a b u v : ℝ}

/-- the first line of (sc:test) and its reflection, for ranks of positions in `[a, b]` -/
@[expose] def TestLow (S : RankData) (b₀ : ℝ) (q : Measure ℝ) : Prop := ∀ a b u v : ℝ, q.real (Iio a) ≤ u → u < v → v ≤ q.real (Iic b) →
  a ≤ b → b - a ≤ b₀ → v ≤ S.F u ∧ S.Fm v ≤ u

/-- the second line of (sc:test) and its reflection, for ranks of positions in `[a, b]` -/
@[expose] def TestHigh (S : RankData) (R₀ : ℝ) (P₂ : ℕ) (q : Measure ℝ) : Prop := ∀ a b u v : ℝ, q.real (Iio a) ≤ u → u < v →
  v ≤ q.real (Iic b) → a ≤ b →
    (b - a ≤ R₀ * S.L u → v ≤ S.F u + S.mu u * S.L u ^ (-(P₂ : ℤ)) * (b - a)) ∧
    (b - a ≤ R₀ * S.L v → S.Fm v - S.mu v * S.L v ^ (-(P₂ : ℤ)) * (b - a) ≤ u)

/-- a rank interval of finite essential width `w` belongs to the positions of an interval `[a, a + w]` -/
theorem exists_span (h0 : 0 ≤ u) (huv : u < v) (h1 : v ≤ 1) {w : ℝ} (w0 : 0 ≤ w)
    (hd : Metric.ediam (q.quantile '' Ioo u v) = ENNReal.ofReal w) : ∃ a, q.real (Iio a) ≤ u ∧ v ≤ q.real (Iic (a + w)) := by
  set A := q.quantile '' Ioo u v
  have hne : A.Nonempty := (nonempty_Ioo.2 huv).image _
  have hb : Bornology.IsBounded A := Metric.isBounded_iff_ediam_ne_top.2 (by rw [hd]; exact ENNReal.ofReal_ne_top)
  have hbb := hb.bddBelow
  have hw {x y : ℝ} (hx : x ∈ A) (hy : y ∈ A) : x - y ≤ w := by
    have h2 := Metric.edist_le_ediam_of_mem hx hy
    rw [hd, edist_dist, ENNReal.ofReal_le_ofReal_iff w0, Real.dist_eq] at h2
    exact (le_abs_self _).trans h2
  have hI (t : ℝ) (ht : t ∈ Ioo u v) : sInf A ≤ q.quantile t ∧ q.quantile t ≤ sInf A + w := by
    refine ⟨csInf_le hbb ⟨t, ht, rfl⟩, ?_⟩
    have := le_csInf hne fun y hy => (by linarith [hw ⟨t, ht, rfl⟩ hy] : q.quantile t - w ≤ y)
    linarith
  refine ⟨sInf A, ?_, ?_⟩
  · refine le_of_forall_gt_imp_ge_of_dense fun t ht => ?_
    rcases lt_or_ge t v with htv | htv
    · have hr := isRank_quantile (q := q) (s := t) ⟨h0.trans_lt ht, htv.trans_le h1⟩
      exact (measureReal_mono (Iio_subset_Iio (hI t ⟨ht, htv⟩).1)).trans hr.1
    · refine le_trans ?_ htv
      have hr := isRank_quantile (q := q) (s := (u + v) / 2) ⟨by linarith, by linarith⟩
      exact ((measureReal_mono (Iio_subset_Iio (hI _ ⟨by linarith, by linarith⟩).1)).trans hr.1).trans (by linarith)
  · refine le_of_forall_lt_imp_le_of_dense fun t ht => ?_
    rcases lt_or_ge u t with htu | htu
    · have hr := isRank_quantile (q := q) (s := t) ⟨h0.trans_lt htu, ht.trans_le h1⟩
      exact hr.2.trans (measureReal_mono (Iic_subset_Iic.2 (hI t ⟨htu, ht⟩).2))
    · have hr := isRank_quantile (q := q) (s := (u + v) / 2) ⟨by linarith, by linarith⟩
      exact le_trans (by linarith) (hr.2.trans (measureReal_mono (Iic_subset_Iic.2 (hI _ ⟨by linarith, by linarith⟩).2)))

theorem shortIntervals_low_iff : S.ShortIntervals False b₀ R₀ P₂ q ↔ S.TestLow b₀ q := by
  constructor
  · intro h a b u v hu huv hv hab hw
    obtain ⟨w, w0, w1, hd⟩ := ediam_quantile_le hu hv hab
    exact (h u v (measureReal_nonneg.trans hu) huv (hv.trans measureReal_le_one) w w0 hd).1 not_false (w1.trans hw)
  · intro h u v h0 huv h1 w w0 hd
    obtain ⟨a, ha, hb⟩ := exists_span h0 huv h1 w0 hd
    exact ⟨fun _ hw => h a (a + w) u v ha huv hb (by linarith) (by linarith), fun h => h.elim⟩

theorem shortIntervals_high_iff (hS : S.Valid) : S.ShortIntervals True b₀ R₀ P₂ q ↔ S.TestHigh R₀ P₂ q := by
  have c (r : ℝ) : 0 ≤ S.mu r * S.L r ^ (-(P₂ : ℤ)) := mul_nonneg (hS.mu_pos r).le (zpow_nonneg (hS.L_pos r).le _)
  constructor
  · intro h a b u v hu huv hv hab
    obtain ⟨w, w0, w1, hd⟩ := ediam_quantile_le hu hv hab
    have k := (h u v (measureReal_nonneg.trans hu) huv (hv.trans measureReal_le_one) w w0 hd).2 trivial
    refine ⟨fun hw => (k.1 (w1.trans hw)).trans ?_, fun hw => le_trans ?_ (k.2 (w1.trans hw))⟩
    · linarith [mul_le_mul_of_nonneg_left w1 (c u)]
    · linarith [mul_le_mul_of_nonneg_left w1 (c v)]
  · intro h u v h0 huv h1 w w0 hd
    obtain ⟨a, ha, hb⟩ := exists_span h0 huv h1 w0 hd
    have k := h a (a + w) u v ha huv hb (by linarith)
    rw [add_sub_cancel_left] at k
    exact ⟨fun h => (h trivial).elim, fun _ => k⟩

/-- positions at distance at most one have ranks at most `k` cells apart -/
@[expose] def Spread (S : RankData) (q : Measure ℝ) (k : ℕ) : Prop :=
  ∀ x y s t, IsRank q x s → IsRank q y t → |x - y| ≤ 1 → S.Near k s t

theorem Near.trans (hS : S.Valid) {k k' : ℕ} {s t r : ℝ} (h : S.Near k s t) (h' : S.Near k' t r) : S.Near (k + k' + 1) s r := by
  obtain ⟨i, j, hi, hj, h1, h2⟩ := h
  obtain ⟨l, hl, h3, h4⟩ := h'.index hS hj
  exact ⟨i, l, hi, hl, by omega, by omega⟩

theorem Near.mono {k k' : ℕ} (hk : k ≤ k') {s t : ℝ} (h : S.Near k s t) : S.Near k' s t := by
  obtain ⟨i, j, hi, hj, h1, h2⟩ := h
  exact ⟨i, j, hi, hj, by omega, by omega⟩

theorem near_self (hS : S.Valid) (hs : s ∈ Icc (0 : ℝ) 1) : S.Near 0 s s := by
  obtain ⟨j, hj⟩ := hS.exists_inCell hs
  exact ⟨j, j, hj, hj, le_rfl, le_rfl⟩

/-- it suffices to treat ranks in increasing order -/
theorem Spread.of_le {k : ℕ} (h : ∀ x y s t, IsRank q x s → IsRank q y t → x ≤ y → y - x ≤ 1 → s ≤ t → S.Near k s t) : S.Spread q k := by
  have h' : ∀ x y s t, IsRank q x s → IsRank q y t → x ≤ y → y - x ≤ 1 → S.Near k s t := fun x y s t hx hy hxy h1 => by
    rcases le_total s t with hst | hst
    · exact h x y s t hx hy hxy h1 hst
    · rcases hxy.lt_or_eq with hlt | rfl
      · exact h x y s t hx hy hxy h1 (hx.le_of_lt hy hlt)
      · exact (h x x t s hy hx le_rfl (by simp) hst).symm
  intro x y s t hx hy h1
  rcases le_total x y with hxy | hxy
  · exact h' x y s t hx hy hxy (by rw [abs_sub_comm] at h1; exact (le_abs_self _).trans h1)
  · exact (h' y x t s hy hx hxy ((le_abs_self _).trans h1)).symm

/-- lines 13626–13641 for `h ≤ 1/2` -/
theorem spread_low : ∀ S : RankData, S.Valid → ∀ (q : Measure ℝ) [IsProbabilityMeasure q] {b₀ : ℝ}, 1 / 2 ≤ b₀ →
    S.TestLow b₀ q → S.Spread q 3 := by
  intro S hS q _ b₀ hb h
  have one {x y s t : ℝ} (hx : IsRank q x s) (hy : IsRank q y t) (hxy : x ≤ y) (h1 : y - x ≤ 1 / 2) (hst : s ≤ t) : S.Near 1 s t := by
    rcases hst.eq_or_lt with rfl | hlt
    · exact (near_self hS hx.mem).mono (by norm_num)
    · exact hS.near_between (hS.near_F hx.mem) ⟨hst, (h x y s t hx.1 hlt hy.2 hxy (h1.trans hb)).1⟩
  refine Spread.of_le fun x y s t hx hy hxy h1 hst => ?_
  set z := (x + y) / 2
  have hxz : x ≤ z := by simp only [z]; linarith
  have hzy : z ≤ y := by simp only [z]; linarith
  rcases hxz.eq_or_lt with e | hlt
  · exact (one hx hy hxy (by simp only [z] at e; linarith) hst).mono (by norm_num)
  · have hzy' : z < y := by simp only [z] at hlt ⊢; linarith
    have hr := isRank_Iic (q := q) z
    exact (one hx hr hxz (by simp only [z]; linarith) (hx.le_of_lt hr hlt)).trans hS (one hr hy hzy (by simp only [z]; linarith) (hr.le_of_lt hy hzy'))

/-- lines 13626–13641 for `h > 1/2`: the ranks of an interval of length `R₀ L(s)` that begins at rank `s` -/
theorem near_high {R₀ : ℝ} (hR : 0 < R₀) {P₂ : ℕ} (hP : 2 ≤ P₂) : ∀ᶠ S in big, ∀ (q : Measure ℝ) [IsProbabilityMeasure q],
    S.TestHigh R₀ P₂ q → ∀ x y s t, IsRank q x s → IsRank q y t → x ≤ y → y - x ≤ R₀ * S.L s → s ≤ t → S.Near 3 s t := by
  filter_upwards [big_cells, eventually_L (eventually_ge_atTop (max 1 (2 * cellConst ^ 3 * cellConst ^ 4 * R₀)))] with S hc hL q _ h x y s t hx hy hxy h1 hst
  obtain ⟨hS, hc⟩ := hc
  have hF := hS.near_F hx.mem
  rcases le_total t (S.F s) with htF | htF
  · exact (hS.near_between hF ⟨hst, htF⟩).mono (by norm_num)
  have L1 := (le_max_left _ _).trans (hL s)
  have L3 := (le_max_right _ _).trans (hL s)
  have m0 := hS.mu_pos s
  have hFs := (hS.g_F hx.mem).1
  rcases hst.eq_or_lt with rfl | hlt
  · exact (near_self hS hx.mem).mono (by norm_num)
  have k1 := (h x y s t hx.1 hlt hy.2 hxy).1 h1
  have hL0 : 0 < S.L s := by linarith
  have k2 : S.L s ^ (-(P₂ : ℤ)) ≤ (S.L s ^ 2)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ L1 hP)
  have k3 := hc.near_mu hS hF
  have k4 : t - S.F s ≤ (2 * cellConst ^ 3)⁻¹ * S.mu (S.F s) := by
    have c1 := one_le_cellConst
    have hC : (0 : ℝ) < cellConst ^ 3 := by positivity
    have e1 : S.mu s * S.L s ^ (-(P₂ : ℤ)) * (y - x) ≤ S.mu s * R₀ * (S.L s)⁻¹ := by
      calc _ ≤ S.mu s * (S.L s ^ 2)⁻¹ * (R₀ * S.L s) := by have := sub_nonneg.2 hxy; gcongr
        _ = _ := by field_simp
    have e2 : S.mu s * R₀ * (S.L s)⁻¹ ≤ (2 * cellConst ^ 3)⁻¹ * S.mu (S.F s) := by
      rw [← div_eq_mul_inv, div_le_iff₀ hL0]
      calc S.mu s * R₀ ≤ (cellConst ^ (1 + 1)) ^ 2 * S.mu (S.F s) * R₀ := by gcongr
        _ = (2 * cellConst ^ 3)⁻¹ * S.mu (S.F s) * (2 * cellConst ^ 3 * cellConst ^ 4 * R₀) := by field_simp; ring
        _ ≤ _ := by have := hS.mu_pos (S.F s); gcongr
    linarith
  have k5 : S.Near 1 (S.F s) t := hc.near_of_small hS hFs hy.mem le_rfl (by rwa [abs_of_nonneg (sub_nonneg.2 htF)])
  exact hF.trans hS k5

theorem spread_high {R₀ : ℝ} (hR : 0 < R₀) {P₂ : ℕ} (hP : 2 ≤ P₂) : ∀ᶠ S in big, ∀ (q : Measure ℝ) [IsProbabilityMeasure q],
    S.TestHigh R₀ P₂ q → S.Spread q 3 := by
  filter_upwards [near_high hR hP, eventually_L (eventually_ge_atTop R₀⁻¹)] with S hn hL q _ h
  exact Spread.of_le fun x y s t hx hy hxy h1 hst => hn q h x y s t hx hy hxy (h1.trans (by have := hL s; rwa [inv_le_iff_one_le_mul₀' hR] at this)) hst

end RankData
end
end SGF
