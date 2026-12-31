module

public import SinkhornGradientFlow.Independent.EndRankShift
public import SinkhornGradientFlow.Admissible.Close

/-! # Integration in the rank variable: the pointwise bounds

Manuscript, Appendix B, lines 15200 to 15236. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF.EndText
open SGF.RankData

/-- **l. 15205–15210**: the choice of the number of cells -/
theorem cell_choice {K₀ τ : ℝ} (hK : 2 ≤ K₀) (hτ : 0 < τ) (h : τ ≤ (2 * K₀ ^ 2)⁻¹) :
    let n := ⌊1 / (K₀ * τ)⌋₊
    K₀ ≤ n ∧ K₀ ≤ 1 / (n * τ) ∧ 1 / (n * τ) ≤ 2 * K₀ := by
  have hK0 : 0 < K₀ := by linarith
  have hy : 0 < K₀ * τ := by positivity
  have h1 : τ * (2 * K₀ ^ 2) ≤ 1 := by rwa [← le_div_iff₀ (by positivity), one_div]
  have h2 : 2 * K₀ ≤ 1 / (K₀ * τ) := by rw [le_div_iff₀ hy]; nlinarith
  have a := Nat.floor_le (a := 1 / (K₀ * τ)) (by positivity)
  have b := Nat.lt_floor_add_one (1 / (K₀ * τ))
  intro m
  have e : 1 / (K₀ * τ) * τ * K₀ = 1 := by field_simp
  have hn : K₀ ≤ (m : ℝ) := by
    change K₀ ≤ (⌊1 / (K₀ * τ)⌋₊ : ℝ)
    linarith
  have c1 : (m : ℝ) * τ * K₀ ≤ 1 := by
    change (⌊1 / (K₀ * τ)⌋₊ : ℝ) * τ * K₀ ≤ 1
    calc (⌊1 / (K₀ * τ)⌋₊ : ℝ) * τ * K₀ ≤ 1 / (K₀ * τ) * τ * K₀ := by gcongr
      _ = 1 := e
  have c2 : 1 ≤ (m : ℝ) * τ * (2 * K₀) := by
    have : 1 / (K₀ * τ) ≤ 2 * (m : ℝ) := by
      change 1 / (K₀ * τ) ≤ 2 * (⌊1 / (K₀ * τ)⌋₊ : ℝ)
      linarith
    calc 1 = 1 / (K₀ * τ) * τ * K₀ := e.symm
      _ ≤ 2 * (m : ℝ) * τ * K₀ := by gcongr
      _ = _ := by ring
  have np : 0 < (m : ℝ) * τ := mul_pos (by linarith) hτ
  refine ⟨hn, ?_, ?_⟩
  · rw [le_div_iff₀ np]; linarith
  · rw [div_le_iff₀ np]; linarith

/-- `L` in terms of the clipped position -/
lemma L_eq_pos {S : RankData} (hS : S.Valid) (s : ℝ) : S.L s = S.K * lineDensity S.U (S.pos s) ^ (-(1 / 3) : ℝ) := by
  have ht := hS.tau_pos.ne'
  rw [RankData.L, RankData.density, hS.Y_clip, mul_div_cancel₀ _ ht, mul_div_cancel_left₀ _ ht]

lemma continuous_L {S : RankData} (hS : S.Valid) : Continuous S.L := by
  have hc : Continuous S.pos := by
    refine continuous_iff_continuousAt.2 fun s => ?_
    have h1 : Continuous S.clip := by
      unfold RankData.clip
      fun_prop
    exact ContinuousAt.comp (g := S.p.meas.quantile) (hS.target.hasDerivAt_quantile (hS.clip_mem_Ioo s)).continuousAt
      h1.continuousAt
  have e : S.L = fun s => S.K * lineDensity S.U (S.pos s) ^ (-(1 / 3) : ℝ) := funext (L_eq_pos hS)
  rw [e]
  exact continuous_const.mul ((hS.target.continuous_density.comp hc).rpow_const fun s => Or.inl (hS.target.density_pos _).ne')

/-- in a terminal cell `L` is constant -/
lemma L_last {S : RankData} (hS : S.Valid) {s : ℝ} (hs : S.cut (S.n - 1) ≤ s) : S.L s = S.L 1 := by
  have h3 := hS.three_le
  rw [L_eq_pos hS, L_eq_pos hS, hS.pos_high hs, hS.pos_high (hS.cut_lt_one (by omega)).le]

/-- between the extreme cuts the clipped position is the position -/
lemma clip_mid {S : RankData} {s : ℝ} (h1 : S.cut 1 ≤ s) (h2 : s ≤ S.cut (S.n - 1)) :
    max (S.cut 1) (min s (S.cut (S.n - 1))) = s := by
  rw [min_eq_left h2, max_eq_right h1]

/-- **l. 15212–15218**: `∫₀¹ L² ≤ K² ∫ p^{1/3} ≤ C K²` -/
theorem length_square : ∃ C : ℝ, 0 < C ∧ ∀ᶠ S in big,
    (∀ s ∈ Ioo (0 : ℝ) 1, S.τ * lineDensity S.U (S.τ * S.P.meas.quantile s) ≤ S.density s) ∧
    IntervalIntegrable (fun s => S.L s ^ 2) volume 0 1 ∧ Integrable (fun z => lineDensity S.U z ^ (1 / 3 : ℝ)) ∧
    ∫ s in (0 : ℝ)..1, S.L s ^ 2 ≤ S.K ^ 2 * ∫ z, lineDensity S.U z ^ (1 / 3 : ℝ) ∧ ∫ z, lineDensity S.U z ^ (1 / 3 : ℝ) ≤ C := by
  have G0 : 0 < cellConst := zero_lt_one.trans_le one_le_cellConst
  refine ⟨Real.exp 6, Real.exp_pos 6, ?_⟩
  filter_upwards [big_cells] with S cS
  obtain ⟨hS, hc⟩ := cS
  have h3 := hS.three_le
  have ht := hS.tau_pos
  have T := hS.target
  have low : ∀ s ∈ Ioo (0 : ℝ) 1, lineDensity S.U (S.p.meas.quantile s) ≤ lineDensity S.U (S.pos s) := by
    intro s hs
    have U : S.U (S.pos s) ≤ S.U (S.p.meas.quantile s) := by
      have tay := (le_trans (by positivity) (T.taylor (S.pos s) (S.p.meas.quantile s)).1 :
        0 ≤ S.U (S.p.meas.quantile s) - S.U (S.pos s) - deriv S.U (S.pos s) * (S.p.meas.quantile s - S.pos s))
      have c1 : S.cut 1 ≤ S.cut (S.n - 1) := hS.cut_mono (by omega) (by omega)
      have p1 : 0 < S.cut 1 := hS.cut_pos one_pos (by omega)
      have p2 : S.cut (S.n - 1) < 1 := hS.cut_lt_one (by omega)
      have prod : 0 ≤ deriv S.U (S.pos s) * (S.p.meas.quantile s - S.pos s) := by
        rcases le_total s (S.cut 1) with k | k
        · have e : S.pos s = S.x 1 := hS.pos_low k
          have q : S.p.meas.quantile s ≤ S.x 1 := by
            rw [← hS.quantile_cut one_pos (by omega)]
            exact Measure.monotoneOn_quantile _ hs ⟨p1, c1.trans_lt p2⟩ k
          have d : deriv S.U (S.x 1) ≤ 0 := by
            have := T.deriv_mono (show S.x 1 ≤ mode S.U by linarith [hc.first])
            rwa [T.deriv_mode] at this
          rw [e]
          exact mul_nonneg_of_nonpos_of_nonpos d (sub_nonpos.2 q)
        rcases le_total s (S.cut (S.n - 1)) with k' | k'
        · have e : S.pos s = S.p.meas.quantile s := by
            rw [RankData.pos, RankData.clip, clip_mid k k']
          rw [e, sub_self, mul_zero]
        · have e : S.pos s = S.x (S.n - 1) := hS.pos_high k'
          have q : S.x (S.n - 1) ≤ S.p.meas.quantile s := by
            rw [← hS.quantile_cut (by omega) (by omega)]
            exact Measure.monotoneOn_quantile _ ⟨p1.trans_le c1, p2⟩ hs k'
          have d : 0 ≤ deriv S.U (S.x (S.n - 1)) := by
            have := T.deriv_mono (show mode S.U ≤ S.x (S.n - 1) by linarith [hc.last])
            rwa [T.deriv_mode] at this
          rw [e]
          exact mul_nonneg d (sub_nonneg.2 q)
      linarith
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg U)) (integral_exp_pos T.potential.integrable_exp_neg_line).le
  have cL := continuous_L hS
  have i2 : IntervalIntegrable (fun s => S.L s ^ 2) volume 0 1 := (cL.pow 2).intervalIntegrable _ _
  obtain ⟨i3, -, up⟩ := T.third_line
  refine ⟨fun s hs => ?_, i2, i3, ?_, up⟩
  · have e : S.τ * S.P.meas.quantile s = S.p.meas.quantile s := by
      rw [hS.quantile_P hs.1 hs.2, mul_div_cancel₀ _ ht.ne']
    rw [e, RankData.density, hS.Y_clip, mul_div_cancel₀ _ ht.ne']
    exact mul_le_mul_of_nonneg_left (low s hs) ht.le
  set g : ℝ → ℝ := fun z => lineDensity S.U z ^ (-(2 / 3) : ℝ) with hg
  have gc : Continuous g := T.continuous_density.rpow_const fun z => Or.inl (T.density_pos _).ne'
  have e3 : ∀ z, g z * lineDensity S.U z = lineDensity S.U z ^ (1 / 3 : ℝ) := by
    intro z
    have p := T.density_pos z
    rw [hg]
    dsimp only
    conv_lhs => arg 2; rw [← Real.rpow_one (lineDensity S.U z)]
    rw [← Real.rpow_add p]
    norm_num
  have gi : Integrable g S.p.meas := by
    rw [T.potential.integrable_density_iff]
    exact i3.congr (ae_of_all _ fun z => (e3 z).symm)
  have mp := Measure.measurePreserving_quantile S.p.meas
  have gq : Integrable (fun s => g (S.p.meas.quantile s)) (volume.restrict (Ioo (0 : ℝ) 1)) := mp.integrable_comp_of_integrable gi
  have val : ∫ s in Ioo (0 : ℝ) 1, g (S.p.meas.quantile s) = ∫ z, lineDensity S.U z ^ (1 / 3 : ℝ) := by
    have h1 : ∫ s in Ioo (0 : ℝ) 1, g (S.p.meas.quantile s) = ∫ z, g z ∂S.p.meas := by
      conv_rhs => rw [← mp.map_eq]
      exact (integral_map mp.measurable.aemeasurable gc.aestronglyMeasurable).symm
    have h2 := T.potential.setIntegral_density MeasurableSet.univ g
    simp only [Measure.restrict_univ] at h2
    rw [h1, h2]
    exact integral_congr_ae (ae_of_all _ e3)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← val, ← integral_const_mul]
  refine setIntegral_mono_on ?_ (gq.const_mul _) measurableSet_Ioo fun s hs => ?_
  · exact ((cL.pow 2).integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self
  have p := T.density_pos (S.pos s)
  have e : S.L s ^ 2 = S.K ^ 2 * g (S.pos s) := by
    rw [L_eq_pos hS, mul_pow, hg]
    dsimp only
    rw [← Real.rpow_natCast (lineDensity S.U (S.pos s) ^ (-(1 / 3) : ℝ)), ← Real.rpow_mul p.le]
    norm_num
  rw [e]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (T.density_pos _) (low s hs) (by norm_num)) (sq_nonneg _)

/-- **l. 15219–15220**: the ranks in `[s₁, s_{n-1}]`. The constant does not depend on `R₀`, `P₂` -/
theorem middle_ranks : ∃ C : ℝ, 0 < C ∧ ∀ (R₀ : ℝ) (P₂ : ℕ), 0 < R₀ → 5 ≤ P₂ → ∀ᶠ S in big, ∀ (q : PTwo ℝ) (b₀ : ℝ), 1 / 2 ≤ b₀ →
    S.TestLow b₀ q.meas ∨ S.TestHigh R₀ P₂ q.meas → ∀ s ∈ Icc (S.cut 1) (S.cut (S.n - 1)),
      |condMean unitCoeff q S.P (q.meas.quantile s) - S.P.meas.quantile s| ≤ C * S.L s := by
  obtain ⟨C₁, C10, N₁, up⟩ := rank_shift_orders
  obtain ⟨C₂, C20, N₂, lo⟩ := SGF.ScaleText.rank_shift_reflected
  obtain ⟨C₃, C31, low⟩ := crossbound_low
  refine ⟨C₁ + C₂ + C₃ + 1, by linarith, fun R₀ P₂ hR hP => ?_⟩
  obtain ⟨C₄, C41, high⟩ := crossbound_high hR hP
  filter_upwards [big_valid, eventually_of_large ⟨N₁, up⟩, eventually_of_large ⟨N₂, lo⟩, low, high,
    eventually_L (eventually_ge_atTop (max 1 C₄))] with S hS up lo low high hL q b₀ hb test s hs
  have h3 := hS.three_le
  have s0 : 0 < s := (hS.cut_pos one_pos (by omega)).trans_le hs.1
  have s1 : s < 1 := hs.2.trans_lt (hS.cut_lt_one (by omega))
  have L1 : 1 ≤ S.L s := (le_max_left _ _).trans (hL s)
  have L4 : C₄ ≤ S.L s := (le_max_right _ _).trans (hL s)
  have L0 : 0 < S.L s := by linarith
  have cross : condMean unitCoeff q S.P (q.meas.quantile s) ≤ S.A s + (C₃ + 1) * S.L s ∧
      S.Am s - (C₃ + 1) * S.L s ≤ condMean unitCoeff q S.P (q.meas.quantile s) := by
    have hx := isRank_quantile (q := q.meas) ⟨s0, s1⟩
    have key : ∀ E, E ≤ (C₃ + 1) * S.L s → condMean unitCoeff q S.P (q.meas.quantile s) ≤ S.A s + E →
        S.Am s - E ≤ condMean unitCoeff q S.P (q.meas.quantile s) →
        condMean unitCoeff q S.P (q.meas.quantile s) ≤ S.A s + (C₃ + 1) * S.L s ∧
          S.Am s - (C₃ + 1) * S.L s ≤ condMean unitCoeff q S.P (q.meas.quantile s) :=
      fun E hE a b => ⟨by linarith, by linarith⟩
    rcases test with t | t
    · obtain ⟨a, b⟩ := low q b₀ hb t _ s hx
      refine key _ ?_ (a s1) (b s0)
      have r : 1 ≤ √(S.L s) := by
        rw [Real.one_le_sqrt]
        exact L1
      refine (div_le_self (by linarith) r).trans ?_
      nlinarith
    · obtain ⟨a, b⟩ := high q t _ s hx
      refine key _ ?_ (a s1) (b s0)
      have r : C₄ / S.L s ≤ 1 := (div_le_one L0).2 L4
      nlinarith
  obtain ⟨cu, cl⟩ := cross
  have a := (up s s0.le hs.2).2.1
  have b := (lo s hs.1 s1.le).2.1
  rw [clip_mid hs.1 hs.2] at a b
  have a' := abs_le.1 a
  have b' := abs_le.1 b
  have m1 := mul_pos C10 L0
  have m2 := mul_pos C20 L0
  have e : (C₁ + C₂ + C₃ + 1) * S.L s = C₁ * S.L s + C₂ * S.L s + (C₃ + 1) * S.L s := by ring
  rw [e]
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith [b'.1]
  · linarith [a'.2]

/-- **l. 15221–15229**: for `s ≥ s_{n-1}` the average `A(s)` is the upper tail mean; `Z = τ Y(s_{n-1})` -/
theorem upper_mean : ∃ C : ℝ, 0 < C ∧ ∀ᶠ S in big, ∀ s ∈ Ico (S.cut (S.n - 1)) 1, S.F s = 1 ∧
    S.A s - S.P.meas.quantile s = (∫ y in Ioi (S.τ * S.P.meas.quantile s), (y - S.τ * S.P.meas.quantile s) * lineDensity S.U y) /
      (S.τ * ∫ y in Ioi (S.τ * S.P.meas.quantile s), lineDensity S.U y) ∧
    0 ≤ S.A s - S.P.meas.quantile s ∧ 0 < deriv S.U (S.τ * S.P.meas.quantile (S.cut (S.n - 1))) ∧
    S.A s - S.P.meas.quantile s ≤ C / (S.τ * deriv S.U (S.τ * S.P.meas.quantile (S.cut (S.n - 1)))) ∧
    1 / (S.τ * deriv S.U (S.τ * S.P.meas.quantile (S.cut (S.n - 1)))) ≤ C * S.L 1 := by
  have G1 := one_le_cellConst
  have G0 : 0 < cellConst := zero_lt_one.trans_le G1
  refine ⟨cellConst * Real.exp 3 + cellConst, by positivity, ?_⟩
  filter_upwards [big_cells] with S cS s hs
  obtain ⟨hS, hc⟩ := cS
  have h3 := hS.three_le
  have ht := hS.tau_pos
  have T := hS.target
  have c0 : 0 < S.cut (S.n - 1) := hS.cut_pos (by omega) (by omega)
  have c1 : S.cut (S.n - 1) < 1 := hS.cut_lt_one (by omega)
  have s0 : 0 < s := c0.trans_le hs.1
  have s1 : s < 1 := hs.2
  have F1 : S.F s = 1 := hS.F_eq_one hs.1 s1.le
  set y := S.p.meas.quantile s with hy
  have eQ : ∀ u ∈ Ioo (0 : ℝ) 1, S.P.meas.quantile u = S.p.meas.quantile u / S.τ := fun u hu => hS.quantile_P hu.1 hu.2
  have ey : S.τ * S.P.meas.quantile s = y := by rw [eQ s ⟨s0, s1⟩, mul_div_cancel₀ _ ht.ne']
  have xc : S.τ * S.P.meas.quantile (S.cut (S.n - 1)) = S.x (S.n - 1) := by
    rw [eQ _ ⟨c0, c1⟩, mul_div_cancel₀ _ ht.ne', hS.quantile_cut (by omega) (by omega)]
  have xy : S.x (S.n - 1) ≤ y := by
    rw [← hS.quantile_cut (by omega) (by omega)]
    exact Measure.monotoneOn_quantile _ ⟨c0, c1⟩ ⟨s0, s1⟩ hs.1
  have my : mode S.U ≤ y := by linarith [hc.last]
  have rk : rankOf S.p.meas y = s := T.potential.rankOf_quantile s0 s1
  have iff : ∀ u ∈ Ioo (0 : ℝ) 1, (y < S.p.meas.quantile u ↔ s < u) := by
    intro u hu
    have k := T.potential.strictMono_rankOf.lt_iff_lt (a := (y : EReal)) (b := (S.p.meas.quantile u : EReal))
    rw [EReal.coe_lt_coe_iff, rk, T.potential.rankOf_quantile hu.1 hu.2] at k
    exact k.symm
  have mp := Measure.measurePreserving_quantile S.p.meas
  have mass : S.p.meas.real (Ioi y) = 1 - s := by
    have e : (Ioi y)ᶜ = Iic y := compl_Ioi
    have k := probReal_compl_eq_one_sub (μ := S.p.meas) (s := Ioi y) measurableSet_Ioi
    rw [e, ← rankOf_coe, rk] at k
    linarith
  have m0 : 0 < 1 - s := sub_pos.2 s1
  have int : ∫ x in Ioi y, x ∂S.p.meas = ∫ u in s..1, S.p.meas.quantile u := by
    have h1 : ∫ x in Ioi y, x ∂S.p.meas = ∫ u in Ioo (0 : ℝ) 1, (Ioi y).indicator id (S.p.meas.quantile u) := by
      rw [← integral_indicator measurableSet_Ioi]
      conv_lhs => rw [← mp.map_eq]
      exact integral_map mp.measurable.aemeasurable ((measurable_id.indicator measurableSet_Ioi).aestronglyMeasurable)
    have h2 : ∫ u in Ioo (0 : ℝ) 1, (Ioi y).indicator id (S.p.meas.quantile u) =
        ∫ u in Ioo (0 : ℝ) 1, (Ioi s).indicator S.p.meas.quantile u := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      by_cases k : s < u
      · rw [indicator_of_mem (show S.p.meas.quantile u ∈ Ioi y from (iff u hu).2 k), indicator_of_mem (show u ∈ Ioi s from k)]
        rfl
      · rw [indicator_of_notMem (show S.p.meas.quantile u ∉ Ioi y from fun h => k ((iff u hu).1 h)),
          indicator_of_notMem (show u ∉ Ioi s from k)]
    have e : Ioo (0 : ℝ) 1 ∩ Ioi s = Ioo s 1 := by
      ext u
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨s0.trans h.1, h.2⟩, h.1⟩⟩
    rw [h1, h2, setIntegral_indicator measurableSet_Ioi, e, intervalIntegral.integral_of_le s1.le, integral_Ioc_eq_integral_Ioo]
  have A : S.A s - S.P.meas.quantile s = (cellMean S.p.meas y ⊤ - y) / S.τ := by
    have h1 : ∫ u in s..1, S.P.meas.quantile u = (∫ u in s..1, S.p.meas.quantile u) / S.τ := by
      rw [← intervalIntegral.integral_div, intervalIntegral.integral_of_le s1.le, integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le s1.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun u hu => eQ u ⟨s0.trans hu.1, hu.2⟩
    have h2 : cellMean S.p.meas y ⊤ = (1 - s)⁻¹ * ∫ u in s..1, S.p.meas.quantile u := by
      rw [cellMean_def, cell_coe_top, mass, int]
    rw [RankData.A, F1, rankMean, h1, h2, eQ s ⟨s0, s1⟩, ← hy]
    ring
  have ratio : (∫ z in Ioi y, (z - y) * lineDensity S.U z) / (S.τ * ∫ z in Ioi y, lineDensity S.U z) =
      (cellMean S.p.meas y ⊤ - y) / S.τ := by
    have h1 : ∫ z in Ioi y, lineDensity S.U z = 1 - s := by
      rw [← T.potential.real_density measurableSet_Ioi, mass]
    have h2 : ∫ z in Ioi y, (z - y) * lineDensity S.U z = (∫ x in Ioi y, x ∂S.p.meas) - (1 - s) * y := by
      rw [← T.potential.setIntegral_density measurableSet_Ioi (fun z => z - y),
        integral_sub (integrable_id_PTwo S.p).integrableOn (integrable_const _), setIntegral_const, mass, smul_eq_mul]
    rw [h1, h2, cellMean_def, cell_coe_top, mass]
    field_simp
  obtain ⟨ex1, ex2⟩ := T.mean_excess my
  have d0 := T.deriv_nonneg my
  have dx : 0 < deriv S.U (S.x (S.n - 1)) := by
    have k := (T.deriv_sub (show mode S.U ≤ S.x (S.n - 1) by linarith [hc.last])).1
    rw [T.deriv_mode] at k
    linarith [hc.last]
  have dxy : deriv S.U (S.x (S.n - 1)) ≤ deriv S.U y := T.deriv_mono xy
  have pos : 0 ≤ cellMean S.p.meas y ⊤ - y := le_trans (div_nonneg (by positivity) (by linarith)) ex1
  have upp : cellMean S.p.meas y ⊤ - y ≤ Real.exp 3 / deriv S.U (S.x (S.n - 1)) :=
    ex2.trans (div_le_div_of_nonneg_left (Real.exp_pos _).le dx (by linarith))
  have c1' : S.cut 1 ≤ S.cut (S.n - 1) := hS.cut_mono (by omega) (by omega)
  have scale : 1 / (S.τ * deriv S.U (S.x (S.n - 1))) ≤ cellConst * S.L 1 := by
    have k := hc.slope_ends 1 (Or.inr c1.le)
    have p1 : S.pos 1 = S.x (S.n - 1) := hS.pos_high c1.le
    rw [p1, abs_of_pos dx] at k
    have q0 : 0 < S.n * S.third 1 := mul_pos hS.n_pos (hS.third_pos 1)
    have eL : S.τ * S.L 1 = (S.n * S.third 1)⁻¹ := by
      rw [← hS.len_eq, RankData.len]
    have e : cellConst * S.L 1 = cellConst / (S.τ * (S.n * S.third 1)) := by
      rw [div_eq_mul_inv, mul_inv, ← eL]
      field_simp
    rw [e, div_le_div_iff₀ (mul_pos ht dx) (mul_pos ht q0), one_mul]
    calc S.τ * (S.n * S.third 1) ≤ S.τ * (cellConst * deriv S.U (S.x (S.n - 1))) := mul_le_mul_of_nonneg_left k ht.le
      _ = _ := by ring
  have L0 := (hS.L_pos 1).le
  refine ⟨F1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ey, A, ratio]
  · rw [A]
    exact div_nonneg pos ht.le
  · rw [xc]
    exact dx
  · rw [xc, A]
    refine (div_le_div_of_nonneg_right upp ht.le).trans ?_
    rw [div_div, mul_comm (deriv S.U (S.x (S.n - 1)))]
    refine div_le_div_of_nonneg_right ?_ (mul_pos ht dx).le
    have m1 := mul_le_mul_of_nonneg_right G1 (Real.exp_pos 3).le
    rw [one_mul] at m1
    linarith
  · rw [xc]
    exact scale.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) L0)

/-- **l. 15230–15231**: the lower average in the last cell -/
theorem lower_mean : ∃ C : ℝ, 0 < C ∧ ∀ᶠ S in big, ∀ s ∈ Icc (S.cut (S.n - 1)) 1, |S.Am s - S.P.meas.quantile (S.cut (S.n - 1))| ≤ C * S.L 1 := by
  obtain ⟨C, C0, N₀, lo⟩ := SGF.ScaleText.rank_shift_reflected
  refine ⟨C, C0, ?_⟩
  filter_upwards [big_valid, eventually_of_large ⟨N₀, lo⟩] with S hS lo s hs
  have h3 := hS.three_le
  have c1 : S.cut 1 ≤ S.cut (S.n - 1) := hS.cut_mono (by omega) (by omega)
  have k := (lo s (c1.trans hs.1) hs.2).2.1
  rwa [min_eq_right hs.1, max_eq_right c1, L_last hS hs.1] at k

/-- **l. 15232–15237**: the last cell, pointwise and integrated -/
theorem last_ranks : ∃ C : ℝ, 0 < C ∧ ∀ (R₀ : ℝ) (P₂ : ℕ), 0 < R₀ → 5 ≤ P₂ → ∀ᶠ S in big, ∀ (q : PTwo ℝ) (b₀ : ℝ), 1 / 2 ≤ b₀ →
    S.TestLow b₀ q.meas ∨ S.TestHigh R₀ P₂ q.meas →
      (∀ s ∈ Ico (S.cut (S.n - 1)) 1, |condMean unitCoeff q S.P (q.meas.quantile s) - S.P.meas.quantile s| ≤
        C * (S.L 1 + |S.P.meas.quantile s - S.P.meas.quantile (S.cut (S.n - 1))|)) ∧
      ∫⁻ s in Ioo (S.cut (S.n - 1)) 1, ENNReal.ofReal (|condMean unitCoeff q S.P (q.meas.quantile s) - S.P.meas.quantile s| ^ 2) ≤
        ENNReal.ofReal (C * ((1 - S.cut (S.n - 1)) * S.L 1 ^ 2)) ∧
      (1 - S.cut (S.n - 1)) * S.L 1 ^ 2 = ∫ s in S.cut (S.n - 1)..1, S.L s ^ 2 := by
  obtain ⟨C₁, C10, up⟩ := upper_mean
  obtain ⟨C₂, C20, N₂, lo⟩ := SGF.ScaleText.rank_shift_reflected
  obtain ⟨C₃, C31, low⟩ := crossbound_low
  obtain ⟨CT, CT0, N₃, mom⟩ := terminal_moments (r := 2) one_le_two
  set B := C₁ * C₁ + C₂ + C₃ + 1 with hB
  have B1 : 1 ≤ B := by linarith [mul_nonneg C10.le C10.le]
  have B0 : 0 < B := by linarith
  refine ⟨B + 2 * B ^ 2 * (1 + CT), by positivity, fun R₀ P₂ hR hP => ?_⟩
  obtain ⟨C₄, C41, high⟩ := crossbound_high hR hP
  filter_upwards [big_valid, up, eventually_of_large ⟨N₂, lo⟩, low, high,
    eventually_of_large ⟨N₃, mom⟩, eventually_L (eventually_ge_atTop (max 1 C₄))] with S hS up lo low high mom hL q b₀ hb test
  have h3 := hS.three_le
  set c := S.cut (S.n - 1) with hc
  have c0 : 0 < c := hS.cut_pos (by omega) (by omega)
  have c1 : c < 1 := hS.cut_lt_one (by omega)
  have cc : S.cut 1 ≤ c := hS.cut_mono (by omega) (by omega)
  have L1 : 1 ≤ S.L 1 := (le_max_left _ _).trans (hL 1)
  have L4 : C₄ ≤ S.L 1 := (le_max_right _ _).trans (hL 1)
  have L0 : 0 < S.L 1 := by linarith
  have point : ∀ s ∈ Ico c 1, |condMean unitCoeff q S.P (q.meas.quantile s) - S.P.meas.quantile s| ≤
      B * (S.L 1 + |S.P.meas.quantile s - S.P.meas.quantile c|) := by
    intro s hs
    have s0 : 0 < s := c0.trans_le hs.1
    have s1 : s < 1 := hs.2
    have eL : S.L s = S.L 1 := L_last hS hs.1
    have cross : condMean unitCoeff q S.P (q.meas.quantile s) ≤ S.A s + (C₃ + 1) * S.L 1 ∧
        S.Am s - (C₃ + 1) * S.L 1 ≤ condMean unitCoeff q S.P (q.meas.quantile s) := by
      have hx := isRank_quantile (q := q.meas) ⟨s0, s1⟩
      have key : ∀ E, E ≤ (C₃ + 1) * S.L 1 → condMean unitCoeff q S.P (q.meas.quantile s) ≤ S.A s + E →
          S.Am s - E ≤ condMean unitCoeff q S.P (q.meas.quantile s) →
          condMean unitCoeff q S.P (q.meas.quantile s) ≤ S.A s + (C₃ + 1) * S.L 1 ∧
            S.Am s - (C₃ + 1) * S.L 1 ≤ condMean unitCoeff q S.P (q.meas.quantile s) :=
        fun E hE a b => ⟨by linarith, by linarith⟩
      rcases test with t | t
      · obtain ⟨a, b⟩ := low q b₀ hb t _ s hx
        refine key _ ?_ (a s1) (b s0)
        have r : 1 ≤ √(S.L s) := by
          rw [Real.one_le_sqrt, eL]
          exact L1
        refine (div_le_self (by linarith) r).trans ?_
        nlinarith
      · obtain ⟨a, b⟩ := high q t _ s hx
        refine key _ ?_ (a s1) (b s0)
        have r : C₄ / S.L s ≤ 1 := by
          rw [eL]
          exact (div_le_one L0).2 L4
        nlinarith
    obtain ⟨cu, cl⟩ := cross
    obtain ⟨-, -, -, -, u1, u2⟩ := up s hs
    have au : S.A s - S.P.meas.quantile s ≤ C₁ * (C₁ * S.L 1) := by
      refine u1.trans ?_
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left u2 C10.le
    have b := (abs_le.1 (lo s (cc.trans hs.1) s1.le).2.1).1
    rw [min_eq_right hs.1, max_eq_right cc, eL] at b
    have d1 := le_abs_self (S.P.meas.quantile s - S.P.meas.quantile c)
    have d2 := neg_abs_le (S.P.meas.quantile s - S.P.meas.quantile c)
    have m1 := mul_nonneg C20.le L0.le
    have m2 := mul_nonneg (mul_nonneg C10.le C10.le) L0.le
    have m3 := mul_nonneg (show 0 ≤ B by positivity) (abs_nonneg (S.P.meas.quantile s - S.P.meas.quantile c))
    have m4 : (S.P.meas.quantile s - S.P.meas.quantile c) ≤ B * |S.P.meas.quantile s - S.P.meas.quantile c| :=
      d1.trans (le_mul_of_one_le_left (abs_nonneg _) B1)
    have m5 : -(B * |S.P.meas.quantile s - S.P.meas.quantile c|) ≤ S.P.meas.quantile s - S.P.meas.quantile c :=
      le_trans (neg_le_neg (le_mul_of_one_le_left (abs_nonneg _) B1)) d2
    have m6 : C₁ * (C₁ * S.L 1) + (C₃ + 1) * S.L 1 ≤ B * S.L 1 := by
      rw [hB]
      linear_combination m1
    have m7 : C₂ * S.L 1 + (C₃ + 1) * S.L 1 ≤ B * S.L 1 := by
      rw [hB]
      linear_combination m2
    rw [mul_add]
    refine abs_le.2 ⟨?_, ?_⟩
    · linear_combination cl + b + m7 + m4
    · linear_combination cu + au + m6 + m3
  refine ⟨fun s hs => ?_, ?_, ?_⟩
  · refine (point s hs).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) ?_)
    positivity
  · set d : ℝ → ℝ := fun s => S.P.meas.quantile s - S.P.meas.quantile c with hd
    have mq : MemLp S.P.meas.quantile 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
      S.P.memLp_id.comp_measurePreserving (Measure.measurePreserving_quantile S.P.meas)
    have sub : Ioo c 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_left c0.le
    have md : MemLp d 2 (volume.restrict (Ioo c 1)) :=
      (mq.mono_measure (Measure.restrict_mono sub le_rfl)).sub (memLp_const _)
    have id2 : IntegrableOn (fun s => d s ^ 2) (Ioo c 1) := md.integrable_sq
    have m2 : ∫ s in Ioo c 1, d s ^ 2 ≤ CT * S.L 1 ^ 2 * (1 - c) := by
      have k := (mom).1.2
      rw [inv_mul_le_iff₀ (sub_pos.2 c1), intervalIntegral.integral_of_le c1.le, integral_Ioc_eq_integral_Ioo] at k
      simp only [Real.rpow_two, sq_abs] at k
      rw [hd]
      linarith
    set h : ℝ → ℝ := fun s => 2 * B ^ 2 * (S.L 1 ^ 2 + d s ^ 2) with hh
    have hi : IntegrableOn h (Ioo c 1) := ((integrableOn_const (by simp)).add id2).const_mul _
    have le : ∀ s ∈ Ioo c 1, ENNReal.ofReal (|condMean unitCoeff q S.P (q.meas.quantile s) - S.P.meas.quantile s| ^ 2) ≤
        ENNReal.ofReal (h s) := by
      intro s hs
      refine ENNReal.ofReal_le_ofReal ?_
      have k := pow_le_pow_left₀ (abs_nonneg _) (point s ⟨hs.1.le, hs.2⟩) 2
      refine k.trans ?_
      have e : (S.L 1 + |d s|) ^ 2 ≤ 2 * (S.L 1 ^ 2 + d s ^ 2) := by
        have := sq_nonneg (S.L 1 - |d s|)
        rw [← sq_abs (d s)]
        nlinarith
      have := mul_le_mul_of_nonneg_left e (sq_nonneg B)
      rw [hh]
      change (B * (S.L 1 + |d s|)) ^ 2 ≤ 2 * B ^ 2 * (S.L 1 ^ 2 + d s ^ 2)
      rw [mul_pow]
      linarith
    refine (setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ le)).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun s => by rw [hh]; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hh, integral_const_mul, integral_add (integrableOn_const (by simp)) id2, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le c1.le]
    have m3 := mul_le_mul_of_nonneg_left m2 (show 0 ≤ 2 * B ^ 2 by positivity)
    have m4 := mul_nonneg B0.le (mul_nonneg (sub_pos.2 c1).le (sq_nonneg (S.L 1)))
    linear_combination m3 + m4
  · have e : ∫ s in c..1, S.L s ^ 2 = ∫ s in c..1, S.L 1 ^ 2 := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le c1.le] at hs
      simp only [L_last hS hs.1]
    rw [e, intervalIntegral.integral_const, smul_eq_mul]

end SGF.EndText
