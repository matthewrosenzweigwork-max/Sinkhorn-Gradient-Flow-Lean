module
public import SinkhornGradientFlow.Independent.LooseLimits
import SinkhornGradientFlow.Scales.QuantileOrders

/-! # N300, l. 13493: the mode, the tails and the quantiles in the wider class

The estimates for the targets of the text, whose constants do not depend on the target, pass to the limit. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section

namespace SGF.LimitText
open SGF.RankData

/-- **l. 12050–12062**: the quadratic bounds at the mode, the mode itself, and the Gaussian bound of the density -/
theorem loose_mode : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsLoose U p → ∃ m : ℝ, deriv U m = 0 ∧ |m| ≤ C ∧
    c ≤ Real.exp (-U m) ∧ Real.exp (-U m) ≤ C ∧
    ∀ y, 1 / 4 * |y - m| ^ 2 ≤ U y - U m ∧ U y - U m ≤ |y - m| ^ 2 ∧ Real.exp (-U y) ≤ C * Real.exp (-(c * y ^ 2)) := by
  obtain ⟨c, C, hc, hC, hB⟩ := loose_bounds
  refine ⟨min c (Real.exp (-C)), 2 * C + Real.exp (C + (2 * C) ^ 2), lt_min hc (Real.exp_pos _), by positivity, fun U p h => ⟨mode U, h.deriv_mode, ?_⟩⟩
  obtain ⟨b1, -, b2⟩ := hB U p h
  have hE := Real.exp_pos (C + (2 * C) ^ 2)
  have m1 : |mode U| ≤ 2 * C := by
    have := (h.abs_deriv 0).1
    rw [zero_sub, abs_neg] at this; linarith [abs_nonneg (U 0)]
  have m2 : mode U ^ 2 ≤ (2 * C) ^ 2 := by rw [← sq_abs]; gcongr
  have s := h.sub_mode 0
  rw [zero_sub, neg_sq] at s
  have a0 := abs_le.1 (show |U 0| ≤ C by linarith [abs_nonneg (deriv U 0)])
  refine ⟨by linarith, (min_le_right _ _).trans (Real.exp_le_exp.2 (by nlinarith [sq_nonneg (mode U)])), ?_, fun y => ?_⟩
  · have : Real.exp (-U (mode U)) ≤ Real.exp (C + (2 * C) ^ 2) := Real.exp_le_exp.2 (by linarith)
    linarith
  · have s' := h.sub_mode y
    rw [sq_abs]
    refine ⟨by linarith [s'.1], s'.2, (b2 y).trans ?_⟩
    have k : Real.exp (-(c * y ^ 2)) ≤ Real.exp (-(min c (Real.exp (-C)) * y ^ 2)) := by
      have := min_le_left c (Real.exp (-C))
      gcongr
    calc _ ≤ C * Real.exp (-(min c (Real.exp (-C)) * y ^ 2)) := by gcongr
      _ ≤ _ := by gcongr; linarith

theorem integral_tail_right (G : ℝ → ℝ) (y : ℝ) : ∫ z in Ioi y, G z = ∫ t in Ioi (0 : ℝ), G (y + 1 * t) := by
  rw [← (measurePreserving_add_left volume y).setIntegral_preimage_emb (measurableEmbedding_addLeft y) G (Ioi y)]
  simp

theorem integral_tail_left (G : ℝ → ℝ) (y : ℝ) : ∫ z in Iio y, G z = ∫ t in Ioi (0 : ℝ), G (y + -1 * t) := by
  rw [← (Measure.measurePreserving_sub_left volume y).setIntegral_preimage_emb (MeasurableEquiv.subLeft y).measurableEmbedding G (Iio y)]
  have e : (fun t => y - t) ⁻¹' Iio y = Ioi 0 := by ext t; simp
  rw [e]
  simp only [sub_eq_add_neg, neg_one_mul]

/-- **l. 12185–12200, (sc:mills)**; for the targets of the text: `mills` -/
theorem loose_mills (j : ℕ) {α : ℝ} (hα : 0 < α) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsLoose U p →
    ∃ m : ℝ, deriv U m = 0 ∧ (∀ y, 1 / 2 * |y - m| ≤ |deriv U y| ∧ |deriv U y| ≤ 2 * |y - m|) ∧
      (∀ y ≥ m + 1, c * (lineDensity U y ^ α / deriv U y ^ (j + 1)) ≤ ∫ z in Ioi y, (z - y) ^ j * lineDensity U z ^ α ∧
        ∫ z in Ioi y, (z - y) ^ j * lineDensity U z ^ α ≤ C * (lineDensity U y ^ α / deriv U y ^ (j + 1))) ∧
      ∀ y ≤ m - 1, c * (lineDensity U y ^ α / |deriv U y| ^ (j + 1)) ≤
          ∫ z in Iio y, (y - z) ^ j * lineDensity U z ^ α ∧
        ∫ z in Iio y, (y - z) ^ j * lineDensity U z ^ α ≤ C * (lineDensity U y ^ α / |deriv U y| ^ (j + 1)) := by
  obtain ⟨c, C, hc, hC, hm⟩ := mills j hα
  refine ⟨c, C, hc, hC, fun U p h => ⟨mode U, h.deriv_mode, fun y => ⟨by linarith [(h.abs_deriv y).1], (h.abs_deriv y).2⟩, fun y hy => ?_, fun y hy => ?_⟩⟩
  all_goals
    obtain ⟨V, q, hV, l⟩ := exists_approx h
    have hy' : Tendsto (fun i => y + (mode (V i) - mode U)) atTop (𝓝 y) := by simpa using (l.tendsto_mode.sub_const (mode U)).const_add y
    have hd := (l.tendsto_density hy').rpow_const (p := α) (.inl (h.density_pos y).ne')
    have hs := l.tendsto_slope hy'
    have key (i : ℕ) := hm (V i) (q i) (hV i)
    have s0 := h.abs_deriv_sub y (mode U)
    rw [h.deriv_mode, sub_zero] at s0
  · have ne : deriv U y ^ (j + 1) ≠ 0 := by
      refine pow_ne_zero _ (abs_pos.1 (lt_of_lt_of_le ?_ s0.1))
      rw [abs_of_nonneg (by linarith)]; linarith
    have hr := hd.div (hs.pow (j + 1)) ne
    have hI := l.tendsto_tail j hα (σ := 1) (by norm_num) hy'
    have e (W : ℝ → ℝ) (x : ℝ) : ∫ z in Ioi x, (z - x) ^ j * lineDensity W z ^ α = ∫ t in Ioi (0 : ℝ), t ^ j * lineDensity W (x + 1 * t) ^ α := by
      rw [integral_tail_right]; simp only [add_sub_cancel_left, one_mul]
    choose m m1 _ m2 _ using key
    have b (i : ℕ) := m2 i (y + (mode (V i) - mode U)) (by rw [(l.conv.loose i).mode_unique (m1 i)]; linarith)
    simp only [e] at b ⊢
    exact ⟨le_of_tendsto_of_tendsto' (hr.const_mul c) hI fun i => (b i).1, le_of_tendsto_of_tendsto' hI (hr.const_mul C) fun i => (b i).2⟩
  · have ne : |deriv U y| ^ (j + 1) ≠ 0 := by
      refine pow_ne_zero _ (lt_of_lt_of_le ?_ s0.1).ne'
      rw [abs_of_nonpos (by linarith)]; linarith
    have hr := hd.div (hs.abs.pow (j + 1)) ne
    have hI := l.tendsto_tail j hα (σ := -1) (by norm_num) hy'
    have e (W : ℝ → ℝ) (x : ℝ) : ∫ z in Iio x, (x - z) ^ j * lineDensity W z ^ α = ∫ t in Ioi (0 : ℝ), t ^ j * lineDensity W (x + -1 * t) ^ α := by
      rw [integral_tail_left]; congr 1; funext t; congr 2; ring
    choose m m1 _ _ m2 using key
    have b (i : ℕ) := m2 i (y + (mode (V i) - mode U)) (by rw [(l.conv.loose i).mode_unique (m1 i)]; linarith)
    simp only [e] at b ⊢
    exact ⟨le_of_tendsto_of_tendsto' (hr.const_mul c) hI fun i => (b i).1, le_of_tendsto_of_tendsto' hI (hr.const_mul C) fun i => (b i).2⟩

/-- **l. 12200–12209**; for the targets of the text: `quantile_orders` -/
theorem loose_quantile_orders : (∃ s₀ c C : ℝ, 0 < s₀ ∧ s₀ < 1 / 2 ∧ 0 < c ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsLoose U p →
      ∀ s, 0 < s → s < s₀ → ∀ x, x = p.meas.quantile s ∨ x = p.meas.quantile (1 - s) →
        c * (lineDensity U x / |deriv U x|) ≤ s ∧ s ≤ C * (lineDensity U x / |deriv U x|) ∧
        c * |deriv U x| ^ 2 ≤ Real.log (1 / s) ∧ Real.log (1 / s) ≤ C * |deriv U x| ^ 2 ∧
        c * (s * √(Real.log (1 / s))) ≤ lineDensity U x ∧ lineDensity U x ≤ C * (s * √(Real.log (1 / s)))) ∧
    ∀ s₀, 0 < s₀ → s₀ < 1 / 2 → ∃ c C : ℝ, 0 < c ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsLoose U p →
      ∀ s ∈ Icc s₀ (1 - s₀), c ≤ lineDensity U (p.meas.quantile s) ∧ lineDensity U (p.meas.quantile s) ≤ C := by
  obtain ⟨⟨s₀, c, C, h0, h1, hc, H⟩, H'⟩ := quantile_orders
  refine ⟨⟨s₀, c, C, h0, h1, hc, fun U p h s s0 s1 x hx => ?_⟩, fun s₀ h0 h1 => ?_⟩
  · obtain ⟨V, q, hV, l⟩ := exists_approx h
    obtain ⟨y, hy, hy'⟩ : ∃ y : ℕ → ℝ, Tendsto y atTop (𝓝 x) ∧ ∀ i, y i = (q i).meas.quantile s ∨ y i = (q i).meas.quantile (1 - s) := by
      rcases hx with rfl | rfl
      · exact ⟨_, l.conv.tendsto_quantile tendsto_const_nhds ⟨s0, by linarith⟩, fun i => .inl rfl⟩
      · exact ⟨_, l.conv.tendsto_quantile tendsto_const_nhds ⟨by linarith, by linarith⟩, fun i => .inr rfl⟩
    have key (i : ℕ) := H (V i) (q i) (hV i) s s0 s1 (y i) (hy' i)
    have hd := l.tendsto_density hy
    have hs := (l.tendsto_slope hy).abs
    have e1 := le_of_tendsto' ((hs.pow 2).const_mul c) fun i => (key i).2.2.1
    have e2 := ge_of_tendsto' ((hs.pow 2).const_mul C) fun i => (key i).2.2.2.1
    have ne : |deriv U x| ≠ 0 := fun h0 => by
      have : 0 < Real.log (1 / s) := Real.log_pos (by rw [lt_div_iff₀ s0]; linarith)
      rw [h0, zero_pow two_ne_zero, mul_zero] at e2; linarith
    have hr := hd.div hs ne
    exact ⟨le_of_tendsto' (hr.const_mul c) fun i => (key i).1, ge_of_tendsto' (hr.const_mul C) fun i => (key i).2.1, e1, e2,
      ge_of_tendsto' hd fun i => (key i).2.2.2.2.1, le_of_tendsto' hd fun i => (key i).2.2.2.2.2⟩
  · obtain ⟨c, C, hc, H⟩ := H' s₀ h0 h1
    refine ⟨c, C, hc, fun U p h s hs => ?_⟩
    obtain ⟨V, q, hV, l⟩ := exists_approx h
    have hd := l.tendsto_density (l.conv.tendsto_quantile (tendsto_const_nhds (x := s)) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    exact ⟨ge_of_tendsto' hd fun i => (H _ _ (hV i) s hs).1, le_of_tendsto' hd fun i => (H _ _ (hV i) s hs).2⟩

end SGF.LimitText
