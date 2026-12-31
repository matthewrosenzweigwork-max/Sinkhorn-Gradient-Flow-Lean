module
public import SinkhornGradientFlow.Scales.QuantileOrders

/-! # The mean excess over a level

Manuscript, line 12741, used in lines 12819–12820 and 13194–13199. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace SGF

theorem cell_coe_top (y : ℝ) : cell y ⊤ = Ioi y := by ext z; simp [cell]
theorem cell_bot_coe (y : ℝ) : cell ⊥ y = Iio y := by ext z; simp [cell]
theorem cell_coe (x y : ℝ) : cell x y = Ioo x y := by ext z; simp [cell]

namespace IsRankTarget
variable {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsRankTarget U p)
include h

/-- the mean excess at every position above the mode -/
theorem mean_excess {y : ℝ} (hy : mode U ≤ y) : Real.exp (-3) / 2 / (1 + deriv U y) ≤ cellMean p.meas y ⊤ - y ∧
    cellMean p.meas y ⊤ - y ≤ Real.exp 3 / (1 + deriv U y) := by
  obtain ⟨t1, t2⟩ := h.tail_mass hy
  obtain ⟨-, g2, g3⟩ := h.tail_rpow one_pos zero_le_one hy
  have ha := h.deriv_nonneg hy
  have hd := h.density_pos y
  have e := h.potential.integral_sub_cellMean (EReal.coe_lt_top y) y
  rw [cell_coe_top, h.potential.setIntegral_density measurableSet_Ioi] at e
  simp only [Real.rpow_one] at g2 g3
  norm_num at g2 g3
  rw [e] at g2 g3
  set Q := p.meas.real (Ioi y)
  set a := deriv U y
  set M := cellMean p.meas y ⊤ - y
  have hQ : 0 < Q := lt_of_lt_of_le (by positivity) t1
  have e3 : Real.exp 3 = Real.exp 2 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have e2 : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; norm_num
  have e4 : Real.exp (-3) * Real.exp 1 = Real.exp (-2) := by rw [← Real.exp_add]; norm_num
  constructor
  · refine le_of_mul_le_mul_left ?_ hQ
    refine le_trans ?_ g3
    calc Q * (Real.exp (-3) / 2 / (1 + a)) ≤ Real.exp 1 * (lineDensity U y / (1 + a)) * (Real.exp (-3) / 2 / (1 + a)) := by gcongr
      _ = _ := by rw [← e4]; field_simp
  · refine le_of_mul_le_mul_left (g2.trans ?_) hQ
    calc Real.exp 1 * (lineDensity U y / (1 + a) ^ 2) = Real.exp (-2) * (lineDensity U y / (1 + a)) * (Real.exp 3 / (1 + a)) := by
          rw [e3]; field_simp; linear_combination -e2
      _ ≤ _ := by gcongr

/-- the reflected conditional means -/
theorem cellMean_neg_target {p' : PTwo ℝ} (e : p'.meas = p.meas.map Neg.neg) (y : ℝ) : cellMean p'.meas (-y : ℝ) ⊤ = -cellMean p.meas ⊥ y := by
  have e1 : p'.meas.real (Ioi (-y)) = p.meas.real (Iio y) := h.real_Iio_neg e y
  have e2 : ∫ z in Ioi (-y), z ∂p'.meas = -∫ z in Iio y, z ∂p.meas := by
    rw [e, setIntegral_map measurableSet_Ioi (by fun_prop) (by fun_prop), ← integral_neg]
    congr 2; ext x; simp
  rw [cellMean_def, cellMean_def, cell_coe_top, cell_bot_coe, e1, e2]; ring

end IsRankTarget

/-- **line 12741**: the distance of the mean of a tail from its endpoint -/
theorem tail_mean_orders : ∃ c C : ℝ, 0 < c ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsRankTarget U p → ∃ m : ℝ, deriv U m = 0 ∧
    (∀ y ≥ m + 1, c / deriv U y ≤ cellMean p.meas y ⊤ - y ∧ cellMean p.meas y ⊤ - y ≤ C / deriv U y) ∧
    ∀ y ≤ m - 1, c / |deriv U y| ≤ y - cellMean p.meas ⊥ y ∧ y - cellMean p.meas ⊥ y ≤ C / |deriv U y| := by
  have key (U : ℝ → ℝ) (p : PTwo ℝ) (h : IsRankTarget U p) (y : ℝ) (hy : mode U + 1 ≤ y) :
      Real.exp (-3) / 6 / deriv U y ≤ cellMean p.meas y ⊤ - y ∧ cellMean p.meas y ⊤ - y ≤ Real.exp 3 / deriv U y := by
    have ha : 1 / 2 ≤ deriv U y := by have := (h.deriv_sub (by linarith : mode U ≤ y)).1; rw [h.deriv_mode] at this; linarith
    obtain ⟨k1, k2⟩ := h.mean_excess (by linarith : mode U ≤ y)
    refine ⟨le_trans ?_ k1, k2.trans (div_le_div_of_nonneg_left (Real.exp_pos _).le (by linarith) (by linarith))⟩
    rw [div_div, div_div]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by linarith) (by linarith)
  refine ⟨Real.exp (-3) / 6, Real.exp 3, by positivity, fun U p h => ⟨mode U, h.deriv_mode, key U p h, fun y hy => ?_⟩⟩
  obtain ⟨p', e, h'⟩ := h.exists_neg
  have k := key _ p' h' (-y) (by rw [h.mode_neg h']; linarith)
  have ha : deriv U y ≤ 0 := by have := h.deriv_mono (by linarith : y ≤ mode U); rwa [h.deriv_mode] at this
  rw [h.cellMean_neg_target e, deriv_comp_neg', neg_neg, ← abs_of_nonpos ha] at k
  constructor <;> linarith [k.1, k.2]

end SGF
