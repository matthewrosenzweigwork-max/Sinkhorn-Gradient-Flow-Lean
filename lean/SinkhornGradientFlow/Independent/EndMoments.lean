module

public import SinkhornGradientFlow.Independent.EndRanks
public import SinkhornGradientFlow.Admissible.Close
public import SinkhornGradientFlow.Flow.StepDefs
public import SinkhornGradientFlow.Plans.RowLaw

/-! # Moments of the targets and of the conditional means

Manuscript, Appendix B, lines 15240 to 15266. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.EndText
open SGF.RankData SGF.StepText

/-- the fourth moment of a normalized target is bounded -/
lemma target_fourth {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsRankTarget U p) :
    Integrable (fun y => y ^ 4) p.meas ∧ ∫ y, y ^ 4 ∂p.meas ≤ 25352 := by
  set m := mode U with hm
  have hπ4 := Real.pi_lt_four
  have pt : ∀ y, (y - m) ^ 4 * lineDensity U y ≤ 128 * Real.exp (-(1 / 8) * (y - m) ^ 2) := by
    intro y
    have k1 := h.density_le y
    have k2 : (y - m) ^ 4 ≤ 128 * Real.exp ((y - m) ^ 2 / 8) := by
      have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ (y - m) ^ 2 / 8 by positivity)
      have e : ((y - m) ^ 2 / 8) ^ 2 = (y - m) ^ 4 / 64 := by ring
      rw [e] at this
      linarith [sq_nonneg (y - m)]
    calc (y - m) ^ 4 * lineDensity U y ≤ 128 * Real.exp ((y - m) ^ 2 / 8) * Real.exp (-((y - m) ^ 2 / 4)) := by
          rw [← hm] at k1
          exact mul_le_mul k2 k1 (h.density_pos y).le (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have g1 : Integrable fun y : ℝ => 128 * Real.exp (-(1 / 8) * (y - m) ^ 2) :=
    ((integrable_exp_neg_mul_sq (by norm_num)).comp_sub_right m).const_mul 128
  have i0 : Integrable fun y => (y - m) ^ 4 * lineDensity U y := by
    refine g1.mono' ((by fun_prop : Continuous fun y : ℝ => (y - m) ^ 4).mul h.continuous_density).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (h.density_pos y).le)]
    exact pt y
  have i1 : Integrable (fun y => (y - m) ^ 4) p.meas := (h.potential.integrable_density_iff _).2 i0
  have b1 : ∫ y, (y - m) ^ 4 ∂p.meas ≤ 768 := by
    have e := h.potential.setIntegral_density MeasurableSet.univ fun y => (y - m) ^ 4
    simp only [Measure.restrict_univ] at e
    rw [e]
    refine (integral_mono i0 g1 pt).trans ?_
    rw [integral_const_mul, integral_sub_right_eq_self (fun y : ℝ => Real.exp (-(1 / 8) * y ^ 2)), integral_gaussian]
    have : √(Real.pi / (1 / 8)) ≤ 6 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    linarith
  have m4 : m ^ 4 ≤ 2401 := by
    have k := h.abs_mode_le
    rw [← hm] at k
    have k2 : m ^ 2 ≤ 7 ^ 2 := sq_le_sq' (neg_le_of_abs_le k) (le_of_abs_le k)
    nlinarith [sq_nonneg m]
  have le : ∀ y : ℝ, y ^ 4 ≤ 8 * (y - m) ^ 4 + 8 * m ^ 4 := by
    intro y
    have a : (y - m + m) ^ 2 ≤ 2 * ((y - m) ^ 2 + m ^ 2) := by nlinarith [sq_nonneg (y - m - m)]
    have b := pow_le_pow_left₀ (sq_nonneg _) a 2
    rw [sub_add_cancel] at b a
    nlinarith [sq_nonneg ((y - m) ^ 2 - m ^ 2)]
  have i2 : Integrable (fun y => 8 * (y - m) ^ 4 + 8 * m ^ 4) p.meas := (i1.const_mul 8).add (integrable_const _)
  have i4 : Integrable (fun y => y ^ 4) p.meas := by
    refine i2.mono' (by fun_prop) (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact le y
  refine ⟨i4, (integral_mono i4 i2 le).trans ?_⟩
  rw [integral_add (i1.const_mul 8) (integrable_const _), integral_const_mul]
  simp
  linarith

/-- the second moment of a normalized target is bounded -/
lemma target_second {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsRankTarget U p) : ∫ y, y ^ 2 ∂p.meas ≤ 48 := by
  set m := mode U with hm
  have i1 := integrable_sq_PTwo p m
  have i2 := integrable_id_PTwo p
  have e : ∫ y, y ^ 2 ∂p.meas = ∫ y, (y - m) ^ 2 ∂p.meas - m ^ 2 := by
    have e1 : (fun y : ℝ => y ^ 2) = fun y => ((y - m) ^ 2 + 2 * m * y) - m ^ 2 := by
      funext y
      ring
    have a : ∫ y, ((y - m) ^ 2 + 2 * m * y) - m ^ 2 ∂p.meas =
        ∫ y, (y - m) ^ 2 + 2 * m * y ∂p.meas - ∫ _, m ^ 2 ∂p.meas :=
      integral_sub (i1.add (i2.const_mul _)) (integrable_const _)
    have b : ∫ y, (y - m) ^ 2 + 2 * m * y ∂p.meas = ∫ y, (y - m) ^ 2 ∂p.meas + ∫ y, 2 * m * y ∂p.meas :=
      integral_add i1 (i2.const_mul _)
    rw [e1, a, b, integral_const_mul, h.centered]
    simp
  rw [e]
  have := h.second_moment
  rw [← hm] at this
  linarith [sq_nonneg m]

/-- Jensen's inequality for the fourth power of the conditional mean -/
lemma lintegral_condMean_four (ε : Coeff) (q ν : PTwo ℝ) :
    ∫⁻ x, ‖condMean ε q ν x‖ₑ ^ 4 ∂q.meas ≤ ∫⁻ y, ‖y‖ₑ ^ 4 ∂ν.meas := by
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q ν
  have j : ∀ᵐ x ∂q.meas, ‖condMean ε q ν x‖ₑ ^ 4 ≤ ∫⁻ y, ‖y‖ₑ ^ 4 ∂(rowLaw ε ν g x) := by
    filter_upwards [h.ae_isProbabilityMeasure_rowLaw] with x hx
    rw [h.condMean_eq]
    set ρ := rowLaw ε ν g x
    have a : ‖∫ y, y ∂ρ‖ₑ ≤ eLpNorm (fun y : ℝ => y) ((4 : ℝ≥0) : ℝ≥0∞) ρ := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      rw [← eLpNorm_one_eq_lintegral_eNorm (f := fun y : ℝ => y) aestronglyMeasurable_id]
      exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
    have b := pow_le_pow_left a 4
    have e := eLpNorm_nnreal_pow_eq_lintegral (μ := ρ) (f := fun y : ℝ => y) (p := 4) (by norm_num) aestronglyMeasurable_id
    have c : ((4 : ℝ≥0) : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
    rw [c] at e
    simp only [ENNReal.rpow_natCast] at e
    rwa [e] at b
  exact (lintegral_mono_ae j).trans_eq (h.lintegral_lintegral_rowLaw (by fun_prop))

/-- from a bound of the fourth moment to the norm in `L⁴(0,1)` -/
lemma eLpNorm_four_le (ε : Coeff) (q ν : PTwo ℝ) {B : ℝ} (hB : 0 ≤ B) (h : ∫⁻ y, ‖y‖ₑ ^ 4 ∂ν.meas ≤ ENNReal.ofReal (B ^ 4)) :
    eLpNorm (condMean ε q ν) 4 q.meas ≤ ENNReal.ofReal B := by
  have m := (measurable_condMean ε q ν).aestronglyMeasurable (μ := q.meas)
  have e := eLpNorm_nnreal_pow_eq_lintegral (μ := q.meas) (f := condMean ε q ν) (p := 4) (by norm_num) m
  have c : ((4 : ℝ≥0) : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
  rw [c] at e
  simp only [ENNReal.rpow_natCast] at e
  have k := (lintegral_condMean_four ε q ν).trans h
  rw [← e, ENNReal.ofReal_pow hB] at k
  exact (ENNReal.pow_le_pow_left_iff (by norm_num)).1 k

/-- the fourth moment under a Gaussian moment bound -/
lemma lintegral_four_of_gaussian {a C : ℝ} (ha : 0 < a) {ν : Measure ℝ} (h : GaussianMomentLE a C ν) :
    ∫⁻ y, ‖y‖ₑ ^ 4 ∂ν ≤ ENNReal.ofReal (2 / a ^ 2 * C) := by
  have pt : ∀ y : ℝ, ‖y‖ₑ ^ 4 ≤ ENNReal.ofReal (2 / a ^ 2) * ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) := by
    intro y
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have k := Real.quadratic_le_exp_of_nonneg (show 0 ≤ a * ‖y‖ ^ 2 by positivity)
    have k' : (a * ‖y‖ ^ 2) ^ 2 / 2 ≤ Real.exp (a * ‖y‖ ^ 2) := by
      have : 0 ≤ a * ‖y‖ ^ 2 := by positivity
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_const_mul _ (by fun_prop), ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' le_rfl h

end SGF.EndText
