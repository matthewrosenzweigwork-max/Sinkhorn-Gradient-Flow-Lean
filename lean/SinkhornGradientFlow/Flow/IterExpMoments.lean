module
public import SinkhornGradientFlow.DefsB.Rest4
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # Moments of all orders and Gaussian moments

If `E e^{aF²} ≤ M`, then `‖F‖_j ≤ C √j` for all `j ≥ 2`, and conversely the bounds `‖Z‖_j ≤ C₁ √j` give the Gaussian moment by the
exponential series (l. 12063–12083). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF.IterationText

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℝ}

theorem abs_rpow_le_exp_sq {a j : ℝ} (ha : 0 < a) (hj : 0 < j) (t : ℝ) : |t| ^ j ≤ (j / (2 * a)) ^ (j / 2) * Real.exp (a * t ^ 2) := by
  have h1 : t ^ 2 = j / (2 * a) * (2 * a * t ^ 2 / j) := by field_simp
  have h2 : 2 * a * t ^ 2 / j ≤ Real.exp (2 * a * t ^ 2 / j) := by linarith [Real.add_one_le_exp (2 * a * t ^ 2 / j)]
  have h3 : 0 ≤ 2 * a * t ^ 2 / j := by positivity
  calc |t| ^ j = (t ^ 2) ^ (j / 2) := by
        rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg t)]; congr 1; push_cast; ring
    _ = (j / (2 * a)) ^ (j / 2) * (2 * a * t ^ 2 / j) ^ (j / 2) := by
        conv_lhs => rw [h1]
        rw [Real.mul_rpow (by positivity) h3]
    _ ≤ (j / (2 * a)) ^ (j / 2) * Real.exp (2 * a * t ^ 2 / j) ^ (j / 2) := by gcongr
    _ = _ := by rw [← Real.exp_mul]; congr 2; field_simp

/-- the moments from a Gaussian moment -/
theorem eLpNorm_le_of_exp_sq (hF : AEStronglyMeasurable F μ) {a M : ℝ} (ha : 0 < a) (hM : 1 ≤ M)
    (h : ∫⁻ x, ENNReal.ofReal (Real.exp (a * F x ^ 2)) ∂μ ≤ ENNReal.ofReal M) {j : ℝ} (hj : 2 ≤ j) :
    eLpNorm F (ENNReal.ofReal j) μ ≤ ENNReal.ofReal (√(j / (2 * a)) * √M) := by
  have j0 : 0 < j := by linarith
  have h1 : ∫⁻ x, ‖F x‖ₑ ^ j ∂μ ≤ ENNReal.ofReal ((j / (2 * a)) ^ (j / 2) * M) := by
    calc _ ≤ ∫⁻ x, ENNReal.ofReal ((j / (2 * a)) ^ (j / 2)) * ENNReal.ofReal (Real.exp (a * F x ^ 2)) ∂μ := by
          refine lintegral_mono fun x => ?_
          rw [← ofReal_norm (F x), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) j0.le, ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (abs_rpow_le_exp_sq ha j0 (F x))
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity)]
          exact mul_le_mul_right h _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using j0) ENNReal.ofReal_ne_top hF, ENNReal.toReal_ofReal j0.le]
  refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  have e1 : j / 2 * (1 / j) = 1 / 2 := by field_simp
  rw [e1]
  have e2 : 1 / j ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hj
  gcongr

/-- the terms of the series are summable -/
theorem summable_pow_div_factorial {x : ℝ} (hx : 0 ≤ x) (h : x * Real.exp 1 < 1) :
    Summable fun l : ℕ => (x * (l + 1 : ℕ)) ^ (l + 1) / (Nat.factorial (l + 1) : ℝ) := by
  have g := (summable_geometric_of_lt_one (by positivity) h).comp_injective Nat.succ_injective
  refine Summable.of_nonneg_of_le (fun l => by positivity) (fun l => ?_) g
  have h1 := Real.pow_div_factorial_le_exp (x := ((l + 1 : ℕ) : ℝ)) (by positivity) (l + 1)
  calc _ = x ^ (l + 1) * (((l + 1 : ℕ) : ℝ) ^ (l + 1) / (Nat.factorial (l + 1) : ℝ)) := by rw [mul_pow]; ring
    _ ≤ x ^ (l + 1) * Real.exp ((l + 1 : ℕ) : ℝ) := by gcongr
    _ = _ := by simp only [Function.comp_apply, Nat.succ_eq_add_one]; rw [mul_pow, ← Real.exp_natCast_mul, mul_one]

/-- the Gaussian moment from the moments, by the exponential series -/
theorem lintegral_exp_sq_le_of_moments [IsProbabilityMeasure μ] (hF : AEStronglyMeasurable F μ) {C₁ : ℝ} (hC : 0 < C₁)
    (h : ∀ j : ℝ, 2 ≤ j → eLpNorm F (ENNReal.ofReal j) μ ≤ ENNReal.ofReal (C₁ * √j)) {c : ℝ} (hc : 0 < c) (h1 : 2 * c * C₁ ^ 2 * Real.exp 1 < 1) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (c * F x ^ 2)) ∂μ ≤
      ENNReal.ofReal (1 + ∑' l : ℕ, (2 * c * C₁ ^ 2 * (l + 1 : ℕ)) ^ (l + 1) / (Nat.factorial (l + 1) : ℝ)) := by
  have S := summable_pow_div_factorial (x := 2 * c * C₁ ^ 2) (by positivity) h1
  have mF : AEMeasurable F μ := hF.aemeasurable
  have e : ∀ x, ENNReal.ofReal (Real.exp (c * F x ^ 2)) = ∑' n : ℕ, ENNReal.ofReal ((c * F x ^ 2) ^ n / (Nat.factorial n : ℝ)) := fun x => by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (Real.summable_pow_div_factorial _), Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  simp_rw [e]
  rw [lintegral_tsum fun n => by fun_prop, ENNReal.ofReal_add zero_le_one (tsum_nonneg fun l => by positivity),
    ENNReal.ofReal_tsum_of_nonneg (fun l => by positivity) S, tsum_eq_zero_add' ENNReal.summable]
  refine add_le_add ?_ (ENNReal.tsum_le_tsum fun l => ?_)
  · simp
  · have j2 : (2 : ℝ) ≤ 2 * ((l + 1 : ℕ) : ℝ) := by push_cast; linarith [show (0 : ℝ) ≤ l from l.cast_nonneg]
    have j0 : (0 : ℝ) < 2 * ((l + 1 : ℕ) : ℝ) := by linarith
    have h2 := h _ j2
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using j0) ENNReal.ofReal_ne_top hF, ENNReal.toReal_ofReal j0.le, one_div,
      ENNReal.rpow_inv_le_iff j0, ENNReal.ofReal_rpow_of_nonneg (by positivity) j0.le] at h2
    have e1 : (C₁ * √(2 * ((l + 1 : ℕ) : ℝ))) ^ (2 * ((l + 1 : ℕ) : ℝ)) = (C₁ ^ 2 * (2 * ((l + 1 : ℕ) : ℝ))) ^ (l + 1) := by
      rw [show 2 * ((l + 1 : ℕ) : ℝ) = ((2 * (l + 1) : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_mul, mul_pow, Real.sq_sqrt (by positivity)]
    have e2 : ∀ x, ENNReal.ofReal ((c * F x ^ 2) ^ (l + 1) / (Nat.factorial (l + 1) : ℝ)) =
        ENNReal.ofReal (c ^ (l + 1) / (Nat.factorial (l + 1) : ℝ)) * ‖F x‖ₑ ^ (2 * ((l + 1 : ℕ) : ℝ)) := fun x => by
      rw [← ofReal_norm (F x), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) j0.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show 2 * ((l + 1 : ℕ) : ℝ) = ((2 * (l + 1) : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_mul, Real.norm_eq_abs, sq_abs, mul_pow]
      ring
    simp_rw [e2]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right h2 _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), e1]
    refine le_of_eq (congrArg _ ?_)
    rw [show 2 * c * C₁ ^ 2 * ((l + 1 : ℕ) : ℝ) = c * (C₁ ^ 2 * (2 * ((l + 1 : ℕ) : ℝ))) by ring, mul_pow]
    ring

end SGF.IterationText
