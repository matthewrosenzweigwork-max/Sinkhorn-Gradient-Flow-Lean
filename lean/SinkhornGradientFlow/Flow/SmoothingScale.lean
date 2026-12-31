module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The choice of the smoothing scale, l. 9962–9971 -/

public section
open Real
noncomputable section
namespace SGF

/-- `1 + log(1/e) ≤ 2 e^{-1/2}` for `e ≤ 1` -/
theorem one_add_log_inv_le {e : ℝ} (he : 0 < e) : 1 + log (1 / e) ≤ 2 * (e ^ (1 / 2 : ℝ))⁻¹ := by
  have h1 : 0 < (e ^ (1 / 2 : ℝ))⁻¹ := by positivity
  have h2 : log (1 / e) = 2 * log ((e ^ (1 / 2 : ℝ))⁻¹) := by
    rw [log_inv, log_rpow he, one_div, log_inv]; ring
  have := log_le_sub_one_of_pos h1
  linarith

/-- **N214**, l. 9962–9971: the choice of the smoothing scale and the size of the error -/
theorem smoothing_scale {Cd B : ℝ} (hC : 0 ≤ Cd) (hB : 0 < B) (h : 4 * Cd ≤ B ^ 2) : ∃ C : ℝ, 0 < C ∧ ∀ e a : ℝ, 0 < e → e ≤ 1 →
    a = B * √(e / (1 + Real.log (1 / e))) → Real.exp (Cd * e / a ^ 2) = Real.exp (Cd / B ^ 2 * (1 + Real.log (1 / e))) ∧
      e * Real.exp (Cd * e / a ^ 2) ≤ C * e ^ (3 / 4 : ℝ) ∧ e ^ (3 / 4 : ℝ) ≤ C * a := by
  have _ := hC
  refine ⟨exp (1 / 4) + √2 / B, by positivity, fun e a he he1 ha => ?_⟩
  set l := log (1 / e) with hl
  have hl0 : 0 ≤ l := log_nonneg (by rw [le_div_iff₀ he]; linarith)
  have hl1 : 0 < 1 + l := by linarith
  have ha2 : a ^ 2 = B ^ 2 * (e / (1 + l)) := by rw [ha, mul_pow, sq_sqrt (by positivity)]
  have e1 : Cd * e / a ^ 2 = Cd / B ^ 2 * (1 + l) := by rw [ha2]; field_simp
  have a0 : 0 ≤ a := by rw [ha]; positivity
  refine ⟨by rw [e1], ?_, ?_⟩
  · have e2 : Cd / B ^ 2 ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith
    have e3 : Cd * e / a ^ 2 ≤ 1 / 4 + 1 / 4 * l := by rw [e1]; nlinarith
    have e4 : exp (1 / 4 * l) = e ^ (-(1 / 4) : ℝ) := by
      rw [rpow_def_of_pos he, hl, one_div e, log_inv]; congr 1; ring
    have e5 : e * e ^ (-(1 / 4) : ℝ) = e ^ (3 / 4 : ℝ) := by
      nth_rw 1 [← rpow_one e]; rw [← rpow_add he]; norm_num
    calc e * exp (Cd * e / a ^ 2) ≤ e * (exp (1 / 4) * exp (1 / 4 * l)) := by
          rw [← exp_add]; exact mul_le_mul_of_nonneg_left (exp_le_exp.2 e3) he.le
      _ = exp (1 / 4) * e ^ (3 / 4 : ℝ) := by rw [e4, ← e5]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ √2 / B by positivity]) (by positivity)
  · have e2 : e ^ (3 / 4 : ℝ) ≤ √2 * √(e / (1 + l)) := by
      rw [← sqrt_mul (by norm_num)]
      refine le_sqrt_of_sq_le ?_
      rw [← rpow_natCast, ← rpow_mul he.le, mul_div_assoc', le_div_iff₀ hl1]
      have h1 := one_add_log_inv_le he
      have h2 : e ^ (3 / 4 * ((2 : ℕ) : ℝ)) = e * e ^ (1 / 2 : ℝ) := by
        nth_rw 2 [← rpow_one e]; rw [← rpow_add he]; norm_num
      have h3 : 0 < e ^ (1 / 2 : ℝ) := by positivity
      rw [h2]
      calc e * e ^ (1 / 2 : ℝ) * (1 + l) ≤ e * e ^ (1 / 2 : ℝ) * (2 * (e ^ (1 / 2 : ℝ))⁻¹) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 * e := by field_simp
    calc e ^ (3 / 4 : ℝ) ≤ √2 / B * a := by rw [ha]; refine e2.trans (le_of_eq ?_); field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [exp_pos (1 / 4)]) a0

end SGF
