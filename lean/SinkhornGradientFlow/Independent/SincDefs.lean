module
public import SinkhornGradientFlow.Defs.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import SinkhornGradientFlow.Independent.SmoothingProduct

/-! # The kernel `j` made of translates of `sinc⁴`

Manuscript, l. 9896–9907: the definitions, and `j(x) ≍ (1+|x|)⁻⁴`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.CancelText
variable {d : ℕ}

/-- the unnormalized function of l. 9900 -/
@[expose] def j₀ (x : ℝ) : ℝ := Real.sinc x ^ 4 + Real.sinc (x + Real.pi / 2) ^ 4 + Real.sinc (x - Real.pi / 2) ^ 4
/-- `j`, l. 9899 -/
@[expose] def j (x : ℝ) : ℝ := j₀ x / ∫ y, j₀ y
/-- the Fourier transform with the sign of l. 9907 -/
@[expose] def ft (f : ℝ → ℝ) (ξ : ℝ) : ℂ := ∫ x : ℝ, Complex.exp (-(Complex.I * x * ξ)) * f x
/-- `J_a`, l. 9905 -/
@[expose] def Ja (a : ℝ) (x : E d) : ℝ := (a ^ d)⁻¹ * ∏ i, j (x i / a)

theorem continuous_j₀ : Continuous j₀ := by
  have := Real.continuous_sinc
  unfold j₀; fun_prop

theorem sinc_mul_abs_le (y : ℝ) : |Real.sinc y| * (1 + |y|) ≤ 2 := by
  have h1 := Real.abs_sinc_le_one y
  have h2 : |Real.sinc y| * |y| ≤ 1 := by
    rw [← abs_mul]
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · rw [Real.sinc_of_ne_zero hy, div_mul_cancel₀ _ hy]; exact Real.abs_sin_le_one y
  linarith

theorem sinc_pow_le (y : ℝ) : Real.sinc y ^ 4 * (1 + |y|) ^ 4 ≤ 16 := by
  have := pow_le_pow_left₀ (by positivity) (sinc_mul_abs_le y) 4
  rw [mul_pow, ← abs_pow, abs_of_nonneg (by positivity)] at this
  linarith

theorem sin_pow_le (y : ℝ) {R : ℝ} (h : |y| ≤ R) : Real.sin y ^ 4 ≤ Real.sinc y ^ 4 * R ^ 4 := by
  have e : Real.sin y = Real.sinc y * y := by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · rw [Real.sinc_of_ne_zero hy, div_mul_cancel₀ _ hy]
  have h2 : y ^ 4 ≤ R ^ 4 := by
    have := pow_le_pow_left₀ (abs_nonneg y) h 4
    rwa [← abs_pow, abs_of_nonneg (by positivity)] at this
  rw [e, mul_pow]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

theorem j₀_bounds (x : ℝ) : 1 / 32 * ((1 + |x|) ^ 4)⁻¹ ≤ j₀ x ∧ j₀ x ≤ 2608 * ((1 + |x|) ^ 4)⁻¹ := by
  have hπ := Real.pi_lt_d2
  have hπ0 := Real.pi_pos
  have ax := abs_nonneg x
  constructor
  · have h1 := sin_pow_le x (R := 2 * (1 + |x|)) (by linarith)
    have h2 := sin_pow_le (x + Real.pi / 2) (R := 2 * (1 + |x|)) (by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_pos (by positivity : 0 < Real.pi / 2)]; linarith)
    rw [Real.sin_add_pi_div_two] at h2
    have h3 : 1 / 2 ≤ Real.sin x ^ 4 + Real.cos x ^ 4 := by nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x ^ 2 - Real.cos x ^ 2)]
    have h4 : 0 ≤ Real.sinc (x - Real.pi / 2) ^ 4 := by positivity
    rw [mul_inv_le_iff₀ (by positivity), j₀]
    have h5 : 0 ≤ Real.sinc (x - Real.pi / 2) ^ 4 * (1 + |x|) ^ 4 := by positivity
    rw [mul_pow] at h1 h2
    nlinarith
  · have key (y : ℝ) (h : |x| ≤ |y| + 2) : Real.sinc y ^ 4 * (1 + |x|) ^ 4 ≤ 1296 := by
      have h1 : (1 + |x|) ^ 4 ≤ (3 * (1 + |y|)) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg y]) 4
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Real.sinc y ^ 4)
      rw [mul_pow] at h2
      linarith [sinc_pow_le y]
    have k1 := sinc_pow_le x
    have k2 := key (x + Real.pi / 2) (by
      have := abs_sub (x + Real.pi / 2) (Real.pi / 2)
      rw [add_sub_cancel_right, abs_of_pos (by positivity : 0 < Real.pi / 2)] at this; linarith)
    have k3 := key (x - Real.pi / 2) (by
      have := abs_add_le (x - Real.pi / 2) (Real.pi / 2)
      rw [sub_add_cancel, abs_of_pos (by positivity : 0 < Real.pi / 2)] at this; linarith)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), j₀]
    linarith

theorem one_add_abs_pow (x : ℝ) : 1 + x ^ 4 ≤ (1 + |x|) ^ 4 ∧ (1 + |x|) ^ 4 ≤ 8 * (1 + x ^ 4) := by
  have e : x ^ 4 = |x| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  rw [e]
  have := abs_nonneg x
  constructor
  · nlinarith [pow_nonneg this 2, pow_nonneg this 3]
  · nlinarith [mul_nonneg (sq_nonneg (|x| - 1)) (sq_nonneg (|x| + 1)), sq_nonneg (|x| - 1), mul_nonneg (sq_nonneg (|x| - 1)) this, mul_nonneg (sq_nonneg (|x| - 1)) (sq_nonneg |x|),
      mul_nonneg (sq_nonneg (|x| - 1)) (sq_nonneg (|x|- 2))]

theorem integrable_of_decay {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (h : ∀ x, (1 + |x| ^ 4) * |f x| ≤ C) : Integrable f := by
  refine (Smoothing.integrable_inv_one_add_pow_four.const_mul C).mono' hf.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have e : x ^ 4 = |x| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  rw [Real.norm_eq_abs, ← div_eq_mul_inv, le_div_iff₀ (by positivity), e, mul_comm]
  exact h x

theorem j₀_pos (x : ℝ) : 0 < j₀ x := lt_of_lt_of_le (by positivity) (j₀_bounds x).1

theorem integrable_j₀ : Integrable j₀ := by
  refine integrable_of_decay continuous_j₀ (C := 2608) fun x => ?_
  have h := (j₀_bounds x).2
  rw [abs_of_pos (j₀_pos x)]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)] at h
  have e : x ^ 4 = |x| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  have := mul_le_mul_of_nonneg_left (one_add_abs_pow x).1 (j₀_pos x).le
  rw [← e]
  linarith

theorem integral_j₀_pos : 0 < ∫ x, j₀ x :=
  integral_pos_of_integrable_nonneg_ne_zero (x := 0) continuous_j₀ integrable_j₀ (fun x => (j₀_pos x).le) (j₀_pos 0).ne'

theorem integral_j : ∫ x, j x = 1 := by
  unfold j
  rw [integral_div, div_self integral_j₀_pos.ne']

theorem continuous_j : Continuous j := continuous_j₀.div_const _

theorem j_pos (x : ℝ) : 0 < j x := div_pos (j₀_pos x) integral_j₀_pos

end SGF.CancelText
