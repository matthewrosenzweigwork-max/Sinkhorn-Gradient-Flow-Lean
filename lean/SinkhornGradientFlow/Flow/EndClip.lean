module
public import SinkhornGradientFlow.Independent.EndSetup
import SinkhornGradientFlow.Flow.EndNodes
import SinkhornGradientFlow.Stationary.GaussianAverage

/-! # The clipped Gaussian coordinate of the final assembly, l. 18361–18362 -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.EndText

theorem abs_clip_le {L : ℝ} (hL : 0 ≤ L) (g : ℝ) : |clip L g| ≤ L :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem clip_eq_self {L g : ℝ} (h : |g| ≤ L) : clip L g = g := by
  rw [clip, min_eq_left (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

theorem abs_sub_clip_le {L : ℝ} (hL : 0 ≤ L) (g : ℝ) : |g - clip L g| ≤ |g| * Real.exp ((g ^ 2 - L ^ 2) / 8) := by
  rcases le_or_gt |g| L with h | h
  · rw [clip_eq_self h, sub_self, abs_zero]; positivity
  · have h1 : L ^ 2 ≤ g ^ 2 := by rw [← sq_abs g]; exact pow_le_pow_left₀ hL h.le 2
    have h2 : 1 ≤ Real.exp ((g ^ 2 - L ^ 2) / 8) := Real.one_le_exp (by linarith)
    have h3 : |g - clip L g| ≤ |g| := by
      rcases le_total 0 g with h0 | h0
      · rw [abs_of_nonneg h0] at h ⊢
        rw [clip, min_eq_right h.le, max_eq_right (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos h0] at h ⊢
        rw [clip, min_eq_left (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]; linarith
    exact h3.trans (le_mul_of_one_le_right (abs_nonneg _) h2)

theorem memLp_mul_exp_lineGaussian {B : ℝ} (hB2 : B ^ 2 < 1.05) : MemLp (fun g => |g| * Real.exp (g ^ 2 / 8)) 2 (lineGaussian B) := by
  rw [lineGaussian_eq_map, memLp_map_measure_iff (by fun_prop) (by fun_prop)]
  refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
  refine ((integrable_exp_sq_gaussianReal (κ := 2 / 3 * B ^ 2) (by linarith)).const_mul 12).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  simp only [Function.comp_apply]
  rw [Real.norm_of_nonneg (by positivity), mul_pow, sq_abs, ← Real.exp_natCast_mul]
  have h1 : (B * y) ^ 2 ≤ 12 * Real.exp ((B * y) ^ 2 / 12) := by linarith [Real.add_one_le_exp ((B * y) ^ 2 / 12)]
  calc _ ≤ 12 * Real.exp ((B * y) ^ 2 / 12) * Real.exp ((2 : ℕ) * ((B * y) ^ 2 / 8)) := by gcongr
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring

theorem cutL_nonneg {Λ t : ℝ} (hΛ : 0 ≤ Λ) : 0 ≤ cutL Λ t := mul_nonneg hΛ (Real.sqrt_nonneg _)

theorem cutL_sq {Λ t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) : cutL Λ t ^ 2 = Λ ^ 2 * Real.log (1 / t) := by
  rw [cutL, mul_pow, Real.sq_sqrt (Real.log_nonneg ((one_le_div h0).2 h1))]

theorem exp_neg_mul_log {t : ℝ} (h0 : 0 < t) (n : ℕ) : Real.exp (-(n * Real.log (1 / t))) = t ^ n := by
  rw [one_div, Real.log_inv, mul_neg, neg_neg, Real.exp_natCast_mul, Real.exp_log h0]

/-- a constant times a positive power of `t` is small -/
theorem eventually_const_mul_pow_le (C : ℝ) {n k : ℕ} (h : n < k) : ∀ᶠ t in 𝓝[>] (0 : ℝ), C * t ^ k ≤ t ^ n := by
  have h1 : Tendsto (fun t : ℝ => C * t ^ (k - n)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => C * t ^ (k - n)) (𝓝 0) (𝓝 (C * 0 ^ (k - n))) := (by fun_prop : Continuous fun t : ℝ => C * t ^ (k - n)).tendsto 0
    rw [zero_pow (by omega), mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [h1.eventually (Iic_mem_nhds one_pos), self_mem_nhdsWithin] with t ht h0
  have h0 : 0 < t := h0
  calc C * t ^ k = C * t ^ (k - n) * t ^ n := by rw [mul_assoc, ← pow_add]; congr 2; omega
    _ ≤ 1 * t ^ n := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := one_mul _

/-- **l. 18362**: `‖G - G_L‖₂ ≤ t^50000` -/
theorem clip_norm_le {B Λ : ℝ} (hB : 0 < B) (hB2 : B ^ 2 < 1.05) (hΛ : 1000 ≤ Λ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), eLpNorm (fun g => g - clip (cutL Λ t) g) 2 (lineGaussian B) ≤ ENNReal.ofReal (t ^ 50000) := by
  have _ := hB
  have hm := memLp_mul_exp_lineGaussian hB2
  set M := (eLpNorm (fun g => |g| * Real.exp (g ^ 2 / 8)) 2 (lineGaussian B)).toReal
  filter_upwards [eventually_const_mul_pow_le M (show 50000 < 125000 by norm_num), self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds one_pos)] with t ht h0 h1
  have h0 : 0 < t := h0
  have h1 : t ≤ 1 := h1
  have hl : 0 ≤ Real.log (1 / t) := Real.log_nonneg ((one_le_div h0).2 h1)
  have he : Real.exp (-(cutL Λ t ^ 2) / 8) ≤ t ^ 125000 := by
    rw [← exp_neg_mul_log h0, cutL_sq h0 h1]
    refine Real.exp_le_exp.2 ?_
    have : (1000 : ℝ) ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ (by norm_num) hΛ 2
    push_cast
    nlinarith
  have h2 : ∀ g, ‖g - clip (cutL Λ t) g‖ ≤ ‖t ^ 125000 * (|g| * Real.exp (g ^ 2 / 8))‖ := fun g => by
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    refine (abs_sub_clip_le (cutL_nonneg (by linarith)) g).trans ?_
    rw [show (g ^ 2 - cutL Λ t ^ 2) / 8 = -(cutL Λ t ^ 2) / 8 + g ^ 2 / 8 by ring, Real.exp_add, mul_left_comm]
    exact mul_le_mul_of_nonneg_right he (by positivity)
  calc _ ≤ eLpNorm (fun g => t ^ 125000 * (|g| * Real.exp (g ^ 2 / 8))) 2 (lineGaussian B) := eLpNorm_mono_ae (by unfold clip; fun_prop) (ae_of_all _ h2)
    _ = ENNReal.ofReal (M * t ^ 125000) := by
        have h3 := eLpNorm_const_smul (t ^ 125000) (fun g => |g| * Real.exp (g ^ 2 / 8)) 2 (lineGaussian B)
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hm.eLpNorm_ne_top, mul_comm, ← Real.eNorm_of_nonneg (by positivity)]
        exact h3
    _ ≤ _ := ENNReal.ofReal_le_ofReal ht

end SGF.EndText
