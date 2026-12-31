module
public import SinkhornGradientFlow.Interval.ColumnFormula
import Mathlib.Tactic

/-! # First derivatives of the bridge kernel

Manuscript lines 11600-11690 and 11852-11860: `∂_x K`, `∂_x ∂_y K` and `(∂_y + b_0) ∂_x K` from the formula of (sc:kernel). -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace SGF

/-- `∫_y^∞ rⁿ e^{xr - W(r)} dr` -/
def tailJ (W : ℝ → ℝ) (n : ℕ) (x y : ℝ) : ℝ := expInt (lineMeasure W) ((Ioi y).indicator fun _ => 1) n x

/-- the derivative of `B = F'/F` -/
def slopeB (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  expInt (lineMeasure W) (fun _ => 1) 2 x / expInt (lineMeasure W) (fun _ => 1) 0 x - (x + weightB W 1 x) ^ 2

/-- `∂_x K` -/
def kernelX (W : ℝ → ℝ) (x y : ℝ) : ℝ :=
  -x * bridgeKernel (weightV W) x y +
    heatKernel 1 x * (tailJ W 2 x y - (x + weightB W 1 x) * tailJ W 1 x y - slopeB W x * tailJ W 0 x y) / heatWeight W y

/-- `∂_y K` -/
def kernelY (W : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (x + weightB W 1 x - y) * heatKernel 1 (x - y) - weightB W 0 y * bridgeKernel (weightV W) x y

/-- `(∂_y + b_0) ∂_x K` -/
def sourceX (W : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (slopeB W x + (y - x) * (x + weightB W 1 x - y)) * heatKernel 1 (x - y)

/-- `∂_x ∂_y K` -/
def kernelXY (W : ℝ → ℝ) (x y : ℝ) : ℝ := sourceX W x y - weightB W 0 y * kernelX W x y

theorem hasDerivAt_heatKernel_sub_left (x y : ℝ) :
    HasDerivAt (fun x => heatKernel 1 (x - y)) ((y - x) * heatKernel 1 (x - y)) x := by
  have := (IsHeatWeight.hasDerivAt_heatKernel_one (x - y)).comp x ((hasDerivAt_id x).sub_const y)
  rw [mul_one, neg_sub] at this
  exact this

theorem hasDerivAt_heatKernel_sub_right (x y : ℝ) :
    HasDerivAt (fun y => heatKernel 1 (x - y)) ((x - y) * heatKernel 1 (x - y)) y := by
  have := (IsHeatWeight.hasDerivAt_heatKernel_one (x - y)).comp y ((hasDerivAt_id y).const_sub x)
  refine this.congr_deriv ?_
  ring

namespace IsHeatWeight
variable {W : ℝ → ℝ} {m C : ℝ} (h : IsHeatWeight W m C)
include h

omit h in
theorem abs_indicator_Ioi_le (y r : ℝ) : |(Ioi y).indicator (fun _ => (1 : ℝ)) r| ≤ 1 := by
  by_cases hr : r ∈ Ioi y
  · rw [indicator_of_mem hr, abs_one]
  · rw [indicator_of_notMem hr, abs_zero]; exact zero_le_one

theorem hasDerivAt_tailJ_left (n : ℕ) (x y : ℝ) : HasDerivAt (fun x => tailJ W n x y) (tailJ W (n + 1) x y) x :=
  h.hasDerivAt_expInt _ (measurable_const.indicator measurableSet_Ioi) (abs_indicator_Ioi_le y) n x

theorem tailJ_eq (n : ℕ) (x y : ℝ) :
    tailJ W n x y = tailJ W n x 0 - ∫ r in (0 : ℝ)..y, r ^ n * Real.exp (x * r) * Real.exp (-W r) := by
  have hi : Integrable (fun r => r ^ n * Real.exp (x * r) * Real.exp (-W r)) := by
    have := h.allExp.integrable (φ := fun _ => 1) aestronglyMeasurable_const (M := 1) (by simp) n x
    rw [integrable_lineMeasure h.continuous_W] at this
    simpa only [mul_one] using this
  have e (y : ℝ) : tailJ W n x y = ∫ r in Ioi y, r ^ n * Real.exp (x * r) * Real.exp (-W r) := by
    rw [tailJ, expInt, integral_lineMeasure h.continuous_W, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (.of_forall fun r => ?_)
    by_cases hr : r ∈ Ioi y
    · simp only [indicator_of_mem hr, mul_one]
    · simp only [indicator_of_notMem hr, mul_zero, zero_mul]
  have := intervalIntegral.integral_Ioi_sub_Ioi' (hi.integrableOn (s := Ioi 0)) (hi.integrableOn (s := Ioi y))
  rw [e, e]; linarith

theorem hasDerivAt_tailJ_right (n : ℕ) (x y : ℝ) :
    HasDerivAt (fun y => tailJ W n x y) (-(y ^ n * Real.exp (x * y) * Real.exp (-W y))) y := by
  have hW := h.continuous_W
  have hc : Continuous fun r => r ^ n * Real.exp (x * r) * Real.exp (-W r) := by fun_prop
  rw [show (fun y => tailJ W n x y) = _ from funext (h.tailJ_eq n x)]
  exact (hc.integral_hasStrictDerivAt 0 y).hasDerivAt.const_sub _

theorem continuous_tailJ (n : ℕ) : Continuous fun z : ℝ × ℝ => tailJ W n z.1 z.2 := by
  have hW := h.continuous_W
  have h1 : Continuous fun x => tailJ W n x 0 := continuous_iff_continuousAt.2 fun x => (h.hasDerivAt_tailJ_left n x 0).continuousAt
  have h2 : Continuous fun z : ℝ × ℝ => ∫ r in (0 : ℝ)..z.2, r ^ n * Real.exp (z.1 * r) * Real.exp (-W r) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
      (f := fun (z : ℝ × ℝ) r => r ^ n * Real.exp (z.1 * r) * Real.exp (-W r)) ?_ continuous_snd
    simp only [Function.uncurry_def]; fun_prop
  rw [show (fun z : ℝ × ℝ => tailJ W n z.1 z.2) = _ from funext fun z => h.tailJ_eq n z.1 z.2]
  exact (h1.comp continuous_fst).sub h2

theorem hasDerivAt_meanB (x : ℝ) : HasDerivAt (fun x => x + weightB W 1 x) (slopeB W x) x := by
  have hF := h.expInt_pos
  have e : (fun x => x + weightB W 1 x) = fun x => expInt (lineMeasure W) (fun _ => 1) 1 x / expInt (lineMeasure W) (fun _ => 1) 0 x :=
    funext fun x => by rw [← h.add_weightB_one, mul_div_cancel_right₀ _ (hF x).ne']
  have h1 := (h.hasDerivAt_expInt (fun _ => 1) measurable_const (M := 1) (by simp) 1 x).fun_div
    (h.hasDerivAt_expInt (fun _ => 1) measurable_const (M := 1) (by simp) 0 x) (hF x).ne'
  rw [e]
  refine h1.congr_deriv ?_
  have h2 := h.add_weightB_one x
  have h3 := (hF x).ne'
  rw [slopeB, ← h2]
  field_simp

theorem continuous_meanB : Continuous fun x => x + weightB W 1 x :=
  continuous_iff_continuousAt.2 fun x => (h.hasDerivAt_meanB x).continuousAt

theorem continuous_slopeB : Continuous (slopeB W) := by
  have hF := h.expInt_pos
  have c (n : ℕ) : Continuous (expInt (lineMeasure W) (fun _ => 1) n) := h.allExp.continuous aestronglyMeasurable_const (M := 1) (by simp) n
  exact ((c 2).div (c 0) fun x => (hF x).ne').sub (h.continuous_meanB.pow 2)

theorem tailInt_eq (x y : ℝ) : tailInt W x y = tailJ W 1 x y - (x + weightB W 1 x) * tailJ W 0 x y := by
  rw [tailJ, tailJ, ← (h.integrable_tailDensity_mul x (measurable_const.indicator measurableSet_Ioi) (abs_indicator_Ioi_le y)).2,
    tailInt, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (.of_forall fun r => ?_)
  by_cases hr : r ∈ Ioi y
  · simp only [indicator_of_mem hr, one_mul]
  · simp only [indicator_of_notMem hr, zero_mul]

theorem bridgeKernel_eq (x y : ℝ) : bridgeKernel (weightV W) x y =
    heatKernel 1 x * (tailJ W 1 x y - (x + weightB W 1 x) * tailJ W 0 x y) / heatWeight W y := by
  rw [← h.tailInt_eq, ← h.bridgeKernel_mul_weight, mul_div_cancel_right₀ _ (show heatWeight W y ≠ 0 from (Real.exp_pos _).ne')]

theorem hasDerivAt_kernel_left (x y : ℝ) : HasDerivAt (fun x => bridgeKernel (weightV W) x y) (kernelX W x y) x := by
  rw [show (fun x => bridgeKernel (weightV W) x y) = _ from funext fun x => h.bridgeKernel_eq x y]
  have h1 := ((hasDerivAt_heatKernel_one x).fun_mul ((h.hasDerivAt_tailJ_left 1 x y).fun_sub
    ((h.hasDerivAt_meanB x).fun_mul (h.hasDerivAt_tailJ_left 0 x y)))).div_const (heatWeight W y)
  refine h1.congr_deriv ?_
  rw [kernelX, h.bridgeKernel_eq]
  ring

theorem hasDerivAt_kernelY_left (x y : ℝ) : HasDerivAt (fun x => kernelY W x y) (kernelXY W x y) x := by
  have h1 := (((h.hasDerivAt_meanB x).sub_const y).fun_mul (hasDerivAt_heatKernel_sub_left x y)).fun_sub
    ((h.hasDerivAt_kernel_left x y).const_mul (weightB W 0 y))
  refine h1.congr_deriv ?_
  rw [kernelXY, sourceX]; ring

/-- `(∂_y + b_0) ∂_x K = g_1 (B' + (y - x)(B - y))` -/
theorem hasDerivAt_kernelX_right (x y : ℝ) : HasDerivAt (fun y => kernelX W x y) (kernelXY W x y) y := by
  have hB (y : ℝ) : heatWeight W y ≠ 0 := (Real.exp_pos _).ne'
  have hBy := hB y
  have h1 := ((h.hasDerivAt_bridgeKernel x y).const_mul (-x)).fun_add
    ((((h.hasDerivAt_tailJ_right 2 x y).fun_sub ((h.hasDerivAt_tailJ_right 1 x y).const_mul (x + weightB W 1 x))).fun_sub
      ((h.hasDerivAt_tailJ_right 0 x y).const_mul (slopeB W x))).const_mul (heatKernel 1 x) |>.fun_div (h.hasDerivAt_weight y) hBy)
  refine h1.congr_deriv ?_
  have e : heatKernel 1 x * (Real.exp (x * y) * Real.exp (-W y)) = heatKernel 1 (x - y) * heatWeight W y := by
    have e' : Real.exp (-x ^ 2 / (2 * 1)) * (Real.exp (x * y) * Real.exp (-W y)) =
        Real.exp (-(x - y) ^ 2 / (2 * 1)) * Real.exp (y ^ 2 / 2 - W y) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    simp only [heatKernel, heatWeight]
    linear_combination (√(2 * Real.pi * 1))⁻¹ * e'
  rw [kernelXY, sourceX, kernelX]
  field_simp
  linear_combination (slopeB W x + (x + weightB W 1 x) * y - y ^ 2) * e

theorem continuous_kernel : Continuous fun z : ℝ × ℝ => bridgeKernel (weightV W) z.1 z.2 := by
  obtain ⟨K, -, hK⟩ := exists_isBridgePotential h.convex.pos h.C_nonneg
  exact (hK W h).continuous_bridgeKernel

omit h in
theorem continuous_heatKernel_one : Continuous (heatKernel 1) := by unfold heatKernel; fun_prop

theorem continuous_weightB_zero : Continuous (weightB W 0) := by
  rw [show weightB W 0 = _ from funext h.weightB_zero]
  exact continuous_id.sub (h.convex.contDiff.continuous_deriv (by norm_num))

theorem continuous_kernelX : Continuous fun z : ℝ × ℝ => kernelX W z.1 z.2 := by
  have h1 := h.continuous_kernel
  have h2 := h.continuous_tailJ
  have h3 := h.continuous_meanB
  have h4 := h.continuous_slopeB
  have h5 := h.continuous_weight
  have h6 := continuous_heatKernel_one
  have h7 : Continuous fun z : ℝ × ℝ => z.1 + weightB W 1 z.1 := h3.comp continuous_fst
  unfold kernelX
  refine (continuous_fst.neg.mul h1).add (((h6.comp continuous_fst).mul
    (((h2 2).sub (h7.mul (h2 1))).sub ((h4.comp continuous_fst).mul (h2 0)))).div (h5.comp continuous_snd) fun z => (Real.exp_pos _).ne')

theorem continuous_kernelY : Continuous fun z : ℝ × ℝ => kernelY W z.1 z.2 := by
  have h7 : Continuous fun z : ℝ × ℝ => z.1 + weightB W 1 z.1 := h.continuous_meanB.comp continuous_fst
  exact ((h7.sub continuous_snd).mul (continuous_heatKernel_one.comp (continuous_fst.sub continuous_snd))).sub
    ((h.continuous_weightB_zero.comp continuous_snd).mul h.continuous_kernel)

theorem continuous_kernelXY : Continuous fun z : ℝ × ℝ => kernelXY W z.1 z.2 := by
  have h7 : Continuous fun z : ℝ × ℝ => z.1 + weightB W 1 z.1 := h.continuous_meanB.comp continuous_fst
  exact (((h.continuous_slopeB.comp continuous_fst).add ((continuous_snd.sub continuous_fst).mul (h7.sub continuous_snd))).mul
    (continuous_heatKernel_one.comp (continuous_fst.sub continuous_snd))).sub
    ((h.continuous_weightB_zero.comp continuous_snd).mul h.continuous_kernelX)

theorem mixedDeriv_kernel : mixedDeriv (bridgeKernel (weightV W)) 0 0 = bridgeKernel (weightV W) ∧
    mixedDeriv (bridgeKernel (weightV W)) 0 1 = kernelY W ∧ mixedDeriv (bridgeKernel (weightV W)) 1 0 = kernelX W ∧
    mixedDeriv (bridgeKernel (weightV W)) 1 1 = kernelXY W := by
  have e (x y : ℝ) : deriv (bridgeKernel (weightV W) x) y = kernelY W x y := (h.hasDerivAt_bridgeKernel x y).deriv
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext x y <;> simp only [mixedDeriv, iteratedDeriv_zero, iteratedDeriv_one]
  · exact e x y
  · exact (h.hasDerivAt_kernel_left x y).deriv
  · simp only [e]; exact (h.hasDerivAt_kernelY_left x y).deriv

/-- all derivatives of order at most one in each variable exist and are continuous -/
theorem hasMixedDerivs {r c : ℕ} (hr : r ≤ 1) (hc : c ≤ 1) (x y : ℝ) : HasMixedDerivs (bridgeKernel (weightV W)) r c x y := by
  obtain ⟨e00, e01, e10, e11⟩ := h.mixedDeriv_kernel
  refine .of_forall fun z => ⟨fun c' hc' => ?_, fun c' hc' r' hr' => ?_, fun c' hc' r' hr' => ?_⟩
  · obtain rfl : c' = 0 := by lia
    rw [iteratedDeriv_zero]
    exact (h.hasDerivAt_bridgeKernel z.1 z.2).differentiableAt
  · obtain rfl : r' = 0 := by lia
    obtain rfl | rfl : c' = 0 ∨ c' = 1 := by lia
    · rw [e00]; exact (h.hasDerivAt_kernel_left z.1 z.2).differentiableAt
    · rw [e01]; exact (h.hasDerivAt_kernelY_left z.1 z.2).differentiableAt
  · obtain rfl | rfl : c' = 0 ∨ c' = 1 := by lia
    · obtain rfl | rfl : r' = 0 ∨ r' = 1 := by lia
      · rw [e00]; exact h.continuous_kernel.continuousAt
      · rw [e10]; exact h.continuous_kernelX.continuousAt
    · obtain rfl | rfl : r' = 0 ∨ r' = 1 := by lia
      · rw [e01]; exact h.continuous_kernelY.continuousAt
      · rw [e11]; exact h.continuous_kernelXY.continuousAt

end IsHeatWeight

end SGF
