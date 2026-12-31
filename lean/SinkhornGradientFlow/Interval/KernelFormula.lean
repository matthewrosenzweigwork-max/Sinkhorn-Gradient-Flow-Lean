module
public import SinkhornGradientFlow.Interval.KernelTail
import Mathlib.Tactic

/-! # The explicit formula for the kernel

(sc:kernel), manuscript lines 11025-11029. The proof does not use Itô's formula or the equation (sc:PDE): the bridge
kernel is the limit of kernels on a mesh, and one step of the mesh is compared with the exact evolution of
`f_τ = w_τ' - b_τ w_τ`. -/

public section
open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace SGF

theorem IsHeatWeight.hasDerivAt_tail_ratio {W : ℝ → ℝ} {m C : ℝ} (h : IsHeatWeight W m C) (x y : ℝ) :
    HasDerivAt (fun x' => (∫ r in Ioi y, heatKernel 1 (x' - r) * heatWeight W r) / gaussAvg (heatWeight W) 1 x')
      (tailInt W x y / expInt (lineMeasure W) (fun _ => 1) 0 x) x := by
  set φ : ℝ → ℝ := (Ioi y).indicator fun _ => 1 with hφ
  have hm : Measurable φ := measurable_const.indicator measurableSet_Ioi
  have hM (r : ℝ) : |φ r| ≤ 1 := by
    simp only [hφ, indicator_apply]; split_ifs <;> simp
  have hk (x : ℝ) : 0 < heatKernel 1 x := by unfold heatKernel; positivity
  have e1 (x : ℝ) : ∫ r in Ioi y, heatKernel 1 (x - r) * heatWeight W r = heatKernel 1 x * expInt (lineMeasure W) φ 0 x := by
    rw [expInt, integral_lineMeasure h.continuous_W, ← integral_const_mul, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (.of_forall fun r => ?_)
    simp only [hφ, indicator_apply, pow_zero, one_mul]
    split_ifs
    · simp only [heatKernel, heatWeight, one_mul, mul_assoc, ← Real.exp_add]
      congr 2; ring
    · simp
  have e2 : (fun x' => (∫ r in Ioi y, heatKernel 1 (x' - r) * heatWeight W r) / gaussAvg (heatWeight W) 1 x') =
      fun x' => expInt (lineMeasure W) φ 0 x' / expInt (lineMeasure W) (fun _ => 1) 0 x' := by
    funext x'
    rw [e1, h.u_one_eq, mul_div_mul_left _ _ (hk x').ne']
  have hF := (h.expInt_pos x).ne'
  rw [e2]
  refine ((h.hasDerivAt_expInt φ hm hM 0 x).fun_div (h.hasDerivAt_expInt (fun _ => 1) measurable_const (M := 1) (by simp) 0 x) hF).congr_deriv ?_
  have e3 : tailInt W x y = ∫ r, φ r * tailDensity W x r := by
    rw [tailInt, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (.of_forall fun r => ?_)
    simp only [hφ, indicator_apply]; split_ifs <;> simp
  rw [e3, (h.integrable_tailDensity_mul x hm hM).2]
  have h1 := h.add_weightB_one x
  simp only [zero_add]
  rw [← h1]
  field_simp

variable {U f g : ℝ → ℝ} {s p : PTwo ℝ}

/-- **(sc:kernel)**, for every `x` and `y`:
`K(x,y) = (u_1(x)/B(y)) ∂_x (∫_y^∞ g_1(x-r) B(r) dr / u_1(x))` -/
theorem bridgeKernel_heatV_eq (h : IsLineStationary U s p) (hd : IsDualPair unitCoeff s p f g) (x y : ℝ) :
    bridgeKernel (heatV U s f) x y = heatU U s f 1 x / crossB U s f y *
      deriv (fun x' => (∫ r in Ioi y, heatKernel 1 (x' - r) * crossB U s f r) / heatU U s f 1 x') x := by
  obtain ⟨m, C, hm, hC, hW⟩ := h.exists_isHeatWeight
  have w := hW f g hd
  have e1 := (heatU_eq hd h.potential w zero_le_one).1
  have eK : bridgeKernel (heatV U s f) x y = bridgeKernel (weightV (lineW U s f)) x y := by
    unfold bridgeKernel
    congr 1
    refine integral_congr_ae (.of_forall fun v => ?_)
    simp only
    congr 1
    refine integral_congr_ae (.of_forall fun τ => ?_)
    exact congrFun (heatU_eq hd h.potential w τ.2.1).2.2 _
  have hB : heatWeight (lineW U s f) y ≠ 0 := (Real.exp_pos _).ne'
  have hF := (w.expInt_pos x).ne'
  rw [eK, e1, crossB_eq_heatWeight hd h.potential, (w.hasDerivAt_tail_ratio x y).deriv, w.u_one_eq]
  refine mul_right_cancel₀ hB ((w.bridgeKernel_mul_weight x y).trans ?_)
  field_simp

end SGF
