module
public import SinkhornGradientFlow.Interval.SiteFactors
import Mathlib.Tactic

/-! # The derivative of the kernel in the initial point and the formula for `z_1`

(sc:Ky) and (sc:column), manuscript lines 11095-11115. -/

public section
open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace SGF
variable {s p : PTwo ℝ} {f g fs : ℝ → ℝ} {U : ℝ → ℝ}

/-- the bridge kernel of `𝒱` for the definitions and for the weight -/
theorem bridgeKernel_heatV_eq_weightV (h : IsLineStationary U s p) (hd : IsDualPair unitCoeff s p f g) :
    bridgeKernel (heatV U s f) = bridgeKernel (weightV (lineW U s f)) := by
  obtain ⟨m, C, hm, hC, hW⟩ := h.exists_isHeatWeight
  have w := hW f g hd
  funext x y
  unfold bridgeKernel
  congr 1
  refine integral_congr_ae (.of_forall fun v => ?_)
  simp only
  congr 1
  refine integral_congr_ae (.of_forall fun τ => ?_)
  exact congrFun (heatU_eq hd h.potential w τ.2.1).2.2 _

theorem IsHeatWeight.weightB_zero {W : ℝ → ℝ} {m C : ℝ} (h : IsHeatWeight W m C) (y : ℝ) : weightB W 0 y = y - deriv W y := by
  have hw : heatWeight W y ≠ 0 := (Real.exp_pos _).ne'
  rw [h.weightB_eq zero_le_one, heatMean, gaussAvg_zero, gaussAvg_zero, mul_div_cancel_right₀ _ hw]

theorem IsHeatWeight.hasDerivAt_weight {W : ℝ → ℝ} {m C : ℝ} (h : IsHeatWeight W m C) (y : ℝ) :
    HasDerivAt (heatWeight W) (weightB W 0 y * heatWeight W y) y := by
  have h1 := ((((hasDerivAt_id y).fun_pow 2).div_const 2).fun_sub (h.convex.hasDerivAt y)).exp
  refine h1.congr_deriv ?_
  rw [h.weightB_zero]
  simp only [id, heatWeight]; push_cast; ring

theorem heatKernel_mul_tailDensity (W : ℝ → ℝ) (x y : ℝ) : heatKernel 1 x * tailDensity W x y =
    (y - (x + weightB W 1 x)) * heatKernel 1 (x - y) * heatWeight W y := by
  have e : Real.exp (-x ^ 2 / (2 * 1)) * (Real.exp (x * y) * Real.exp (-W y)) =
      Real.exp (-(x - y) ^ 2 / (2 * 1)) * Real.exp (y ^ 2 / 2 - W y) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  simp only [heatKernel, tailDensity, heatWeight]
  linear_combination (√(2 * Real.pi * 1))⁻¹ * (y - (x + weightB W 1 x)) * e

theorem IsHeatWeight.hasDerivAt_bridgeKernel {W : ℝ → ℝ} {m C : ℝ} (h : IsHeatWeight W m C) (x y : ℝ) :
    HasDerivAt (fun y => bridgeKernel (weightV W) x y)
      ((x + weightB W 1 x - y) * heatKernel 1 (x - y) - weightB W 0 y * bridgeKernel (weightV W) x y) y := by
  have hB (y : ℝ) : heatWeight W y ≠ 0 := (Real.exp_pos _).ne'
  have e : (fun y => bridgeKernel (weightV W) x y) = fun y => heatKernel 1 x * tailInt W x y / heatWeight W y := by
    funext y; rw [← h.bridgeKernel_mul_weight, mul_div_cancel_right₀ _ (hB y)]
  have h1 := (((h.hasDerivAt_tailInt x y).const_mul (heatKernel 1 x)).fun_div (h.hasDerivAt_weight y) (hB y))
  rw [e]
  refine h1.congr_deriv ?_
  have h2 := heatKernel_mul_tailDensity W x y
  have h3 := h.bridgeKernel_mul_weight x y
  have hBy := hB y
  rw [div_eq_iff (pow_ne_zero 2 hBy), mul_neg, h2, ← h3]
  ring

/-- **(sc:Ky)**: `(∂_y + b_0(y)) K(x,y) = (B_{s,p}(x) - y) g_1(x - y)`, for every `x` and `y` -/
theorem hasDerivAt_bridgeKernel_heatV (h : IsLineStationary U s p) (hd : IsDualPair unitCoeff s p f g) (x y : ℝ) :
    HasDerivAt (fun y => bridgeKernel (heatV U s f) x y)
      ((condMean unitCoeff s p x - y) * heatKernel 1 (x - y) - heatB U s f 0 y * bridgeKernel (heatV U s f) x y) y := by
  obtain ⟨m, C, hm, hC, hW⟩ := h.exists_isHeatWeight
  have w := hW f g hd
  rw [bridgeKernel_heatV_eq_weightV h hd, condMean_cross_eq h hd, (heatU_eq hd h.potential w zero_le_one).2.1,
    (heatU_eq hd h.potential w le_rfl).2.1]
  exact w.hasDerivAt_bridgeKernel x y

/-- (sc:Ky) with the derivative written out, and its middle member -/
theorem deriv_bridgeKernel_add (h : IsLineStationary U s p) (hd : IsDualPair unitCoeff s p f g) (x y : ℝ) :
    deriv (fun y => bridgeKernel (heatV U s f) x y) y + heatB U s f 0 y * bridgeKernel (heatV U s f) x y =
        -(heatU U s f 1 x * deriv (fun x' => heatKernel 1 (x' - y) / heatU U s f 1 x') x) ∧
      deriv (fun y => bridgeKernel (heatV U s f) x y) y + heatB U s f 0 y * bridgeKernel (heatV U s f) x y =
        (condMean unitCoeff s p x - y) * heatKernel 1 (x - y) := by
  have e2 : deriv (fun y => bridgeKernel (heatV U s f) x y) y + heatB U s f 0 y * bridgeKernel (heatV U s f) x y =
      (condMean unitCoeff s p x - y) * heatKernel 1 (x - y) := by
    rw [(hasDerivAt_bridgeKernel_heatV h hd x y).deriv]; ring
  refine ⟨e2.trans ?_, e2⟩
  obtain ⟨m, C, hm, hC, hW⟩ := h.exists_isHeatWeight
  have w := hW f g hd
  have hu := (w.u_pos le_rfl x).ne'
  have h1 := w.hasDerivAt_logU le_rfl x
  have h2 : HasDerivAt (gaussAvg (heatWeight (lineW U s f)) 1) (weightB (lineW U s f) 1 x * gaussAvg (heatWeight (lineW U s f)) 1 x) x := by
    have h3 := w.hasDerivAt_u le_rfl x
    have h4 := h1.unique (h3.log hu)
    refine h3.congr_deriv ?_
    rw [h4, div_mul_cancel₀ _ hu]
  have h5 : HasDerivAt (fun x' => heatKernel 1 (x' - y)) (-(x - y) * heatKernel 1 (x - y)) x := by
    have := (IsHeatWeight.hasDerivAt_heatKernel_one (x - y)).comp x ((hasDerivAt_id x).sub_const y)
    rw [mul_one] at this
    exact this
  rw [condMean_cross_eq h hd, (heatU_eq hd h.potential w zero_le_one).2.1, (heatU_eq hd h.potential w zero_le_one).1,
    (h5.fun_div h2 hu).deriv]
  field_simp
  ring

section
variable (h : IsLineStationary U s p) (hd : IsDualPair unitCoeff s p f g) (hs : IsDualPair unitCoeff s s fs fs)
include h hd hs

theorem integrable_column (x : ℝ) :
    Integrable (fun y => (y - condMean unitCoeff s p x) * heatKernel 1 (x - y)) (selfA s fs) := by
  rw [integrable_heatKernel_selfA hs]
  have i1 := (allExp_selfSigma hs).integrable (φ := fun _ => 1) aestronglyMeasurable_const (M := 1) (by simp) 1 x
  have i0 := (allExp_selfSigma hs) x
  refine (i1.sub (i0.const_mul (condMean unitCoeff s p x))).congr (.of_forall fun y => ?_)
  simp only [Pi.sub_apply]; ring

/-- (sc:column), second line -/
theorem heatZ_eq_integral (x : ℝ) :
    heatZ U s f fs x = ∫ y, (y - condMean unitCoeff s p x) * heatKernel 1 (x - y) ∂selfA s fs := by
  have i1 := (allExp_selfSigma hs).integrable (φ := fun _ => 1) aestronglyMeasurable_const (M := 1) (by simp) 1 x
  have i0 := (allExp_selfSigma hs) x
  rw [heatZ_eq h hd hs, integral_heatKernel_selfA hs, heatOne_eq hs, velocity]
  have e : ∫ y, (y - condMean unitCoeff s p x) * Real.exp (x * y) ∂selfSigma s fs =
      expInt (selfSigma s fs) (fun _ => 1) 1 x - condMean unitCoeff s p x * expInt (selfSigma s fs) (fun _ => 1) 0 x := by
    rw [expInt, expInt, ← integral_const_mul]
    simp only [pow_zero, one_mul]
    rw [← integral_sub i1 (i0.const_mul _)]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only; ring
  rw [e, ← condMean_self_mul hs]
  ring

/-- **(sc:column)**: the three forms of `z_1` -/
theorem heatZ_column (x : ℝ) :
    heatZ U s f fs x = ∫ y, (deriv (fun x' => heatKernel 1 (x' - y)) x - heatB U s f 1 x * heatKernel 1 (x - y)) ∂selfA s fs ∧
      heatZ U s f fs x = ∫ y, (y - condMean unitCoeff s p x) * heatKernel 1 (x - y) ∂selfA s fs ∧
      heatZ U s f fs x = -∫ y, (deriv (fun y => bridgeKernel (heatV U s f) x y) y +
        heatB U s f 0 y * bridgeKernel (heatV U s f) x y) ∂selfA s fs := by
  have e := heatZ_eq_integral h hd hs x
  refine ⟨e.trans (integral_congr_ae (.of_forall fun y => ?_)), e, e.trans ?_⟩
  · have h5 : HasDerivAt (fun x' => heatKernel 1 (x' - y)) (-(x - y) * heatKernel 1 (x - y)) x := by
      have := (IsHeatWeight.hasDerivAt_heatKernel_one (x - y)).comp x ((hasDerivAt_id x).sub_const y)
      rw [mul_one] at this
      exact this
    simp only
    rw [h5.deriv, condMean_cross_eq h hd]; ring
  · rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only
    rw [(deriv_bridgeKernel_add h hd x y).2]; ring

end
end SGF
