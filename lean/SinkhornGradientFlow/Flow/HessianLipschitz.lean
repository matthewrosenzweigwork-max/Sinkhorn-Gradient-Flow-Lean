module
public import SinkhornGradientFlow.Defs.Shared
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue

/-! # A bound on the quadratic form of the Hessian makes the gradient Lipschitz

Used for `∇ log a_p` in (sh:curv), l. 9775, and in the comparison of norms, l. 9812. -/

public section
open TauCeti Filter Topology Set
open scoped NNReal InnerProductSpace RealInnerProductSpace ContDiff Gradient
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] {F : V → ℝ} {K : ℝ}

/-- a symmetric bilinear form is bounded by its quadratic form -/
theorem abs_bilin_le_of_quadratic {B : V →L[ℝ] V →L[ℝ] ℝ} (hs : ∀ u v, B u v = B v u) (hq : ∀ v, |B v v| ≤ K * ‖v‖ ^ 2) (u v : V) :
    |B u v| ≤ K * ‖u‖ * ‖v‖ := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  -- polarisation at the vectors `‖v‖ u` and `‖u‖ v` of equal length
  set a := ‖v‖ • u
  set b := ‖u‖ • v
  have ha : ‖a‖ = ‖u‖ * ‖v‖ := by simp [a, norm_smul, mul_comm]
  have hb : ‖b‖ = ‖u‖ * ‖v‖ := by simp [b, norm_smul]
  have h1 : 4 * B a b = B (a + b) (a + b) - B (a - b) (a - b) := by
    simp only [map_add, map_sub, _root_.add_apply, _root_.sub_apply, hs b a]; ring
  have h2 : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 4 * (‖u‖ * ‖v‖) ^ 2 := by
    have := parallelogram_law_with_norm ℝ a b
    rw [ha, hb] at this; nlinarith
  have h3 : B a b = ‖u‖ * ‖v‖ * B u v := by simp [a, b]; ring
  have h4 : |4 * B a b| ≤ 4 * (K * (‖u‖ * ‖v‖) ^ 2) := by
    rw [h1]
    calc _ ≤ |B (a + b) (a + b)| + |B (a - b) (a - b)| := abs_sub _ _
      _ ≤ K * ‖a + b‖ ^ 2 + K * ‖a - b‖ ^ 2 := add_le_add (hq _) (hq _)
      _ = _ := by rw [← mul_add, h2]; ring
  rw [h3, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (mul_pos hu' hv')] at h4
  have h5 : (‖u‖ * ‖v‖) * |B u v| ≤ (‖u‖ * ‖v‖) * (K * ‖u‖ * ‖v‖) := by nlinarith
  exact le_of_mul_le_mul_left h5 (mul_pos hu' hv')

theorem lipschitzWith_gradient (hF : ContDiff ℝ 2 F) (hK : 0 ≤ K) (h : ∀ y v, |iteratedFDeriv ℝ 2 F y ![v, v]| ≤ K * ‖v‖ ^ 2) :
    LipschitzWith K.toNNReal (∇ F) := by
  have hd : Differentiable ℝ (fderiv ℝ F) := (hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h1 : LipschitzWith K.toNNReal (fderiv ℝ F) := by
    refine lipschitzWith_of_nnNorm_fderiv_le hd fun y => ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hK, coe_nnNorm]
    refine ContinuousLinearMap.opNorm_le_bound _ hK fun u => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    refine abs_bilin_le_of_quadratic (B := fderiv ℝ (fderiv ℝ F) y) (fun u v => ?_) (fun v => ?_) u v
    · exact (hF.contDiffAt.isSymmSndFDerivAt (by simp)) u v
    · simpa [iteratedFDeriv_two_apply] using h y v
  have h2 := (InnerProductSpace.toDual ℝ V).symm.lipschitzWith.comp h1
  rw [one_mul] at h2
  exact h2

end SGF
