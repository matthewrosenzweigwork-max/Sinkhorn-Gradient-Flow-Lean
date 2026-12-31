module
public import SinkhornGradientFlow.Nested.TargetScore
import SinkhornGradientFlow.Functional.StronglyLogConcave

/-! # Two-sided bounds for the covariance of a law with two-sided bounds on the Hessian, l. 9752–9770

For `P ∝ e^{-W}` with `k ≤ D²W ≤ Λ`: `∫ (∂_v W)² dP = ∫ ∂_vv W dP` and `|v|²/Λ ≤ Var(v·Y) ≤ |v|²/k`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff Gradient
noncomputable section
namespace SGF
variable {d : ℕ} {P : PTwo (E d)} {W : E d → ℝ} {k Λ : ℝ}

theorem memLp_fderiv_apply (hk : 0 < k) (hkL : k ≤ Λ) (hW : ContDiff ℝ 2 W) (h1 : HessianGE k W) (h2 : HessianLE Λ W) (P : PTwo (E d)) (v : E d) :
    MemLp (fun y => fderiv ℝ W y v) 2 P.meas :=
  ((memLp_gradient_potential hk hkL hW h1 h2 P).inner_const (𝕜 := ℝ) v).ae_eq (ae_of_all _ fun _ => InnerProductSpace.toDual_symm_apply)

/-- `∫ (∂_v W)² dP = ∫ ∂_vv W dP` -/
theorem integral_fderiv_sq (hk : 0 < k) (hkL : k ≤ Λ) (hW : ContDiff ℝ 2 W) (h1 : HessianGE k W) (h2 : HessianLE Λ W) (hP : HasPotential P W)
    (v : E d) : Integrable (fun y => iteratedFDeriv ℝ 2 W y ![v, v]) P.meas ∧
      ∫ y, fderiv ℝ W y v ^ 2 ∂P.meas = ∫ y, iteratedFDeriv ℝ 2 W y ![v, v] ∂P.meas ∧ ∫ y, fderiv ℝ W y v ^ 2 ∂P.meas ≤ Λ * ‖v‖ ^ 2 := by
  have mi := memLp_fderiv_apply hk hkL hW h1 h2 P v
  have hc : ContDiff ℝ 1 fun y => fderiv ℝ W y v := (hW.fderiv_right (by norm_num)).clm_apply contDiff_const
  have e2 (y) : fderiv ℝ (fun y => fderiv ℝ W y v) y v = iteratedFDeriv ℝ 2 W y ![v, v] := by
    rw [iteratedFDeriv_two_apply, fderiv_clm_apply ((hW.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) y) (differentiableAt_const _)]
    simp
  have ii : Integrable (fun y => iteratedFDeriv ℝ 2 W y ![v, v]) P.meas := by
    refine Integrable.of_bound (((hc.continuous_fderiv (by norm_num)).clm_apply continuous_const).congr e2).aestronglyMeasurable (Λ * ‖v‖ ^ 2)
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg ((by positivity : 0 ≤ k * ‖v‖ ^ 2).trans (h1 y v))]; exact h2 y v
  have h4 := hP.integral_fderiv (hW.of_le (by norm_num)) hc v (mi.integrable (by norm_num)) (mi.integrable_mul mi) (by simp only [e2]; exact ii)
  simp only [e2] at h4
  have h5 : ∫ y, fderiv ℝ W y v ^ 2 ∂P.meas = ∫ y, iteratedFDeriv ℝ 2 W y ![v, v] ∂P.meas := by simp only [sq]; exact h4.symm
  refine ⟨ii, h5, h5.le.trans ?_⟩
  calc _ ≤ ∫ _, Λ * ‖v‖ ^ 2 ∂P.meas := integral_mono ii (integrable_const _) fun y => h2 y v
    _ = _ := by simp

/-- **the lower bound for the variance** -/
theorem le_variance_inner (hk : 0 < k) (hkL : k ≤ Λ) (hW : ContDiff ℝ 2 W) (h1 : HessianGE k W) (h2 : HessianLE Λ W) (hP : HasPotential P W)
    (v : E d) : ‖v‖ ^ 2 / Λ ≤ variance (fun y => ⟪v, y⟫) P.meas := by
  have hΛ : 0 < Λ := hk.trans_le hkL
  set a := ∫ y, ⟪v, y⟫ ∂P.meas with ha
  have m0 : MemLp (fun y : E d => ⟪v, y⟫) 2 P.meas := P.memLp_id.const_inner v
  have m1 : MemLp (fun y : E d => ⟪v, y⟫ - a) 2 P.meas := m0.sub (memLp_const a)
  have m2 := memLp_fderiv_apply hk hkL hW h1 h2 P v
  have hf (y : E d) : fderiv ℝ (fun y : E d => ⟪v, y⟫ - a) y v = ‖v‖ ^ 2 := by
    rw [fderiv_sub_const, show fderiv ℝ (fun y : E d => ⟪v, y⟫) y = innerSL ℝ v from (innerSL ℝ v).fderiv]
    exact real_inner_self_eq_norm_sq v
  have h3 := hP.integral_fderiv (hW.of_le (by norm_num)) (φ := fun y => ⟪v, y⟫ - a) ((contDiff_const.inner ℝ contDiff_id).sub contDiff_const) v
    (m1.integrable (by norm_num)) (m1.integrable_mul m2) (by simp only [hf]; exact integrable_const _)
  simp only [hf] at h3
  have h4 := (integral_fderiv_sq hk hkL hW h1 h2 hP v).2.2
  have h5 : 0 ≤ ∫ y, ((⟪v, y⟫ - a) - Λ⁻¹ * fderiv ℝ W y v) ^ 2 ∂P.meas := integral_nonneg fun _ => sq_nonneg _
  have i1 : Integrable (fun y => (⟪v, y⟫ - a) ^ 2) P.meas := m1.integrable_sq
  have i2 : Integrable (fun y => 2 * Λ⁻¹ * ((⟪v, y⟫ - a) * fderiv ℝ W y v)) P.meas := (m1.integrable_mul m2).const_mul _
  have i3 : Integrable (fun y => Λ⁻¹ ^ 2 * fderiv ℝ W y v ^ 2) P.meas := m2.integrable_sq.const_mul _
  have i4 : Integrable (fun y => (⟪v, y⟫ - a) ^ 2 - 2 * Λ⁻¹ * ((⟪v, y⟫ - a) * fderiv ℝ W y v)) P.meas := i1.sub i2
  have e1 (y : E d) : ((⟪v, y⟫ - a) - Λ⁻¹ * fderiv ℝ W y v) ^ 2 =
      (⟪v, y⟫ - a) ^ 2 - 2 * Λ⁻¹ * ((⟪v, y⟫ - a) * fderiv ℝ W y v) + Λ⁻¹ ^ 2 * fderiv ℝ W y v ^ 2 := by ring
  simp only [e1] at h5
  rw [integral_add i4 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul, ← h3] at h5
  rw [variance_eq_integral m0.aemeasurable]
  simp only [integral_const, probReal_univ, one_smul] at h5
  have h6 : Λ⁻¹ ^ 2 * ∫ y, fderiv ℝ W y v ^ 2 ∂P.meas ≤ Λ⁻¹ ^ 2 * (Λ * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left h4 (by positivity)
  have h7 : Λ⁻¹ ^ 2 * (Λ * ‖v‖ ^ 2) = ‖v‖ ^ 2 / Λ := by field_simp
  have h8 : 2 * Λ⁻¹ * ‖v‖ ^ 2 = 2 * (‖v‖ ^ 2 / Λ) := by field_simp
  rw [h7] at h6
  rw [h8] at h5
  linarith

/-- **the upper bound for the variance** -/
theorem variance_inner_le (hk : 0 < k) (hW : ContDiff ℝ 2 W) (h1 : HessianGE k W) (hP : HasPotential P W) (v : E d) :
    variance (fun y => ⟪v, y⟫) P.meas ≤ ‖v‖ ^ 2 / k := by
  rw [hP]; exact variance_inner_tilted_neg_le (HessianGE.strongConvexOn hW h1) hk v

end SGF
