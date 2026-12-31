module

public import SinkhornGradientFlow.Independent.TransferLocal
public import SinkhornGradientFlow.Independent.ExpansionEnergy
public import SinkhornGradientFlow.Flow.LabelPlan
public import SinkhornGradientFlow.Flow.RowCov
public import SinkhornGradientFlow.Plans.DensityCoupling

/-! # Lemma `ng:lem:transfer-rows` (line 15378), the choice of one label (lines 15420 to 15450) -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff

noncomputable section

namespace SGF.Transfer

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- the derivative of the conditional mean is symmetric -/
lemma fderiv_condMean_symm (ε : Coeff) {q ν : PTwo V} (hν : HasGaussianMoment ν.meas ∨ ν = q) (x v w : V) :
    ⟪fderiv ℝ (condMean ε q ν) x v, w⟫ = ⟪fderiv ℝ (condMean ε q ν) x w, v⟫ := by
  have s := logPartition_smooth_grad ε q ν hν
  set Φ := logPartition ε q ν with hΦ
  set B := condMean ε q ν with hB
  have d1 : fderiv ℝ Φ = fun y => (ε.1)⁻¹ • innerSL ℝ (E := V) (B y) := by
    funext y
    refine ((s.2 y).hasFDerivAt.congr_fderiv ?_).fderiv
    refine ContinuousLinearMap.ext fun z => ?_
    rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_apply, innerSL_apply_apply, smul_eq_mul]
  have dB : DifferentiableAt ℝ B x := (SGF.analyticOnNhd_condMean ε hν x (mem_univ x)).differentiableAt
  have d2 : HasFDerivAt (fderiv ℝ Φ) ((ε.1)⁻¹ • (innerSL ℝ (E := V)).comp (fderiv ℝ B x)) x := by
    rw [d1]
    exact ((innerSL ℝ (E := V)).hasFDerivAt.comp x dB.hasFDerivAt).const_smul (ε.1)⁻¹
  have sym : IsSymmSndFDerivAt ℝ Φ x :=
    (s.1.contDiffAt.of_le (show (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from
      WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt (by simp)
  have h := sym.eq v w
  rw [d2.fderiv] at h
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul] at h
  exact mul_left_cancel₀ (inv_ne_zero ε.2.ne') h

/-- **the derivative of the conditional mean is at most the second moment of the row over `ε`** -/
lemma norm_fderiv_condMean_le (ε : Coeff) {q ν : PTwo V} {f g : V → ℝ} (h : IsDualPair ε q ν f g)
    (hν : HasGaussianMoment ν.meas ∨ ν = q) (x : V) {M : ℝ} (M0 : 0 ≤ M)
    (hM : ∫ y, ‖y‖ ^ 2 ∂(rowLaw ε ν g x) ≤ M) : ‖fderiv ℝ (condMean ε q ν) x‖ ≤ M / ε.1 := by
  set T := fderiv ℝ (condMean ε q ν) x with hT
  have hp := h.isProbabilityMeasure_rowLaw hν x
  have hε := ε.2
  have quad : ∀ v, 0 ≤ ⟪v, T v⟫ ∧ ⟪v, T v⟫ ≤ M / ε.1 * ‖v‖ ^ 2 := by
    intro v
    have e := h.inner_fderiv_condMean hν x v
    have m := h.memLp_inner_rowLaw hν x v
    have v0 := variance_nonneg (fun y => ⟪v, y⟫) (rowLaw ε ν g x)
    have v1 := variance_le_expectation_sq (μ := rowLaw ε ν g x) m.aestronglyMeasurable
    have v2 : ∫ y, ⟪v, y⟫ ^ 2 ∂(rowLaw ε ν g x) ≤ ‖v‖ ^ 2 * M := by
      have i : Integrable (fun y : V => ‖y‖ ^ 2) (rowLaw ε ν g x) :=
        (h.memLp_id_rowLaw hν x).integrable_norm_pow two_ne_zero
      refine (integral_mono m.integrable_sq (i.const_mul (‖v‖ ^ 2)) fun y => ?_).trans ?_
      · change ⟪v, y⟫ ^ 2 ≤ ‖v‖ ^ 2 * ‖y‖ ^ 2
        rw [← mul_pow, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hM (pow_two_nonneg _)
    change ε.1 * ⟪v, T v⟫ = _ at e
    constructor
    · exact nonneg_of_mul_nonneg_right (e ▸ v0) hε
    · rw [div_mul_eq_mul_div, le_div_iff₀ hε, mul_comm _ ε.1, e, mul_comm M]
      exact v1.trans v2
  have C0 : 0 ≤ M / ε.1 := div_nonneg M0 hε.le
  have symm : ∀ v w, ⟪T v, w⟫ = ⟪T w, v⟫ := fun v w => fderiv_condMean_symm ε hν x v w
  have unit : ∀ v w : V, ‖v‖ = 1 → ‖w‖ = 1 → ⟪w, T v⟫ ≤ M / ε.1 := by
    intro v w hv hw
    have p := quad (w + v)
    have m := quad (w - v)
    have e : ⟪w + v, T (w + v)⟫ - ⟪w - v, T (w - v)⟫ = 4 * ⟪w, T v⟫ := by
      have s1 : ⟪v, T w⟫ = ⟪w, T v⟫ := by
        rw [real_inner_comm, symm, real_inner_comm]
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, s1]
      ring
    have par : ‖w + v‖ ^ 2 + ‖w - v‖ ^ 2 = 4 := by
      rw [norm_add_sq_real, norm_sub_sq_real, hv, hw]
      ring
    have q4 : ‖w + v‖ ^ 2 ≤ 4 := par ▸ le_add_of_nonneg_right (pow_two_nonneg _)
    have := mul_le_mul_of_nonneg_left q4 C0
    linarith [p.2, m.1]
  refine ContinuousLinearMap.opNorm_le_of_unit_norm C0 fun v hv => ?_
  by_cases h0 : T v = 0
  · rw [h0, norm_zero]
    exact C0
  have n0 : ‖T v‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hw : ‖‖T v‖⁻¹ • T v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0]
  have u := unit v _ hv hw
  rwa [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ n0] at u

end SGF.Transfer
