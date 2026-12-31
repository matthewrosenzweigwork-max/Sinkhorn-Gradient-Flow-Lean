module
public import SinkhornGradientFlow.Plans.RowLaw
import SinkhornGradientFlow.Plans.BasePoint
import SinkhornGradientFlow.Plans.OptimalPlanSpec
import SinkhornGradientFlow.Plans.SelfPlan
import SinkhornGradientFlow.Flow.CrossRow
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Statistics.ExponentialFamily.Basic
import TauCeti.Statistics.ExponentialFamily.LogPartition

/-! # The conditional mean given the target variable

The first part of Section 4.1.2 of the manuscript (lines 3975-4003): for `(X,Y)` with law `π_{q,p}`, where the
Lebesgue measure is absolutely continuous with respect to `p`, the integral `L(y)` is finite for every `y`, the
potential of `p` may be taken to be `ε log L`, its gradient is `g(y) = E[X | Y = y]`, and `ε Dg(y) = Cov(X | Y = y)`.
No Gaussian moment of `q` is used. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q p : PTwo V} {f g : V → ℝ}

/-- `ζ(y) = ε log L(y)`, `L(y) = ∫ e^{(x·y - θ(x))/ε} dq(x)` -/
def rightPot (ε : Coeff) (q : PTwo V) (f : V → ℝ) (y : V) : ℝ :=
  ε.1 * Real.log (∫ x, Real.exp ((⟪y, x⟫ - f x) / ε.1) ∂q.meas)

/-- `L` is finite everywhere -/
theorem IsDualPair.integrable_right (h : IsDualPair ε q p f g) (hp : (volume : Measure V) ≪ p.meas) (y : V) :
    Integrable (fun x => Real.exp ((⟪y, x⟫ - f x) / ε.1)) q.meas := by
  have hf := h.measurable_left
  have : NeZero q.meas := ⟨IsProbabilityMeasure.ne_zero _⟩
  have hcomb (y z x : V) (a b : ℝ) (hab : a + b = 1) : (⟪a • y + b • z, x⟫ - f x) / ε.1 =
      a * ((⟪y, x⟫ - f x) / ε.1) + b * ((⟪z, x⟫ - f x) / ε.1) := by
    obtain rfl : a = 1 - b := by linarith
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    ring
  have hall : {y | Integrable (fun x => Real.exp ((⟪y, x⟫ - f x) / ε.1)) q.meas} = univ := by
    refine eq_univ_of_convex_of_ae_mem ?_ (hp.ae_le (h.swap.ae_exp_eq.mono fun y hy => hy.1))
    intro y hy z hz a b ha hb hab
    simp only [mem_ofPred_eq, hcomb y z _ a b hab]
    exact (integrable_exp_convex_comb (by fun_prop) (by fun_prop) hy hz ha hb hab).1
  have := mem_univ y; rwa [← hall] at this

/-- the potential of the second marginal agrees with `ε log L` -/
theorem IsDualPair.ae_eq_rightPot (h : IsDualPair ε q p f g) : g =ᵐ[p.meas] rightPot ε q f := by
  have hε := ε.2
  filter_upwards [h.swap.ae_exp_eq] with y hy
  rw [rightPot, hy.2, Real.log_exp]
  field_simp

section smooth
variable (h : IsDualPair ε q p f g) (hp : (volume : Measure V) ≪ p.meas)
include h hp

theorem IsDualPair.isProbabilityMeasure_right (y : V) : IsProbabilityMeasure (rowLaw ε q f y) :=
  isProbabilityMeasure_tilted (h.integrable_right hp y)

theorem IsDualPair.rowLaw_right_eq (y : V) :
    rowLaw ε q f y = exponentialFamilyMeasure (rowLaw ε q f 0) (fun x => ε.1⁻¹ • x) y := by
  rw [rowLaw_eq_tilted (h.integrable_right hp 0) y, exponentialFamilyMeasure_def]
  congr 1; funext x
  rw [sub_zero, real_inner_smul_left, real_inner_smul_right]

theorem IsDualPair.mem_interior_right (y : V) :
    y ∈ interior (naturalParameterSpace (rowLaw ε q f 0) fun x => ε.1⁻¹ • x) := by
  have : naturalParameterSpace (rowLaw ε q f 0) (fun x => ε.1⁻¹ • x) = univ := by
    refine eq_univ_of_forall fun y => ?_
    rw [mem_naturalParameterSpace]
    refine (integrable_tilted_iff (h.integrable_right hp 0) _).2 ((h.integrable_right hp y).congr
      (ae_of_all _ fun x => ?_))
    simp only [smul_eq_mul, ← Real.exp_add, real_inner_smul_right, inner_zero_left]
    congr 1; ring
  rw [this, interior_univ]; trivial

theorem IsDualPair.rightPot_eq (y : V) : rightPot ε q f y = rightPot ε q f 0 +
    ε.1 * logPartition (rowLaw ε q f 0) (fun x => ε.1⁻¹ • x) y := by
  have h0 := integral_exp_pos (h.integrable_right hp 0)
  have : NeZero q.meas := ⟨IsProbabilityMeasure.ne_zero _⟩
  have hy := integral_exp_pos (h.integrable_right hp y)
  have e : ∫ x, Real.exp ⟪y, ε.1⁻¹ • x⟫ ∂rowLaw ε q f 0 = (∫ x, Real.exp ((⟪y, x⟫ - f x) / ε.1) ∂q.meas) /
      ∫ x, Real.exp ((⟪(0 : V), x⟫ - f x) / ε.1) ∂q.meas := by
    rw [rowLaw, integral_tilted, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [smul_eq_mul, real_inner_smul_right, inner_zero_left]
    rw [div_mul_eq_mul_div, ← Real.exp_add]
    congr 2; ring
  rw [logPartition_def, e, Real.log_div hy.ne' h0.ne', rightPot, rightPot]
  ring

theorem IsDualPair.contDiff_rightPot : ContDiff ℝ ω (rightPot ε q f) := by
  rw [funext (h.rightPot_eq hp)]
  exact contDiff_const.add (contDiff_const.mul (contDiff_iff_contDiffAt.2 fun y =>
    (analyticOnNhd_logPartition y (h.mem_interior_right hp y)).contDiffAt))

theorem IsDualPair.memLp_right (y : V) : MemLp (fun x : V => x) 2 (rowLaw ε q f y) := by
  have h1 := memLp_exponentialFamilyMeasure (h.mem_interior_right hp y) 2
  rw [← h.rowLaw_right_eq hp y] at h1
  have h2 := h1.const_smul ε.1
  refine (memLp_congr_ae (ae_of_all _ fun x => ?_)).1 h2
  simp only [Pi.smul_apply, smul_smul, mul_inv_cancel₀ ε.2.ne', one_smul]

/-- `∇ζ(y) = g(y) = E[X | Y = y]` -/
theorem IsDualPair.hasFDerivAt_rightPot (y : V) :
    HasFDerivAt (rightPot ε q f) (innerSL ℝ (condMean ε p q y)) y := by
  have h1 := ((hasFDerivAt_logPartition (h.mem_interior_right hp y)).const_mul ε.1).const_add (rightPot ε q f 0)
  rw [funext (h.rightPot_eq hp)]
  refine h1.congr_fderiv ?_
  rw [← h.rowLaw_right_eq hp y, integral_smul, ← h.swap.condMean_eq, map_smul, smul_smul,
    mul_inv_cancel₀ ε.2.ne', one_smul]

theorem IsDualPair.contDiff_condMean_right : ContDiff ℝ 1 (condMean ε p q) := by
  have h1 : (fun y => innerSL ℝ (condMean ε p q y)) = fderiv ℝ (rightPot ε q f) :=
    funext fun y => ((h.hasFDerivAt_rightPot hp y).fderiv).symm
  have h2 : ContDiff ℝ 1 fun y => innerSL ℝ (condMean ε p q y) := by
    rw [h1]; exact (h.contDiff_rightPot hp).fderiv_right (by norm_num)
  have h3 : condMean ε p q = fun y => (InnerProductSpace.toDual ℝ V).symm (innerSL ℝ (condMean ε p q y)) := by
    funext y; exact ((InnerProductSpace.toDual ℝ V).symm_apply_apply _).symm
  rw [h3]
  exact (InnerProductSpace.toDual ℝ V).symm.contDiff.comp h2

/-- `ε Dg(y) = Cov(X | Y = y)` -/
theorem IsDualPair.fderiv_condMean_right (y u v : V) :
    ε.1 * ⟪fderiv ℝ (condMean ε p q) y u, v⟫ = cov[fun x => ⟪u, x⟫, fun x => ⟪v, x⟫; rowLaw ε q f y] := by
  have hε := ε.2
  have h1 := fderiv_fderiv_logPartition_apply (h.mem_interior_right hp y) u v
  rw [← h.rowLaw_right_eq hp y] at h1
  simp only [real_inner_smul_right] at h1
  rw [covariance_const_mul_left, covariance_const_mul_right] at h1
  have h2 (z : V) : fderiv ℝ (logPartition (rowLaw ε q f 0) fun x => ε.1⁻¹ • x) z =
      ε.1⁻¹ • innerSL ℝ (condMean ε p q z) := by
    rw [(hasFDerivAt_logPartition (h.mem_interior_right hp z)).fderiv, ← h.rowLaw_right_eq hp z, integral_smul,
      ← h.swap.condMean_eq, map_smul]
  have hd : HasFDerivAt (condMean ε p q) (fderiv ℝ (condMean ε p q) y) y :=
    ((h.contDiff_condMean_right hp).differentiable (by norm_num) y).hasFDerivAt
  have h3 : HasFDerivAt (fun z => ε.1⁻¹ • innerSL ℝ (condMean ε p q z))
      (ε.1⁻¹ • (innerSL ℝ).comp (fderiv ℝ (condMean ε p q) y)) y := by
    have : HasFDerivAt (fun z => innerSL ℝ (condMean ε p q z)) ((innerSL ℝ).comp (fderiv ℝ (condMean ε p q) y)) y :=
      (innerSL ℝ).hasFDerivAt.comp y hd
    exact this.const_smul ε.1⁻¹
  rw [funext h2, h3.fderiv] at h1
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul] at h1
  field_simp at h1 ⊢
  linarith

end smooth
end SGF
