module
public import SinkhornGradientFlow.GaussianTarget.SelfSquare
public import TauCeti.Statistics.ExponentialFamily.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
import TauCeti.Statistics.ExponentialFamily.LogPartition
import SinkhornGradientFlow.Plans.OptimalPlanSpec
import SinkhornGradientFlow.Flow.Empirical

/-! # The density of the smoothed midpoint of the self plan

(sh:factors) and (sh:self) of the manuscript (l. 9508–9532): the law `r_q` of `Z = (X + X' + √ε G)/2` has a positive analytic density
`e^{midLog}`, its logarithmic gradient is `4 (E[X | Z = z] - z)/ε`, and `I(r_q) = (4/ε²) (dε - E|X - X'|²)`. No Gaussian moment of `q` is
used. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff Gradient
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q : PTwo V} {f : V → ℝ}

/-- `e^{-|x|²/ε} dσ_q(x)` -/
def midBase (ε : Coeff) (q : PTwo V) (f : V → ℝ) : Measure V :=
  (selfFactor ε q f).withDensity fun x => ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / ε.1))

/-- the logarithm of the density of the midpoint -/
def midLog (ε : Coeff) (q : PTwo V) (f : V → ℝ) (z : V) : ℝ :=
  (Module.finrank ℝ V : ℝ) / 2 * Real.log (2 / (Real.pi * ε.1)) +
    2 * (-‖z‖ ^ 2 / ε.1 + logPartition (midBase ε q f) (fun x => (2 / ε.1) • x) z)

/-- the midpoint is square integrable -/
theorem hasFiniteMoment_mid (ε : Coeff) (q : PTwo V) : HasFiniteMoment 2 ((midSpace ε q).map (smoothMidpoint ε)) := by
  have hm := (measurable_smoothMidpoint (V := V) ε).aemeasurable (μ := midSpace ε q)
  rw [hasFiniteMoment_iff_memLp_id, memLp_map_measure_iff aestronglyMeasurable_id hm]
  have hc := isCoupling_optimalPlan ε q q
  have hq : MemLp (id : V → V) 2 q.meas := hasFiniteMoment_iff_memLp_id.1 (WassersteinSpace.hasFiniteMoment q)
  have h1 := (hq.comp_measurePreserving hc.measurePreserving_fst).comp_measurePreserving (measurePreserving_pair q ε)
  have h2 := (hq.comp_measurePreserving hc.measurePreserving_snd).comp_measurePreserving (measurePreserving_pair q ε)
  have h3 := (IsGaussian.memLp_two_id (μ := stdGaussian V)).comp_measurePreserving (measurePreserving_noise q ε)
  exact ((h1.add h2).add (h3.const_smul (√ε.1))).const_smul (2⁻¹ : ℝ)

/-- the law `r_q` of the midpoint as an element of `PTwo` -/
def midLaw (ε : Coeff) (q : PTwo V) : PTwo V :=
  WassersteinSpace.mk ⟨(midSpace ε q).map (smoothMidpoint ε), (Measure.isProbabilityMeasure_map_iff (measurable_smoothMidpoint ε).aemeasurable).2 inferInstance⟩
    (hasFiniteMoment_mid ε q)

theorem midLaw_meas (ε : Coeff) (q : PTwo V) : (midLaw ε q).meas = (midSpace ε q).map (smoothMidpoint ε) := PTwo.meas_mk _ _

theorem midWeight_eq (z x : V) : midWeight ε z x = ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / ε.1)) *
    (ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / ε.1)) * ENNReal.ofReal (Real.exp ⟪z, (2 / ε.1) • x⟫)) := by
  have hε := ε.2
  rw [midWeight, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
  congr 2
  rw [norm_sub_sq_real, inner_smul_right, real_inner_comm]
  field_simp; ring

theorem lintegral_midBase (F : V → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x, F x ∂midBase ε q f = ∫⁻ x, ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / ε.1)) * F x ∂selfFactor ε q f := by
  rw [midBase, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF]; rfl

theorem midMass_eq (ε : Coeff) (q : PTwo V) (f : V → ℝ) (z : V) : midMass ε q f z = ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / ε.1)) *
    ∫⁻ x, ENNReal.ofReal (Real.exp ⟪z, (2 / ε.1) • x⟫) ∂midBase ε q f := by
  rw [midMass, lintegral_midBase _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
  exact lintegral_congr fun x => midWeight_eq z x

section
variable (h : IsDualPair ε q q f f)
include h

/-- the Laplace transform of the base measure is finite everywhere: the set where it is finite is convex and has full measure -/
theorem IsDualPair.integrable_midBase (z : V) : Integrable (fun x => Real.exp ⟪z, (2 / ε.1) • x⟫) (midBase ε q f) := by
  set N := naturalParameterSpace (midBase ε q f) (fun x : V => (2 / ε.1) • x) with hN
  have h1 : ∀ᵐ y : V, y ∈ N := by
    filter_upwards [h.ae_midMass_ne_top] with y hy
    rw [hN, mem_naturalParameterSpace]
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (Real.exp_pos _).le)]
    rw [midMass_eq] at hy
    refine lt_top_iff_ne_top.2 fun h0 => hy ?_
    rw [h0, ENNReal.mul_top (by simp [Real.exp_pos])]
  have h2 : ∀ᵐ y : V, (2 : ℝ) • z - y ∈ N :=
    (Measure.measurePreserving_sub_left (volume : Measure V) ((2 : ℝ) • z)).quasiMeasurePreserving.ae h1
  obtain ⟨y, hy1, hy2⟩ := (h1.and h2).exists
  have h3 := convex_naturalParameterSpace (midBase ε q f) (fun x : V => (2 / ε.1) • x) hy1 hy2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h4 : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • ((2 : ℝ) • z - y) = z := by module
  rw [h4] at h3
  exact mem_naturalParameterSpace.1 h3

theorem IsDualPair.mem_interior_mid (z : V) : z ∈ interior (naturalParameterSpace (midBase ε q f) (fun x : V => (2 / ε.1) • x)) := by
  rw [show naturalParameterSpace (midBase ε q f) (fun x : V => (2 / ε.1) • x) = univ from eq_univ_of_forall fun z => mem_naturalParameterSpace.2 (h.integrable_midBase z),
    interior_univ]
  trivial

theorem IsDualPair.neZero_midBase : NeZero (midBase ε q f) := ⟨fun h0 => h.midMass_ne_zero 0 (by rw [midMass_eq, h0]; simp)⟩

theorem IsDualPair.contDiff_midLog : ContDiff ℝ ω (midLog ε q f) := by
  have h1 : ContDiff ℝ ω (logPartition (midBase ε q f) (fun x : V => (2 / ε.1) • x)) :=
    contDiff_iff_contDiffAt.2 fun y => (analyticOnNhd_logPartition y (h.mem_interior_mid y)).contDiffAt
  unfold midLog
  exact contDiff_const.add (contDiff_const.mul (((contDiff_norm_sq ℝ).neg.div_const _).add h1))

/-- `0 < ∫ e^{-|x-z|²/ε} dσ_q(x) < ∞` -/
theorem IsDualPair.midMass_eq_exp (z : V) : midMass ε q f z =
    ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / ε.1 + logPartition (midBase ε q f) (fun x => (2 / ε.1) • x) z)) := by
  have := h.neZero_midBase
  have h1 := h.integrable_midBase z
  rw [midMass_eq, ← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun x => (Real.exp_pos _).le), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    Real.exp_add, logPartition_def, Real.exp_log (integral_exp_pos h1)]

theorem IsDualPair.midConst_mul_sq (z : V) : midConst V ε * midMass ε q f z ^ 2 = ENNReal.ofReal (Real.exp (midLog ε q f z)) := by
  have hε := ε.2
  rw [h.midMass_eq_exp, midConst, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), midLog, Real.exp_add,
    Real.rpow_def_of_pos (by positivity), ← Real.exp_add, ← Real.exp_natCast_mul, ← Real.exp_add]
  congr 2
  push_cast; ring
  
/-- **the density of the midpoint** -/
theorem IsDualPair.midLaw_eq : (midLaw ε q).meas = volume.withDensity fun z => ENNReal.ofReal (Real.exp (midLog ε q f z)) := by
  rw [midLaw_meas, h.map_mid]; simp only [h.midConst_mul_sq]

theorem IsDualPair.midRow_eq (z : V) : midRow ε q f z = exponentialFamilyMeasure (midBase ε q f) (fun x => (2 / ε.1) • x) z := by
  have := h.neZero_midBase
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have h1 := h.integrable_midBase z
  rw [lintegral_midRow z hF, exponentialFamilyMeasure_def, lintegral_tilted, lintegral_midBase _ (by fun_prop), midMass_eq,
    ← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun x => (Real.exp_pos _).le), ← lintegral_const_mul _ (by unfold midWeight; fun_prop)]
  refine lintegral_congr fun x => ?_
  rw [midWeight_eq, ENNReal.ofReal_div_of_pos (integral_exp_pos h1), ENNReal.mul_inv (by simp [Real.exp_pos]) (by simp), ENNReal.div_eq_inv_mul]
  have e1 : ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / ε.1)) ≠ 0 := by simp [Real.exp_pos]
  set A := ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / ε.1))
  calc _ = (A⁻¹ * A) * ((ENNReal.ofReal (∫ x, Real.exp ⟪z, (2 / ε.1) • x⟫ ∂midBase ε q f))⁻¹ * (ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / ε.1)) *
        ENNReal.ofReal (Real.exp ⟪z, (2 / ε.1) • x⟫)) * F x) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel e1 ENNReal.ofReal_ne_top]; ring

/-- **the score of the midpoint**: `∇ log r_q(z) = 4 (E[X | Z = z] - z)/ε` -/
theorem IsDualPair.gradient_midLog (z : V) : ∇ (midLog ε q f) z = (4 / ε.1) • (∫ x, x ∂midRow ε q f z - z) := by
  have hε := ε.2
  have h1 := hasFDerivAt_logPartition (h.mem_interior_mid z)
  have h2 : HasFDerivAt (fun y : V => ‖y‖ ^ 2) (2 • innerSL ℝ z) z := (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  have h3 := (((h2.neg.mul_const ε.1⁻¹).add h1).const_mul 2).const_add ((Module.finrank ℝ V : ℝ) / 2 * Real.log (2 / (Real.pi * ε.1)))
  refine (h3.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => by simp [midLog, div_eq_mul_inv])
  rw [← h.midRow_eq, integral_smul]
  ext v
  simp
  field_simp; ring

end
end SGF
