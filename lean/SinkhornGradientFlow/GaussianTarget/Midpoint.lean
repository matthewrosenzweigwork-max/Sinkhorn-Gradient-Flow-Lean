module
public import SinkhornGradientFlow.Plans.OptimalPlan
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.Plans.GaussianKernel
public import SinkhornGradientFlow.GaussianTarget.PlanMoments
public import Mathlib.Probability.Independence.Conditional
import SinkhornGradientFlow.Plans.OptimalPlanSpec
public import SinkhornGradientFlow.Plans.SelfPlan
import TauCeti.Probability.Distributions.Gaussian.Density

/-! # The smoothed midpoint of the self plan

The variable `Z = (X + X' + √ε G)/2` and (midjoint) of the manuscript (lines 3883-3890 and 3943-3957): the joint law of
`(X, Z, X')`, and the conditional independence and equal laws of `X`, `X'` given `Z`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q : PTwo V} {f : V → ℝ}

/-- the law of `((X, X'), G)`: the self plan times an independent standard Gaussian -/
def midSpace (ε : Coeff) (q : PTwo V) : Measure ((V × V) × V) := (optimalPlan ε q q).prod (stdGaussian V)

@[fun_prop]
theorem measurable_smoothMidpoint (ε : Coeff) : Measurable (smoothMidpoint ε : (V × V) × V → V) := by
  unfold smoothMidpoint; fun_prop

instance (ε : Coeff) (q : PTwo V) : IsProbabilityMeasure (midSpace ε q) := by unfold midSpace; infer_instance

/-- `e^{-|x-z|²/ε}` -/
def midWeight (ε : Coeff) (z x : V) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-‖x - z‖ ^ 2 / ε.1))

@[fun_prop]
theorem measurable_midWeight (ε : Coeff) : Measurable fun p : V × V => midWeight ε p.1 p.2 := by
  unfold midWeight; fun_prop

/-- `(2/(πε))^{d/2}` -/
def midConst (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ε : Coeff) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 / (Real.pi * ε.1)) ^ ((Module.finrank ℝ V : ℝ) / 2))

/-- the law of `m + (√ε/2) G` -/
theorem lintegral_add_smul_stdGaussian (ε : Coeff) (m : V) {F : V → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g, F (m + (√ε.1 / 2) • g) ∂stdGaussian V =
      ∫⁻ z, midConst V ε * ENNReal.ofReal (Real.exp (-(2 * ‖z - m‖ ^ 2) / ε.1)) * F z := by
  have hε := ε.2
  have hc : √ε.1 / 2 ≠ 0 := by positivity
  have h1 := lintegral_map (μ := stdGaussian V) (f := fun u => F (m + u)) (g := fun g => (√ε.1 / 2) • g)
    (by fun_prop) (by fun_prop)
  rw [← h1, Probability.map_smul_stdGaussian_eq_withDensity_norm V hc,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    ← lintegral_sub_right_eq_self _ m]
  refine lintegral_congr fun z => ?_
  rw [Pi.mul_apply, add_sub_cancel, midConst, ← ENNReal.ofReal_mul (by positivity)]
  congr 3
  · rw [neg_div, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
    congr 1
    rw [div_pow, Real.sq_sqrt hε.le]; field_simp
  · rw [div_pow, Real.sq_sqrt hε.le]; field_simp

/-- the parallelogram identity between the Gaussian weights -/
theorem gaussK_mul_midWeight (ε : Coeff) (x x' z : V) :
    gaussK ε x x' * ENNReal.ofReal (Real.exp (-(2 * ‖z - (2⁻¹ : ℝ) • (x + x')‖ ^ 2) / ε.1)) =
      midWeight ε z x * midWeight ε z x' := by
  have hε := ε.2
  rw [gaussK, midWeight, midWeight, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
  congr 2
  have h : ‖x - z‖ ^ 2 + ‖x' - z‖ ^ 2 = ‖x - x'‖ ^ 2 / 2 + 2 * ‖z - (2⁻¹ : ℝ) • (x + x')‖ ^ 2 := by
    rw [norm_sub_sq_real x z, norm_sub_sq_real x' z, norm_sub_sq_real x x', norm_sub_sq_real z, norm_smul, mul_pow,
      norm_add_sq_real, inner_smul_right, inner_add_right, real_inner_comm z x, real_inner_comm z x']
    norm_num
    ring
  field_simp
  linarith

section joint
variable (h : IsDualPair ε q q f f)
include h

/-- integrals against the joint law of `(Z, X, X')` -/
theorem IsDualPair.lintegral_midSpace {F : V × V × V → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F (smoothMidpoint ε w, w.1.1, w.1.2) ∂midSpace ε q =
      ∫⁻ z, ∫⁻ x, ∫⁻ x', midConst V ε * (midWeight ε z x * midWeight ε z x') * F (z, x, x')
        ∂selfFactor ε q f ∂selfFactor ε q f := by
  rw [midSpace, lintegral_prod _ (by fun_prop)]
  have e (x x' g : V) : smoothMidpoint ε ((x, x'), g) = (2⁻¹ : ℝ) • (x + x') + (√ε.1 / 2) • g := by
    rw [smoothMidpoint, smul_add, smul_smul]; congr 2; ring
  have h1 (x x' : V) : ∫⁻ g, F (smoothMidpoint ε ((x, x'), g), x, x') ∂stdGaussian V =
      ∫⁻ z, midConst V ε * ENNReal.ofReal (Real.exp (-(2 * ‖z - (2⁻¹ : ℝ) • (x + x')‖ ^ 2) / ε.1)) *
        F (z, x, x') := by
    simp only [e]
    exact lintegral_add_smul_stdGaussian ε _ (F := fun z => F (z, x, x')) (by fun_prop)
  have h2 (z : V × V) : ∫⁻ g, F (smoothMidpoint ε (z, g), z.1, z.2) ∂stdGaussian V = _ := h1 z.1 z.2
  simp only [h2]
  rw [h.lintegral_optimalPlan (F := fun y : V × V => ∫⁻ z, midConst V ε * ENNReal.ofReal
    (Real.exp (-(2 * ‖z - (2⁻¹ : ℝ) • (y.1 + y.2)‖ ^ 2) / ε.1)) * F (z, y.1, y.2))
    (Measurable.lintegral_prod_right' (f := fun p : (V × V) × V => midConst V ε * ENNReal.ofReal
      (Real.exp (-(2 * ‖p.2 - (2⁻¹ : ℝ) • (p.1.1 + p.1.2)‖ ^ 2) / ε.1)) * F (p.2, p.1.1, p.1.2)) (by fun_prop))]
  have h3 (x x' : V) : gaussK ε x x' * ∫⁻ z, midConst V ε * ENNReal.ofReal
      (Real.exp (-(2 * ‖z - (2⁻¹ : ℝ) • (x + x')‖ ^ 2) / ε.1)) * F (z, x, x') =
      ∫⁻ z, midConst V ε * (midWeight ε z x * midWeight ε z x') * F (z, x, x') := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun z => ?_
    rw [← gaussK_mul_midWeight]; ring
  simp only [h3]
  have h4 (x : V) : ∫⁻ x', (∫⁻ z, midConst V ε * (midWeight ε z x * midWeight ε z x') * F (z, x, x'))
      ∂selfFactor ε q f = ∫⁻ z, ∫⁻ x', midConst V ε * (midWeight ε z x * midWeight ε z x') * F (z, x, x')
      ∂selfFactor ε q f := lintegral_lintegral_swap
        (f := fun x' z => midConst V ε * (midWeight ε z x * midWeight ε z x') * F (z, x, x'))
        (Measurable.aemeasurable (by unfold Function.uncurry midWeight; fun_prop))
  simp only [h4]
  refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
  exact Measurable.lintegral_prod_right' (f := fun p : (V × V) × V =>
    midConst V ε * (midWeight ε p.1.2 p.1.1 * midWeight ε p.1.2 p.2) * F (p.1.2, p.1.1, p.2))
    (by unfold midWeight; fun_prop)

/-- **(midjoint)**: the joint law of `(X, Z, X')` -/
theorem IsDualPair.midjoint : (midSpace ε q).map (fun w => (w.1.1, smoothMidpoint ε w, w.1.2)) =
    ((selfFactor ε q f).prod (volume.prod (selfFactor ε q f))).withDensity fun p => ENNReal.ofReal
      ((2 / (Real.pi * ε.1)) ^ ((Module.finrank ℝ V : ℝ) / 2) *
        Real.exp (-‖p.1 - p.2.1‖ ^ 2 / ε.1) * Real.exp (-‖p.2.2 - p.2.1‖ ^ 2 / ε.1)) := by
  have hε := ε.2
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF]
  refine (h.lintegral_midSpace (F := fun p => F (p.2.1, p.1, p.2.2)) (by fun_prop)).trans ?_
  have e (x z x' : V) : midConst V ε * (midWeight ε z x * midWeight ε z x') * F (x, z, x') =
      ((fun p : V × V × V => ENNReal.ofReal ((2 / (Real.pi * ε.1)) ^ ((Module.finrank ℝ V : ℝ) / 2) *
        Real.exp (-‖p.1 - p.2.1‖ ^ 2 / ε.1) * Real.exp (-‖p.2.2 - p.2.1‖ ^ 2 / ε.1))) * F) (x, z, x') := by
    rw [Pi.mul_apply, midConst, midWeight, midWeight, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (by positivity), mul_assoc]
  simp only [e]
  rw [lintegral_prod _ (Measurable.aemeasurable (by fun_prop))]
  rw [lintegral_lintegral_swap (Measurable.aemeasurable (Measurable.lintegral_prod_right'
    (f := fun p : (V × V) × V => ((fun p : V × V × V => ENNReal.ofReal
      ((2 / (Real.pi * ε.1)) ^ ((Module.finrank ℝ V : ℝ) / 2) *
        Real.exp (-‖p.1 - p.2.1‖ ^ 2 / ε.1) * Real.exp (-‖p.2.2 - p.2.1‖ ^ 2 / ε.1))) * F) (p.1.2, p.1.1, p.2))
    (by fun_prop)))]
  refine lintegral_congr fun x => ?_
  rw [lintegral_prod _ (Measurable.aemeasurable (by fun_prop))]

end joint

/-- the total weight at `z` -/
def midMass (ε : Coeff) (q : PTwo V) (f : V → ℝ) (z : V) : ℝ≥0∞ := ∫⁻ x, midWeight ε z x ∂selfFactor ε q f

theorem measurable_midMass (ε : Coeff) (q : PTwo V) (f : V → ℝ) : Measurable (midMass ε q f) :=
  Measurable.lintegral_prod_right' (f := fun p : V × V => midWeight ε p.1 p.2) (by fun_prop)

theorem measurable_midWeight_div (ε : Coeff) (q : PTwo V) (f : V → ℝ) :
    Measurable (Function.uncurry fun z x : V => (midMass ε q f z)⁻¹ * midWeight ε z x) :=
  ((measurable_midMass ε q f).inv.comp measurable_fst).mul (measurable_midWeight ε)

/-- the common conditional law of `X` and `X'` given `Z = z`, proportional to `e^{-|x-z|²/ε} σ_q(dx)` -/
def midRow (ε : Coeff) (q : PTwo V) (f : V → ℝ) : Kernel V V :=
  Kernel.withDensity (Kernel.const V (selfFactor ε q f)) fun z x => (midMass ε q f z)⁻¹ * midWeight ε z x

theorem lintegral_midRow (z : V) {F : V → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂midRow ε q f z = (midMass ε q f z)⁻¹ * ∫⁻ x, midWeight ε z x * F x ∂selfFactor ε q f := by
  have h1 : Measurable fun x => midWeight ε z x := by unfold midWeight; fun_prop
  rw [midRow, Kernel.withDensity_apply _ (measurable_midWeight_div ε q f), Kernel.const_apply,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF, ← lintegral_const_mul _ (by fun_prop)]
  simp only [Pi.mul_apply, mul_assoc]

instance : IsFiniteKernel (midRow ε q f) := ⟨1, ENNReal.one_lt_top, fun z => by
  rw [← lintegral_one, lintegral_midRow z measurable_const]
  simp [midMass, ENNReal.inv_mul_le_one]⟩

section cond
variable (h : IsDualPair ε q q f f)
include h

theorem IsDualPair.midMass_ne_zero (z : V) : midMass ε q f z ≠ 0 := by
  intro h0
  have h1 : Measurable fun x => midWeight ε z x := by unfold midWeight; fun_prop
  rw [midMass, lintegral_eq_zero_iff h1] at h0
  have h2 : selfFactor ε q f = 0 := by
    rw [← ae_eq_bot, ← Filter.eventually_false_iff_eq_bot]
    filter_upwards [h0] with x hx
    exact absurd (ENNReal.ofReal_eq_zero.1 hx) (Real.exp_pos _).not_ge
  have h3 := h.lintegral_optimalPlan (F := fun _ => 1) measurable_const
  rw [h2] at h3
  simp at h3

theorem IsDualPair.lintegral_midMass_sq : ∫⁻ z, midConst V ε * midMass ε q f z ^ 2 = 1 := by
  have h1 := h.lintegral_midSpace (F := fun _ => 1) measurable_const
  simp only [lintegral_const, measure_univ, mul_one] at h1
  rw [h1]
  refine lintegral_congr fun z => ?_
  have h2 : Measurable fun x => midWeight ε z x := by unfold midWeight; fun_prop
  have h3 (x : V) : ∫⁻ x', midConst V ε * (midWeight ε z x * midWeight ε z x') ∂selfFactor ε q f =
      midConst V ε * (midWeight ε z x * midMass ε q f z) := by
    rw [lintegral_const_mul _ (h2.const_mul _), lintegral_const_mul _ h2, midMass]
  simp only [h3]
  rw [lintegral_const_mul _ (h2.mul_const _), lintegral_mul_const _ h2, sq]
  rfl

theorem IsDualPair.ae_midMass_ne_top : ∀ᵐ z, midMass ε q f z ≠ ⊤ := by
  have hε := ε.2
  have h1 : midConst V ε ≠ 0 := by
    unfold midConst; simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  filter_upwards [ae_lt_top (((measurable_midMass ε q f).pow_const 2).const_mul _)
    (by rw [h.lintegral_midMass_sq]; exact ENNReal.one_ne_top)] with z hz h2
  rw [h2] at hz
  simp [ENNReal.mul_top h1] at hz

/-- integrals against the joint law through the conditional laws given `Z` -/
theorem IsDualPair.lintegral_midSpace_eq_midRow {F : V × V × V → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F (smoothMidpoint ε w, w.1.1, w.1.2) ∂midSpace ε q = ∫⁻ z, midConst V ε * midMass ε q f z ^ 2 *
      ∫⁻ x, ∫⁻ x', F (z, x, x') ∂midRow ε q f z ∂midRow ε q f z := by
  rw [h.lintegral_midSpace hF]
  refine lintegral_congr_ae ?_
  filter_upwards [h.ae_midMass_ne_top] with z hz
  have hz0 := h.midMass_ne_zero z
  have hw : Measurable fun x => midWeight ε z x := by unfold midWeight; fun_prop
  have hm : Measurable fun x => ∫⁻ x', F (z, x, x') ∂midRow ε q f z :=
    Measurable.lintegral_prod_right' (f := fun p : V × V => F (z, p.1, p.2)) (by fun_prop)
  have hm' : Measurable fun x => ∫⁻ x', midWeight ε z x' * F (z, x, x') ∂selfFactor ε q f :=
    Measurable.lintegral_prod_right' (f := fun p : V × V => midWeight ε z p.2 * F (z, p.1, p.2))
      ((hw.comp measurable_snd).mul (by fun_prop))
  rw [lintegral_midRow z hm]
  have e1 (x : V) : ∫⁻ x', F (z, x, x') ∂midRow ε q f z =
      (midMass ε q f z)⁻¹ * ∫⁻ x', midWeight ε z x' * F (z, x, x') ∂selfFactor ε q f :=
    lintegral_midRow z (by fun_prop)
  have e2 (x : V) : ∫⁻ x', midConst V ε * (midWeight ε z x * midWeight ε z x') * F (z, x, x') ∂selfFactor ε q f =
      midConst V ε * (midWeight ε z x * ∫⁻ x', midWeight ε z x' * F (z, x, x') ∂selfFactor ε q f) := by
    rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
    simp only [mul_assoc]
  simp only [e1, e2]
  rw [lintegral_const_mul _ (by fun_prop)]
  simp only [mul_left_comm (midWeight ε z _) (midMass ε q f z)⁻¹]
  rw [lintegral_const_mul _ (by fun_prop)]
  set A := ∫⁻ x, midWeight ε z x * ∫⁻ x', midWeight ε z x' * F (z, x, x') ∂selfFactor ε q f ∂selfFactor ε q f
  set S := midMass ε q f z
  calc _ = midConst V ε * ((S * S⁻¹) * (S * S⁻¹) * A) := by rw [ENNReal.mul_inv_cancel hz0 hz]; ring
    _ = _ := by ring

theorem IsDualPair.midRow_univ {z : V} (hz : midMass ε q f z ≠ ⊤) : midRow ε q f z univ = 1 := by
  rw [← lintegral_one, lintegral_midRow z measurable_const]
  simpa [midMass] using ENNReal.inv_mul_cancel (h.midMass_ne_zero z) hz

/-- the law of `Z` has the density `(2/(πε))^{d/2} (∫ e^{-|x-z|²/ε} dσ_q)²` -/
theorem IsDualPair.map_mid : (midSpace ε q).map (smoothMidpoint ε) =
    volume.withDensity fun z => midConst V ε * midMass ε q f z ^ 2 := by
  have hS := ((measurable_midMass ε q f).pow_const 2).const_mul (midConst V ε)
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ hS hF]
  refine (h.lintegral_midSpace_eq_midRow (F := fun p => F p.1) (by fun_prop)).trans (lintegral_congr_ae ?_)
  filter_upwards [h.ae_midMass_ne_top] with z hz
  simp [h.midRow_univ hz]

/-- the joint law of `(Z, (X, X'))` is disintegrated by `midRow ⊗ midRow` -/
theorem IsDualPair.map_mid_pair : (midSpace ε q).map (fun w => (smoothMidpoint ε w, w.1.1, w.1.2)) =
    (midSpace ε q).map (smoothMidpoint ε) ⊗ₘ (midRow ε q f ×ₖ midRow ε q f) := by
  have hS := ((measurable_midMass ε q f).pow_const 2).const_mul (midConst V ε)
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF (by fun_prop), h.lintegral_midSpace_eq_midRow hF, Measure.lintegral_compProd hF,
    h.map_mid, lintegral_withDensity_eq_lintegral_mul _ hS hF.lintegral_kernel_prod_right']
  refine lintegral_congr fun z => ?_
  rw [Pi.mul_apply, Kernel.prod_apply, lintegral_prod _ (Measurable.aemeasurable (by fun_prop))]

/-- `X` and `X'` have the same conditional law given `Z` -/
theorem IsDualPair.condDistrib_midpoint :
    condDistrib (fun w : (V × V) × V => w.1.1) (smoothMidpoint ε) (midSpace ε q)
        =ᵐ[(midSpace ε q).map (smoothMidpoint ε)] midRow ε q f ∧
      condDistrib (fun w : (V × V) × V => w.1.2) (smoothMidpoint ε) (midSpace ε q)
        =ᵐ[(midSpace ε q).map (smoothMidpoint ε)] midRow ε q f := by
  have hS := ((measurable_midMass ε q f).pow_const 2).const_mul (midConst V ε)
  have key {F : V × V → ℝ≥0∞} (hF : Measurable F) :
      ∫⁻ p, F p ∂((midSpace ε q).map (smoothMidpoint ε) ⊗ₘ midRow ε q f) =
        ∫⁻ z, midConst V ε * midMass ε q f z ^ 2 * ∫⁻ x, F (z, x) ∂midRow ε q f z := by
    rw [Measure.lintegral_compProd hF, h.map_mid,
      lintegral_withDensity_eq_lintegral_mul _ hS hF.lintegral_kernel_prod_right']
    rfl
  constructor <;> refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (by fun_prop) (by fun_prop)
    (Measure.ext_of_lintegral _ fun F hF => ?_) <;> rw [lintegral_map hF (by fun_prop), key hF]
  · refine (h.lintegral_midSpace_eq_midRow (F := fun p => F (p.1, p.2.1)) (by fun_prop)).trans
      (lintegral_congr_ae ?_)
    filter_upwards [h.ae_midMass_ne_top] with z hz
    simp [h.midRow_univ hz]
  · refine (h.lintegral_midSpace_eq_midRow (F := fun p => F (p.1, p.2.2)) (by fun_prop)).trans
      (lintegral_congr_ae ?_)
    filter_upwards [h.ae_midMass_ne_top] with z hz
    simp [h.midRow_univ hz]

end cond

/-- **`X` and `X'` are conditionally independent given `Z`, with the same conditional law** -/
theorem condIndep_midpoint (ε : Coeff) (q : PTwo V) :
    CondIndepFun (MeasurableSpace.comap (smoothMidpoint ε) inferInstance) (measurable_smoothMidpoint ε).comap_le
      (fun w : (V × V) × V => w.1.1) (fun w => w.1.2) (midSpace ε q) ∧
    condDistrib (fun w : (V × V) × V => w.1.1) (smoothMidpoint ε) (midSpace ε q) =ᵐ[(midSpace ε q).map (smoothMidpoint ε)]
      condDistrib (fun w : (V × V) × V => w.1.2) (smoothMidpoint ε) (midSpace ε q) := by
  obtain ⟨f, h⟩ := exists_isDualPair_self ε q
  obtain ⟨h1, h2⟩ := h.condDistrib_midpoint
  refine ⟨?_, h1.trans h2.symm⟩
  rw [condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib (by fun_prop) (by fun_prop) (by fun_prop),
    h.map_mid_pair, ← Measure.compProd_eq_comp_prod]
  refine Measure.compProd_congr ?_
  filter_upwards [h1, h2] with z h3 h4
  rw [Kernel.prod_apply, Kernel.prod_apply, h3, h4]

end SGF
