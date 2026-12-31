module
public import SinkhornGradientFlow.Strict.RowPotential
public import SinkhornGradientFlow.Flow.RowCov

/-! # The self plan of the target, with regular potentials (l. 5121–5133)

`selfPot` is the everywhere defined, smooth version of the potential of the self plan and `kern` is the density of the self plan with
respect to the product. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- the regular potential of the self plan -/
def selfPot (ε : Coeff) (p : PTwo V) : V → ℝ := rowPotential ε p (exists_isDualPair_self ε p).choose

/-- the density of the self plan -/
def kern (ε : Coeff) (p : PTwo V) (x y : V) : ℝ := Real.exp ((⟪x, y⟫ - selfPot ε p x - selfPot ε p y) / ε.1)

variable (ε : Coeff) (p : PTwo V)

theorem selfPot_ae_eq : selfPot ε p =ᵐ[p.meas] (exists_isDualPair_self ε p).choose :=
  (exists_isDualPair_self ε p).choose_spec.rowPotential_ae_eq

theorem isDualPair_selfPot : IsDualPair ε p p (selfPot ε p) (selfPot ε p) := by
  have h := (exists_isDualPair_self ε p).choose_spec
  have hm : Measurable (selfPot ε p) := measurable_rowPotential ε p h.measurable_right
  refine h.congr hm hm 0 ?_ ?_
  · filter_upwards [selfPot_ae_eq ε p] with x hx; rw [hx, add_zero]
  · filter_upwards [selfPot_ae_eq ε p] with x hx; rw [hx, sub_zero]

theorem integrable_exp_selfPot (x : V) : Integrable (fun y => Real.exp ((⟪x, y⟫ - selfPot ε p y) / ε.1)) p.meas :=
  ((isDualPair_selfPot ε p).rowFinite (.inr rfl) x).1

theorem rowPotential_selfPot : rowPotential ε p (selfPot ε p) = selfPot ε p := by
  funext x
  have h : ∫ y, Real.exp ((⟪x, y⟫ - selfPot ε p y) / ε.1) ∂p.meas =
      ∫ y, Real.exp ((⟪x, y⟫ - (exists_isDualPair_self ε p).choose y) / ε.1) ∂p.meas :=
    integral_congr_ae ((selfPot_ae_eq ε p).mono fun y hy => by simp only [hy])
  rw [rowPotential, h]; rfl

theorem integral_exp_selfPot (x : V) :
    ∫ y, Real.exp ((⟪x, y⟫ - selfPot ε p y) / ε.1) ∂p.meas = Real.exp (selfPot ε p x / ε.1) := by
  have h := exp_rowPotential (integrable_exp_selfPot ε p x)
  rw [rowPotential_selfPot] at h
  exact h.symm

theorem hasFDerivAt_selfPot (x : V) : HasFDerivAt (selfPot ε p) (innerSL ℝ (condMean ε p p x)) x := by
  have h := (isDualPair_selfPot ε p).hasFDerivAt_rowPotential (.inr rfl) x
  rwa [rowPotential_selfPot] at h

theorem contDiff_selfMean : ContDiff ℝ ∞ (condMean ε p p) :=
  contDiffOn_univ.1 ((SGF.analyticOnNhd_condMean ε (.inr rfl)).contDiffOn uniqueDiffOn_univ)

theorem contDiff_selfPot : ContDiff ℝ ∞ (selfPot ε p) := by
  refine contDiff_infty_iff_fderiv.2 ⟨fun x => (hasFDerivAt_selfPot ε p x).differentiableAt, ?_⟩
  rw [show fderiv ℝ (selfPot ε p) = fun x => innerSL ℝ (condMean ε p p x) from funext fun x => (hasFDerivAt_selfPot ε p x).fderiv]
  exact (innerSL ℝ).contDiff.comp (contDiff_selfMean ε p)

@[fun_prop] theorem continuous_selfPot : Continuous (selfPot ε p) := (contDiff_selfPot ε p).continuous
@[fun_prop] theorem continuous_selfMean : Continuous (condMean ε p p) := (contDiff_selfMean ε p).continuous

/-- the potential is above its tangents -/
theorem inner_condMean_le_selfPot (x z : V) : ⟪z - x, condMean ε p p x⟫ ≤ selfPot ε p z - selfPot ε p x := by
  have h := (isDualPair_selfPot ε p).inner_condMean_le (.inr rfl) x z
  rwa [rowPotential_selfPot] at h

/-! ### the density -/

theorem kern_pos (x y : V) : 0 < kern ε p x y := Real.exp_pos _

theorem kern_comm (x y : V) : kern ε p x y = kern ε p y x := by
  rw [kern, kern, real_inner_comm]; congr 2; ring

@[fun_prop] theorem continuous_kern : Continuous fun z : V × V => kern ε p z.1 z.2 := by unfold kern; fun_prop

@[fun_prop] theorem continuous_kern_right (x : V) : Continuous (kern ε p x) :=
  (continuous_kern ε p).comp (by fun_prop : Continuous fun y => (x, y))

theorem kern_eq (x y : V) :
    kern ε p x y = (Real.exp (selfPot ε p x / ε.1))⁻¹ * Real.exp ((⟪x, y⟫ - selfPot ε p y) / ε.1) := by
  rw [kern, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring

theorem integrable_kern (x : V) : Integrable (kern ε p x) p.meas := by
  rw [show kern ε p x = _ from funext (kern_eq ε p x)]
  exact (integrable_exp_selfPot ε p x).const_mul _

theorem integral_kern (x : V) : ∫ y, kern ε p x y ∂p.meas = 1 := by
  simp only [kern_eq, integral_const_mul, integral_exp_selfPot]
  exact inv_mul_cancel₀ (Real.exp_pos _).ne'

theorem rowLaw_selfPot (x : V) : rowLaw ε p (selfPot ε p) x = p.meas.withDensity fun y => ENNReal.ofReal (kern ε p x y) := by
  rw [rowLaw, Measure.tilted, integral_exp_selfPot]
  congr with y
  rw [kern_eq, div_eq_inv_mul]

theorem integrable_rowLaw_selfPot_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : V → E} (x : V) :
    Integrable F (rowLaw ε p (selfPot ε p) x) ↔ Integrable (fun y => kern ε p x y • F y) p.meas := by
  rw [rowLaw_selfPot, integrable_withDensity_iff_integrable_smul' (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp [(kern_pos ε p x _).le]

theorem integral_rowLaw_selfPot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : V → E) (x : V) :
    ∫ y, F y ∂(rowLaw ε p (selfPot ε p) x) = ∫ y, kern ε p x y • F y ∂p.meas := by
  rw [rowLaw_selfPot, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp [(kern_pos ε p x _).le]

theorem isProbabilityMeasure_rowLaw_selfPot (x : V) : IsProbabilityMeasure (rowLaw ε p (selfPot ε p) x) :=
  (isDualPair_selfPot ε p).isProbabilityMeasure_rowLaw (.inr rfl) x

/-- the conditional mean -/
theorem integral_kern_smul_id (x : V) : ∫ y, kern ε p x y • y ∂p.meas = condMean ε p p x := by
  rw [(isDualPair_selfPot ε p).condMean_eq, integral_rowLaw_selfPot]

theorem integrable_kern_smul_id (x : V) : Integrable (fun y => kern ε p x y • y) p.meas :=
  (integrable_rowLaw_selfPot_iff ε p x).1 (((isDualPair_selfPot ε p).memLp_id_rowLaw (.inr rfl) x).integrable (by norm_num))

/-- the kernel is dominated by its values on the diagonal -/
theorem kern_sq_le (x y : V) : kern ε p x y ^ 2 ≤ kern ε p x x * kern ε p y y := by
  rw [kern, kern, kern, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, ← add_div, ← mul_div_assoc,
    div_le_div_iff_of_pos_right ε.2, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  push_cast
  have h := real_inner_le_norm x y
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- exponential growth of the kernel -/
theorem kern_le_exp (x y : V) : kern ε p x y ≤
    Real.exp ((‖x‖ * ‖y‖ + (‖x‖ + ‖y‖) * ‖condMean ε p p 0‖ - 2 * selfPot ε p 0) / ε.1) := by
  rw [kern, Real.exp_le_exp, div_le_div_iff_of_pos_right ε.2]
  have h1 := inner_condMean_le_selfPot ε p 0 x
  have h2 := inner_condMean_le_selfPot ε p 0 y
  rw [sub_zero] at h1 h2
  have h3 := (abs_le.1 (abs_real_inner_le_norm x (condMean ε p p 0))).1
  have h4 := (abs_le.1 (abs_real_inner_le_norm y (condMean ε p p 0))).1
  have h5 := real_inner_le_norm x y
  linarith

/-- the derivative of the kernel in either variable -/
theorem hasFDerivAt_kern_left (x y : V) :
    HasFDerivAt (fun x => kern ε p x y) ((kern ε p x y / ε.1) • innerSL ℝ (y - condMean ε p p x)) x := by
  have h1 : HasFDerivAt (fun x : V => ⟪x, y⟫) (innerSL ℝ y) x := by
    have : (fun x : V => ⟪x, y⟫) = innerSL ℝ y := funext fun x => real_inner_comm y x
    rw [this]; exact (innerSL ℝ y).hasFDerivAt
  have h2 := (((h1.sub (hasFDerivAt_selfPot ε p x)).sub_const (selfPot ε p y)).mul_const (ε.1)⁻¹).exp
  refine h2.congr_fderiv ?_
  rw [map_sub, smul_smul]; rfl

theorem hasFDerivAt_kern_right (x y : V) :
    HasFDerivAt (kern ε p x) ((kern ε p x y / ε.1) • innerSL ℝ (x - condMean ε p p y)) y := by
  have h := hasFDerivAt_kern_left ε p y x
  rw [kern_comm ε p y x] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun z => kern_comm ε p x z)

theorem contDiff_kern_right (x : V) : ContDiff ℝ ∞ (kern ε p x) := by
  have h := contDiff_selfPot ε p
  unfold kern
  exact (((contDiff_const.inner ℝ contDiff_id).sub contDiff_const).sub h).div_const _ |>.exp

end SGF.Lin
