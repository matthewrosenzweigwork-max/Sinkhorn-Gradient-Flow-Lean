module
public import SinkhornGradientFlow.Linear.SelfKernel
public import SinkhornGradientFlow.Linear.Laplace
public import SinkhornGradientFlow.DefsB.Thms

/-! # Averages of square-integrable functions over the self plan (l. 5134–5175)

`avg u` is the smooth version of `P u`. The formula for its gradient and the two inequalities that give the strict contraction of `P` on
functions of mean zero. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {m : ℝ} {u : V → ℝ}

/-- `(P u)(x) = ∫ ℓ(x,y) u(y) dp(y)` -/
def avg (ε : Coeff) (p : PTwo V) (u : V → ℝ) (x : V) : ℝ := ∫ y, kern ε p x y * u y ∂p.meas

theorem avg_eq_integral_rowLaw (u : V → ℝ) (x : V) : avg ε p u x = ∫ y, u y ∂(rowLaw ε p (selfPot ε p) x) :=
  (integral_rowLaw_selfPot ε p u x).symm

/-- the average of the statement, for any pair of potentials -/
theorem rowAverage_eq_avg {f g : V → ℝ} (h : IsDualPair ε p p f g) (u : V → ℝ) : rowAverage ε p g u = avg ε p u := by
  funext x
  rw [avg_eq_integral_rowLaw, rowAverage, h.rowLaw_eq (isDualPair_selfPot ε p) x]

theorem avg_congr {u u' : V → ℝ} (h : u =ᵐ[p.meas] u') : avg ε p u = avg ε p u' :=
  funext fun x => integral_congr_ae (h.mono fun y hy => by simp only [hy])

theorem memLp_exp_norm (hG : HasGaussianMoment p.meas) (r : ℝ) : MemLp (fun y => Real.exp (r * ‖y‖)) 2 p.meas := by
  obtain ⟨b, hb, h⟩ := hG
  refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
  have h1 := integrable_exp_inner_add hb h 0 (2 * r)
  refine h1.congr (ae_of_all _ fun y => ?_)
  simp only [inner_zero_left, zero_add, ← Real.exp_nat_mul]
  congr 1; push_cast; ring

/-- the weight in the Laplace transform -/
def wt (ε : Coeff) (p : PTwo V) (u : V → ℝ) (y : V) : ℝ := Real.exp (-selfPot ε p y / ε.1) * u y

theorem exp_neg_selfPot_le (y : V) :
    Real.exp (-selfPot ε p y / ε.1) ≤ Real.exp (-selfPot ε p 0 / ε.1) * Real.exp (‖condMean ε p p 0‖ / ε.1 * ‖y‖) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 := inner_condMean_le_selfPot ε p 0 y
  rw [sub_zero] at h1
  have h2 := (abs_le.1 (abs_real_inner_le_norm y (condMean ε p p 0))).1
  have h3 : -selfPot ε p y ≤ -selfPot ε p 0 + ‖condMean ε p p 0‖ * ‖y‖ := by linarith
  refine (div_le_div_of_nonneg_right h3 ε.2.le).trans_eq (by ring)

theorem aestronglyMeasurable_wt (hu : MemLp u 2 p.meas) : AEStronglyMeasurable (wt ε p u) p.meas :=
  AEStronglyMeasurable.mul (by have := continuous_selfPot ε p; fun_prop) hu.aestronglyMeasurable

theorem exp_moments_wt (hG : HasGaussianMoment p.meas) (hu : MemLp u 2 p.meas) (r : ℝ) :
    Integrable (fun y => Real.exp (r * ‖y‖) * ‖wt ε p u y‖) p.meas := by
  have h1 := ((memLp_exp_norm hG (r + ‖condMean ε p p 0‖ / ε.1)).integrable_mul hu.norm).const_mul (Real.exp (-selfPot ε p 0 / ε.1))
  refine h1.mono' (AEStronglyMeasurable.mul (by fun_prop) (aestronglyMeasurable_wt hu).norm) (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity), wt, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (exp_neg_selfPot_le (ε := ε) (p := p) y) (norm_nonneg (u y)))
    (Real.exp_pos (r * ‖y‖)).le
  refine h2.trans_eq ?_
  simp only [Pi.mul_apply]
  rw [add_mul, Real.exp_add]; ring

theorem kern_mul_eq (x y : V) (c : ℝ) :
    kern ε p x y * c = (Real.exp (selfPot ε p x / ε.1))⁻¹ * (Real.exp ⟪(ε.1)⁻¹ • x, y⟫ * (Real.exp (-selfPot ε p y / ε.1) * c)) := by
  rw [kern_eq, real_inner_smul_left, mul_assoc]
  congr 1
  rw [← mul_assoc, ← Real.exp_add]
  congr 2; ring

theorem avg_eq (u : V → ℝ) (x : V) :
    avg ε p u x = (Real.exp (selfPot ε p x / ε.1))⁻¹ * ∫ y, Real.exp ⟪(ε.1)⁻¹ • x, y⟫ • wt ε p u y ∂p.meas := by
  simp only [avg, kern_mul_eq, integral_const_mul, wt, smul_eq_mul]

theorem integrable_kern_mul (hG : HasGaussianMoment p.meas) (hu : MemLp u 2 p.meas) (x : V) :
    Integrable (fun y => kern ε p x y * u y) p.meas := by
  simp only [kern_mul_eq]
  exact (integrable_exp_inner_smul (aestronglyMeasurable_wt hu) (exp_moments_wt hG hu) _).const_mul _

theorem contDiff_avg (hG : HasGaussianMoment p.meas) (hu : MemLp u 2 p.meas) : ContDiff ℝ ∞ (avg ε p u) := by
  rw [show avg ε p u = _ from funext (avg_eq u)]
  have h1 := (contDiff_exp_weight (aestronglyMeasurable_wt (ε := ε) hu) (exp_moments_wt hG hu)).comp (contDiff_const_smul (𝕜 := ℝ) (n := ∞) (ε.1)⁻¹)
  have h2 : ContDiff ℝ ∞ fun x => (Real.exp (selfPot ε p x / ε.1))⁻¹ :=
    (((contDiff_selfPot ε p).div_const _).exp).inv fun x => (Real.exp_pos _).ne'
  exact h2.mul h1

/-- the derivative of the average -/
theorem fderiv_avg (hG : HasGaussianMoment p.meas) (hu : MemLp u 2 p.meas) (x v : V) :
    Integrable (fun y => kern ε p x y * (u y * ⟪y, v⟫)) p.meas ∧
    fderiv ℝ (avg ε p u) x v = (ε.1)⁻¹ * (∫ y, kern ε p x y * (u y * ⟪y, v⟫) ∂p.meas - avg ε p u x * ⟪condMean ε p p x, v⟫) := by
  have hwm := aestronglyMeasurable_wt (ε := ε) hu
  have hw := exp_moments_wt (ε := ε) hG hu
  obtain ⟨hs, h1⟩ := exp_moments_smulRight hwm hw
  have h2 := hasFDerivAt_exp_weight hwm hw ((ε.1)⁻¹ • x)
  have i2 := integrable_exp_inner_smul hs h1 ((ε.1)⁻¹ • x)
  have h3 := h2.comp x ((hasFDerivAt_id x).const_smul (ε.1)⁻¹)
  have h4 : HasFDerivAt (fun x => (Real.exp (selfPot ε p x / ε.1))⁻¹)
      ((-(Real.exp (selfPot ε p x / ε.1))⁻¹ * (ε.1)⁻¹) • innerSL ℝ (condMean ε p p x)) x := by
    have := ((hasFDerivAt_selfPot ε p x).mul_const (-(ε.1)⁻¹)).exp
    have e : (fun x => (Real.exp (selfPot ε p x / ε.1))⁻¹) = fun x => Real.exp (selfPot ε p x * -(ε.1)⁻¹) := by
      funext x; rw [← Real.exp_neg]; congr 1; ring
    rw [e, ← Real.exp_neg, show -(selfPot ε p x / ε.1) = selfPot ε p x * -(ε.1)⁻¹ by ring]
    refine this.congr_fderiv ?_
    rw [smul_smul]; congr 1; ring
  have h5 := h4.mul h3
  have i3 := (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp i2
  have e3 : ∀ y, kern ε p x y * (u y * ⟪y, v⟫) = (Real.exp (selfPot ε p x / ε.1))⁻¹ *
      (ContinuousLinearMap.apply ℝ ℝ v) (Real.exp ⟪(ε.1)⁻¹ • x, y⟫ • (innerSL ℝ y).smulRight (wt ε p u y)) := fun y => by
    rw [kern_mul_eq]
    simp only [ContinuousLinearMap.apply_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, wt]
    ring
  refine ⟨by simp only [e3]; exact i3.const_mul _, ?_⟩
  have h6 : HasFDerivAt (avg ε p u) _ x := h5.congr_of_eventuallyEq (Eventually.of_forall fun x => avg_eq u x)
  rw [h6.fderiv, avg_eq]
  simp only [e3, integral_const_mul]
  rw [ContinuousLinearMap.integral_comp_comm _ i2]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, innerSL_apply_apply, smul_eq_mul,
    Function.comp_apply, map_smul, ContinuousLinearMap.id_apply]
  ring

theorem gradient_avg_inner (hG : HasGaussianMoment p.meas) (hu : MemLp u 2 p.meas) (x v : V) :
    ⟪gradient (avg ε p u) x, v⟫ =
      (ε.1)⁻¹ * (∫ y, kern ε p x y * (u y * ⟪y, v⟫) ∂p.meas - avg ε p u x * ⟪condMean ε p p x, v⟫) := by
  rw [← (fderiv_avg hG hu x v).2, gradient, InnerProductSpace.toDual_symm_apply]

/-! ### integration against the target -/

theorem lintegral_lintegral_kern {F : V → ℝ≥0∞} (hF : AEMeasurable F p.meas) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (kern ε p x y) * F y ∂p.meas ∂p.meas = ∫⁻ y, F y ∂p.meas := by
  have hk : Measurable fun z : V × V => ENNReal.ofReal (kern ε p z.1 z.2) := (continuous_kern ε p).measurable.ennreal_ofReal
  rw [lintegral_lintegral_swap (hk.aemeasurable.mul (hF.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))]
  refine lintegral_congr fun y => ?_
  have hky : Measurable fun x => ENNReal.ofReal (kern ε p x y) := by simp only [kern_comm ε p _ y]; fun_prop
  rw [lintegral_mul_const _ hky]
  have h1 : ∫⁻ x, ENNReal.ofReal (kern ε p x y) ∂p.meas = 1 := by
    simp only [kern_comm ε p _ y]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_kern ε p y) (ae_of_all _ fun x => (kern_pos ε p y x).le), integral_kern,
      ENNReal.ofReal_one]
  rw [h1, one_mul]

/-- integrable functions stay integrable under the average, with the same integral -/
theorem integrable_prod_kern_mul {F : V → ℝ} (hF : Integrable F p.meas) :
    Integrable (fun z : V × V => kern ε p z.1 z.2 * F z.2) (p.meas.prod p.meas) := by
  have hk : Continuous fun z : V × V => kern ε p z.1 z.2 := continuous_kern ε p
  have hFm : AEStronglyMeasurable (fun z : V × V => F z.2) (p.meas.prod p.meas) := hF.1.comp_snd
  refine ⟨hk.aestronglyMeasurable.mul hFm, ?_⟩
  have hfm : AEStronglyMeasurable (fun z : V × V => kern ε p z.1 z.2 * F z.2) (p.meas.prod p.meas) := hk.aestronglyMeasurable.mul hFm
  rw [HasFiniteIntegral, lintegral_prod _ hfm.enorm]
  have h1 := lintegral_lintegral_kern (ε := ε) (p := p) hF.1.enorm
  have e : ∀ x y, ‖kern ε p x y * F y‖ₑ = ENNReal.ofReal (kern ε p x y) * ‖F y‖ₑ := fun x y => by
    rw [enorm_mul, Real.enorm_of_nonneg (kern_pos ε p x y).le]
  simp only [e]
  rw [h1]; exact hF.2

theorem integral_avg {F : V → ℝ} (hF : Integrable F p.meas) :
    Integrable (avg ε p F) p.meas ∧ ∫ x, avg ε p F x ∂p.meas = ∫ x, F x ∂p.meas := by
  have h := integrable_prod_kern_mul (ε := ε) hF
  refine ⟨h.integral_prod_left, ?_⟩
  change ∫ x, ∫ y, kern ε p x y * F y ∂p.meas ∂p.meas = _
  rw [integral_integral_swap h]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  rw [integral_mul_const]
  simp only [kern_comm ε p _ y]
  rw [integral_kern, one_mul]

/-- `|∇(P u)(x)|² ≤ (m ε²)⁻¹ (P(u²)(x) - (P u)(x)²)` -/
theorem norm_gradient_avg_sq_le (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hG : HasGaussianMoment p.meas) (hu : MemLp u 2 p.meas) {x : V}
    (hx : Integrable (fun y => kern ε p x y * u y ^ 2) p.meas) :
    (avg ε p u x) ^ 2 + m * ε.1 ^ 2 * ‖gradient (avg ε p u) x‖ ^ 2 ≤ avg ε p (fun y => u y ^ 2) x := by
  have hε := ε.2
  have h := isDualPair_selfPot ε p
  have hP := isProbabilityMeasure_rowLaw_selfPot ε p x
  set v := gradient (avg ε p u) x with hv
  set R := rowLaw ε p (selfPot ε p) x with hR
  set B := condMean ε p p x with hB
  set c := avg ε p u x with hc
  have hac : R ≪ p.meas := by rw [hR, rowLaw_selfPot]; exact withDensity_absolutelyContinuous _ _
  have i1 : MemLp u 2 R := (memLp_two_iff_integrable_sq (hu.aestronglyMeasurable.mono_ac hac)).2 ((integrable_rowLaw_selfPot_iff ε p x).2 (by simpa using hx))
  have i0 : MemLp (fun y : V => y) 2 R := h.memLp_id_rowLaw (.inr rfl) x
  have i2 : MemLp (fun y : V => ⟪v, y⟫) 2 R := i0.const_inner v
  -- the pairing of `u` with the linear function
  have e1 : ∫ y, u y * ⟪v, y⟫ ∂R = ε.1 * ‖v‖ ^ 2 + c * ⟪v, B⟫ := by
    have h1 := gradient_avg_inner (ε := ε) hG hu x v
    rw [← hv, real_inner_self_eq_norm_sq, ← hc, ← hB] at h1
    have h2 : ∫ y, u y * ⟪v, y⟫ ∂R = ∫ y, kern ε p x y * (u y * ⟪y, v⟫) ∂p.meas := by
      rw [hR, integral_rowLaw_selfPot]
      simp only [smul_eq_mul, real_inner_comm]
    rw [h2, h1, real_inner_comm B v]; field_simp; ring
  have e2 : ∫ y, ⟪v, y⟫ ∂R = ⟪v, B⟫ := by
    rw [integral_inner (i0.integrable (by norm_num)), hB, h.condMean_eq]
  have e3 : ∫ y, u y ∂R = c := by rw [hc, avg_eq_integral_rowLaw]
  have hv2 : ∫ y, ⟪v, y⟫ ^ 2 ∂R ≤ ‖v‖ ^ 2 / m + ⟪v, B⟫ ^ 2 := by
    have h1 := h.variance_inner_rowLaw_cross_le hp hm x v
    rw [variance_eq_sub i2] at h1
    simp only [Pi.pow_apply] at h1
    rw [e2] at h1
    linarith
  -- the square of `(u - c) - ε m (⟨v,y⟩ - ⟨v,B⟩)`
  set s := ε.1 * m with hs
  have j1 : Integrable (fun y => u y ^ 2) R := i1.integrable_sq
  have j2 : Integrable (fun y => ⟪v, y⟫ ^ 2) R := i2.integrable_sq
  have j3 : Integrable (fun y => u y * ⟪v, y⟫) R := i1.integrable_mul i2
  have j4 : Integrable u R := i1.integrable (by norm_num)
  have j5 : Integrable (fun y : V => ⟪v, y⟫) R := i2.integrable (by norm_num)
  have h3 : 0 ≤ ∫ y, (u y - c - s * (⟪v, y⟫ - ⟪v, B⟫)) ^ 2 ∂R := integral_nonneg fun y => sq_nonneg _
  have e4 : ∀ y, (u y - c - s * (⟪v, y⟫ - ⟪v, B⟫)) ^ 2 = u y ^ 2 + s ^ 2 * ⟪v, y⟫ ^ 2 + (-2 * s) * (u y * ⟪v, y⟫) +
      (2 * (s * ⟪v, B⟫ - c)) * u y + (-2 * s * (s * ⟪v, B⟫ - c)) * ⟪v, y⟫ + (s * ⟪v, B⟫ - c) ^ 2 := fun y => by ring
  simp only [e4] at h3
  rw [integral_add ((((j1.fun_add (j2.const_mul _)).fun_add (j3.const_mul _)).fun_add (j4.const_mul _)).fun_add (j5.const_mul _))
      (integrable_const _),
    integral_add (((j1.fun_add (j2.const_mul _)).fun_add (j3.const_mul _)).fun_add (j4.const_mul _)) (j5.const_mul _),
    integral_add ((j1.fun_add (j2.const_mul _)).fun_add (j3.const_mul _)) (j4.const_mul _),
    integral_add (j1.fun_add (j2.const_mul _)) (j3.const_mul _), integral_add j1 (j2.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, e1, e2, e3] at h3
  simp only [integral_const, probReal_univ, one_smul] at h3
  have e5 : avg ε p (fun y => u y ^ 2) x = ∫ y, u y ^ 2 ∂R := avg_eq_integral_rowLaw _ _
  rw [e5]
  have h4 := mul_le_mul_of_nonneg_left hv2 (sq_nonneg s)
  have e6 : s ^ 2 * (‖v‖ ^ 2 / m + ⟪v, B⟫ ^ 2) = m * ε.1 ^ 2 * ‖v‖ ^ 2 + s ^ 2 * ⟪v, B⟫ ^ 2 := by rw [hs]; field_simp
  rw [e6] at h4
  have e7 : s * (ε.1 * ‖v‖ ^ 2) = m * ε.1 ^ 2 * ‖v‖ ^ 2 := by rw [hs]; ring
  nlinarith

end SGF.Lin
