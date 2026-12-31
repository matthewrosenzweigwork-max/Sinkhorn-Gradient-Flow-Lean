module
public import SinkhornGradientFlow.GaussianTarget.Midpoint
import SinkhornGradientFlow.Plans.OptimalPlanSpec

/-! # The second moments of the conditional mean at the smoothed midpoint

The displays after (midjoint) and (self-square) of the manuscript (lines 3957-3972), in an arbitrary direction `e`.
The manuscript takes the coordinate directions. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {q : PTwo V}

/-- `w_e(Z) = E[⟨X,e⟩ | Z]` -/
def midMean (ε : Coeff) (q : PTwo V) (e : V) : (V × V) × V → ℝ :=
  (midSpace ε q)[fun w => ⟪w.1.1, e⟫ | MeasurableSpace.comap (smoothMidpoint ε) inferInstance]

/-! ### moments of a coupling and of the standard Gaussian -/

theorem memLp_inner_stdGaussian (e : V) : MemLp (fun g => ⟪g, e⟫) 2 (stdGaussian V) :=
  (IsGaussian.memLp_two_id (μ := stdGaussian V)).inner_const e

theorem integral_inner_stdGaussian (e : V) : ∫ g, ⟪g, e⟫ ∂stdGaussian V = 0 := by
  have := integral_strongDual_stdGaussian (innerSL ℝ e)
  simpa only [innerSL_apply_apply, real_inner_comm] using this

theorem integral_inner_sq_stdGaussian (e : V) : ∫ g, ⟪g, e⟫ ^ 2 ∂stdGaussian V = ‖e‖ ^ 2 := by
  have h1 := variance_dual_stdGaussian (innerSL ℝ e)
  have h2 : ⇑(innerSL ℝ e) = fun g : V => ⟪g, e⟫ := by
    funext g; rw [innerSL_apply_apply, real_inner_comm]
  rw [h2, variance_of_integral_eq_zero (memLp_inner_stdGaussian e).aestronglyMeasurable.aemeasurable
    (integral_inner_stdGaussian e)] at h1
  rw [h1, innerSL_apply_norm]

theorem memLp_inner_fst {p : PTwo V} {π : Measure (V × V)} (h : IsCoupling π q.meas p.meas) (e : V) :
    MemLp (fun z : V × V => ⟪z.1, e⟫) 2 π :=
  (q.memLp_id.inner_const e).comp_measurePreserving h.measurePreserving_fst

theorem memLp_inner_snd {p : PTwo V} {π : Measure (V × V)} (h : IsCoupling π q.meas p.meas) (e : V) :
    MemLp (fun z : V × V => ⟪z.2, e⟫) 2 π :=
  (p.memLp_id.inner_const e).comp_measurePreserving h.measurePreserving_snd

/-- the integral of a linear combination of three functions -/
theorem integral_comb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F G H : Ω → ℝ} (hF : Integrable F P)
    (hG : Integrable G P) (hH : Integrable H P) (a b c : ℝ) :
    Integrable (fun w => a * F w + b * G w + c * H w) P ∧
    ∫ w, (a * F w + b * G w + c * H w) ∂P = a * ∫ w, F w ∂P + b * ∫ w, G w ∂P + c * ∫ w, H w ∂P := by
  have h1 : Integrable (fun w => a * F w) P := hF.const_mul a
  have h2 : Integrable (fun w => b * G w) P := hG.const_mul b
  have h3 : Integrable (fun w => c * H w) P := hH.const_mul c
  have h4 : Integrable (fun w => a * F w + b * G w) P := h1.add h2
  exact ⟨h4.add h3, by rw [integral_add h4 h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_const_mul]⟩

section
variable (ε : Coeff) (q) (e : V)

theorem measurePreserving_pair : MeasurePreserving Prod.fst (midSpace ε q) (optimalPlan ε q q) :=
  measurePreserving_fst

theorem measurePreserving_noise : MeasurePreserving Prod.snd (midSpace ε q) (stdGaussian V) :=
  measurePreserving_snd

theorem memLp_midX : MemLp (fun w : (V × V) × V => ⟪w.1.1, e⟫) 2 (midSpace ε q) :=
  (memLp_inner_fst (isCoupling_optimalPlan ε q q) e).comp_measurePreserving (measurePreserving_pair q ε)

theorem memLp_midX' : MemLp (fun w : (V × V) × V => ⟪w.1.2, e⟫) 2 (midSpace ε q) :=
  (memLp_inner_snd (isCoupling_optimalPlan ε q q) e).comp_measurePreserving (measurePreserving_pair q ε)

theorem memLp_midG : MemLp (fun w : (V × V) × V => ⟪w.2, e⟫) 2 (midSpace ε q) :=
  (memLp_inner_stdGaussian e).comp_measurePreserving (measurePreserving_noise q ε)

theorem inner_smoothMidpoint (w : (V × V) × V) :
    ⟪smoothMidpoint ε w, e⟫ = 2⁻¹ * (⟪w.1.1, e⟫ + ⟪w.1.2, e⟫ + √ε.1 * ⟪w.2, e⟫) := by
  rw [smoothMidpoint, real_inner_smul_left, inner_add_left, inner_add_left, real_inner_smul_left]

theorem memLp_midZ : MemLp (fun w => ⟪smoothMidpoint ε w, e⟫) 2 (midSpace ε q) := by
  simp only [inner_smoothMidpoint]
  exact (((memLp_midX q ε e).add (memLp_midX' q ε e)).add ((memLp_midG q ε e).const_mul _)).const_mul _

theorem integral_midX_sq : ∫ w, ⟪w.1.1, e⟫ ^ 2 ∂midSpace ε q = ∫ x, ⟪x, e⟫ ^ 2 ∂q.meas := by
  rw [← (isCoupling_optimalPlan ε q q).integral_comp_fst (f := fun x => ⟪x, e⟫ ^ 2) (by fun_prop),
    ← (measurePreserving_pair q ε).map_eq, integral_map (by fun_prop) (by fun_prop)]

theorem integral_midX'_sq : ∫ w, ⟪w.1.2, e⟫ ^ 2 ∂midSpace ε q = ∫ x, ⟪x, e⟫ ^ 2 ∂q.meas := by
  rw [← (isCoupling_optimalPlan ε q q).integral_comp_snd (f := fun x => ⟪x, e⟫ ^ 2) (by fun_prop),
    ← (measurePreserving_pair q ε).map_eq, integral_map (by fun_prop) (by fun_prop)]

theorem integral_midX_mul : ∫ w, ⟪w.1.1, e⟫ * ⟪w.1.2, e⟫ ∂midSpace ε q =
    ∫ z, ⟪z.1, e⟫ * ⟪z.2, e⟫ ∂optimalPlan ε q q := by
  rw [← (measurePreserving_pair q ε).map_eq, integral_map (by fun_prop) (by fun_prop)]

theorem integral_mid_noise (F : V × V → ℝ) : ∫ w, F w.1 * ⟪w.2, e⟫ ∂midSpace ε q = 0 := by
  rw [midSpace, integral_prod_mul F fun g => ⟪g, e⟫, integral_inner_stdGaussian, mul_zero]

theorem integral_midG_sq : ∫ w, ⟪w.2, e⟫ ^ 2 ∂midSpace ε q = ‖e‖ ^ 2 := by
  rw [← integral_inner_sq_stdGaussian e, ← (measurePreserving_noise q ε).map_eq,
    integral_map (by fun_prop) (by fun_prop)]

/-- `E[X_e Z_e] = E[X_e² + X_e X'_e]/2` -/
theorem integral_midX_mul_midZ : ∫ w, ⟪w.1.1, e⟫ * ⟪smoothMidpoint ε w, e⟫ ∂midSpace ε q =
    2⁻¹ * (∫ x, ⟪x, e⟫ ^ 2 ∂q.meas + ∫ z, ⟪z.1, e⟫ * ⟪z.2, e⟫ ∂optimalPlan ε q q) := by
  have h1 := (memLp_midX q ε e).integrable_sq
  have h2 := (memLp_midX q ε e).integrable_mul (memLp_midX' q ε e)
  have h3 := (memLp_midX q ε e).integrable_mul (memLp_midG q ε e)
  refine (integral_congr_ae (ae_of_all _ fun w => ?_)).trans ((integral_comb h1 h2 h3 2⁻¹ 2⁻¹ (√ε.1 / 2)).2.trans ?_)
  · simp only [Pi.mul_apply, inner_smoothMidpoint]; ring
  · simp only [Pi.mul_apply]
    rw [integral_mid_noise q ε e fun z => ⟪z.1, e⟫, integral_midX_sq, integral_midX_mul]; ring

/-- `E Z_e² = E[X_e² + X_e X'_e]/2 + ε|e|²/4` -/
theorem integral_midZ_sq : ∫ w, ⟪smoothMidpoint ε w, e⟫ ^ 2 ∂midSpace ε q =
    2⁻¹ * (∫ x, ⟪x, e⟫ ^ 2 ∂q.meas + ∫ z, ⟪z.1, e⟫ * ⟪z.2, e⟫ ∂optimalPlan ε q q) + ε.1 / 4 * ‖e‖ ^ 2 := by
  have h1 := (memLp_midX q ε e).integrable_sq
  have h1' := (memLp_midX' q ε e).integrable_sq
  have h2 := (memLp_midX q ε e).integrable_mul (memLp_midX' q ε e)
  have h3 := (memLp_midX q ε e).integrable_mul (memLp_midG q ε e)
  have h3' := (memLp_midX' q ε e).integrable_mul (memLp_midG q ε e)
  have h5 := (memLp_midG q ε e).integrable_sq
  have k1 := integral_comb h1 h1' h2 4⁻¹ 4⁻¹ 2⁻¹
  have k2 := integral_comb h5 h3 h3' (ε.1 / 4) (√ε.1 / 2) (√ε.1 / 2)
  refine (integral_congr_ae (ae_of_all _ fun w => ?_)).trans ((integral_add k1.1 k2.1).trans ?_)
  · simp only [Pi.mul_apply, inner_smoothMidpoint]
    linear_combination ⟪w.2, e⟫ ^ 2 / 4 * Real.sq_sqrt ε.2.le
  · rw [k1.2, k2.2]
    simp only [Pi.mul_apply]
    rw [integral_mid_noise q ε e fun z => ⟪z.1, e⟫, integral_mid_noise q ε e fun z => ⟪z.2, e⟫, integral_midX_sq,
      integral_midX'_sq, integral_midX_mul, integral_midG_sq]
    ring

theorem memLp_midMean : MemLp (midMean ε q e) 2 (midSpace ε q) :=
  (memLp_midX q ε e).condExp (by norm_num)

/-- `E[w_e(Z) Z_e] = E[X_e Z_e]` -/
theorem integral_midMean_mul_midZ : ∫ w, midMean ε q e w * ⟪smoothMidpoint ε w, e⟫ ∂midSpace ε q =
    ∫ w, ⟪w.1.1, e⟫ * ⟪smoothMidpoint ε w, e⟫ ∂midSpace ε q := by
  have hm := (measurable_smoothMidpoint ε : Measurable (smoothMidpoint ε : (V × V) × V → V)).comap_le
  have hZ : StronglyMeasurable[MeasurableSpace.comap (smoothMidpoint ε) inferInstance]
      fun w : (V × V) × V => ⟪smoothMidpoint ε w, e⟫ := by
    have : Measurable[MeasurableSpace.comap (smoothMidpoint ε) inferInstance]
        fun w : (V × V) × V => ⟪smoothMidpoint ε w, e⟫ :=
      (measurable_id.inner_const (c := e)).comp (comap_measurable (smoothMidpoint ε))
    exact this.stronglyMeasurable
  have h1 := condExp_mul_of_stronglyMeasurable_right (μ := midSpace ε q) (f := fun w : (V × V) × V => ⟪w.1.1, e⟫) hZ
    ((memLp_midX q ε e).integrable_mul (memLp_midZ q ε e)) ((memLp_midX q ε e).integrable (by norm_num))
  rw [← integral_condExp hm (f := fun w : (V × V) × V => ⟪w.1.1, e⟫ * ⟪smoothMidpoint ε w, e⟫)]
  exact (integral_congr_ae h1).symm

/-- `E w_e(Z)² = E[X_e X'_e]` -/
theorem integral_midMean_sq : ∫ w, midMean ε q e w ^ 2 ∂midSpace ε q =
    ∫ z, ⟪z.1, e⟫ * ⟪z.2, e⟫ ∂optimalPlan ε q q := by
  obtain ⟨f, h⟩ := exists_isDualPair_self ε q
  set φ : V → ℝ := fun z => ∫ x, ⟪x, e⟫ ∂midRow ε q f z with hφ
  have hφm : StronglyMeasurable φ := (StronglyMeasurable.integral_kernel_prod_right' (κ := midRow ε q f)
    (f := fun p : V × V => ⟪p.2, e⟫) (by fun_prop))
  have hw : midMean ε q e =ᵐ[midSpace ε q] fun w => φ (smoothMidpoint ε w) := by
    have h1 := condExp_ae_eq_integral_condDistrib (μ := midSpace ε q) (measurable_smoothMidpoint ε)
      (Y := fun w : (V × V) × V => w.1.1) (f := fun x => ⟪x, e⟫) (by fun_prop) (by fun_prop)
      ((memLp_midX q ε e).integrable (by norm_num))
    refine h1.trans ?_
    filter_upwards [ae_of_ae_map (by fun_prop) h.condDistrib_midpoint.1] with w hw
    rw [hw]
  have hint : Integrable (fun p : V × V × V => ⟪p.2.1, e⟫ * ⟪p.2.2, e⟫)
      ((midSpace ε q).map fun w => (smoothMidpoint ε w, w.1.1, w.1.2)) := by
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    exact (memLp_midX q ε e).integrable_mul (memLp_midX' q ε e)
  rw [← integral_midX_mul]
  have h2 : ∫ w, ⟪w.1.1, e⟫ * ⟪w.1.2, e⟫ ∂midSpace ε q = ∫ p, ⟪p.2.1, e⟫ * ⟪p.2.2, e⟫
      ∂((midSpace ε q).map fun w => (smoothMidpoint ε w, w.1.1, w.1.2)) := by
    rw [integral_map (by fun_prop) (by fun_prop)]
  rw [h2, h.map_mid_pair]
  rw [h.map_mid_pair] at hint
  rw [Measure.integral_compProd hint, integral_map (by fun_prop) ?_]
  · refine integral_congr_ae ?_
    filter_upwards [hw] with w hw
    rw [hw, Kernel.prod_apply, integral_prod_mul (fun x => ⟪x, e⟫) fun x => ⟪x, e⟫, sq]
  · have : (fun z => ∫ p, ⟪p.1, e⟫ * ⟪p.2, e⟫ ∂(midRow ε q f ×ₖ midRow ε q f) z) = fun z => φ z * φ z := by
      funext z; rw [Kernel.prod_apply, integral_prod_mul (fun x => ⟪x, e⟫) fun x => ⟪x, e⟫]
    rw [this]; exact (hφm.mul hφm).aestronglyMeasurable

/-- **(self-square)**: for a unit vector `e` and `ρ ≠ 0`,
`ρ⁻¹ E|(1+ρ) w_e(Z) - 2ρ Z_e|² = (ρ + ρ⁻¹) E[X_e X'_e] - 2 E X_e² + ερ` -/
theorem self_square (he : ‖e‖ = 1) {ρ : ℝ} (hρ : ρ ≠ 0) :
    ρ⁻¹ * ∫ w, ((1 + ρ) * midMean ε q e w - 2 * ρ * ⟪smoothMidpoint ε w, e⟫) ^ 2 ∂midSpace ε q =
      (ρ + ρ⁻¹) * ∫ z, ⟪z.1, e⟫ * ⟪z.2, e⟫ ∂optimalPlan ε q q - 2 * ∫ x, ⟪x, e⟫ ^ 2 ∂q.meas + ε.1 * ρ := by
  have h1 := (memLp_midMean q ε e).integrable_sq
  have h2 := (memLp_midMean q ε e).integrable_mul (memLp_midZ q ε e)
  have h3 := (memLp_midZ q ε e).integrable_sq
  have key := (integral_comb h1 h2 h3 ((1 + ρ) ^ 2) (-(4 * ρ * (1 + ρ))) (4 * ρ ^ 2)).2
  have h4 : ∫ w, ((1 + ρ) * midMean ε q e w - 2 * ρ * ⟪smoothMidpoint ε w, e⟫) ^ 2 ∂midSpace ε q = _ :=
    (integral_congr_ae (ae_of_all _ fun w => by simp only [Pi.mul_apply]; ring)).trans key
  simp only [Pi.mul_apply] at h4
  rw [h4, integral_midMean_sq, integral_midMean_mul_midZ, integral_midX_mul_midZ, integral_midZ_sq, he]
  field_simp
  ring

end
end SGF
