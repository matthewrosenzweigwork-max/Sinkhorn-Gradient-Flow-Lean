module
public import SinkhornGradientFlow.Plans.RowLaw
import SinkhornGradientFlow.Plans.OptimalPlanSpec
import SinkhornGradientFlow.Plans.ConditionalMeanSpec

/-! # Second moments of an entropic plan through the conditional means

`E[X_e Y_e'] = ∫ x_e B_{q,p}(x)_e' dq(x)`, the plan with the two variables exchanged, the conditional expectation of `X`
given `Y`, and the average of the conditional variances. Used in (gibp) and in the first identity of Proposition 4.1 of
the manuscript (lines 3957-4028). -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q p : PTwo V} {f g : V → ℝ}

instance (ε : Coeff) (q ν : PTwo V) : IsProbabilityMeasure (optimalPlan ε q ν) :=
  (isCoupling_optimalPlan ε q ν).isProbabilityMeasure

theorem memLp_plan_fst {π : Measure (V × V)} (h : IsCoupling π q.meas p.meas) (e : V) :
    MemLp (fun z : V × V => ⟪z.1, e⟫) 2 π :=
  (q.memLp_id.inner_const e).comp_measurePreserving h.measurePreserving_fst

theorem memLp_plan_snd {π : Measure (V × V)} (h : IsCoupling π q.meas p.meas) (e : V) :
    MemLp (fun z : V × V => ⟪z.2, e⟫) 2 π :=
  (p.memLp_id.inner_const e).comp_measurePreserving h.measurePreserving_snd

/-- the plan with the variables exchanged -/
theorem map_swap_optimalPlan (ε : Coeff) (q p : PTwo V) :
    (optimalPlan ε q p).map Prod.swap = optimalPlan ε p q := by
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q p
  have h1 := h.measurable_density.ennreal_ofReal
  have h2 := h.swap.measurable_density.ennreal_ofReal
  rw [h.optimalPlan_eq, h.swap.optimalPlan_eq]
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hF' : Measurable fun z : V × V => F z.swap := hF.comp measurable_swap
  rw [lintegral_map hF measurable_swap, lintegral_withDensity_eq_lintegral_mul _ h1 hF',
    lintegral_withDensity_eq_lintegral_mul _ h2 hF, ← (Measure.measurePreserving_swap (μ := q.meas)
      (ν := p.meas)).lintegral_comp (h2.mul hF)]
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply, Prod.fst_swap, Prod.snd_swap]
  rw [real_inner_comm, sub_right_comm]

theorem memLp_inner_condMean (ε : Coeff) (q p : PTwo V) (e : V) :
    MemLp (fun x => ⟪condMean ε q p x, e⟫) 2 q.meas := (memLp_condMean ε q p).inner_const e

/-- `E[φ(X) Y_e] = ∫ φ(x) B_{q,p}(x)_e dq(x)` -/
theorem integral_mul_snd_optimalPlan (ε : Coeff) (q p : PTwo V) {φ : V → ℝ} (hφ : MemLp φ 2 q.meas) (e : V) :
    ∫ z, φ z.1 * ⟪z.2, e⟫ ∂optimalPlan ε q p = ∫ x, φ x * ⟪condMean ε q p x, e⟫ ∂q.meas := by
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q p
  have hc := isCoupling_optimalPlan ε q p
  have hi : Integrable (fun z : V × V => φ z.1 * ⟪z.2, e⟫) (optimalPlan ε q p) :=
    (hφ.comp_measurePreserving hc.measurePreserving_fst).integrable_mul (memLp_plan_snd hc e)
  have hy : Integrable (fun z : V × V => z.2) (optimalPlan ε q p) :=
    (p.memLp_id.comp_measurePreserving hc.measurePreserving_snd).integrable (by norm_num)
  rw [h.optimalPlan_eq_compProd] at hi hy ⊢
  rw [Measure.integral_compProd hi]
  refine integral_congr_ae ?_
  filter_upwards [((Measure.integrable_compProd_iff hy.aestronglyMeasurable).1 hy).1] with x hx
  rw [integral_const_mul, h.condMean_eq]
  congr 1
  have := integral_inner (𝕜 := ℝ) hx e
  simp only [real_inner_comm] at this ⊢
  exact this

/-- the conditional expectation of the first variable given the second -/
theorem condExp_fst_optimalPlan (ε : Coeff) (q p : PTwo V) (e : V) :
    (optimalPlan ε q p)[fun z => ⟪z.1, e⟫ | MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[optimalPlan ε q p]
      fun z => ⟪condMean ε p q z.2, e⟫ := by
  have hc := isCoupling_optimalPlan ε q p
  have hs : Integrable (fun z : V × V => ⟪z.1, e⟫) (optimalPlan ε q p) :=
    (memLp_plan_fst hc e).integrable (by norm_num)
  have hB : Integrable (fun z : V × V => ⟪condMean ε p q z.2, e⟫) (optimalPlan ε q p) :=
    ((memLp_inner_condMean ε p q e).comp_measurePreserving hc.measurePreserving_snd).integrable (by norm_num)
  have hm : MeasurableSpace.comap (Prod.snd : V × V → V) inferInstance ≤
      (inferInstance : MeasurableSpace (V × V)) := measurable_snd.comap_le
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hs (fun s _ _ => hB.integrableOn) ?_ ?_).symm
  · rintro _ ⟨A, hA, rfl⟩ -
    have h1 : MemLp (A.indicator fun _ => (1 : ℝ)) 2 p.meas := memLp_indicator_const 2 hA.nullMeasurableSet 1 (Or.inr (measure_ne_top _ _))
    have h2 := integral_mul_snd_optimalPlan ε p q h1 e
    have hFm : Measurable fun z : V × V => A.indicator (fun _ => (1 : ℝ)) z.1 * ⟪z.2, e⟫ :=
      ((measurable_const.indicator hA).comp measurable_fst).mul (by fun_prop)
    rw [← map_swap_optimalPlan ε q p, integral_map measurable_swap.aemeasurable hFm.aestronglyMeasurable] at h2
    have hBm : Measurable fun x => (A.indicator (fun _ => (1 : ℝ)) x) * ⟪condMean ε p q x, e⟫ :=
      (measurable_const.indicator hA).mul ((measurable_condMean ε p q).inner_const)
    rw [← hc.measurePreserving_snd.map_eq, integral_map (by fun_prop) hBm.aestronglyMeasurable] at h2
    rw [← integral_indicator (measurable_snd hA), ← integral_indicator (measurable_snd hA)]
    have e1 (F : V × V → ℝ) : (Prod.snd ⁻¹' A).indicator F = fun z => A.indicator (fun _ => (1 : ℝ)) z.2 * F z := by
      funext z
      by_cases hz : z.2 ∈ A <;> simp [indicator, hz]
    rw [e1, e1]
    exact h2.symm
  · exact (((measurable_condMean ε p q).inner_const).comp (comap_measurable _)).aestronglyMeasurable

/-- the conditional variances are integrable, with average `E X_e² - E g_e(Y)²` -/
theorem IsDualPair.integral_variance_rowLaw (h : IsDualPair ε q p f g) (e : V) :
    Integrable (fun x => variance (fun y => ⟪y, e⟫) (rowLaw ε p g x)) q.meas ∧
      ∫ x, variance (fun y => ⟪y, e⟫) (rowLaw ε p g x) ∂q.meas =
        ∫ y, ⟪y, e⟫ ^ 2 ∂p.meas - ∫ x, ⟪condMean ε q p x, e⟫ ^ 2 ∂q.meas := by
  have hc := isCoupling_optimalPlan ε q p
  have hi := (memLp_plan_snd hc e).integrable_sq
  have hy : Integrable (fun z : V × V => z.2) (optimalPlan ε q p) :=
    (p.memLp_id.comp_measurePreserving hc.measurePreserving_snd).integrable (by norm_num)
  have h0 : ∫ z, ⟪z.2, e⟫ ^ 2 ∂optimalPlan ε q p = ∫ y, ⟪y, e⟫ ^ 2 ∂p.meas :=
    hc.integral_comp_snd (f := fun x => ⟪x, e⟫ ^ 2) (by fun_prop)
  rw [h.optimalPlan_eq_compProd] at hi hy h0
  have h1 : Integrable (fun x => ∫ y, ⟪y, e⟫ ^ 2 ∂rowLaw ε p g x) q.meas := hi.integral_compProd
  have h2 := (memLp_inner_condMean ε q p e).integrable_sq
  have h3 : (fun x => variance (fun y => ⟪y, e⟫) (rowLaw ε p g x)) =ᵐ[q.meas]
      fun x => ∫ y, ⟪y, e⟫ ^ 2 ∂rowLaw ε p g x - ⟪condMean ε q p x, e⟫ ^ 2 := by
    filter_upwards [((Measure.integrable_compProd_iff hy.aestronglyMeasurable).1 hy).1,
      ((Measure.integrable_compProd_iff hi.aestronglyMeasurable).1 hi).1, h.ae_isProbabilityMeasure_rowLaw]
      with x hx hx2 hx3
    have h4 : MemLp (fun y : V => ⟪y, e⟫) 2 (rowLaw ε p g x) :=
      (memLp_two_iff_integrable_sq (by fun_prop)).2 hx2
    rw [variance_eq_sub h4, h.condMean_eq]
    have := integral_inner (𝕜 := ℝ) hx e
    simp only [real_inner_comm] at this ⊢
    simp only [Pi.pow_apply]
    rw [rowKernel_apply] at this
    rw [← this]
  refine ⟨(h1.sub h2).congr h3.symm, ?_⟩
  rw [integral_congr_ae h3, integral_sub h1 h2, ← h0, Measure.integral_compProd hi]
  rfl

end SGF
