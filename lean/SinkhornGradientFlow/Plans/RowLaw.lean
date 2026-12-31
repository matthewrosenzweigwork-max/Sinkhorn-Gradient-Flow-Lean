module
public import SinkhornGradientFlow.Plans.ConditionalMean
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-! # The conditional laws of the optimal plan

The everywhere-defined laws (s2:row) of the manuscript (line 748) form a kernel, and the optimal plan is `q ⊗ₘ` this
kernel. The conditional mean is measurable and is a contraction from `L²(ν)` to `L²(q)`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q ν : PTwo V} {f g : V → ℝ}

theorem measurable_rowWeight (ε : Coeff) (hg : Measurable g) :
    Measurable fun z : V × V => Real.exp ((⟪z.1, z.2⟫ - g z.2) / ε.1) := by fun_prop

/-- the denominator in (s2:row) is measurable -/
theorem measurable_rowMass (ε : Coeff) (ν : PTwo V) (hg : Measurable g) :
    Measurable fun x => ∫ y, Real.exp ((⟪x, y⟫ - g y) / ε.1) ∂ν.meas :=
  (measurable_rowWeight ε hg).stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_rowLaw (ε : Coeff) (ν : PTwo V) (hg : Measurable g) : Measurable (rowLaw ε ν g) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [rowLaw, tilted_apply' _ _ hs]
  have h1 := (measurable_rowWeight ε hg).div ((measurable_rowMass ε ν hg).comp measurable_fst)
  exact h1.ennreal_ofReal.lintegral_prod_right' (ν := ν.meas.restrict s)

theorem rowLaw_univ_le (ε : Coeff) (ν : PTwo V) (g : V → ℝ) (x : V) : rowLaw ε ν g x univ ≤ 1 := by
  by_cases h : Integrable (fun y => Real.exp ((⟪x, y⟫ - g y) / ε.1)) ν.meas
  · have := isProbabilityMeasure_tilted h
    exact (measure_univ (μ := ν.meas.tilted _)).le
  · simp [rowLaw, tilted_of_not_integrable h]

instance (ε : Coeff) (ν : PTwo V) (g : V → ℝ) (x : V) : IsFiniteMeasure (rowLaw ε ν g x) :=
  ⟨(rowLaw_univ_le ε ν g x).trans_lt ENNReal.one_lt_top⟩

/-- the conditional laws as a kernel -/
def rowKernel (ε : Coeff) (ν : PTwo V) (hg : Measurable g) : Kernel V V := ⟨rowLaw ε ν g, measurable_rowLaw ε ν hg⟩

theorem rowKernel_apply (ε : Coeff) (ν : PTwo V) (hg : Measurable g) (x : V) :
    rowKernel ε ν hg x = rowLaw ε ν g x := rfl

instance (ε : Coeff) (ν : PTwo V) (hg : Measurable g) : IsFiniteKernel (rowKernel ε ν hg) :=
  ⟨1, ENNReal.one_lt_top, fun x => rowLaw_univ_le ε ν g x⟩

namespace IsDualPair

/-- the first marginal identity: `e^{f(x)/ε} = ∫ e^{(x·y - g(y))/ε} dν(y)` for `q`-almost every `x` -/
theorem ae_exp_eq (h : IsDualPair ε q ν f g) : ∀ᵐ x ∂q.meas,
    Integrable (fun y => Real.exp ((⟪x, y⟫ - g y) / ε.1)) ν.meas ∧
      ∫ y, Real.exp ((⟪x, y⟫ - g y) / ε.1) ∂ν.meas = Real.exp (f x / ε.1) := by
  have hf := h.measurable_left
  have hg := h.measurable_right
  filter_upwards [ae_lintegral_row_eq_one h.measurable_density.ennreal_ofReal h.isCoupling] with x hx
  have hint : Integrable (fun y => Real.exp ((⟪x, y⟫ - f x - g y) / ε.1)) ν.meas := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => (Real.exp_pos _).le)]
    exact hx ▸ ENNReal.one_lt_top
  have h1 : ∫ y, Real.exp ((⟪x, y⟫ - f x - g y) / ε.1) ∂ν.meas = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (Real.exp_pos _).le) (by fun_prop), hx]; rfl
  have h2 : (fun y => Real.exp ((⟪x, y⟫ - g y) / ε.1)) =
      fun y => Real.exp (f x / ε.1) * Real.exp ((⟪x, y⟫ - f x - g y) / ε.1) := by
    funext y; rw [← Real.exp_add]; ring_nf
  rw [h2]
  exact ⟨hint.const_mul _, by rw [integral_const_mul, h1, mul_one]⟩

/-- almost everywhere the conditional law has the density of the optimal plan -/
theorem ae_rowLaw_eq (h : IsDualPair ε q ν f g) : ∀ᵐ x ∂q.meas, rowLaw ε ν g x =
    ν.meas.withDensity fun y => ENNReal.ofReal (Real.exp ((⟪x, y⟫ - f x - g y) / ε.1)) := by
  filter_upwards [h.ae_exp_eq] with x hx
  rw [rowLaw, Measure.tilted, hx.2]
  congr with y
  rw [← Real.exp_sub]
  ring_nf

theorem ae_isProbabilityMeasure_rowLaw (h : IsDualPair ε q ν f g) :
    ∀ᵐ x ∂q.meas, IsProbabilityMeasure (rowLaw ε ν g x) := by
  filter_upwards [h.ae_exp_eq] with x hx using isProbabilityMeasure_tilted hx.1

/-- the optimal plan is disintegrated by the conditional laws -/
theorem optimalPlan_eq_compProd (h : IsDualPair ε q ν f g) :
    optimalPlan ε q ν = q.meas ⊗ₘ rowKernel ε ν h.measurable_right := by
  ext s hs
  have hD := h.measurable_density.ennreal_ofReal
  rw [h.optimalPlan_eq, withDensity_apply _ hs, Measure.compProd_apply hs, ← lintegral_indicator hs,
    lintegral_prod _ (hD.indicator hs).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [h.ae_rowLaw_eq] with x hx
  rw [rowKernel_apply, hx, withDensity_apply _ (measurable_prodMk_left hs),
    ← lintegral_indicator (measurable_prodMk_left hs)]
  rfl

/-- averaging the conditional laws gives the second marginal -/
theorem lintegral_lintegral_rowLaw (h : IsDualPair ε q ν f g) {F : V → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, ∫⁻ y, F y ∂(rowLaw ε ν g x) ∂q.meas = ∫⁻ y, F y ∂ν.meas := by
  have h1 := h.isOptimalPlan.1
  rw [← h.optimalPlan_eq, h.optimalPlan_eq_compProd] at h1
  rw [← h1.lintegral_comp_snd hF.aemeasurable]
  exact (Measure.lintegral_compProd (μ := q.meas) (κ := rowKernel ε ν h.measurable_right)
    (f := fun z : V × V => F z.2) (hF.comp measurable_snd)).symm

end IsDualPair

theorem measurable_condMean (ε : Coeff) (q ν : PTwo V) : Measurable (condMean ε q ν) := by
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q ν
  have h1 : condMean ε q ν = fun x => ∫ y, y ∂(rowKernel ε ν h.measurable_right x) := funext h.condMean_eq
  rw [h1]
  exact (measurable_snd.stronglyMeasurable.integral_kernel_prod_right' (κ := rowKernel ε ν h.measurable_right)
    (f := fun z : V × V => z.2)).measurable

theorem measurable_velocity (ε : Coeff) (q p : PTwo V) : Measurable (velocity ε q p) :=
  (measurable_condMean ε q p).sub (measurable_condMean ε q q)

theorem enorm_integral_id_sq_le (ρ : Measure V) [IsProbabilityMeasure ρ] :
    ‖∫ y, y ∂ρ‖ₑ ^ 2 ≤ ∫⁻ y, ‖y‖ₑ ^ 2 ∂ρ := by
  rw [← TauCeti.eLpNorm_two_sq_eq_lintegral (f := fun y : V => y) aestronglyMeasurable_id]
  gcongr
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [← eLpNorm_one_eq_lintegral_eNorm (f := fun y : V => y) aestronglyMeasurable_id]
  exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)

/-- Jensen's inequality for the conditional mean -/
theorem IsDualPair.ae_enorm_condMean_sq_le (h : IsDualPair ε q ν f g) : ∀ᵐ x ∂q.meas,
    ‖condMean ε q ν x‖ₑ ^ 2 ≤ ∫⁻ y, ‖y‖ₑ ^ 2 ∂(rowLaw ε ν g x) := by
  filter_upwards [h.ae_isProbabilityMeasure_rowLaw] with x hx
  rw [h.condMean_eq]
  exact enorm_integral_id_sq_le _

/-- the conditional mean is a contraction from `L²(ν)` to `L²(q)` -/
theorem lintegral_enorm_condMean_sq_le (ε : Coeff) (q ν : PTwo V) :
    ∫⁻ x, ‖condMean ε q ν x‖ₑ ^ 2 ∂q.meas ≤ ∫⁻ y, ‖y‖ₑ ^ 2 ∂ν.meas := by
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q ν
  exact (lintegral_mono_ae h.ae_enorm_condMean_sq_le).trans_eq
    (h.lintegral_lintegral_rowLaw (by fun_prop))

theorem memLp_condMean (ε : Coeff) (q ν : PTwo V) : MemLp (condMean ε q ν) 2 q.meas := by
  have hm := (measurable_condMean ε q ν).aestronglyMeasurable (μ := q.meas)
  have h := lintegral_enorm_condMean_sq_le ε q ν
  rw [← TauCeti.eLpNorm_two_sq_eq_lintegral hm,
    ← TauCeti.eLpNorm_two_sq_eq_lintegral (f := fun y : V => y) aestronglyMeasurable_id] at h
  exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    (((ENNReal.pow_le_pow_left_iff two_ne_zero).1 h).trans_lt ν.memLp_id.eLpNorm_lt_top)

theorem memLp_velocity (ε : Coeff) (q p : PTwo V) : MemLp (velocity ε q p) 2 q.meas :=
  (memLp_condMean ε q p).sub (memLp_condMean ε q q)

end SGF
