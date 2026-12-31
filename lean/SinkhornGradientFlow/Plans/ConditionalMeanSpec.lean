module
public import SinkhornGradientFlow.Plans.BasePoint

/-! # Specification of the conditional mean and stationarity

The conditional mean of (s2:row), manuscript line 748, is the conditional expectation of the second coordinate under
the optimal plan, and the integrals which define it are finite. A state is stationary exactly when its velocity
vanishes almost everywhere, because the velocity is continuous. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem IsDualPair.ae_rowFinite {ε : Coeff} {q ν : PTwo V} {f g : V → ℝ} (h : IsDualPair ε q ν f g) :
    ∀ᵐ x ∂q.meas, RowFinite ε ν g x := by
  have h1 : ∫⁻ x, ∫⁻ y, ‖y‖ₑ ∂(rowLaw ε ν g x) ∂q.meas ≠ ⊤ := by
    rw [h.lintegral_lintegral_rowLaw (by fun_prop)]
    exact ν.integrable_id.2.ne
  have hm : Measurable fun x => ∫⁻ y, ‖y‖ₑ ∂(rowLaw ε ν g x) :=
    Measurable.lintegral_kernel (κ := rowKernel ε ν h.measurable_right) (by fun_prop)
  filter_upwards [h.ae_exp_eq, ae_lt_top hm h1] with x hx1 hx2
  refine ⟨hx1.1, ((integrable_tilted_iff hx1.1 fun y : V => ‖y‖).1 ?_).congr (ae_of_all _ fun y => ?_)⟩
  · have h2 : Integrable (fun y : V => y) (rowLaw ε ν g x) := ⟨aestronglyMeasurable_id, hx2⟩
    exact h2.norm
  · simp only [smul_eq_mul]; ring

theorem integrable_condMean (ε : Coeff) (q ν : PTwo V) : Integrable (condMean ε q ν) q.meas :=
  (memLp_condMean ε q ν).integrable (by norm_num)

theorem condExp_snd_optimalPlan (ε : Coeff) (q ν : PTwo V) :
    (optimalPlan ε q ν)[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[optimalPlan ε q ν]
      fun z => condMean ε q ν z.1 := by
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q ν
  have hc1 : (optimalPlan ε q ν).map Prod.fst = q.meas := (isCoupling_optimalPlan ε q ν).fst_eq
  have hc2 : (optimalPlan ε q ν).map Prod.snd = ν.meas := (isCoupling_optimalPlan ε q ν).snd_eq
  have hs : Integrable (Prod.snd : V × V → V) (optimalPlan ε q ν) := by
    have := ν.integrable_id
    rw [← hc2] at this
    exact this.comp_measurable measurable_snd
  have hB : Integrable (fun z : V × V => condMean ε q ν z.1) (optimalPlan ε q ν) := by
    have := integrable_condMean ε q ν
    rw [← hc1] at this
    exact this.comp_measurable measurable_fst
  have hm : MeasurableSpace.comap (Prod.fst : V × V → V) inferInstance ≤ (inferInstance : MeasurableSpace (V × V)) := measurable_fst.comap_le
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hs (fun s _ _ => hB.integrableOn) ?_ ?_).symm
  · rintro _ ⟨A, hA, rfl⟩ -
    have h1 : ∫ z in Prod.fst ⁻¹' A, condMean ε q ν z.1 ∂optimalPlan ε q ν = ∫ x in A, condMean ε q ν x ∂q.meas := by
      conv_rhs => rw [← hc1]
      exact (setIntegral_map hA (measurable_condMean ε q ν).aestronglyMeasurable measurable_fst.aemeasurable).symm
    rw [h1, ← prod_univ, h.optimalPlan_eq_compProd, Measure.setIntegral_compProd hA MeasurableSet.univ]
    · exact integral_congr_ae (ae_of_all _ fun x => by simp only [Measure.restrict_univ]; exact h.condMean_eq x)
    · rw [← h.optimalPlan_eq_compProd]; exact hs.integrableOn
  · exact ((measurable_condMean ε q ν).comp (comap_measurable _)).aestronglyMeasurable

theorem condMean_spec (ε : Coeff) (q ν : PTwo V) :
    (∀ f g, IsDualPair ε q ν f g → ∀ x, condMean ε q ν x = ∫ y, y ∂(rowLaw ε ν g x)) ∧
    ((optimalPlan ε q ν)[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[optimalPlan ε q ν]
      fun z => condMean ε q ν z.1) ∧
    ∀ f g, IsDualPair ε q ν f g →
      (∀ᵐ x ∂q.meas, RowFinite ε ν g x) ∧ (HasGaussianMoment ν.meas ∨ ν = q → ∀ x, RowFinite ε ν g x) :=
  ⟨fun _ _ h => h.condMean_eq, condExp_snd_optimalPlan ε q ν, fun _ _ h => ⟨h.ae_rowFinite, h.rowFinite⟩⟩

theorem analyticOnNhd_velocity (ε : Coeff) (s : PTwo V) {p : PTwo V} (hp : HasGaussianMoment p.meas) :
    AnalyticOnNhd ℝ (velocity ε s p) univ :=
  (analyticOnNhd_condMean ε (Or.inl hp)).sub (analyticOnNhd_condMean ε (Or.inr rfl))

theorem isStationary_iff (ε : Coeff) {s p : PTwo V} (hp : HasGaussianMoment p.meas) :
    IsStationary ε s p ↔ ∀ᵐ x ∂s.meas, velocity ε s p x = 0 := by
  have hc : Continuous (velocity ε s p) := (analyticOnNhd_velocity ε s hp).continuous
  refine ⟨fun h => ?_, fun h x hx => ?_⟩
  · filter_upwards [Measure.support_mem_ae (μ := s.meas)] with x hx using h x hx
  · by_contra hne
    have h1 := (Measure.mem_support_iff_forall x).1 hx _ ((hc.isOpen_preimage _ isOpen_compl_singleton).mem_nhds hne)
    exact h1.ne' (ae_iff.1 h)

end SGF
