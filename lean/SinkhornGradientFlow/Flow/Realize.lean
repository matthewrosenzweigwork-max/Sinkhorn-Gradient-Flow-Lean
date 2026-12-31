module
public import SinkhornGradientFlow.Flow.LabelPlan
public import SinkhornGradientFlow.Foundation.WassersteinDistance

/-! # The Wasserstein distance and square-integrable variables

The distance of two laws is at most the `L²` distance of variables with these laws, with equality for the coordinates
of an optimal coupling. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem ofReal_norm_sub_sq_eq_lintegral (X Y : Lp V 2 P) :
    ENNReal.ofReal (‖X - Y‖ ^ 2) = ∫⁻ w, ‖X w - Y w‖ₑ ^ 2 ∂P := by
  rw [Lp.norm_def, ← ENNReal.toReal_pow, ENNReal.ofReal_toReal (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top _)),
    eLpNorm_congr_ae (Lp.coeFn_sub X Y)]
  have hm : AEStronglyMeasurable (⇑X - ⇑Y) P := (Lp.aestronglyMeasurable X).sub (Lp.aestronglyMeasurable Y)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  simp

/-- the distance of the laws is at most the distance of the variables -/
theorem dist_lawOf_le (X Y : Lp V 2 P) : dist (lawOf X) (lawOf Y) ≤ ‖X - Y‖ := by
  have hX := measurePreserving_lawOf X
  have hY := measurePreserving_lawOf Y
  have h1 := (dist_sq_isLeast (lawOf X) (lawOf Y)).2 _ (isCoupling_map_prodMk_of_measurePreserving hX hY)
  rw [lintegral_map (by fun_prop) (hX.measurable.prodMk hY.measurable), ← ofReal_norm_sub_sq_eq_lintegral,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  exact (pow_le_pow_iff_left₀ dist_nonneg (norm_nonneg _) two_ne_zero).1 h1

/-- the coordinates of an optimal quadratic coupling -/
theorem exists_isCoupling_norm_eq_dist (q q' : PTwo V) :
    ∃ (π : Measure (V × V)) (_ : IsProbabilityMeasure π) (X Y : Lp V 2 π), IsCoupling π q.meas q'.meas ∧
      X =ᵐ[π] Prod.fst ∧ Y =ᵐ[π] Prod.snd ∧ lawOf X = q ∧ lawOf Y = q' ∧ ‖X - Y‖ = dist q q' := by
  obtain ⟨π, hπ, h⟩ := (dist_sq_isLeast q q').1
  have hP := hπ.isProbabilityMeasure
  have m1 : MemLp (Prod.fst : V × V → V) 2 π := q.memLp_id.comp_measurePreserving hπ.measurePreserving_fst
  have m2 : MemLp (Prod.snd : V × V → V) 2 π := q'.memLp_id.comp_measurePreserving hπ.measurePreserving_snd
  have e1 := m1.coeFn_toLp
  have e2 := m2.coeFn_toLp
  refine ⟨π, hP, m1.toLp _, m2.toLp _, hπ, e1, e2, ?_, ?_, ?_⟩
  · exact PTwo.ext_meas ((lawOf_meas _).trans ((Measure.map_congr e1).trans hπ.measurePreserving_fst.map_eq))
  · exact PTwo.ext_meas ((lawOf_meas _).trans ((Measure.map_congr e2).trans hπ.measurePreserving_snd.map_eq))
  · refine (pow_left_inj₀ (norm_nonneg _) dist_nonneg two_ne_zero).1
      ((ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).1 ?_)
    rw [ofReal_norm_sub_sq_eq_lintegral, h]
    refine lintegral_congr_ae ?_
    filter_upwards [e1, e2] with z h1 h2
    rw [h1, h2]

/-- the second moment of the law -/
theorem norm_sq_eq_integral_lawOf (X : Lp V 2 P) : ‖X‖ ^ 2 = ∫ x, ‖x‖ ^ 2 ∂(lawOf X).meas := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, lawOf_meas,
    integral_map (Lp.stronglyMeasurable X).measurable.aemeasurable (by fun_prop)]
  simp only [real_inner_self_eq_norm_sq]

end SGF
