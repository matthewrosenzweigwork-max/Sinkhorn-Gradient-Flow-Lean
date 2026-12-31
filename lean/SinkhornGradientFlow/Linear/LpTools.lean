module
public import SinkhornGradientFlow.Flow.Laws

/-! # Elementary estimates for square-integrable variables

Support for the proof of Theorem 2.5. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : PTwo V}

theorem eLpNorm_eq_ofReal (F : Lp V 2 P) : eLpNorm F 2 P = ENNReal.ofReal ‖F‖ := by
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top F)]

/-- a pointwise affine bound passes to the norm -/
theorem norm_le_add_of_ae {F Y : Lp V 2 P} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ∀ᵐ w ∂P, ‖F w‖ ≤ a + b * ‖Y w‖) : ‖F‖ ≤ a + b * ‖Y‖ := by
  have hY : AEStronglyMeasurable (fun w => b * ‖Y w‖) P := (Lp.aestronglyMeasurable Y).norm.const_mul b
  have h1 : eLpNorm F 2 P ≤ eLpNorm ((fun _ => a) + fun w => b * ‖Y w‖) 2 P := by
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable F) (h.mono fun w hw => hw.trans ?_)
    rw [Pi.add_apply, Real.norm_of_nonneg (by positivity)]
  have h2 : eLpNorm (fun w => b * ‖Y w‖) 2 P = ENNReal.ofReal (b * ‖Y‖) := by
    have : (fun w => b * ‖Y w‖) = b • fun w => ‖Y w‖ := rfl
    rw [this, eLpNorm_const_smul, eLpNorm_norm _ (Lp.aestronglyMeasurable Y), eLpNorm_eq_ofReal, ENNReal.ofReal_mul hb, Real.enorm_eq_ofReal hb]
  have h3 : eLpNorm (fun _ : Ω => a) 2 P = ENNReal.ofReal a := by
    rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero P)]
    simp [Real.enorm_eq_ofReal ha]
  have h4 := h1.trans (eLpNorm_add_le (by norm_num))
  rw [h2, h3, eLpNorm_eq_ofReal, ← ENNReal.ofReal_add ha (by positivity)] at h4
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h4

/-- a field in `L²` of the law, evaluated at the variable -/
theorem memLp_comp_lawOf {F : V → V} (X : Lp V 2 P) (h : MemLp F 2 (lawOf X).meas) : MemLp (fun w => F (X w)) 2 P :=
  h.comp_measurePreserving (measurePreserving_lawOf X)

theorem lawOf_toLp_comp {F : V → V} (hF : Measurable F) (X : Lp V 2 P) (h : MemLp (fun w => F (X w)) 2 P) :
    (lawOf (h.toLp _)).meas = (lawOf X).meas.map F := by
  rw [lawOf_meas, Measure.map_congr h.coeFn_toLp, lawOf_meas, Measure.map_map hF (Lp.stronglyMeasurable X).measurable]
  rfl

/-- the norm of a field at the variable is its norm under the law -/
theorem norm_sq_toLp_comp {F : V → V} (X : Lp V 2 P) (hX : lawOf X = p) (hF : AEStronglyMeasurable F p.meas) (h : MemLp (fun w => F (X w)) 2 P) :
    ‖h.toLp _‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 ∂p.meas := by
  rw [norm_sq_eq_integral]
  have h1 := measurePreserving_lawOf X
  rw [hX] at h1
  rw [← h1.map_eq, integral_map h1.measurable.aemeasurable (by rw [h1.map_eq]; exact hF.norm.pow 2)]
  exact integral_congr_ae (h.coeFn_toLp.mono fun w hw => by simp only [hw])

end SGF.Lin
