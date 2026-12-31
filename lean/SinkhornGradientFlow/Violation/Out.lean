module
public import SinkhornGradientFlow.Admissible.Rescale

/-! # The output law of one step

Manuscript, Appendix B, lines 13929–13953: the law `q⁺ = T_# q`, its map, and the masses counted by ranks of the input law. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF

/-- the output law `q⁺ = T_# q` -/
@[expose] def out (q ν : PTwo ℝ) (h : ℝ) : Measure ℝ := (step unitCoeff ν h q).meas

instance (q ν : PTwo ℝ) (h : ℝ) : IsProbabilityMeasure (out q ν h) := by unfold out; infer_instance

theorem measurable_mapT (q ν : PTwo ℝ) (h : ℝ) : Measurable (mapT q ν h) := by
  have := (measurable_velocity unitCoeff q ν).const_mul h
  have e : mapT q ν h = fun x => x + h * velocity unitCoeff q ν x := funext fun x => mapT_eq q ν h x
  rw [e]; exact measurable_id.add this

/-- the mass of a set for the output law, counted by ranks of the input law -/
theorem out_real (q ν : PTwo ℝ) (h : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    (out q ν h).real A = volume.real {t ∈ Ioo 0 1 | mapT q ν h (q.meas.quantile t) ∈ A} := by
  have m := measurable_mapT q ν h
  rw [out, step_eq_map, map_measureReal_apply m hA, Measure.real, Measure.real,
    ← (Measure.measurePreserving_quantile q.meas).measure_preimage (m hA).nullMeasurableSet, Measure.restrict_apply' measurableSet_Ioo]
  congr 2
  ext t; simp only [mem_inter_iff, mem_preimage, mem_setOf_eq]; tauto

end SGF
