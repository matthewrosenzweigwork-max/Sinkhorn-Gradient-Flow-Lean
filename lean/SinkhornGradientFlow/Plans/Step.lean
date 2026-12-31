module
public import SinkhornGradientFlow.Plans.RowLaw

/-! # One step of the population iteration stays in `PTwo V`

The step `(Id + h V_{q,p})_# q` of (s2:pop) in the manuscript (line 810) is well defined, since the conditional means
are contractions in `L²`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- the image of a law of finite second moment under one step has finite second moment -/
theorem hasFiniteMoment_step (ε : Coeff) (p : PTwo V) (h : ℝ) (q : PTwo V) :
    AEMeasurable (fun x => x + h • velocity ε q p x) q.meas ∧
      HasFiniteMoment 2 (q.meas.map fun x => x + h • velocity ε q p x) := by
  have hm : AEMeasurable (fun x => x + h • velocity ε q p x) q.meas :=
    (measurable_id.add ((measurable_velocity ε q p).const_smul h)).aemeasurable
  have := (Measure.isProbabilityMeasure_map_iff hm).2 (inferInstance : IsProbabilityMeasure q.meas)
  exact ⟨hm, hasFiniteMoment_iff_memLp_id.2 ((memLp_map_measure_iff aestronglyMeasurable_id hm).2
    (q.memLp_id.add ((memLp_velocity ε q p).const_smul h)))⟩
/-- one step `(Id + h V_{q,p})_# q` -/
def step (ε : Coeff) (p : PTwo V) (h : ℝ) (q : PTwo V) : PTwo V :=
  .mk ⟨q.meas.map fun x => x + h • velocity ε q p x,
    (Measure.isProbabilityMeasure_map_iff (hasFiniteMoment_step ε p h q).1).2 inferInstance⟩
    (hasFiniteMoment_step ε p h q).2
/-- (s2:pop) and, for empirical data, (eq:iteration) -/
def iterate (ε : Coeff) (p : PTwo V) (h : ℕ → ℝ) (q₀ : PTwo V) : ℕ → PTwo V
  | 0 => q₀
  | k + 1 => step ε p (h k) (iterate ε p h q₀ k)

end SGF
