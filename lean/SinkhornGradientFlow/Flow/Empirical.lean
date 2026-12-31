module
public import SinkhornGradientFlow.Defs.Particles

/-! # The population iteration of an empirical law is the particle iteration

Replacing the initial law in (s2:pop) by an empirical measure gives (eq:iteration)
(manuscript lines 805–815). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem PTwo.ext_meas {q q' : PTwo V} (h : q.meas = q'.meas) : q = q' :=
  WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective h)

@[simp] theorem PTwo.meas_mk (μ : ProbabilityMeasure V) (hμ : HasFiniteMoment 2 (μ : Measure V)) :
    PTwo.meas (WassersteinSpace.mk μ hμ) = (μ : Measure V) :=
  congrArg _ (WassersteinSpace.coe_mk μ hμ)

theorem step_meas (ε : Coeff) (p : PTwo V) (h : ℝ) (q : PTwo V) :
    (step ε p h q).meas = q.meas.map fun x => x + h • velocity ε q p x := PTwo.meas_mk _ _

theorem empirical_meas {N : ℕ} [NeZero N] (x : Fin N → V) : (empirical x).meas = empiricalMeasure x := PTwo.meas_mk _ _

theorem map_empiricalMeasure {N : ℕ} (x : Fin N → V) {F : V → V} (hF : Measurable F) :
    (empiricalMeasure x).map F = empiricalMeasure fun i => F (x i) := by
  rw [empiricalMeasure, empiricalMeasure, Measure.map_smul _ hF.aemeasurable, ← Measure.mapₗ_apply_of_measurable hF,
    map_sum]
  simp [Measure.mapₗ_apply_of_measurable hF, Measure.map_dirac' hF]

theorem step_empirical (ε : Coeff) (p : PTwo V) (h : ℝ) {N : ℕ} [NeZero N] (x : Fin N → V) :
    step ε p h (empirical x) = empirical (particleStep ε p h x) := by
  refine PTwo.ext_meas ?_
  rw [step_meas, empirical_meas, empirical_meas]
  exact map_empiricalMeasure x (measurable_id.add ((measurable_velocity ε _ p).const_smul h))

theorem iterate_empirical (ε : Coeff) (p : PTwo V) (h : ℕ → ℝ) {N : ℕ} [NeZero N] (x : Fin N → V) (k : ℕ) :
    iterate ε p h (empirical x) k = empirical (particles ε p h x k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate, ih, step_empirical, particles]

end SGF
