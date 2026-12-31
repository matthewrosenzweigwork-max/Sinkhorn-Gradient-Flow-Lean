module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
import SinkhornGradientFlow.GaussianTarget.RiseSmoothing
import SinkhornGradientFlow.GaussianTarget.RiseTwoPoint

/-! # The distance to a Gaussian target may increase

Remark 4.2 (`rise`) of the manuscript (line 4218). -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem distance_may_increase (ε : Coeff) {γ : PTwo ℝ} (hγ : γ.meas = gaussianReal 0 1) :
    ∃ q₀ : PTwo ℝ, HasAnalyticDensity q₀.meas ∧ ∀ q, IsFlow (fun _ => ε) γ q → q 0 = q₀ →
      ∃ c > 0, HasDerivWithinAt (fun t => dist (q t) γ ^ 2 / 2) c (Ici 0) 0 := by
  obtain ⟨A, a, z, Z, hAa, hZ, hpos⟩ := exists_step_inner_pos ε hγ
  exact rise_of_step hγ hAa hZ hpos

end SGF
