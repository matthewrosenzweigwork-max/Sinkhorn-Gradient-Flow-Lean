module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
import SinkhornGradientFlow.Cooling.Vanishing
import SinkhornGradientFlow.Cooling.Wellposed

/-! # Theorem 2.15: a nonincreasing regularization that tends to zero (l. 2301–2310, proof l. 2312–2366 and 10404–10734) -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem cooling {p q₀ : PTwo V} (hp : HasGaussianMoment p.meas) (hq₀ : q₀.meas ≪ volume)
    (ε : ℝ → Coeff) (hanti : AntitoneOn (fun t => (ε t).1) (Ici 0))
    (hlim : Tendsto (fun t => (ε t).1) atTop (𝓝 0)) :
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X₀ : Lp V 2 P),
      lawOf X₀ = q₀ → (∃ X : ℝ → Lp V 2 P, X 0 = X₀ ∧ IsCharacteristicCurve ε p X) ∧
      ∀ X Y : ℝ → Lp V 2 P, X 0 = X₀ → Y 0 = X₀ → IsCharacteristicCurve ε p X →
        IsCharacteristicCurve ε p Y → EqOn X Y (Ici 0)) ∧
    ∀ q, IsFlow ε p q → q 0 = q₀ → Tendsto q atTop (𝓝 p) := by
  refine ⟨fun Ω _ P _ X₀ _ => ⟨CoolStart.exists_curve hp ε hanti X₀, fun X Y hX hY hXc hYc =>
    CoolStart.eqOn_of_curves hp ε hanti (hX.trans hY.symm) hXc hYc⟩, fun q hq h0 => ?_⟩
  exact CoolText.tendsto_target hp ε hanti hlim hq (by rw [h0]; exact hq₀)

end SGF
