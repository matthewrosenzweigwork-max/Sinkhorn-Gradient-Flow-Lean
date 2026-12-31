module
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.Defs.Particles
import SinkhornGradientFlow.Flow.Oscillation

/-! # The two inequalities inside (ng:oneindex), l. 8871–8879 -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.StartText
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {d : ℕ}

/-- **l. 8871–8879**: the two inequalities of (ng:oneindex), for `j ≥ K` and `η = c - ∫ φ d(Q_j - p) > 0` -/
theorem one_index_steps (ε : Coeff) {p q₀ : PTwo V} {φ : V → ℝ} (hφ : IsTest φ) {c : ℝ} (h : ℕ → ℝ) {K j : ℕ} (hj : K ≤ j)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ ζ : ℕ → Ω → V} (N M : ℕ) [NeZero N] [NeZero M] :
    let η := c - gap φ (iterate ε p h q₀ j) p
    P {w | ∀ k ≥ K, c ≤ gap φ (particleLaw ε h ξ ζ N M k w) p} ≤
        P {w | η ≤ gap φ (particleLaw ε h ξ ζ N M j w) (iterate ε p h q₀ j)} ∧
      P {w | η ≤ gap φ (particleLaw ε h ξ ζ N M j w) (iterate ε p h q₀ j)} ≤
        P {w | η ≤ dist (particleLaw ε h ξ ζ N M j w) (iterate ε p h q₀ j)} := by
  intro η
  refine ⟨measure_mono fun w hw => ?_, measure_mono fun w hw => ?_⟩
  · have h1 : c ≤ gap φ (particleLaw ε h ξ ζ N M j w) p := hw j hj
    change c - gap φ (iterate ε p h q₀ j) p ≤ gap φ (particleLaw ε h ξ ζ N M j w) (iterate ε p h q₀ j)
    unfold gap at h1 ⊢; linarith
  · obtain ⟨a, b, hab, -, hb⟩ := hφ
    exact le_trans hw ((le_abs_self _).trans (abs_integral_sub_le_dist (hb.weaken (le_trans (by simp) hab : b ≤ 1)) _ _))

end SGF.StartText
