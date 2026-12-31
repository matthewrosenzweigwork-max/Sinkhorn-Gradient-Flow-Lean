module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.Flow.DelayProof

/-! # Proposition 2.4 (`delay`), manuscript lines 1290–1350 -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem delay (ε : Coeff) {m L : ℝ} (hm : 0 < m) (hm1 : m < 1) (hL : 1 < L) :
    ∃ U : ℕ → ℝ → ℝ, (∀ i, AnalyticOnNhd ℝ (U i) univ ∧ (∀ x, U i (-x) = U i x) ∧
        (∀ x, m ≤ iteratedDeriv 2 (U i) x ∧ iteratedDeriv 2 (U i) x ≤ L) ∧
        ∫ x, Real.exp (-U i x) = 1 ∧ ∫ x, x ^ 2 * Real.exp (-U i x) = 1) ∧
      ∃ c C η : ℝ, 0 < c ∧ 0 < C ∧ 0 < η ∧ ∀ᶠ d : ℕ in atTop, ∃ φ : E d → ℝ, IsTest φ ∧
        ∀ P γ : PTwo (E d), HasPotential P (fun x => ∑ i : Fin d, U i (x i)) →
          γ.meas = stdGaussian (E d) → ∀ q₀ p, (q₀, p) = (P, γ) ∨ (q₀, p) = (γ, P) →
          ∀ q, IsFlow (fun _ => ε) p q → q 0 = q₀ →
          ∀ t, 0 ≤ t → t ≤ Real.exp (c * (d : ℝ) ^ (1 / 3 : ℝ)) →
            η ≤ |gap φ (q t) p| ∧
            1 - C * Real.exp (-c * (d : ℝ) ^ (1 / 3 : ℝ)) ≤
              ⨆ A : {A : Set (E d) // MeasurableSet A}, |(q t).meas.real A.1 - p.meas.real A.1| :=
  delay_aux ε hm hm1 hL

end SGF
