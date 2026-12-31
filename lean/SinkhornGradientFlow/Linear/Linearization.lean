module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
import SinkhornGradientFlow.Linear.LinearizationReal

/-! # Theorem 2.5: stability and linearization at the target

Theorem 2.5 of the manuscript (l. 1380–1402, proof l. 5096–5499). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem linearization {d : ℕ} [NeZero d] (ε : Coeff) {m L : ℝ} (hm : 0 < m) (hmL : m < L)
    {p : PTwo (E d)} (hp : p ∈ targetClass ⊤ m L) :
    (∀ δ > 0, ∃ r > 0, ∀ q, IsFlow (fun _ => ε) p q → dist (q 0) p < r →
      ∀ t ≥ 0, dist (q t) p ≤ δ) ∧
    ∃ A : GradientFields p →L[ℝ] GradientFields p,
      IsCompactOperator A ∧ (∀ H K, ⟪A H, K⟫ = ⟪H, A K⟫) ∧ (∀ H, ⟪A H, H⟫ ≤ 0) ∧ (∀ H, A H = 0 → H = 0) ∧
      (∀ (φ : E d → ℝ) (H : GradientFields p), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        H.toLp =ᵐ[p.meas] gradient φ →
        ∀ f g (ρ : E d → ℝ), IsDualPair ε p p f g → (∀ x, 0 < ρ x) → ContDiff ℝ ∞ ρ →
          p.meas = volume.withDensity (fun x => ENNReal.ofReal (ρ x)) →
          ∃ u : E d → ℝ, MemLp u 2 p.meas ∧ ∫ x, u x ∂p.meas = 0 ∧
            (∀ᵐ x ∂p.meas, u x - rowAverage ε p g (rowAverage ε p g u) x =
              -(ρ x)⁻¹ * ∑ i, fderiv ℝ (fun y => ρ y * gradient φ y i) x (EuclideanSpace.single i 1)) ∧
            Differentiable ℝ (rowAverage ε p g u) ∧
            (A H).toLp =ᵐ[p.meas]
              fun x => -ε.1 • gradient (rowAverage ε p g u) x) ∧
      (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (G : Lp (E d) 2 P),
        lawOf G = p → ∀ (H : GradientFields p) (T : ℝ), ∀ κ > 0, ∃ δ₀ > 0, ∀ δ : ℝ, |δ| ≤ δ₀ →
        ∀ X : ℝ → Lp (E d) 2 P, IsCharacteristicCurve (fun _ => ε) p X →
          X 0 =ᵐ[P] (fun w => G w + δ • H.toLp (G w)) →
          ∀ t, 0 ≤ t → t ≤ T →
            eLpNorm (fun w => X t w - G w - δ • (NormedSpace.exp (t • A) H).toLp (G w)) 2 P ≤ ENNReal.ofReal (κ * |δ|)) ∧
      (∀ H, Tendsto (fun t : ℝ => NormedSpace.exp (t • A) H) atTop (𝓝 0)) ∧
      ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ = 1 :=
  linearization_real ε hm hmL hp

end SGF
