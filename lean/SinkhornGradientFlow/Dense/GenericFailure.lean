module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
import SinkhornGradientFlow.Dense.FailureSets
import SinkhornGradientFlow.Dense.SingleTarget

/-! # Theorem 2.7: failure for generic targets, and one analytic target with failure at every scale (proof l. 7580–7938) -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem generic_failure : ∃ D : ℝ → ℝ → ℕ, ∀ (d : ℕ) (ε : Coeff) (m L : ℝ), 0 < m → m < L →
    (ExplicitRange d (ε.1 * m) ∨ (D (ε.1 * m) (ε.1 * L) ≤ d ∧ ε.1 * m < 1 / √2)) →
    (∀ η : ℝ, 0 < η → η < 1 / 2 → ∃ O : ℝ → Set (PTwo (E d)),
      (∀ r > 0, IsRelOpenDense (targetClass ⊤ m L) (O r) ∧
        (∀ p ∈ O r, ∃ (𝒰 B : Set (PTwo (E d))) (φ : E d → ℝ) (hs C : ℝ) (J : Set Coeff),
          IsOpen 𝒰 ∧ p ∈ 𝒰 ∧ IsGoodBall B ∧ IsCutoff φ ∧ 0 < hs ∧ 0 < C ∧ IsOpen J ∧ ε ∈ J ∧
          ∀ p' ∈ 𝒰 ∩ targetClass ⊤ m L, FailsOnBall J r (1 - η) B φ hs C p') ∧
        targetClass ⊤ m L ⊆ closure {p ∈ O r | HasAnalyticDensity p.meas} ∧
        LocallySmoothlyDense m L (O r)) ∧
      targetClass ⊤ m L ⊆ closure (⋂ j : ℕ, O (1 / (j + 1)))) ∧
    (∃ Z : Set (PTwo (E d)), IsGδ Z ∧ targetClass ⊤ m L ⊆ closure (targetClass ⊤ m L ∩ Z) ∧
      ∀ p ∈ targetClass ⊤ m L ∩ Z, ¬ LocallyConverges ε p) ∧
    ∃ p ∈ targetClass ⊤ m L, HasAnalyticDensity p.meas ∧ ∀ r > 0,
      ∃ (B : Set (PTwo (E d))) (φ : E d → ℝ) (hs C : ℝ), IsGoodBall B ∧ IsCutoff φ ∧ 0 < hs ∧ 0 < C ∧
        FailsOnBall {ε} r (1 / 2) B φ hs C p := by
  obtain ⟨D₁, hD₁⟩ := Dense.failure_sets
  obtain ⟨D₂, -, hD₂⟩ := Dense.exists_single_target
  refine ⟨fun a A => max (D₁ a A) (D₂ a A), fun d ε m L hm hmL hr => ?_⟩
  obtain ⟨h1, h2⟩ := hD₁ d ε m L hm hmL (hr.imp_right fun h => ⟨(le_max_left _ _).trans h.1, h.2⟩)
  obtain ⟨p, hp, hpa, h3⟩ := hD₂ d ε m L hm hmL (hr.imp_right fun h => ⟨(le_max_right _ _).trans h.1, h.2⟩)
  refine ⟨fun η hη hη2 => ?_, h2, p, hp, hpa, fun r hr => ?_⟩
  · obtain ⟨O, h4, h5, -⟩ := h1 η hη hη2
    exact ⟨O, fun r hr => ⟨(h4 r hr).1, (h4 r hr).2.1, (h4 r hr).2.2.1, (h4 r hr).2.2.2.1⟩, h5⟩
  · obtain ⟨B, φ, hs, C, h4, h5, h6, h7, h8⟩ := h3 r hr
    exact ⟨B, φ, hs, C, h4, h5, h6, h7, Dense.FailsOnBall.mono_all h8 subset_rfl le_rfl (by norm_num)⟩

end SGF
