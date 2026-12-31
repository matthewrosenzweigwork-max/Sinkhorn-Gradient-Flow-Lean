module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
import SinkhornGradientFlow.Flow.SharpUpper
import SinkhornGradientFlow.Flow.SharpLower

/-! # Theorem 2.13 of the manuscript (`s2:sharp`, line 2147) -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem sharp_regularization (d : ℕ) [NeZero d] (Λ : ℝ) : ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧
    ∀ (m L : ℝ) (ε : Coeff), 0 < m → m < L → L / m = Λ → m * ε.1 < δ →
    (∀ p ∈ targetClass (V := E d) 2 m L, ∀ q, IsFlow (fun _ => ε) p q → (q 0).meas ≪ volume →
      limsup (fun t => dist (q t) p) atTop ≤ C * sharpRate m ε.1) ∧
    (3 ≤ d → ∃ p ∈ targetClass (V := E d) ⊤ m L, HasAnalyticDensity p.meas ∧
      ∃ (B 𝒰 : Set (PTwo (E d))) (φ : E d → ℝ), IsGoodBall B ∧ IsOpen 𝒰 ∧ p ∈ 𝒰 ∧
        (∃ K, ∀ x, |φ x| ≤ K) ∧ LipschitzWith 1 φ ∧
        ∀ p' ∈ 𝒰 ∩ targetClass ⊤ m L, ∀ q, IsFlow (fun _ => ε) p' q → q 0 ∈ B → ∀ t ≥ 0,
          c * sharpRate m ε.1 ≤ gap φ (q t) p' ∧ gap φ (q t) p' ≤ W1 (q t) p') := by
  by_cases hΛ : 1 < Λ
  swap
  · refine ⟨1, 1, 1, one_pos, one_pos, one_pos, fun m L ε hm hmL hL _ => (hΛ ?_).elim⟩
    rw [← hL]; exact (one_lt_div hm).2 hmL
  obtain ⟨C, hC, h1⟩ := sharp_upper d (zero_le_one.trans hΛ.le)
  have key : ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ (3 ≤ d → ∀ (m L : ℝ) (ε : Coeff), 0 < m → L / m = Λ → m * ε.1 < δ →
      ∃ p ∈ targetClass (V := E d) ⊤ m L, HasAnalyticDensity p.meas ∧ IsSeparated ε m L (c * sharpRate m ε.1) p) := by
    by_cases hd : 3 ≤ d
    · obtain ⟨c, δ, hc, hδ, h⟩ := sharp_lower hd hΛ
      exact ⟨c, δ, hc, hδ, fun _ => h⟩
    · exact ⟨1, 1, one_pos, one_pos, fun h => (hd h).elim⟩
  obtain ⟨c, δ, hc, hδ, h2⟩ := key
  refine ⟨c, C, min 1 δ, hc, hC, by positivity, fun m L ε hm hmL hL hε => ⟨h1 m L ε hm hmL.le hL (hε.le.trans (min_le_left _ _)), fun hd => ?_⟩⟩
  obtain ⟨p, hp, hpa, B, 𝒰, φ, g1, g2, g3, g4, g5, g6⟩ := h2 hd m L ε hm hL (hε.trans_le (min_le_right _ _))
  exact ⟨p, hp, hpa, B, 𝒰, φ, g1, g2, g3, g4, g5, fun p' hp' => g6 p' ⟨hp'.1, targetClass_two_of_top hp'.2⟩⟩

end SGF
