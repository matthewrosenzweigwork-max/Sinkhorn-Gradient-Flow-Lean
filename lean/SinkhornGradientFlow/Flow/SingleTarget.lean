module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
import SinkhornGradientFlow.Flow.DenseTargets

/-! # Theorem 2.14 of the manuscript (`s2:single`) -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem single_target {d : ℕ} (hd : 3 ≤ d) (Λ : ℝ) :
    (∀ k : ℕ, 2 ≤ k → ∃ c > 0, ∀ m L : ℝ, 0 < m → m < L → L / m = Λ → ∀ ε : ℕ → Coeff,
      Tendsto (fun j => (ε j).1) atTop (𝓝 0) →
      ∃ p ∈ targetClass (V := E d) k m L, ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j,
      ∃ B : Set (PTwo (E d)), IsGoodBall B ∧ ∀ q, IsFlow (fun _ => ε (σ j)) p q → q 0 ∈ B →
        ∀ t ≥ 0, c * sharpRate m (ε (σ j)).1 ≤ W1 (q t) p) ∧
    ∀ m L : ℝ, 0 < m → m < L → ∀ ε : ℕ → Coeff, Tendsto (fun j => (ε j).1) atTop (𝓝 0) →
      ∀ om : ℝ → ℝ, (∀ e > 0, 0 < om e) → Tendsto om (𝓝[>] 0) (𝓝 0) →
      ∃ p ∈ targetClass (V := E d) ⊤ m L, ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j,
      ∃ B : Set (PTwo (E d)), IsGoodBall B ∧ ∀ q, IsFlow (fun _ => ε (σ j)) p q → q 0 ∈ B →
        ∀ t ≥ 0, om (ε (σ j)).1 * sharpRate m (ε (σ j)).1 ≤ W1 (q t) p := by
  have h1 : ∀ m L : ℝ, 0 < m → m < L → 1 < L / m := fun m L hm h => (one_lt_div hm).2 h
  refine ⟨fun k hk => ?_, fun m L hm hmL ε hε om _ hom => ?_⟩
  · by_cases hΛ : 1 < Λ
    swap
    · exact ⟨1, one_pos, fun m L hm hmL hL => (hΛ (hL ▸ h1 m L hm hmL)).elim⟩
    obtain ⟨c₀, hc₀, H⟩ := dense_separatedPots hd hΛ
    refine ⟨c₀ / √k, div_pos hc₀ (Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < k))), fun m L hm hmL hL ε hε => ?_⟩
    exact exists_target_of_dense (by exact_mod_cast hk) hmL.le ((H m L hm hL ε hε).1 k hk).2
  · obtain ⟨c₀, hc₀, H⟩ := dense_separatedPots hd (h1 m L hm hmL)
    exact exists_target_of_dense le_top hmL.le ((H m L hm rfl ε hε).2 om hom).2

end SGF
