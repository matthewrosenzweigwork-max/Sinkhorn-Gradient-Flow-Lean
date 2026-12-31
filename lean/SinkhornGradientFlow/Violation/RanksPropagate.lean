module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.DefsB.Rest2
public import SinkhornGradientFlow.DefsB.Rest3
import SinkhornGradientFlow.Violation.RanksUniform

/-! # Proposition B.2

Manuscript, l. 13457–13464. It follows from the uniform form. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem ranks_propagate :
    (∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsRankTarget U p → ∀ n ≥ 3, ∃ z g, IsRankCoordinate p.meas n z g) ∧
    ∃ D β : ℝ, 0 < β ∧ (∃ C δ₀ K₁ : ℝ, 0 < δ₀ ∧ ∀ S : RankData, S.Valid → K₁ ≤ S.n → K₁ ≤ S.K →
      S.HasModulus D β C δ₀) ∧
    ∀ H₁ P₁ : ℕ, 100 * (D + 100) / β < H₁ → H₁ + 100 < P₁ → ∃ ρ > 0,
      ∃ κ₀ > 0, ∃ K₀ : ℝ, ∀ S : RankData, S.Valid → K₀ ≤ S.n → K₀ ≤ S.K → ∀ (γ : PTwo ℝ) (ε : Coeff),
      γ.meas = gaussianReal 0 1 → ε.1 = S.τ ^ 2 →
      (∀ h, 0 < h → h ≤ 1 → ∀ k, S.AdmissiblePop ρ κ₀ H₁ P₁ h
        ((iterate ε S.p (fun _ => h) γ k).meas.map fun x => x / S.τ)) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] (ξ ζ : ℕ → Ω → ℝ),
        IsSampling Pr γ S.p ξ ζ → ∀ δ > 0, ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
          Pr {w | ¬ ∀ h, 0 < h → h ≤ 1 → ∀ k, S.AdmissibleEmp ρ κ₀ H₁ P₁ h
            ((particleLaw ε (fun _ => h) ξ ζ N M k w).meas.map fun x => x / S.τ)} ≤ ENNReal.ofReal δ := by
  obtain ⟨h1, D, β, hβ, hm, h2⟩ := ranks_propagate_uniform
  refine ⟨h1, D, β, hβ, hm, fun H₁ P₁ a b => ?_⟩
  obtain ⟨ρ, hρ, κ, hκ, K₀, hpop, hemp⟩ := h2 H₁ P₁ a b
  refine ⟨ρ, hρ, κ, hκ, K₀, fun S hS hn hK γ ε hγ hε => ⟨hpop S hS hn hK γ ε hγ hε, ?_⟩⟩
  intro Ω _ Pr _ ξ ζ hs δ hδ
  obtain ⟨n₀, h⟩ := hemp S.τ hS.tau_pos δ hδ
  exact ⟨n₀, fun N M _ _ hN hM => h S hS rfl hn hK γ ε hγ hε Ω Pr ξ ζ hs N M hN hM⟩

end SGF
