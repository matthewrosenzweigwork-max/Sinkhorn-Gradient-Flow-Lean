module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
import SinkhornGradientFlow.DefsB.Rest1
import SinkhornGradientFlow.Iteration.Indices
import SinkhornGradientFlow.Iteration.LateIndex

/-! Theorem 2.12 of the manuscript (`s2:exclusion`, lines 2064–2073; proof in lines 8863–9207). -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem exclusion {d : ℕ} [NeZero d] (ε : Coeff) {γ p : PTwo (E d)} (hγ : γ.meas = stdGaussian (E d))
    {U : E d → ℝ} (hU : AnalyticOnNhd ℝ U univ) (hpU : HasPotential p U)
    (hUm : HessianGE (1 / 2) U) (hUL : HessianLE 2 U) (hp0 : ∫ x, x ∂p.meas = 0)
    (hcov : ∀ v : E d, 1 / 2 * ‖v‖ ^ 2 ≤ covarianceBilin p.meas v v ∧
      covarianceBilin p.meas v v ≤ 2 * ‖v‖ ^ 2)
    (hε : ε.1 ≤ 1 ∧ ∀ v : E d, ε.1 * ‖v‖ ^ 2 ≤ covarianceBilin p.meas v v)
    {φ : E d → ℝ} (hφ : IsTest φ) :
    ∃ μ, IsGreatest ((fun s => gap φ s p) '' stationaryAbove ε p) μ ∧ ∀ c > μ,
      let Small (h : ℝ) (K : ℕ) : Prop :=
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (ξ ζ : ℕ → Ω → E d), IsSampling P γ p ξ ζ → ∀ δ > 0, ∃ n₀ : ℕ,
          ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
          P {w | ∀ k ≥ K, c ≤ gap φ (particleLaw ε (fun _ => h) ξ ζ N M k w) p} ≤ ENNReal.ofReal δ
      ∃ b h₀ : ℝ, 0 < b ∧ 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ →
        (∀ K : ℕ, (K : ℝ) ≤ Real.exp (b / (2 * h)) → Small h K) ∧
        (IsProductOfLineOrRadial p → ∀ K, Small h K) := by
  have hT : IsMatchedTarget ε p U := ⟨hU, hpU, hUm, hUL, hp0, hcov, hε⟩
  obtain ⟨-, -, μ, hμ, -⟩ := test_max hT hφ
  refine ⟨μ, hμ, fun c hc => ?_⟩
  obtain ⟨b, h₀, hb, hh₀, H⟩ := exists_late_index hγ hT hφ hμ hc
  refine ⟨b, h₀, hb, hh₀, fun h h0 hh => ⟨fun K hK => ?_, fun hprod K => ?_⟩⟩
  · obtain ⟨j, hj, hj'⟩ := H h h0 hh K (Or.inl hK)
    exact fun Ω _ P _ ξ ζ hs δ hδ => small_of_index ε hφ (fun _ => h) hj hj' hs hδ
  · obtain ⟨j, hj, hj'⟩ := H h h0 hh K (Or.inr hprod)
    exact fun Ω _ P _ ξ ζ hs δ hδ => small_of_index ε hφ (fun _ => h) hj hj' hs hδ

end SGF
