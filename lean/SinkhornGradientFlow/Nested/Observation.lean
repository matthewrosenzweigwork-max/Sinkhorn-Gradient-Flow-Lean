module
public import SinkhornGradientFlow.Generic.FailureNearGaussian
public import SinkhornGradientFlow.Nested.SampleRows

/-! # The observed averages in the examples of Theorem 2.6 (N004, l. 531–544, 1529–1537)

`near_gaussian_observation` is Theorem 2.6 with one more clause: the average of the cutoff over the particles stays at least 1/4 above
its average over the sample of the target. The proof uses
`failure_near_gaussian` and `sample_observation`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF

/-- **N004**, l. 531–544, 1529–1537: Theorem 2.6 with the observed average of the target sample in place of `p` -/
theorem near_gaussian_observation : ∃ D : ℝ → ℕ, ∀ (d : ℕ) (ε : Coeff) (Λ : Matrix (Fin d) (Fin d) ℝ),
    Λ.PosDef → ∀ lam, IsGreatest (spectrum ℝ Λ) lam →
    (ExplicitRange d (ε.1 * lam) ∨ (D (ε.1 * lam) ≤ d ∧ ε.1 * lam < 1 / √2)) →
    ∃ (p q₀ : ℕ → PTwo (E d)) (v : ℕ → E d → ℝ), (∀ j, ¬ IsGaussian (p j).meas) ∧
      (∀ j, HasAnalyticDensity (p j).meas ∧ HasAnalyticDensity (q₀ j).meas) ∧
      (∀ j, ContDiff ℝ ∞ (v j) ∧ (p j).meas = (multivariateGaussian 0 Λ⁻¹).withDensity
        fun x => ENNReal.ofReal (Real.exp (v j x))) ∧
      (∀ k : ℕ, ∀ δ > 0, ∀ᶠ j in atTop, ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i (v j) x‖ ≤ δ) ∧
      Tendsto (fun j => dist (q₀ j) (p j)) atTop (𝓝 0) ∧
      ∀ j, ∃ φ : E d → ℝ, IsCutoff φ ∧
        (∀ q, IsFlow (fun _ => ε) (p j) q → q 0 = q₀ j → ∀ t ≥ 0, 1 / 2 ≤ gap φ (q t) (p j)) ∧
        ∃ hs > 0, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (ξ ζ : ℕ → Ω → E d), IsSampling P (q₀ j) (p j) ξ ζ →
          (∀ δ > 0, ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
            P {w | ¬ ∀ (h : ℕ → ℝ), (∀ i, 0 < h i ∧ h i ≤ hs) → ∀ k,
              1 / 2 ≤ gap φ (particleLaw ε h ξ ζ N M k w) (p j)} ≤ ENNReal.ofReal δ) ∧
          ∀ δ > 0, ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
            P {w | ¬ ∀ (h : ℕ → ℝ), (∀ i, 0 < h i ∧ h i ≤ hs) → ∀ k,
              1 / 4 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, φ (particles ε (empirical fun j : Fin M => ζ j w) h (fun i : Fin N => ξ i w) k i) -
                (M : ℝ)⁻¹ * ∑ i : Fin M, φ (ζ i w)} ≤ ENNReal.ofReal δ := by
  obtain ⟨D, hD⟩ := failure_near_gaussian
  refine ⟨D, fun d ε Λ hΛ lam hlam hr => ?_⟩
  obtain ⟨p, q₀, v, hng, han, hv, hsmall, hdist, hfail⟩ := hD d ε Λ hΛ lam hlam hr
  refine ⟨p, q₀, v, hng, han, hv, hsmall, hdist, fun j => ?_⟩
  obtain ⟨φ, hφ, hflow, hs, hs0, hsamp⟩ := hfail j
  exact ⟨φ, hφ, hflow, hs, hs0, fun Ω _ P _ ξ ζ hS =>
    ⟨hsamp Ω P ξ ζ hS, sample_observation ε hφ hS (hsamp Ω P ξ ζ hS)⟩⟩

end SGF
