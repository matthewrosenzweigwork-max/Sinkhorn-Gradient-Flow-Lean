module
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.Defs.Particles

/-! # The definitions for the way from Proposition 7.1 to Theorem 2.11 and Corollary 7.2

Manuscript, l. 8693–8833. Definitions: the projection and the tube of Proposition 7.1, the cutoff of l. 8711, the last part of
7.1 for a test, and the conclusions of Theorem 2.11 for one target. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.StartText

variable {d : ℕ}

/-- `π₁`, the projection onto the coordinates in `I`, as in Proposition 7.1 -/
def proj (I : Finset (Fin d)) (x : E d) : E d := WithLp.toLp 2 fun j => if j ∈ I then x j else 0

/-- `{x : dist(π₁ x, Γ) ≤ r}`, the set of Proposition 7.1 -/
def tube {n : ℕ} (I : Finset (Fin d)) (Γ : Fin n → ℝ → E d) (r : ℝ) : Set (E d) :=
  {x | ∃ i, ∃ s ∈ Icc (0 : ℝ) 1, dist (proj I x) (Γ i s) ≤ r}

/-- `Γ_*`, the union of the curves -/
def curves {n : ℕ} (Γ : Fin n → ℝ → E d) : Set (E d) := ⋃ i, Γ i '' Icc (0 : ℝ) 1

/-- `φ(x) = min {1, (2 - r⁻¹ dist(π₁ x, Γ_*))₊}` -/
def cutoff {n : ℕ} (I : Finset (Fin d)) (Γ : Fin n → ℝ → E d) (r : ℝ) (x : E d) : ℝ :=
  min 1 (max 0 (2 - r⁻¹ * Metric.infDist (proj I x) (curves Γ)))

/-- the curves of Proposition 7.1: `n` curves in the coordinates `I` of total length at most `l` -/
def IsCurveFamily {n : ℕ} (I : Finset (Fin d)) (l : ℝ≥0) (Γ : Fin n → ℝ → E d) : Prop :=
  (∀ i, ContinuousOn (Γ i) (Icc 0 1) ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ j ∉ I, Γ i s j = 0) ∧
    ∑ i, eVariationOn (Γ i) (Icc 0 1) ≤ l

/-- (ng:inputs) and (ng:tube) at the initial variance `σ²`, with the test `φ` in place of the tube -/
def TestAtLeast (ε : Coeff) (p : PTwo (E d)) (φ : E d → ℝ) (m₀ σ : ℝ) : Prop :=
  ∃ h₀ δ₀ a₀ C₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ 0 < δ₀ ∧ 0 < a₀ ∧ a₀ < m₀ / 8 ∧
    ∫ y, Real.exp (a₀ * ‖y‖ ^ 2) ∂p.meas < C₀ ∧
    ∀ g : PTwo (E d), g.meas = scaledGaussian d σ → ∀ (N M : ℕ) [NeZero N] [NeZero M]
      (x : Fin N → E d) (y : Fin M → E d), dist (empirical x) g + dist (empirical y) p < δ₀ →
      ∫ y, Real.exp (a₀ * ‖y‖ ^ 2) ∂(empirical y).meas ≤ C₀ →
      ∀ h : ℕ → ℝ, (∀ j, 0 < h j ∧ h j ≤ h₀) → ∀ k,
      0.98 ≤ ∫ x, φ x ∂(iterate ε (empirical y) h (empirical x) k).meas

/-- the conclusions of Theorem 2.11 for one target `p` (`GaussianStartFailure` without the quantifier over `p`) -/
def FailsAt (ε : Coeff) (δ κ : ℝ) (γ p : PTwo (E d)) : Prop :=
  ∃ (U φ : E d → ℝ) (h₀ m : ℝ), HasPotential p U ∧ AnalyticOnNhd ℝ U univ ∧
    ∫ x, x ∂p.meas = 0 ∧ IsTest φ ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ 0 < m ∧ HessianGE m U ∧
    HessianLE ((1 + δ) * m) U ∧
    ∃ 𝒱 𝒰 : Set (PTwo (E d)), IsOpen 𝒱 ∧ γ ∈ 𝒱 ∧ IsOpen 𝒰 ∧ p ∈ 𝒰 ∧
      ∀ q₀ ∈ 𝒱, ∀ p' ∈ 𝒰 ∩ targetClass ⊤ m ((1 + δ) * m),
        (∀ q, IsFlow (fun _ => ε) p' q → q 0 = q₀ → ∀ t ≥ 0, κ ≤ gap φ (q t) p') ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (ξ ζ : ℕ → Ω → E d), IsSampling P q₀ p' ξ ζ → ∀ᵐ w ∂P, ∃ n₀ : ℕ,
          ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M → ∀ h : ℕ → ℝ,
          (∀ j, 0 < h j ∧ h j ≤ h₀) → ∀ k, κ ≤ gap φ (particleLaw ε h ξ ζ N M k w) p'

end SGF.StartText
