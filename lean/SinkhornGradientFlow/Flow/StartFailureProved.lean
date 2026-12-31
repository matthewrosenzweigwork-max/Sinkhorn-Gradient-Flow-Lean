module
public import SinkhornGradientFlow.Flow.EndHypotheses
public import SinkhornGradientFlow.Flow.StartDefs
public import SinkhornGradientFlow.Independent.EndSetup
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import SinkhornGradientFlow.Flow.StagesProved
import SinkhornGradientFlow.Flow.ConfinePolygon
import SinkhornGradientFlow.Flow.SmallVarianceOf
import SinkhornGradientFlow.Flow.StartSingle
import SinkhornGradientFlow.Flow.StartFailure
import SinkhornGradientFlow.Flow.AnisoRatio
import SinkhornGradientFlow.Slow.SlowConfinement

/-! # Proposition 7.1, Theorem 2.11 and Corollary 7.2

The proofs are the implications proved before, applied to `SGF.startup` and `SGF.slow_confinement`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section

namespace SGF.EndText
variable {J e e' : ℕ} [NeZero J]

/-- Proposition C.11, as the hypothesis of the implications in `Flow` -/
theorem slowConfinementText : SlowConfinementText := SGF.slow_confinement

/-- **l. 18622–18626 and 18660–18710**: from the first mesh point after `T₂` on, the first block stays within `t^{17/4}`
of the designated site outside a set of labels of mass `t^1700`, for every finite number of steps. The hypothesis
`tail` is (ng:eq:ng-tail) -/
theorem confine_polygon {J e e' : ℕ} [NeZero J] (D : Setup J e e') {a₀ : ℝ} (ha : 0 < a₀) (C₀ K : ℝ) :
    ∃ Λ₀ : ℝ, ∀ Λ ≥ Λ₀, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ε : Coeff, ε.1 = t⁻¹ →
      ∀ pt : PTwo (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')), dist pt (D.p t) ≤ t ^ 30000 →
      ∃ δ₀ > 0, ∃ h₀ > 0, h₀ ≤ 1 ∧ ∀ p' : PTwo (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')), dist p' pt < δ₀ →
        GaussianMomentLE a₀ C₀ p'.meas → ∀ h : ℕ → ℝ, (∀ j, 0 < h j ∧ h j ≤ h₀) →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (lab : Ω → (Fin D.S.n × Fin D.S'.n) × ℝ)
          (X : ℕ → Lp (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')) 2 P)
          (Xb : Lp (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')) 2 P),
          HasLaw lab (labelMeasure D.B D.S D.S') P →
          (∀ k, X (k + 1) =ᵐ[P] fun w => X k w + h k • velocity ε (lawOf (X k)) p' (X k w)) →
          (∀ k, ∀ F : Set Ω, MeasurableSet F → eLpNorm (F.indicator (X k)) 2 P ≤
            ENNReal.ofReal (δ₀ + K * t ^ (-(1 / 2) : ℝ) * P.real F ^ (1 / 4 : ℝ))) →
          ‖X 0 - Xb‖ ≤ 3 * t ^ 900 →
          eLpNorm (fun w => Xb w - D.goal (cutL Λ t) (lab w)) ⊤ P ≤ ENNReal.ofReal (t ^ 27) →
          P.real {w | t ^ 27 < ‖X 0 w - Xb w‖} ≤ t ^ 1700 ∧
          ∀ k, P.real {w | t ^ (17 / 4 : ℝ) ≤ ‖blockOne (X k w) - D.S.x (lab w).1.1‖} ≤ t ^ 1700 :=
  confine_polygon_of slowConfinementText D ha C₀ K

end SGF.EndText

namespace SGF

/-- **Proposition 7.1** -/
theorem small_initial_variance : ∀ᶠ d : ℕ in atTop, ∀ δ > 0, ∃ (m₀ : ℝ) (C : ℕ) (I : Finset (Fin d)),
    0 < m₀ ∧ 2 ≤ I.card ∧ ∀ r : ℝ, 0 < r → r < 1 →
    ∃ (ε : Coeff) (p : PTwo (E d)) (Γ : Fin C → ℝ → E d),
      p ∈ targetClass ⊤ m₀ ((1 + δ) * m₀) ∧ HasAnalyticDensity p.meas ∧ ∫ x, x ∂p.meas = 0 ∧
      (∀ v : E d, 1 / 2 * ‖v‖ ^ 2 ≤ covarianceBilin p.meas v v ∧
        covarianceBilin p.meas v v ≤ 2 * ‖v‖ ^ 2) ∧
      (∀ i, ContinuousOn (Γ i) (Icc 0 1) ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ j ∉ I, Γ i s j = 0) ∧
      ∑ i, eVariationOn (Γ i) (Icc 0 1) ≤ C ∧
      ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∃ h₀ δ₀ a₀ C₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ 0 < δ₀ ∧ 0 < a₀ ∧ a₀ < m₀ / 8 ∧
        ∫ y, Real.exp (a₀ * ‖y‖ ^ 2) ∂p.meas < C₀ ∧
        ∀ (g : PTwo (E d)), g.meas = scaledGaussian d σ → ∀ (N M : ℕ) [NeZero N] [NeZero M]
          (x : Fin N → E d) (y : Fin M → E d), dist (empirical x) g + dist (empirical y) p < δ₀ →
          ∫ y, Real.exp (a₀ * ‖y‖ ^ 2) ∂(empirical y).meas ≤ C₀ →
          ∀ h : ℕ → ℝ, (∀ j, 0 < h j ∧ h j ≤ h₀) → ∀ k,
          0.98 ≤ (iterate ε (empirical y) h (empirical x) k).meas.real
            {x | ∃ i, ∃ s ∈ Icc (0 : ℝ) 1,
              dist (WithLp.toLp 2 fun j => if j ∈ I then x j else 0) (Γ i s) ≤ r} :=
  small_initial_variance_of EndText.startupText EndText.slowConfinementText

namespace StartText

/-- **l. 8693–8714**: a single test for all the iterates; `r`, the target and the test are fixed before `σ` tends to zero -/
theorem single_test : ∀ᶠ d : ℕ in atTop, ∀ δ > 0, ∃ (m₀ : ℝ) (r : ℝ≥0) (ε : Coeff) (p : PTwo (E d)) (φ : E d → ℝ),
    0 < m₀ ∧ 0 < r ∧ r < 1 ∧ p ∈ targetClass ⊤ m₀ ((1 + δ) * m₀) ∧ HasAnalyticDensity p.meas ∧ ∫ x, x ∂p.meas = 0 ∧
      (∀ v : E d, 1 / 2 * ‖v‖ ^ 2 ≤ covarianceBilin p.meas v v ∧ covarianceBilin p.meas v v ≤ 2 * ‖v‖ ^ 2) ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ LipschitzWith r⁻¹ φ ∧ ∫ x, φ x ∂p.meas ≤ 0.01 ∧
      ∀ᶠ σ in 𝓝[>] (0 : ℝ), TestAtLeast ε p φ m₀ σ :=
  single_test_of SGF.small_initial_variance

/-- **l. 8778–8799**: Theorem 2.11 with the covariance of the target that its proof gives, `ε/(2ε_*) I ≤ Cov p ≤ 2ε/ε_* I`, where `ε_*`
depends only on `d` and `δ` -/
theorem start_failure_cov : ∀ᶠ d : ℕ in atTop, ∀ δ > 0, ∃ es ε₀ : ℝ, 0 < es ∧ ∀ ε : Coeff, ε₀ ≤ ε.1 →
    ∀ γ : PTwo (E d), γ.meas = stdGaussian (E d) → ∃ p : PTwo (E d), FailsAt ε δ (4 / 5) γ p ∧
      ∀ v : E d, ε.1 / (2 * es) * ‖v‖ ^ 2 ≤ covarianceBilin p.meas v v ∧
        covarianceBilin p.meas v v ≤ 2 * ε.1 / es * ‖v‖ ^ 2 :=
  start_failure_cov_of single_test

/-- **l. 8802–8807 and 8825–8833**: Corollary 7.2 with the ratio of the variances: `λ_max(Cov γ') / λ_min(Cov p) ≤ 4ε_*/ε'`, where `ε'`
may be any sufficiently large number and `ε_*` depends only on `d` and `δ` -/
theorem aniso_ratio : ∀ᶠ d : ℕ in atTop, ∀ δ > 0, ∃ es ε₀ : ℝ, 0 < es ∧ ∀ ε ε' : Coeff, ε₀ ≤ ε'.1 →
    ∃ (S : Matrix (Fin d) (Fin d) ℝ) (γ p : PTwo (E d)), S.PosDef ∧ (∀ c : ℝ, S ≠ c • 1) ∧
      γ.meas = multivariateGaussian 0 S ∧ FailsAt ε δ (4 / 5 * min 1 √(ε.1 / ε'.1)) γ p ∧
      ∀ u v : E d, covarianceBilin γ.meas u u * ‖v‖ ^ 2 ≤ 4 * es / ε'.1 * covarianceBilin p.meas v v * ‖u‖ ^ 2 :=
  aniso_ratio_of start_failure_cov

end StartText

/-- **Theorem 2.11** -/
theorem gaussian_start_failure : ∀ᶠ d : ℕ in atTop, ∀ δ > 0, ∃ ε₀ : ℝ, ∀ ε : Coeff, ε₀ ≤ ε.1 →
    ∃ (p : PTwo (E d)) (U φ : E d → ℝ) (h₀ m : ℝ), HasPotential p U ∧ AnalyticOnNhd ℝ U univ ∧
      ∫ x, x ∂p.meas = 0 ∧ IsTest φ ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ 0 < m ∧ HessianGE m U ∧
      HessianLE ((1 + δ) * m) U ∧ ∀ γ : PTwo (E d), γ.meas = stdGaussian (E d) →
      ∃ 𝒱 𝒰 : Set (PTwo (E d)), IsOpen 𝒱 ∧ γ ∈ 𝒱 ∧ IsOpen 𝒰 ∧ p ∈ 𝒰 ∧
        ∀ q₀ ∈ 𝒱, ∀ p' ∈ 𝒰 ∩ targetClass ⊤ m ((1 + δ) * m),
          (∀ q, IsFlow (fun _ => ε) p' q → q 0 = q₀ → ∀ t ≥ 0, 4 / 5 ≤ gap φ (q t) p') ∧
          ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (ξ ζ : ℕ → Ω → E d), IsSampling P q₀ p' ξ ζ → ∀ᵐ w ∂P, ∃ n₀ : ℕ,
            ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M → ∀ h : ℕ → ℝ,
            (∀ j, 0 < h j ∧ h j ≤ h₀) → ∀ k, 4 / 5 ≤ gap φ (particleLaw ε h ξ ζ N M k w) p' :=
  StartText.gaussian_start_failure_of StartText.start_failure_cov

/-- **Corollary 7.2** -/
theorem anisotropic_start_failure : ∀ᶠ d : ℕ in atTop, ∀ δ > 0, ∀ ε : Coeff,
    ∃ (S : Matrix (Fin d) (Fin d) ℝ) (γ : PTwo (E d)) (κ : ℝ), S.PosDef ∧ (∀ c : ℝ, S ≠ c • 1) ∧
      γ.meas = multivariateGaussian 0 S ∧ 0 < κ ∧ GaussianStartFailure ε δ κ γ :=
  StartText.anisotropic_start_failure_of StartText.aniso_ratio

end SGF
