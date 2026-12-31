module
public import SinkhornGradientFlow.GaussianTarget.Reference
public import SinkhornGradientFlow.Plans.ConditionalMean

/-! # The conditional mean of the Gaussian self plan

For `γ = N(0, diag β)` the conditional law of `π_{γ,γ}` at every `x` is `P(x,·) = N(Γx, εΓ)`, so its mean is `Γx`
(manuscript, lines 3859-3882 and 4414). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {d : ℕ} {ε : Coeff} {β ρ : Fin d → ℝ} {γ : PTwo (E d)}

/-- the conditional law of the Gaussian self plan, at every point -/
theorem rowLaw_gaussPot (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) (x : E d) : rowLaw ε γ (gaussPot ε ρ) x = gaussRow ε ρ x := by
  have hg : Measurable (gaussPot ε ρ : E d → ℝ) := measurable_gaussPot
  have h1 := gausskernel hρ x
  rw [← hγ] at h1
  have e (y : E d) : Real.exp ((⟪x, y⟫ - gaussPot ε ρ x - gaussPot ε ρ y) / ε.1) =
      Real.exp ((⟪x, y⟫ - gaussPot ε ρ y) / ε.1) / Real.exp (gaussPot ε ρ x / ε.1) := by
    rw [← Real.exp_sub]; congr 1; ring
  have h2 : ∫⁻ y, ENNReal.ofReal (Real.exp ((⟪x, y⟫ - gaussPot ε ρ x - gaussPot ε ρ y) / ε.1)) ∂γ.meas = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← h1, measure_univ]
  have h3 : ∫ y, Real.exp ((⟪x, y⟫ - gaussPot ε ρ x - gaussPot ε ρ y) / ε.1) ∂γ.meas = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (Real.exp_pos _).le) (by fun_prop), h2,
      ENNReal.toReal_one]
  simp only [e] at h3
  rw [integral_div, div_eq_one_iff_eq (Real.exp_pos _).ne'] at h3
  rw [rowLaw, Measure.tilted, h3, h1]
  simp only [e]

/-- the conditional mean of the Gaussian self plan is `x ↦ Γx` -/
theorem condMean_gaussian (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) (x : E d) : condMean ε γ γ x = scalePoint ρ x := by
  rw [(isDualPair_gaussPot hγ hρ).condMean_eq, rowLaw_gaussPot hγ hρ, gaussRow]
  exact integral_id_multivariateGaussian

end SGF
