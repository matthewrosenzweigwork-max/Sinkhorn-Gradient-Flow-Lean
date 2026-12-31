module
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.DefsB.Rest1
import SinkhornGradientFlow.Flow.GaussStep
import SinkhornGradientFlow.Flow.GaussPair

/-! # The plan between two centred Gaussian laws and one step, l. 8535–8561 -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.StepText

/-- **l. 8535–8561**: the plan between two centred Gaussian laws, both conditional means, and one step as a convex combination -/
theorem gaussian_pair (ε : Coeff) {s b : ℝ≥0} (hs : 0 < s) (hb : 0 < b) {q p : PTwo ℝ} (hq : q.meas = gaussianReal 0 (s ^ 2)) (hp : p.meas = gaussianReal 0 (b ^ 2))
    {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    let c : ℝ → ℝ := fun w => (√(ε.1 ^ 2 + 4 * w ^ 2) - ε.1) / 2
    let s' : ℝ := s + h / s * (c (s * b) - c (s ^ 2))
    IsGaussian (optimalPlan ε q p) ∧ ∫ z, z.1 * z.2 ∂optimalPlan ε q p = c (s * b) ∧ c (s * b) / ((s : ℝ) ^ 2 * b ^ 2 - c (s * b) ^ 2) = 1 / ε.1 ∧
      (∀ x, condMean ε q p x = c (s * b) / s ^ 2 * x) ∧ (∀ x, condMean ε q q x = c (s ^ 2) / s ^ 2 * x) ∧
      (∀ w : ℝ, 0 < w → HasDerivAt c (2 * w / √(ε.1 ^ 2 + 4 * w ^ 2)) w ∧ 0 < 2 * w / √(ε.1 ^ 2 + 4 * w ^ 2) ∧ 2 * w / √(ε.1 ^ 2 + 4 * w ^ 2) < 1) ∧
      0 < s' ∧ (step ε p h q).meas = gaussianReal 0 (s' ^ 2).toNNReal ∧
      ∃ x ∈ uIcc ((s : ℝ) ^ 2) (s * b), s' = (1 - h * deriv c x) * s + h * deriv c x * b := by
  intro c s'
  have hs' : (0 : ℝ) < s := hs
  have hb' : (0 : ℝ) < b := hb
  have hq' : q.meas = gaussianReal 0 ((s : ℝ) ^ 2).toNNReal := by rw [hq, ← NNReal.coe_pow, Real.toNNReal_coe]
  have hp' : p.meas = gaussianReal 0 ((b : ℝ) ^ 2).toNNReal := by rw [hp, ← NNReal.coe_pow, Real.toNNReal_coe]
  have hc : 0 < gaussCov ε (s * b) := gaussCov_pos (by positivity)
  have h1 : gaussCov ε (s * b) ^ 2 + ε.1 * gaussCov ε (s * b) = (s : ℝ) ^ 2 * (b : ℝ) ^ 2 := by rw [gaussCov_eq]; ring
  have h2 : gaussCov ε ((s : ℝ) ^ 2) ^ 2 + ε.1 * gaussCov ε ((s : ℝ) ^ 2) = (s : ℝ) ^ 2 * (s : ℝ) ^ 2 := by rw [gaussCov_eq]; ring
  have hε := ε.2
  refine ⟨GaussPair.isGaussian_optimalPlan hs' hb' hc h1 hq' hp', GaussPair.integral_mul_eq hs' hb' hc h1 hq' hp', ?_, GaussPair.condMean_eq hs' hb' hc h1 hq' hp',
    GaussPair.condMean_eq hs' hs' (gaussCov_pos (by positivity)) h2 hq' hq', fun w hw => hasDerivAt_gaussCov hw, gaussNext_pos hs' hb' hh hh1, step_gaussian hs' hb' hq' hp', ?_⟩
  · change gaussCov ε (s * b) / ((s : ℝ) ^ 2 * b ^ 2 - gaussCov ε (s * b) ^ 2) = 1 / ε.1
    rw [← h1, add_sub_cancel_left]; field_simp
  · obtain ⟨x, hx, -, h3⟩ := exists_convex (ε := ε) (h := h) hs' hb'
    exact ⟨x, hx, h3⟩

end SGF.StepText
