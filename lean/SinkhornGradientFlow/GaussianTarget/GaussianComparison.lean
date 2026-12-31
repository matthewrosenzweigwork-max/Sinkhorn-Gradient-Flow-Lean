module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
import SinkhornGradientFlow.GaussianTarget.CrossSobolev
import SinkhornGradientFlow.GaussianTarget.SelfEntropy
import SinkhornGradientFlow.GaussianTarget.CrossSquare
import SinkhornGradientFlow.Plans.SelfFactor

/-! # Comparison with a Gaussian target

Proposition 4.1 (`compare`) of the manuscript (line 3920). -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem gaussian_comparison {d : ℕ} [NeZero d] (ε : Coeff) {β ρ : Fin d → ℝ} (hβ : ∀ i, 0 < β i)
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) {γ : PTwo (E d)}
    (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β)) (q : PTwo (E d)) :
    let e := EuclideanSpace.basisFun (Fin d) ℝ
    let Ds i := selfDefect ε q (e i) (ρ i)
    let Dc i := crossDefect ε q γ (e i) (ρ i) 0
    (∀ i, Ds i + Dc i = β i - ∫ x, x i ^ 2 ∂q.meas -
      (ρ i + (ρ i)⁻¹) * ∫ x, x i * velocity ε q γ x i ∂q.meas) ∧
    0 ≤ sinkhornDiv ε q γ ∧
    sinkhornDiv ε q γ ≤ ∑ i, (β i / ε.1 * Ds i + ρ i / 2 * Dc i) ∧
    ∀ βs, IsGreatest (range β) βs →
      ∑ i, (β i / ε.1 * Ds i + ρ i / 2 * Dc i) ≤ βs / ε.1 * defect ε q γ e ρ 0 := by
  intro e Ds Dc
  have hε := ε.2
  have hDs (i) : 0 ≤ Ds i :=
    mul_nonneg (inv_nonneg.2 (hρ i).1.le) (integral_nonneg fun z => sq_nonneg _)
  have hDc (i) : 0 ≤ Dc i := integral_nonneg fun z => sq_nonneg _
  refine ⟨fun i => selfDefect_add_crossDefect hβ hγ q i (hρ i), ?_, ?_, ?_⟩
  · obtain ⟨f, hf⟩ := exists_isDualPair_self ε q
    obtain ⟨g, hg⟩ := exists_isDualPair_self ε γ
    refine le_trans ?_ (hf.smoothFactor_sub_le hg).2
    exact mul_nonneg (by positivity) (integral_nonneg fun z => sq_nonneg _)
  · obtain ⟨f, hf⟩ := exists_isDualPair_self ε q
    obtain ⟨h1, h2⟩ := hf.self_entropy hρ hγ hβ
    have h3 := crossEntropy_le hβ hγ hρ q
    have h4 : ε.1 * (crossEntropy ε ρ q γ).toReal ≤ ∑ i, ρ i / 2 * Dc i := by
      have h5 := ENNReal.toReal_le_of_le_ofReal
        (Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [(hρ i).1]) (hDc i)) h3
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le] at h5
    have h6 : ∑ i, β i / ε.1 * Ds i = 1 / ε.1 * ∑ i, β i * Ds i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [sinkhornDiv_split hγ hρ, Finset.sum_add_distrib, h6]
    have h7 := h1.trans h2
    linarith
  · intro βs hs
    rw [defect, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨r0, r1, r2⟩ := hρ i
    have h1 : β i ≤ βs := hs.2 (mem_range_self i)
    have h2 : ρ i / 2 ≤ βs / ε.1 := by
      rw [le_div_iff₀ hε]
      nlinarith [mul_pos (hβ i) (pow_pos r0 2)]
    have h3 : β i / ε.1 ≤ βs / ε.1 := by gcongr
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right h3 (hDs i)) (mul_le_mul_of_nonneg_right h2 (hDc i))

end SGF
