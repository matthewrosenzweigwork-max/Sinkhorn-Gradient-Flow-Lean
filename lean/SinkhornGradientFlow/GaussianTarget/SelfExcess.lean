module
public import SinkhornGradientFlow.GaussianTarget.CrossEntropy
import SinkhornGradientFlow.GaussianTarget.Bridge
import SinkhornGradientFlow.Plans.SelfPlan
import SinkhornGradientFlow.Plans.Payoff
import SinkhornGradientFlow.Flow.Empirical

/-! # The self term is nonnegative

`ℓ_q ≥ 0`, a consequence of (mass-b) of the manuscript (line 4144) and Jensen's inequality:
`∫ f_γ dq ≤ A(q,q)/2`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF
variable {d : ℕ} {ε : Coeff} {β ρ : Fin d → ℝ}

theorem integral_gaussPot_le (hβ : ∀ i, 0 < β i) (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) (q : PTwo (E d)) :
    ∫ x, gaussPot ε ρ x ∂q.meas ≤ payoff ε q q / 2 := by
  have hε := ε.2
  obtain ⟨f, h⟩ := exists_isDualPair_self ε q
  have hf := h.measurable_left
  have hg : Measurable (gaussPot ε ρ : E d → ℝ) := measurable_gaussPot
  have hG : HasFiniteMoment 2 (multivariateGaussian (0 : E d) (Matrix.diagonal β)) :=
    hasFiniteMoment_iff_memLp_id.2 IsGaussian.memLp_two_id
  obtain ⟨γ, hγ⟩ : ∃ γ : PTwo (E d), γ.meas = multivariateGaussian 0 (Matrix.diagonal β) :=
    ⟨.mk ⟨multivariateGaussian 0 (Matrix.diagonal β), inferInstance⟩ hG, PTwo.meas_mk _ _⟩
  have hb := (h.bridgeWeight_univ_le hρ hγ).2
  rw [bridgeWeight, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hb
  have hm : Measurable fun x => Real.exp ((gaussPot ε ρ x - f x) / ε.1) := by fun_prop
  have hi : Integrable (fun x => Real.exp ((gaussPot ε ρ x - f x) / ε.1)) q.meas := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => (Real.exp_pos _).le)]
    exact hb.trans_lt ENNReal.one_lt_top
  have h1 : ∫ x, Real.exp ((gaussPot ε ρ x - f x) / ε.1) ∂q.meas ≤ 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (Real.exp_pos _).le) hm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hb)
  have i1 : Integrable (fun x => gaussPot ε ρ x - f x) q.meas := (integrable_gaussPot q).sub h.integrable.1
  have i2 : Integrable (fun x => (gaussPot ε ρ x - f x) / ε.1 + 1) q.meas :=
    (i1.div_const ε.1).add (integrable_const 1)
  have h2 := integral_mono i2 hi fun x => Real.add_one_le_exp ((gaussPot ε ρ x - f x) / ε.1)
  rw [integral_add (i1.div_const ε.1) (integrable_const 1), integral_div, integral_const, probReal_univ, one_smul] at h2
  have h3 : ∫ x, (gaussPot ε ρ x - f x) ∂q.meas ≤ 0 := by
    by_contra! hc
    have := div_pos hc hε
    linarith
  rw [integral_sub (integrable_gaussPot q) h.integrable.1] at h3
  rw [(payoff_spec ε q q).1 f f h]
  linarith

/-- `ℓ_q ≥ 0` -/
theorem selfExcess_nonneg (hβ : ∀ i, 0 < β i) (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) (q : PTwo (E d)) :
    0 ≤ selfExcess ε ρ q :=
  mul_nonneg (inv_nonneg.2 ε.2.le) (sub_nonneg.2 (integral_gaussPot_le hβ hρ q))

end SGF
