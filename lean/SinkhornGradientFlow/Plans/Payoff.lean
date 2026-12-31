module
public import SinkhornGradientFlow.Plans.OptimalPlanSpec
public import SinkhornGradientFlow.Defs.Shared
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

/-! # F9: the payoff `A(q,ν)`

`A(q,ν) = ∫ f dq + ∫ g dν` for every dual pair, and `A(q,ν)` is the maximum in (s2:payoff) of the manuscript
(lines 737 and 2444). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q ν : PTwo V} {f g : V → ℝ}

/-- the regularised cost of a coupling of finite entropy, in terms of its payoff -/
theorem toReal_cost_eq {π : Measure (V × V)} (hπ : IsCoupling π q.meas ν.meas)
    (hKL : InformationTheory.klDiv π (q.meas.prod ν.meas) ≠ ⊤) :
    ∫⁻ z, halfSqCost z ∂π + (Coeff.nn ε : ℝ≥0∞) * InformationTheory.klDiv π (q.meas.prod ν.meas) ≠ ⊤ ∧
    (∫⁻ z, halfSqCost z ∂π + (Coeff.nn ε : ℝ≥0∞) * InformationTheory.klDiv π (q.meas.prod ν.meas)).toReal =
      (∫ x, ‖x‖ ^ 2 ∂q.meas) / 2 + (∫ x, ‖x‖ ^ 2 ∂ν.meas) / 2 -
        (∫ z, ⟪z.1, z.2⟫ ∂π - ε.1 * (InformationTheory.klDiv π (q.meas.prod ν.meas)).toReal) := by
  have h1 := lintegral_halfSqCost_ne_top hπ
  have h2 := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := Coeff.nn ε)) hKL
  refine ⟨ENNReal.add_ne_top.2 ⟨h1, h2⟩, ?_⟩
  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, lintegral_halfSqCost_eq hπ,
    ENNReal.toReal_ofReal (integral_nonneg fun z => by positivity), integral_sq_sub_of_isCoupling hπ,
    ENNReal.coe_toReal, Coeff.coe_nn]
  ring

/-- the relative entropy of any coupling absolutely continuous with respect to `q ⊗ ν`, in terms of the plan `π`
with potentials `f`, `g`: the density of `π` has integrable logarithm -/
theorem IsDualPair.integral_log_density (h : IsDualPair ε q ν f g) {γ : Measure (V × V)}
    (hγ : IsCoupling γ q.meas ν.meas) :
    Integrable (fun z : V × V => (⟪z.1, z.2⟫ - f z.1 - g z.2) / ε.1) γ ∧
    ∫ z, (⟪z.1, z.2⟫ - f z.1 - g z.2) / ε.1 ∂γ =
      (∫ z, ⟪z.1, z.2⟫ ∂γ - ∫ x, f x ∂q.meas - ∫ y, g y ∂ν.meas) / ε.1 := by
  have h1 := integrable_inner_of_isCoupling hγ
  have h2 := hγ.integrable_comp_fst h.integrable.1
  have h3 := hγ.integrable_comp_snd h.integrable.2
  refine ⟨((h1.sub h2).sub h3).div_const _, ?_⟩
  rw [integral_div, ← hγ.integral_comp_fst h.integrable.1.1, ← hγ.integral_comp_snd h.integrable.2.1]
  congr 1
  exact (integral_sub (h1.sub h2) h3).trans (by rw [integral_sub' h1 h2])

/-- the relative entropy of the optimal plan -/
theorem IsDualPair.toReal_klDiv (h : IsDualPair ε q ν f g) :
    (InformationTheory.klDiv (optimalPlan ε q ν) (q.meas.prod ν.meas)).toReal =
      (∫ z, ⟪z.1, z.2⟫ ∂optimalPlan ε q ν - ∫ x, f x ∂q.meas - ∫ y, g y ∂ν.meas) / ε.1 := by
  have hac : optimalPlan ε q ν ≪ q.meas.prod ν.meas := by
    rw [h.optimalPlan_eq]; exact withDensity_absolutelyContinuous _ _
  rw [InformationTheory.toReal_klDiv_of_measure_eq hac (by simp),
    ← (h.integral_log_density (isCoupling_optimalPlan ε q ν)).2]
  refine integral_congr_ae ?_
  have hf := h.measurable_left
  have hg := h.measurable_right
  have := hac.ae_le (llr_withDensity_exp (R := q.meas.prod ν.meas)
    (f := fun z => (⟪z.1, z.2⟫ - f z.1 - g z.2) / ε.1) (by fun_prop))
  rwa [← h.optimalPlan_eq] at this

theorem payoff_spec (ε : Coeff) (q ν : PTwo V) :
    (∀ f g, IsDualPair ε q ν f g → payoff ε q ν = ∫ x, f x ∂q.meas + ∫ y, g y ∂ν.meas) ∧
    IsGreatest {a : ℝ | ∃ π, IsCoupling π q.meas ν.meas ∧
      InformationTheory.klDiv π (q.meas.prod ν.meas) ≠ ⊤ ∧
      a = ∫ z, ⟪z.1, z.2⟫ ∂π - ε.1 * (InformationTheory.klDiv π (q.meas.prod ν.meas)).toReal}
      (payoff ε q ν) := by
  have hπ := isCoupling_optimalPlan ε q ν
  have hKL := klDiv_optimalPlan_ne_top ε q ν
  have hval : payoff ε q ν = ∫ z, ⟪z.1, z.2⟫ ∂optimalPlan ε q ν -
      ε.1 * (InformationTheory.klDiv (optimalPlan ε q ν) (q.meas.prod ν.meas)).toReal := by
    rw [payoff, entropicCost, ← (isOptimalPlan_optimalPlan ε q ν).2, (toReal_cost_eq hπ hKL).2]
    ring
  refine ⟨fun f g h => ?_, ⟨_, hπ, hKL, hval⟩, ?_⟩
  · have hε := ε.2
    rw [hval, h.toReal_klDiv]
    field_simp
    ring
  · rintro a ⟨γ, hγ, hγK, rfl⟩
    have h1 := ENNReal.toReal_mono (toReal_cost_eq (ε := ε) hγ hγK).1
      (entropicTransportCost_le hγ halfSqCost (Coeff.nn ε))
    rw [(toReal_cost_eq hγ hγK).2] at h1
    rw [payoff, entropicCost]
    linarith

end SGF
