module
public import SinkhornGradientFlow.Defs.Basic

/-! # Second moments and the quadratic cost

Finite second moments of the elements of `PTwo V`, integrability of the dot product, of the norms and of the
quadratic cost against every coupling. Used throughout Section 3.1 of the manuscript (lines 2395–2480). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem Coeff.nn_ne_zero (ε : Coeff) : Coeff.nn ε ≠ 0 := fun h => ε.2.ne' (congrArg NNReal.toReal h)

@[simp] theorem Coeff.coe_nn (ε : Coeff) : ((Coeff.nn ε : ℝ≥0) : ℝ) = ε.1 := rfl

theorem PTwo.hasFiniteMoment (q : PTwo V) : HasFiniteMoment 2 q.meas := by
  exact WassersteinSpace.hasFiniteMoment q

theorem PTwo.memLp_id (q : PTwo V) : MemLp (fun x => x) 2 q.meas := hasFiniteMoment_iff_memLp_id.1 q.hasFiniteMoment

theorem PTwo.integrable_sq (q : PTwo V) : Integrable (fun x => ‖x‖ ^ 2) q.meas :=
  (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 q.memLp_id

theorem PTwo.integrable_id (q : PTwo V) : Integrable (fun x => x) q.meas := q.memLp_id.integrable (by norm_num)

theorem PTwo.integrable_norm (q : PTwo V) : Integrable (fun x => ‖x‖) q.meas := q.integrable_id.norm

theorem measurable_halfSqCost :
    Measurable (halfSqCost : V × V → ℝ≥0∞) := by
  unfold halfSqCost; fun_prop

theorem halfSqCost_ne_top (z : V × V) : halfSqCost z ≠ ⊤ := ENNReal.ofReal_ne_top

theorem toReal_halfSqCost (z : V × V) : (halfSqCost z).toReal = ‖z.1 - z.2‖ ^ 2 / 2 :=
  ENNReal.toReal_ofReal (by positivity)

section coupling
variable {q ν : PTwo V} {π : Measure (V × V)}

theorem integrable_inner_of_isCoupling (hπ : IsCoupling π q.meas ν.meas) :
    Integrable (fun z : V × V => ⟪z.1, z.2⟫) π := by
  have h1 := hπ.integrable_comp_fst q.integrable_sq
  have h2 := hπ.integrable_comp_snd ν.integrable_sq
  refine (h1.add h2).mono' (by fun_prop) (ae_of_all _ fun z => ?_)
  have := abs_real_inner_le_norm z.1 z.2
  rw [Real.norm_eq_abs]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖z.1‖ - ‖z.2‖), sq_nonneg (‖z.1‖ + ‖z.2‖)]

theorem integrable_sq_sub_of_isCoupling (hπ : IsCoupling π q.meas ν.meas) :
    Integrable (fun z : V × V => ‖z.1 - z.2‖ ^ 2 / 2) π := by
  have h1 := hπ.integrable_comp_fst q.integrable_sq
  have h2 := hπ.integrable_comp_snd ν.integrable_sq
  refine (((h1.add h2).div_const 2).sub (integrable_inner_of_isCoupling hπ)).congr (ae_of_all _ fun z => ?_)
  simp only [Pi.sub_apply, Pi.add_apply, norm_sub_sq_real]
  ring

theorem lintegral_halfSqCost_eq (hπ : IsCoupling π q.meas ν.meas) :
    ∫⁻ z, halfSqCost z ∂π = ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ^ 2 / 2 ∂π) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_sq_sub_of_isCoupling hπ) (ae_of_all _ fun z => by positivity)).symm

theorem lintegral_halfSqCost_ne_top (hπ : IsCoupling π q.meas ν.meas) : ∫⁻ z, halfSqCost z ∂π ≠ ⊤ := by
  rw [lintegral_halfSqCost_eq hπ]; exact ENNReal.ofReal_ne_top

theorem integral_sq_sub_of_isCoupling (hπ : IsCoupling π q.meas ν.meas) :
    ∫ z, ‖z.1 - z.2‖ ^ 2 / 2 ∂π =
      (∫ x, ‖x‖ ^ 2 ∂q.meas) / 2 + (∫ x, ‖x‖ ^ 2 ∂ν.meas) / 2 - ∫ z, ⟪z.1, z.2⟫ ∂π := by
  have h1 := hπ.integrable_comp_fst q.integrable_sq
  have h2 := hπ.integrable_comp_snd ν.integrable_sq
  have h3 := integrable_inner_of_isCoupling hπ
  rw [← hπ.integral_comp_fst (f := fun x => ‖x‖ ^ 2) (by fun_prop),
    ← hπ.integral_comp_snd (f := fun x => ‖x‖ ^ 2) (by fun_prop), ← integral_div, ← integral_div,
    ← integral_add (h1.div_const 2) (h2.div_const 2)]
  refine (integral_congr_ae (ae_of_all _ fun z => ?_)).trans (integral_sub ((h1.div_const 2).add (h2.div_const 2)) h3)
  simp only [norm_sub_sq_real]
  ring

end coupling

theorem entropicTransportCost_ne_top (ε : Coeff) (q ν : PTwo V) :
    entropicTransportCost halfSqCost (Coeff.nn ε) q.meas ν.meas ≠ ⊤ :=
  entropicTransportCost_ne_top_of_lintegral_ne_top (lintegral_halfSqCost_ne_top (isCoupling_prod _ _)) _

theorem ofReal_entropicCost (ε : Coeff) (q ν : PTwo V) :
    ENNReal.ofReal (entropicCost ε q ν) = entropicTransportCost halfSqCost (Coeff.nn ε) q.meas ν.meas :=
  ENNReal.ofReal_toReal (entropicTransportCost_ne_top ε q ν)

end SGF
