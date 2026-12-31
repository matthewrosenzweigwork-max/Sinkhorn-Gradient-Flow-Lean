module

public import SinkhornGradientFlow.DefsB.Rest4
public import SinkhornGradientFlow.Plans.Payoff
import SinkhornGradientFlow.Plans.BasePoint
import SinkhornGradientFlow.Plans.RowLaw

/-!
# Lemma C.2, the energy coefficients: the value of the variational problem

Manuscript lines 15708–15717: `A_b(q,ν) = ∫ w_{q,ν} dq + ∫ log S dν`, with `A_b` the supremum of
`b ∫ x·y dπ - KL(π ‖ q ⊗ ν)` over the couplings `π`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace Nat

noncomputable section

namespace SGF

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- the payoff divided by the coefficient, through the normalised potential -/
theorem inv_mul_payoff_eq_integral_logPartition (ε : Coeff) (q ν : PTwo V)
    (hν : HasGaussianMoment ν.meas ∨ ν = q) :
    ε.1⁻¹ * payoff ε q ν = ∫ x, logPartition ε q ν x ∂q.meas +
      ∫ y, Real.log (∫ x, Real.exp (ε.1⁻¹ * ⟪x, y⟫ - logPartition ε q ν x) ∂q.meas) ∂ν.meas := by
  have : IsProbabilityMeasure q.meas := (q : ProbabilityMeasure V).2
  have : IsProbabilityMeasure ν.meas := (ν : ProbabilityMeasure V).2
  have hε := ε.2
  obtain ⟨f, g, h, hw⟩ := (existsUnique_logPartition ε q ν).choose_spec.1
  change ∀ x, logPartition ε q ν x = _ at hw
  have U0 : 0 < ∫ y, Real.exp ((⟪(0 : V), y⟫ - g y) / ε.1) ∂ν.meas :=
    integral_exp_pos (h.rowFinite hν 0).1
  set c := Real.log (∫ y, Real.exp ((⟪(0 : V), y⟫ - g y) / ε.1) ∂ν.meas) with hc
  have w_ae : ∀ᵐ x ∂q.meas, logPartition ε q ν x = f x / ε.1 - c := by
    filter_upwards [h.ae_exp_eq] with x hx
    rw [hw x, hx.2, Real.log_div (Real.exp_pos _).ne' U0.ne', Real.log_exp]
  have S_ae : ∀ᵐ y ∂ν.meas,
      Real.log (∫ x, Real.exp (ε.1⁻¹ * ⟪x, y⟫ - logPartition ε q ν x) ∂q.meas) = g y / ε.1 + c := by
    filter_upwards [h.swap.ae_exp_eq] with y hy
    have e : ∫ x, Real.exp (ε.1⁻¹ * ⟪x, y⟫ - logPartition ε q ν x) ∂q.meas
        = Real.exp (g y / ε.1) * Real.exp c := by
      rw [← hy.2, ← integral_mul_const]
      refine integral_congr_ae ?_
      filter_upwards [w_ae] with x hx
      rw [hx, ← Real.exp_add, real_inner_comm x y]
      congr 1
      ring
    rw [e, Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
  have fi := h.integrable.1
  have gi := h.integrable.2
  rw [integral_congr_ae w_ae, integral_congr_ae S_ae, integral_sub (fi.div_const _) (integrable_const _),
    integral_add (gi.div_const _) (integrable_const _), integral_div, integral_div,
    (payoff_spec ε q ν).1 f g h]
  simp only [integral_const, probReal_univ, one_smul]
  ring

/-- **l. 15708–15717**: the value of the variational problem through the normalised potential -/
theorem value_formula {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (ε : Coeff) (q ν : PTwo V) (hq : ∃ R, ∀ᵐ x ∂q.meas, ‖x‖ ≤ R)
    (hν : HasGaussianMoment ν.meas) :
    IsGreatest {a : ℝ | ∃ π, IsCoupling π q.meas ν.meas ∧ InformationTheory.klDiv π (q.meas.prod ν.meas) ≠ ⊤ ∧
      a = ε.1⁻¹ * ∫ z, ⟪z.1, z.2⟫ ∂π - (InformationTheory.klDiv π (q.meas.prod ν.meas)).toReal}
      (∫ x, logPartition ε q ν x ∂q.meas +
        ∫ y, Real.log (∫ x, Real.exp (ε.1⁻¹ * ⟪x, y⟫ - logPartition ε q ν x) ∂q.meas) ∂ν.meas) := by
  have hε := ε.2
  rw [← inv_mul_payoff_eq_integral_logPartition ε q ν (Or.inl hν)]
  have key : ∀ I K : ℝ, ε.1⁻¹ * (I - ε.1 * K) = ε.1⁻¹ * I - K := fun I K => by
    rw [mul_sub, inv_mul_cancel_left₀ hε.ne']
  obtain ⟨⟨π, hπ, hK, e⟩, up⟩ := (payoff_spec ε q ν).2
  refine ⟨⟨π, hπ, hK, by rw [e, key]⟩, ?_⟩
  rintro a ⟨γ, hγ, hγK, rfl⟩
  rw [← key]
  exact mul_le_mul_of_nonneg_left (up ⟨γ, hγ, hγK, rfl⟩) (inv_nonneg.2 hε.le)

end SGF
