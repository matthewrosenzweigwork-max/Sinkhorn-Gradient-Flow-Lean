module
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.Empirical.Hessian
public import SinkhornGradientFlow.Empirical.Labels
import SinkhornGradientFlow.Plans.SelfFactor

/-! # Proposition 3.5 (`emp-descent`, line 3400)

The self payoff of labelled points is convex and `C²` with second derivative at most `L_N`, and an explicit step
of the flow decreases the Sinkhorn divergence for `h L_N < 2`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

/-- a quadratic upper bound from a bound of the second derivative -/
theorem le_quadratic_of_second_deriv_le {g g' g'' : ℝ → ℝ} {C : ℝ} (h1 : ∀ t, HasDerivAt g (g' t) t)
    (h2 : ∀ t, HasDerivAt g' (g'' t) t) (hC : ∀ t, g'' t ≤ C) {h : ℝ} (hh : 0 ≤ h) :
    g h ≤ g 0 + h * g' 0 + C * h ^ 2 / 2 := by
  have d1 : ∀ t, HasDerivAt (fun t => C * t - g' t) (C - g'' t) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul C).fun_sub (h2 t)
  have m1 : Monotone fun t => C * t - g' t :=
    monotone_of_deriv_nonneg (fun t => (d1 t).differentiableAt) fun t => by
      rw [(d1 t).deriv]; exact sub_nonneg.2 (hC t)
  have d2 : ∀ t, HasDerivAt (fun t => t * g' 0 + C * t ^ 2 / 2 - g t) (g' 0 + C * t - g' t) t := fun t => by
    have e := (((hasDerivAt_id' t).mul_const (g' 0)).fun_add
      (((hasDerivAt_pow 2 t).const_mul C).div_const 2)).fun_sub (h1 t)
    refine e.congr_deriv ?_
    norm_num
    ring
  have m2 : MonotoneOn (fun t => t * g' 0 + C * t ^ 2 / 2 - g t) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t _ => (d2 t).continuousAt.continuousWithinAt)
      (fun t _ => (d2 t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(d2 t).deriv]
    have ht0 : 0 ≤ t := interior_subset ht
    have := m1 ht0
    simp only [mul_zero, zero_sub] at this
    linarith
  have := m2 (mem_Ici.2 le_rfl) (mem_Ici.2 hh) hh
  simp only [zero_mul] at this
  norm_num at this
  linarith

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- the self payoff along a line lies above its tangent -/
theorem self_payoff_line (ε : Coeff) {N : ℕ} [NeZero N] (X H : Fin N → V) (t : ℝ) :
    t * ((N : ℝ)⁻¹ * ∑ i, ⟪H i, condMean ε (empirical X) (empirical X) (X i)⟫) ≤
      payoff ε (empirical (X + t • H)) (empirical (X + t • H)) / 2 - payoff ε (empirical X) (empirical X) / 2 := by
  refine le_trans (le_of_eq ?_) (average_inner_self_le_payoff_sub ε X (X + t • H))
  rw [mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, real_inner_smul_left]

/-- the gradient of the self payoff and the lower bound of its second derivative -/
theorem self_payoff_gradient (ε : Coeff) {N : ℕ} [NeZero N] (X H : Fin N → V) :
    fderiv ℝ (fun X : Fin N → V => payoff ε (empirical X) (empirical X) / 2) X H =
      (N : ℝ)⁻¹ * ∑ i, ⟪H i, condMean ε (empirical X) (empirical X) (X i)⟫ ∧
    0 ≤ iteratedFDeriv ℝ 2 (fun X : Fin N → V => payoff ε (empirical X) (empirical X) / 2) X ![H, H] := by
  obtain ⟨f1, f2⟩ := hasDerivAt_line (contDiff_payoff_empirical_self (N := N) (V := V) ε) X H
  replace f2 := f2 0
  set l := (N : ℝ)⁻¹ * ∑ i, ⟪H i, condMean ε (empirical X) (empirical X) (X i)⟫ with hl
  have d1 := fun t => (f1 t).sub ((hasDerivAt_id t).mul_const l)
  have d2 := f2.sub (hasDerivAt_const (0 : ℝ) (1 * l))
  have hmin : ∀ t : ℝ, payoff ε (empirical (X + (0 : ℝ) • H)) (empirical (X + (0 : ℝ) • H)) / 2 - id (0 : ℝ) * l ≤
      payoff ε (empirical (X + t • H)) (empirical (X + t • H)) / 2 - id t * l := fun t => by
    have := self_payoff_line ε X H t
    simp only [zero_smul, add_zero, id, zero_mul, sub_zero]
    linarith
  have h1 := IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall hmin) (d1 0)
  have h2 := nonneg_of_hasDerivAt_of_min d1 d2 hmin
  rw [zero_smul, add_zero] at h1 h2
  exact ⟨by linarith, by linarith⟩

theorem empirical_descent (ε : Coeff) {N : ℕ} [NeZero N] (ν : PTwo V) :
    (ContDiff ℝ 2 (fun X : Fin N → V => payoff ε (empirical X) (empirical X) / 2) ∧
      ∀ X H : Fin N → V,
        0 ≤ iteratedFDeriv ℝ 2 (fun X : Fin N → V => payoff ε (empirical X) (empirical X) / 2) X ![H, H] ∧
        iteratedFDeriv ℝ 2 (fun X : Fin N → V => payoff ε (empirical X) (empirical X) / 2) X ![H, H] ≤
          descentConst N * ((N : ℝ)⁻¹ * ∑ i, ‖H i‖ ^ 2)) ∧
    ∀ (X : Fin N → V) (h : ℝ), 0 < h →
      sinkhornDiv ε (empirical (particleStep ε ν h X)) ν - sinkhornDiv ε (empirical X) ν ≤
        -h * (1 - h * descentConst N / 2) *
          ((N : ℝ)⁻¹ * ∑ i, ‖velocity ε (empirical X) ν (X i)‖ ^ 2) := by
  refine ⟨⟨contDiff_payoff_empirical_self ε, fun X H => ⟨(self_payoff_gradient ε X H).2, iteratedFDeriv_self_le ε X H⟩⟩,
    fun X h hh => ?_⟩
  set F : Fin N → V := fun i => velocity ε (empirical X) ν (X i) with hF
  have hstep : particleStep ε ν h X = X + h • F := rfl
  rw [hstep, sinkhornDiv_eq_payoff, sinkhornDiv_eq_payoff]
  obtain ⟨f1, f2⟩ := hasDerivAt_line (contDiff_payoff_empirical_self (N := N) (V := V) ε) X F
  have h1 := le_quadratic_of_second_deriv_le f1 f2 (fun t => iteratedFDeriv_self_le ε (X + t • F) F) hh.le
  rw [zero_smul, add_zero, (self_payoff_gradient ε X F).1] at h1
  have h2 := average_inner_le_payoff_sub ε ν X (X + h • F)
  have e1 : (N : ℝ)⁻¹ * ∑ i, ⟪(X + h • F) i - X i, condMean ε (empirical X) ν (X i)⟫ =
      h * ((N : ℝ)⁻¹ * ∑ i, ⟪F i, condMean ε (empirical X) ν (X i)⟫) := by
    rw [mul_left_comm h, Finset.mul_sum (a := h)]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, real_inner_smul_left]
  rw [e1] at h2
  have e2 : (N : ℝ)⁻¹ * ∑ i, ⟪F i, condMean ε (empirical X) ν (X i)⟫ -
      (N : ℝ)⁻¹ * ∑ i, ⟪F i, condMean ε (empirical X) (empirical X) (X i)⟫ = (N : ℝ)⁻¹ * ∑ i, ‖F i‖ ^ 2 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [← inner_sub_right, ← real_inner_self_eq_norm_sq]
    rfl
  have e3 : ∑ i, ‖velocity ε (empirical X) ν (X i)‖ ^ 2 = ∑ i, ‖F i‖ ^ 2 := rfl
  rw [e3, ← e2]
  rw [← e2] at h1
  nlinarith [h1, h2]

end SGF
