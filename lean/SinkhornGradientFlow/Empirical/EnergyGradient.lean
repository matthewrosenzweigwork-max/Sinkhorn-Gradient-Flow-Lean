module
public import SinkhornGradientFlow.Empirical.AnalyticEnergy
public import SinkhornGradientFlow.Defs.Particles
import SinkhornGradientFlow.Empirical.Descent
import SinkhornGradientFlow.Flow.ChangeTarget
import SinkhornGradientFlow.Plans.SelfFactor

/-! # Coercivity and gradient of the energy of labelled points

Manuscript lines 8169–8179 (`sc:gradient`) and 8206–8215: `X ↦ S_ε(q_X,ν)` tends to infinity with `X`, and its gradient
for the inner product with weight `1/N` is minus the velocity at the positions. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {N : ℕ} [NeZero N]

/-- the diagonal table: `A(q_X,q_X) ≥ ‖X‖₂² - ε log N` -/
theorem average_sq_sub_le_payoff_self (ε : Coeff) (X : Fin N → V) :
    (N : ℝ)⁻¹ * ∑ i, ‖X i‖ ^ 2 - ε.1 * Real.log N ≤ payoff ε (empirical X) (empirical X) := by
  classical
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  obtain ⟨⟨-, h1⟩, -, h2⟩ := selfPlanTable_spec ε X
  have ht : IsTable (fun _ : Fin N => (N : ℝ)⁻¹) (fun _ : Fin N => (N : ℝ)⁻¹) fun i j => if i = j then (N : ℝ)⁻¹ else 0 :=
    ⟨fun i j => by dsimp only; split_ifs <;> positivity, fun i => by simp, fun j => by simp⟩
  rw [h2]
  refine le_trans (le_of_eq ?_) (h1 _ ht).1
  have e : ∀ i j : Fin N, (if i = j then (N : ℝ)⁻¹ else 0) *
      (⟪X i, X j⟫ - ε.1 * Real.log ((if i = j then (N : ℝ)⁻¹ else 0) / ((N : ℝ)⁻¹ * (N : ℝ)⁻¹))) =
      if i = j then (N : ℝ)⁻¹ * (‖X i‖ ^ 2 - ε.1 * Real.log N) else 0 := fun i j => by
    split_ifs with h
    · rw [← h, real_inner_self_eq_norm_sq, div_mul_cancel_left₀ (inv_ne_zero hN.ne'), inv_inv]
    · rw [zero_mul]
  simp only [tableValue, e, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub]
  congr 1
  field_simp

/-- Cauchy–Schwarz: `A(q,ν) ≤ (∫ |x|² dq)^{1/2} (∫ |y|² dν)^{1/2}` -/
theorem payoff_le_sqrt_mul_sqrt (ε : Coeff) (q ν : PTwo V) :
    payoff ε q ν ≤ √(∫ x, ‖x‖ ^ 2 ∂q.meas) * √(∫ y, ‖y‖ ^ 2 ∂ν.meas) := by
  obtain ⟨π, hπ, -, h⟩ := (payoff_spec ε q ν).2.1
  have n1 : ∀ p : PTwo V, ‖p.memLp_id.toLp (fun x => x)‖ = √(∫ x, ‖x‖ ^ 2 ∂p.meas) := fun p => by
    rw [← Real.sqrt_sq (norm_nonneg (p.memLp_id.toLp fun x => x)), norm_sq_eq_integral]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [p.memLp_id.coeFn_toLp] with x hx
    rw [hx]
  have h1 := (le_abs_self _).trans (abs_integral_inner_coupling_le hπ (q.memLp_id.toLp fun x => x) (ν.memLp_id.toLp fun x => x))
  rw [n1, n1] at h1
  have e : ∫ z, ⟪(q.memLp_id.toLp fun x => x) z.1, (ν.memLp_id.toLp fun x => x) z.2⟫ ∂π = ∫ z, ⟪z.1, z.2⟫ ∂π := by
    refine integral_congr_ae ?_
    filter_upwards [hπ.measurePreserving_fst.quasiMeasurePreserving.ae q.memLp_id.coeFn_toLp,
      hπ.measurePreserving_snd.quasiMeasurePreserving.ae ν.memLp_id.coeFn_toLp] with z w1 w2
    rw [w1, w2]
  rw [e] at h1
  rw [h]
  have := mul_nonneg ε.2.le (ENNReal.toReal_nonneg (a := InformationTheory.klDiv π (q.meas.prod ν.meas)))
  linarith

/-- the energy tends to infinity with the positions, for every target -/
theorem tendsto_sinkhornDiv_empirical (ε : Coeff) (ν : PTwo V) :
    Tendsto (fun X : Fin N → V => sinkhornDiv ε (empirical X) ν) (Bornology.cobounded (Fin N → V)) atTop := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  set r : (Fin N → V) → ℝ := fun X => √((N : ℝ)⁻¹ * ∑ i, ‖X i‖ ^ 2) with hr
  have r0 : ∀ X : Fin N → V, 0 ≤ (N : ℝ)⁻¹ * ∑ i, ‖X i‖ ^ 2 := fun X => by positivity
  have r1 : ∀ X, (√N)⁻¹ * ‖X‖ ≤ r X := fun X => by
    rw [inv_mul_le_iff₀ (Real.sqrt_pos.2 hN), hr, ← Real.sqrt_mul hN.le, mul_inv_cancel_left₀ hN.ne']
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun i => ‖X i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  have r2 : Tendsto r (Bornology.cobounded (Fin N → V)) atTop :=
    tendsto_atTop_mono r1 (tendsto_norm_cobounded_atTop.const_mul_atTop (inv_pos.2 (Real.sqrt_pos.2 hN)))
  set m := √(∫ y, ‖y‖ ^ 2 ∂ν.meas) with hm
  set c := payoff ε ν ν / 2 - ε.1 * Real.log N / 2 with hc
  have h1 : Tendsto (fun s : ℝ => s * (s / 2 - m) + c) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_mul_atTop₀
      (tendsto_atTop_add_const_right _ (-m) (tendsto_id.atTop_div_const two_pos)))
  refine tendsto_atTop_mono (fun X => ?_) (h1.comp r2)
  have h2 := average_sq_sub_le_payoff_self ε X
  have h3 := payoff_le_sqrt_mul_sqrt ε (empirical X) ν
  rw [integral_empirical X fun x => ‖x‖ ^ 2] at h3
  have h4 : r X ^ 2 = (N : ℝ)⁻¹ * ∑ i, ‖X i‖ ^ 2 := Real.sq_sqrt (r0 X)
  rw [← h4] at h2
  simp only [Function.comp_apply]
  rw [sinkhornDiv_eq_payoff]
  change _ ≤ r X * m at h3
  nlinarith

/-- the derivative of the cross payoff in the positions, wherever it is differentiable -/
theorem fderiv_payoff_empirical (ε : Coeff) (ν : PTwo V) (X H : Fin N → V)
    (hd : DifferentiableAt ℝ (fun X : Fin N → V => payoff ε (empirical X) ν) X) :
    fderiv ℝ (fun X : Fin N → V => payoff ε (empirical X) ν) X H =
      (N : ℝ)⁻¹ * ∑ i, ⟪H i, condMean ε (empirical X) ν (X i)⟫ := by
  set l := (N : ℝ)⁻¹ * ∑ i, ⟪H i, condMean ε (empirical X) ν (X i)⟫ with hl
  have h1 : HasDerivAt (fun t : ℝ => X + t • H) H 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const H).const_add X
  have h2 : HasFDerivAt (fun X : Fin N → V => payoff ε (empirical X) ν)
      (fderiv ℝ (fun X : Fin N → V => payoff ε (empirical X) ν) X) (X + (0 : ℝ) • H) := by
    rw [zero_smul, add_zero]; exact hd.hasFDerivAt
  have h3 := (HasFDerivAt.comp_hasDerivAt (l := fun X : Fin N → V => payoff ε (empirical X) ν)
    (f := fun t : ℝ => X + t • H) (0 : ℝ) h2 h1).sub ((hasDerivAt_id (0 : ℝ)).mul_const l)
  have hmin : ∀ t : ℝ, payoff ε (empirical (X + (0 : ℝ) • H)) ν - id (0 : ℝ) * l ≤
      payoff ε (empirical (X + t • H)) ν - id t * l := fun t => by
    have h4 := average_inner_le_payoff_sub ε ν X (X + t • H)
    have h5 : (N : ℝ)⁻¹ * ∑ i, ⟪(X + t • H) i - X i, condMean ε (empirical X) ν (X i)⟫ = t * l := by
      rw [hl, mul_left_comm, Finset.mul_sum (a := t)]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by
        rw [Pi.add_apply, Pi.smul_apply, add_sub_cancel_left, real_inner_smul_left]
    rw [h5] at h4
    simp only [zero_smul, add_zero, id, zero_mul, sub_zero]
    linarith
  have := IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall hmin) h3
  linarith

/-- the gradient of the energy for the inner product with weight `1/N` is minus the velocity at the positions -/
theorem fderiv_sinkhornDiv_empirical (ε : Coeff) {ν : PTwo V} (hν : ν.meas.support.Finite) (X H : Fin N → V) :
    fderiv ℝ (fun X : Fin N → V => sinkhornDiv ε (empirical X) ν) X H =
      (N : ℝ)⁻¹ * ∑ i, ⟪H i, -velocity ε (empirical X) ν (X i)⟫ := by
  have d1 : DifferentiableAt ℝ (fun X : Fin N → V => payoff ε (empirical X) (empirical X) / 2) X := by
    simpa only [div_eq_mul_inv] using
      ((analyticOnNhd_payoff_empirical_self (N := N) (V := V) ε X (mem_univ X)).differentiableAt).mul_const (2 : ℝ)⁻¹
  have d2 := (analyticOnNhd_payoff_empirical (N := N) ε hν X (mem_univ X)).differentiableAt
  have e : (fun X : Fin N → V => sinkhornDiv ε (empirical X) ν) = fun X : Fin N → V =>
      payoff ε (empirical X) (empirical X) / 2 + payoff ε ν ν / 2 - payoff ε (empirical X) ν :=
    funext fun X => sinkhornDiv_eq_payoff ..
  rw [e, fderiv_fun_sub (d1.add_const _) d2, fderiv_add_const, sub_apply, (self_payoff_gradient ε X H).1,
    fderiv_payoff_empirical ε ν X H d2, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [velocity, neg_sub, inner_sub_right]

end SGF
