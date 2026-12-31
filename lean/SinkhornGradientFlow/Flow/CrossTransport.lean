module
public import SinkhornGradientFlow.Flow.CrossIdentity
public import SinkhornGradientFlow.Flow.HeatDensity
import SinkhornGradientFlow.Flow.CrossRow
import SinkhornGradientFlow.GaussianTarget.CrossMean
import SinkhornGradientFlow.Plans.OptimalPlanSpec

/-! # (sh:first), l. 9590–9600: the cross plan and the heat flow

For `(X, Y)` with the plan of `(q, p)`, `p ∝ e^{-U}`: `W₂²(p, H_ε q) ≤ 2 ε K ≤ ε² ∫ |b + ∇U|² dp`, `K = KL(π_{q,p} | q(dx) N(x, εI)(dy))`, where `K` is
expressed through the potentials. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff Gradient
noncomputable section
namespace SGF
variable {d : ℕ} {ε : Coeff} {q p : PTwo (E d)} {U f g : E d → ℝ} {m L : ℝ}

/-- the logarithm of the density of `p ∝ e^{-U}` -/
def potLog (U : E d → ℝ) (y : E d) : ℝ := -U y - Real.log (∫ x, Real.exp (-U x))

theorem HasPotential.meas_eq_potLog (hp : HasPotential p U) (hi : Integrable fun x => Real.exp (-U x)) :
    p.meas = volume.withDensity fun y => ENNReal.ofReal (Real.exp (potLog U y)) := by
  rw [hp, Measure.tilted]
  simp only [potLog, Real.exp_sub, Real.exp_log (integral_exp_pos hi)]

/-- `log a`: the logarithm of the density of the rows of the plan with respect to `N(x, εI)`, up to a function of `x` -/
def crossLog (ε : Coeff) (q : PTwo (E d)) (f U : E d → ℝ) (y : E d) : ℝ := (‖y‖ ^ 2 / 2 - rightPot ε q f y) / ε.1 + potLog U y

theorem optimalPlan_eq_heatRow (hm : 0 < m) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (hp : HasPotential p U) (h : IsDualPair ε q p f g) :
    optimalPlan ε q p = (q.meas ⊗ₘ heatRow d ε.1).withDensity fun z =>
      ENNReal.ofReal (Real.exp (crossLog ε q f U z.2 - ((f z.1 - ‖z.1‖ ^ 2 / 2) / ε.1 - d / 2 * Real.log (2 * Real.pi * ε.1)))) := by
  have hε := ε.2
  have mf := h.measurable_left
  have hv := IsStronglyLogConcave.volume_absolutelyContinuous (p := p) ⟨U, hU, h1, hp⟩ hm
  have mr : Measurable (rightPot ε q f) := (h.contDiff_rightPot hv).continuous.measurable
  have mU : Measurable U := hU.continuous.measurable
  have ml : Measurable (potLog U) := by unfold potLog; fun_prop
  have mc : Measurable (crossLog ε q f U) := by unfold crossLog; fun_prop
  have h2 : ∀ᵐ z ∂q.meas.prod p.meas, g z.2 = rightPot ε q f z.2 := Measure.quasiMeasurePreserving_snd.ae (h.ae_eq_rightPot)
  have h3 : (fun z : E d × E d => ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - f z.1 - g z.2) / ε.1))) =ᵐ[q.meas.prod p.meas]
      fun z => ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - f z.1 - rightPot ε q f z.2) / ε.1)) := h2.mono fun z hz => by dsimp only; rw [hz]
  rw [h.optimalPlan_eq, withDensity_congr_ae h3, hp.meas_eq_potLog (target_moments hm hU h1).1,
    prod_withDensity_right (by fun_prop), ← withDensity_mul _ (by fun_prop) (by fun_prop),
    compProd_heatRow_withDensity hε _ (k := fun z => crossLog ε q f U z.2 - ((f z.1 - ‖z.1‖ ^ 2 / 2) / ε.1 - d / 2 * Real.log (2 * Real.pi * ε.1))) (by fun_prop)]
  congr 1; funext z
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  rw [crossLog, norm_sub_sq_real, real_inner_comm z.1 z.2]
  field_simp; ring

theorem gradient_crossLog (hm : 0 < m) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (hp : HasPotential p U) (h : IsDualPair ε q p f g) :
    ContDiff ℝ 2 (crossLog ε q f U) ∧ ∀ y, ∇ (crossLog ε q f U) y = -(crossDrift ε q p y + ∇ U y) := by
  have hε := ε.2
  have hv := IsStronglyLogConcave.volume_absolutelyContinuous (p := p) ⟨U, hU, h1, hp⟩ hm
  have hr := h.contDiff_rightPot hv
  have hc : ContDiff ℝ 2 (crossLog ε q f U) := by
    unfold crossLog potLog
    exact ((((contDiff_norm_sq ℝ).div_const 2).sub (hr.of_le (by simp))).div_const _).add ((hU.neg).sub contDiff_const)
  refine ⟨hc, fun y => ?_⟩
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  have a1 : HasFDerivAt (fun y : E d => ‖y‖ ^ 2) (2 • innerSL ℝ y) y := (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have a2 := h.hasFDerivAt_rightPot hv y
  have a3 := (hU.differentiable (by norm_num) y).hasGradientAt.hasFDerivAt
  have a4 := (((a1.mul_const (2⁻¹ : ℝ)).sub a2).mul_const ε.1⁻¹).add (a3.neg.sub_const (Real.log (∫ x, Real.exp (-U x))))
  refine (a4.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [crossLog, potLog, div_eq_mul_inv])
  ext v
  simp [crossDrift]
  ring

/-- **(sh:first)** with the value of the relative entropy -/
theorem cross_transport (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U) (hp : HasPotential p U)
    (h : IsDualPair ε q p f g) :
    Integrable (potLog U) p.meas ∧ ∃ K : ℝ, 0 ≤ K ∧
      K = ((∫ x, ‖x‖ ^ 2 ∂q.meas) / 2 + (∫ y, ‖y‖ ^ 2 ∂p.meas) / 2 - payoff ε q p) / ε.1 + ∫ y, potLog U y ∂p.meas + d / 2 * Real.log (2 * Real.pi * ε.1) ∧
      dist p (PTwo.heat ε.1 q) ^ 2 ≤ 2 * ε.1 * K ∧ 2 * ε.1 * K ≤ ε.1 ^ 2 * ∫ y, ‖crossDrift ε q p y + ∇ U y‖ ^ 2 ∂p.meas := by
  have hε := ε.2
  have mf := h.measurable_left
  have hc := isCoupling_optimalPlan ε q p
  obtain ⟨g1, g2⟩ := gradient_crossLog hm hU h1 hp h
  have g3 (y) : ‖∇ (crossLog ε q f U) y‖ ^ 2 = ‖crossDrift ε q p y + ∇ U y‖ ^ 2 := by rw [g2, norm_neg]
  have iq : Integrable (fun x : E d => ‖x‖ ^ 2 / 2) q.meas := (q.memLp_id.integrable_norm_pow two_ne_zero).div_const 2
  have ip : Integrable (fun x : E d => ‖x‖ ^ 2 / 2) p.meas := (p.memLp_id.integrable_norm_pow two_ne_zero).div_const 2
  obtain ⟨jf, jg, _⟩ := (isDualPair_spec ε q p).2.2 f g h
  have jr : Integrable (rightPot ε q f) p.meas := jg.congr h.ae_eq_rightPot
  have jc : Integrable (fun x => (f x - ‖x‖ ^ 2 / 2) / ε.1) q.meas := (jf.sub iq).div_const _
  have mU : MemLp (∇ U) 2 p.meas := memLp_gradient_potential hm hmL hU h1 h2 p
  obtain ⟨k1, k2, k3, k4⟩ := heat_transport_entropy (φ := crossLog ε q f U) (c := fun x => (f x - ‖x‖ ^ 2 / 2) / ε.1 - d / 2 * Real.log (2 * Real.pi * ε.1))
    (μ := optimalPlan ε q p) hc.fst_eq hc.snd_eq.symm hε (g1.of_le (by norm_num)) (by fun_prop) (optimalPlan_eq_heatRow hm hU h1 hp h)
    (by simp only [g3]; exact ((memLp_crossDrift ε q p).add mU).integrable_norm_pow two_ne_zero) (jc.sub (integrable_const _))
  simp only [g3] at k4
  have j1 : Integrable (fun y => (‖y‖ ^ 2 / 2 - rightPot ε q f y) / ε.1) p.meas := (ip.sub jr).div_const _
  have j2 : Integrable (potLog U) p.meas := (k1.sub j1).congr (ae_of_all _ fun y => by simp [crossLog])
  refine ⟨j2, _, k2, ?_, k3, k4⟩
  have e1 : ∫ y, crossLog ε q f U y ∂p.meas = ((∫ y, ‖y‖ ^ 2 ∂p.meas) / 2 - ∫ y, g y ∂p.meas) / ε.1 + ∫ y, potLog U y ∂p.meas := by
    simp only [crossLog]
    rw [integral_add j1 j2, integral_div, integral_sub ip jr, integral_div, integral_congr_ae h.ae_eq_rightPot]
  have e2 : ∫ x, ((f x - ‖x‖ ^ 2 / 2) / ε.1 - d / 2 * Real.log (2 * Real.pi * ε.1)) ∂q.meas =
      (∫ x, f x ∂q.meas - (∫ x, ‖x‖ ^ 2 ∂q.meas) / 2) / ε.1 - d / 2 * Real.log (2 * Real.pi * ε.1) := by
    rw [integral_sub jc (integrable_const _), integral_div, integral_sub jf iq, integral_div]; simp
  rw [e1, e2, (payoff_spec ε q p).1 f g h]
  field_simp; ring

end SGF
