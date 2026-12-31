module
public import SinkhornGradientFlow.Flow.EnergyTexts
import SinkhornGradientFlow.Flow.CrossTransport
import SinkhornGradientFlow.Plans.SelfPlan

/-! # Bounds of the midpoint density and of the factor, and the densities of the two plans

Manuscript, l. 9617–9620 and l. 9659–9667 (Section 8.1). -/

public section
open MeasureTheory ProbabilityTheory InformationTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal Gradient InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF

section general
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q : PTwo V} {f : V → ℝ}

theorem midWeight_mul_le (z x y : V) : midWeight ε z x * midWeight ε z y ≤ gaussK ε x y := by
  have hε := ε.2
  simp only [midWeight, gaussK]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h3 := parallelogram_law_with_norm ℝ (x - z) (y - z)
  rw [sub_sub_sub_cancel_right] at h3
  have h4 : ‖x - y‖ ^ 2 ≤ 2 * (‖x - z‖ ^ 2 + ‖y - z‖ ^ 2) := by
    have := mul_self_nonneg ‖x - z + (y - z)‖
    simp only [sq]; linarith
  rw [← add_div, div_le_div_iff₀ hε (by positivity)]
  linarith [mul_le_mul_of_nonneg_left h4 hε.le]

theorem IsDualPair.lintegral_gaussK_eq_one (h : IsDualPair ε q q f f) : ∫⁻ x, ∫⁻ y, gaussK ε x y ∂selfFactor ε q f ∂selfFactor ε q f = 1 := by
  have h1 := h.lintegral_optimalPlan (F := fun _ => 1) measurable_const
  have h2 : ∫⁻ _z : V × V, 1 ∂optimalPlan ε q q = 1 := by rw [lintegral_one, measure_univ]
  rw [h2] at h1
  simp only [mul_one] at h1
  exact h1.symm

theorem midMass_sq_eq (z : V) : midMass ε q f z ^ 2 = ∫⁻ x, ∫⁻ y, midWeight ε z x * midWeight ε z y ∂selfFactor ε q f ∂selfFactor ε q f := by
  have mw : Measurable fun x => midWeight ε z x := by unfold midWeight; fun_prop
  have h1 (x : V) : ∫⁻ y, midWeight ε z x * midWeight ε z y ∂selfFactor ε q f = midWeight ε z x * midMass ε q f z := lintegral_const_mul (μ := selfFactor ε q f) (midWeight ε z x) mw
  have h2 : ∫⁻ x, midWeight ε z x * midMass ε q f z ∂selfFactor ε q f = midMass ε q f z * midMass ε q f z := lintegral_mul_const (μ := selfFactor ε q f) (midMass ε q f z) mw
  rw [lintegral_congr h1, h2, sq]

/-- `∫ e^{-|x-z|²/ε} σ_q(dx) ≤ 1` for every `z` -/
theorem IsDualPair.midMass_le_one (h : IsDualPair ε q q f f) (z : V) : midMass ε q f z ≤ 1 := by
  have h5 : midMass ε q f z ^ 2 ≤ 1 := by
    rw [midMass_sq_eq, ← h.lintegral_gaussK_eq_one]
    exact lintegral_mono fun x => lintegral_mono fun y => midWeight_mul_le z x y
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (h5.trans_eq (one_pow 2).symm)

/-- `r_q` is bounded above -/
theorem IsDualPair.midLog_le (h : IsDualPair ε q q f f) (z : V) : midLog ε q f z ≤ (Module.finrank ℝ V : ℝ) / 2 * Real.log (2 / (Real.pi * ε.1)) := by
  have hε := ε.2
  have h1 := h.midConst_mul_sq z
  have h2 : ENNReal.ofReal (Real.exp (midLog ε q f z)) ≤ midConst V ε := by
    rw [← h1]
    exact mul_le_of_le_one_right' (pow_le_one (h.midMass_le_one z) 2)
  rw [midConst, ENNReal.ofReal_le_ofReal_iff (by positivity), Real.rpow_def_of_pos (by positivity)] at h2
  exact (Real.exp_le_exp.1 h2).trans_eq (mul_comm _ _)

end general

namespace EnergyText
variable {d : ℕ}

theorem heatOf_eq_toReal {h : ℝ} (hh : 0 ≤ h) (a : Measure (E d)) (x : E d) : heatOf h a x = (heatConv h a x).toReal := by
  have m : Measurable (heatDensity d h) := measurable_heatDensity d h
  rw [heatOf, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => by rw [gd_eq]; exact heatDensity_nonneg hh _) (by
    simp only [gd_eq]; exact (m.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)]
  simp only [gd_eq, heatConv]

/-- **l. 9617–9620**: `r_q` is bounded, and `-C(1 + |x|²) ≤ log A_q(x) ≤ C` -/
theorem mid_and_factor_bounded {ε : Coeff} {q : PTwo (E d)} {f : E d → ℝ} (h : IsDualPair ε q q f f) :
    ∃ C : ℝ, (∀ z, midLog ε q f z ≤ C) ∧ ∀ x, 0 < heatOf ε.1 (aOf ε q f) x ∧ Real.log (heatOf ε.1 (aOf ε q f) x) ≤ C ∧
      -(C * (1 + ‖x‖ ^ 2)) ≤ Real.log (heatOf ε.1 (aOf ε q f) x) := by
  have hε := ε.2
  set a : Measure (E d) := aOf ε q f
  have ha : a = heatFactor ε q f := rfl
  set A : ℝ := (2 * Real.pi * ε.1) ^ ((d : ℝ) / 4)
  have hA : 0 < A := by positivity
  set c0 : ℝ := (2 * Real.pi * ε.1) ^ (-(d / 2 : ℝ))
  have hc0 : 0 < c0 := by positivity
  -- the bound from above
  have up (x : E d) : heatConv ε.1 a x ≤ ENNReal.ofReal (c0 * A) := by
    rw [heatConv_eq_gaussK, ENNReal.ofReal_mul hc0.le]
    refine mul_le_mul_right ?_ _
    change ∫⁻ y, gaussK ε x y ∂(ENNReal.ofReal A • selfFactor ε q f) ≤ _
    rw [lintegral_smul_measure, smul_eq_mul]
    exact mul_le_of_le_one_right' (h.lintegral_gaussK_le_one x)
  have fin (x : E d) : heatConv ε.1 a x ≠ ⊤ := ((up x).trans_lt ENNReal.ofReal_lt_top).ne
  -- a ball of positive mass
  have ha0 : a ≠ 0 := fun h0 => by
    have h1 := h.eq_withDensity_heatFactor
    rw [← ha, h0, withDensity_zero_left] at h1
    exact IsProbabilityMeasure.ne_zero q.meas h1
  obtain ⟨n, hn⟩ : ∃ n : ℕ, a (Metric.ball 0 (n : ℝ)) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine ha0 (Measure.measure_univ_eq_zero.1 ?_)
    rw [← Metric.iUnion_ball_nat (0 : E d)]
    exact measure_iUnion_null hcon
  set R : ℝ := (n : ℝ)
  set κ : ℝ := (min (a (Metric.ball 0 R)) 1).toReal with hκ
  have hm : min (a (Metric.ball 0 R)) 1 ≠ ⊤ := (min_le_right _ _).trans_lt ENNReal.one_lt_top |>.ne
  have hκ0 : 0 < κ := ENNReal.toReal_pos (by simp [hn]) hm
  have low (x : E d) : c0 * κ * Real.exp (-(‖x‖ ^ 2 + R ^ 2) / ε.1) ≤ heatOf ε.1 a x := by
    rw [heatOf_eq_toReal hε.le, ← ENNReal.ofReal_le_iff_le_toReal (fin x), show c0 * κ * Real.exp (-(‖x‖ ^ 2 + R ^ 2) / ε.1) =
      c0 * Real.exp (-(‖x‖ ^ 2 + R ^ 2) / ε.1) * κ by ring, ENNReal.ofReal_mul (by positivity), hκ, ENNReal.ofReal_toReal hm]
    refine (mul_le_mul_right (min_le_left _ _) _).trans ?_
    rw [← setLIntegral_const]
    refine (setLIntegral_mono' Metric.isOpen_ball.measurableSet fun y hy => ?_).trans (setLIntegral_le_lintegral _ _)
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc0.le)
    have h1 : ‖y‖ < R := by simpa using hy
    have h2 := norm_sub_le x y
    have h3 : ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + R ^ 2) := by nlinarith [norm_nonneg (x - y), norm_nonneg x, norm_nonneg y, sq_nonneg (‖x‖ - ‖y‖)]
    rw [div_le_div_iff₀ hε (by positivity)]
    nlinarith
  have pos (x : E d) : 0 < heatOf ε.1 a x := lt_of_lt_of_le (by positivity) (low x)
  set C1 : ℝ := (Module.finrank ℝ (E d) : ℝ) / 2 * Real.log (2 / (Real.pi * ε.1))
  set C2 : ℝ := Real.log (c0 * A)
  set C3 : ℝ := |Real.log (c0 * κ)| + R ^ 2 / ε.1 + 1 / ε.1
  have hC3 : 0 ≤ C3 := by positivity
  refine ⟨max C1 (max C2 C3), fun z => (h.midLog_le z).trans (le_max_left _ _), fun x => ⟨pos x, ?_, ?_⟩⟩
  · refine (Real.log_le_log (pos x) ?_).trans ((le_max_left C2 C3).trans (le_max_right _ _))
    rw [heatOf_eq_toReal hε.le]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (up x)
  · have h1 : -(C3 * (1 + ‖x‖ ^ 2)) ≤ Real.log (heatOf ε.1 a x) := by
      refine le_trans ?_ (Real.log_le_log (by positivity) (low x))
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
      have h2 := neg_abs_le (Real.log (c0 * κ))
      have h3 : 0 ≤ (|Real.log (c0 * κ)| + R ^ 2 / ε.1) * ‖x‖ ^ 2 := by positivity
      have h4 : 0 < 1 / ε.1 := by positivity
      have h5 : -(‖x‖ ^ 2 + R ^ 2) / ε.1 = -(1 / ε.1 * ‖x‖ ^ 2) - R ^ 2 / ε.1 := by ring
      rw [h5]; nlinarith
    refine le_trans (neg_le_neg (mul_le_mul_of_nonneg_right ((le_max_right C2 C3).trans (le_max_right _ _)) (by positivity))) h1

/-- **l. 9659–9667**: the densities of the two plans -/
theorem plan_densities {ε : Coeff} {q p : PTwo (E d)} {U f g f' : E d → ℝ} {m : ℝ} (hm : 0 < m) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (hp : HasPotential p U)
    (h : IsDualPair ε q p f g) (h' : IsDualPair ε q q f' f') :
    optimalPlan ε q p = (q.meas.prod p.meas).withDensity (fun z => ENNReal.ofReal
        (Real.exp (crossLog ε q f U z.2 - ((f z.1 - ‖z.1‖ ^ 2 / 2) / ε.1 - d / 2 * Real.log (2 * Real.pi * ε.1))) * gd ε.1 (z.1 - z.2) / Real.exp (potLog U z.2))) ∧
      optimalPlan ε q q = (q.meas.prod q.meas).withDensity fun z => ENNReal.ofReal (gd ε.1 (z.1 - z.2) / (Real.exp (logA ε f' z.1) * Real.exp (logA ε f' z.2))) := by
  have _ := (⟨hm, hU, h1, hp⟩ : 0 < m ∧ ContDiff ℝ 2 U ∧ HessianGE m U ∧ HasPotential p U)
  have hε := ε.2
  have hgd (z : E d) : gd ε.1 z = Real.exp (-(d / 2 * Real.log (2 * Real.pi * ε.1)) - ‖z‖ ^ 2 / (2 * ε.1)) := by
    rw [gd, Real.rpow_def_of_pos (by positivity), ← Real.exp_add]; congr 1; ring
  constructor
  · have h2 : ∀ᵐ z ∂q.meas.prod p.meas, g z.2 = rightPot ε q f z.2 := Measure.quasiMeasurePreserving_snd.ae (h.ae_eq_rightPot)
    rw [h.optimalPlan_eq]
    refine withDensity_congr_ae (h2.mono fun z hz => ?_)
    dsimp only
    rw [hz, hgd, ← Real.exp_add, ← Real.exp_sub, crossLog, norm_sub_sq_real]
    congr 2
    field_simp; ring
  · rw [h'.optimalPlan_eq]
    refine congrArg _ (funext fun z => ?_)
    rw [hgd, ← Real.exp_add, ← Real.exp_sub, logA, logA, norm_sub_sq_real]
    congr 2
    field_simp; ring

end EnergyText
end SGF
