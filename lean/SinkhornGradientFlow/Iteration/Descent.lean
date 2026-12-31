module
public import SinkhornGradientFlow.Strict.MomentCompact
public import SinkhornGradientFlow.Plans.Step
public import SinkhornGradientFlow.Linear.SelfKernel
import SinkhornGradientFlow.Iteration.SelfChange
import SinkhornGradientFlow.Iteration.Growth
import SinkhornGradientFlow.Iteration.Tail
import SinkhornGradientFlow.Flow.Tracking
import SinkhornGradientFlow.Flow.Laws
import SinkhornGradientFlow.Flow.Support
import SinkhornGradientFlow.Flow.Empirical

/-! # Descent of the Sinkhorn divergence along the iteration, for a step independent of the number of particles

Manuscript, Section 7.3, lines 9080–9158: (ng:crosschange), (ng:inc). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p q : PTwo V} {a : ℝ} {M : ℝ≥0}

theorem integrable_inner_velocity (ε : Coeff) (q p ν : PTwo V) :
    Integrable (fun x => ⟪velocity ε q p x, condMean ε q ν x⟫) q.meas :=
  integrable_inner_of_memLp_two (memLp_velocity ε q p) (memLp_condMean ε q ν)

/-- **(ng:crosschange)**, l. 9099 -/
theorem payoff_cross_step_ge (ε : Coeff) (p q : PTwo V) (h : ℝ) :
    h * ∫ x, ⟪velocity ε q p x, condMean ε q p x⟫ ∂q.meas ≤ payoff ε (step ε p h q) p - payoff ε q p := by
  have h1 := inner_condMeanLp_le_payoff_sub ε p (idLp q) (idLp q + h • drift ε p (idLp q))
  rw [lawOf_add_smul_drift, lawOf_idLp, add_sub_cancel_left, real_inner_smul_left, inner_eq_integral] at h1
  refine le_trans (le_of_eq ?_) h1
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [coeFn_idLp q, coeFn_drift ε p (idLp q), coeFn_condMeanLp ε p (idLp q)] with x a1 a2 a3
  rw [a2, a3, a1, lawOf_idLp]

/-- l. 9381–9388: the old self plan tests the new self problem. The text keeps the error `- h² v²`; it is not needed, since
the self plan is positive -/
theorem payoff_self_step_ge (ε : Coeff) (p q : PTwo V) (h : ℝ) :
    2 * h * ∫ x, ⟪velocity ε q p x, condMean ε q q x⟫ ∂q.meas ≤
      payoff ε (step ε p h q) (step ε p h q) - payoff ε q q := by
  have h1 := inner_selfMean_le_payoff_sub ε (idLp q) (idLp q + h • drift ε p (idLp q))
  rw [lawOf_add_smul_drift, lawOf_idLp, add_sub_cancel_left, real_inner_smul_left, inner_eq_integral] at h1
  have e : ∫ x, ⟪velocity ε q p x, condMean ε q q x⟫ ∂q.meas =
      ∫ x, ⟪(drift ε p (idLp q) : Lp V 2 q.meas) x, (condMeanLp ε q (idLp q) : Lp V 2 q.meas) x⟫ ∂q.meas := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_idLp q, coeFn_drift ε p (idLp q), coeFn_condMeanLp ε q (idLp q)] with x a1 a2 a3
    rw [a2, a3, a1, lawOf_idLp]
  rw [e]
  linarith

/-- **l. 9139–9143**: the change of `S_ε(·,p)` in one step -/
theorem sinkhornDiv_step_sub_le (ε : Coeff) (p q : PTwo V) (h : ℝ)
    (hi : Integrable (fun x => Lin.selfPot ε q (x + (2 * h) • velocity ε q p x) - Lin.selfPot ε q x) q.meas) :
    sinkhornDiv ε (step ε p h q) p - sinkhornDiv ε q p ≤
      -h * ∫ x, ‖velocity ε q p x‖ ^ 2 ∂q.meas + h ^ 2 / 2 * ∫ x, ‖velocity ε q p x‖ ^ 2 ∂q.meas +
        1 / 2 * ∫ x, (Lin.selfPot ε q (x + (2 * h) • velocity ε q p x) - Lin.selfPot ε q x -
          2 * h * ⟪velocity ε q p x, condMean ε q q x⟫) ∂q.meas := by
  have mV := measurable_velocity ε q p
  have hV := memLp_velocity ε q p
  have hT : MeasurePreserving (fun x => x + h • velocity ε q p x) q.meas (step ε p h q).meas :=
    ⟨by fun_prop, (step_meas ε p h q).symm⟩
  have e2 (x : V) : (2 : ℝ) • h • velocity ε q p x = (2 * h) • velocity ε q p x := smul_smul _ _ _
  have h1 := payoff_self_sub_le ε (W := fun x => h • velocity ε q p x) (by fun_prop) (hV.const_smul h) hT
    (by simpa only [e2] using hi)
  have h2 := payoff_cross_step_ge ε p q h
  have iS := integrable_inner_velocity ε q p q
  have iC := integrable_inner_velocity ε q p p
  have e3 : ∫ x, ‖velocity ε q p x‖ ^ 2 ∂q.meas = ∫ x, ⟪velocity ε q p x, condMean ε q p x⟫ ∂q.meas -
      ∫ x, ⟪velocity ε q p x, condMean ε q q x⟫ ∂q.meas := by
    rw [← integral_sub iC iS]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change ‖velocity ε q p x‖ ^ 2 = ⟪velocity ε q p x, condMean ε q p x⟫ - ⟪velocity ε q p x, condMean ε q q x⟫
    rw [← inner_sub_right, ← real_inner_self_eq_norm_sq]; rfl
  simp only [e2, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, integral_const_mul] at h1
  rw [integral_sub hi (iS.const_mul _), integral_const_mul, sinkhornDiv_eq_payoff, sinkhornDiv_eq_payoff]
  have e4 : h * ∫ x, ‖velocity ε q p x‖ ^ 2 ∂q.meas = h * ∫ x, ⟪velocity ε q p x, condMean ε q p x⟫ ∂q.meas -
      h * ∫ x, ⟪velocity ε q p x, condMean ε q q x⟫ ∂q.meas := by rw [e3]; ring
  linarith

/-- the second-order remainder of the self potential, from the bound of its second derivative on the segment -/
theorem selfPot_remainder (ε : Coeff) (q : PTwo V) {K : ℝ} (x u : V)
    (hK : ∀ y, ‖y‖ ≤ ‖x‖ + ‖u‖ → ‖fderiv ℝ (condMean ε q q) y‖ ≤ K) :
    0 ≤ Lin.selfPot ε q (x + u) - Lin.selfPot ε q x - ⟪u, condMean ε q q x⟫ ∧
      Lin.selfPot ε q (x + u) - Lin.selfPot ε q x - ⟪u, condMean ε q q x⟫ ≤ K * ‖u‖ ^ 2 := by
  have h1 := Lin.inner_condMean_le_selfPot ε q x (x + u)
  have h2 := Lin.inner_condMean_le_selfPot ε q (x + u) x
  rw [add_sub_cancel_left] at h1
  rw [sub_add_cancel_left, inner_neg_left] at h2
  refine ⟨by linarith, ?_⟩
  have hd : ∀ y ∈ Metric.closedBall (0 : V) (‖x‖ + ‖u‖), DifferentiableAt ℝ (condMean ε q q) y := fun y _ =>
    ((Lin.contDiff_selfMean ε q).differentiable (by simp)).differentiableAt
  have h3 := (convex_closedBall (0 : V) (‖x‖ + ‖u‖)).norm_image_sub_le_of_norm_fderiv_le hd
    (fun y hy => hK y (by simpa using hy)) (x := x) (y := x + u) (by simp) (by simpa using norm_add_le x u)
  rw [add_sub_cancel_left] at h3
  have h4 : ⟪u, condMean ε q q (x + u) - condMean ε q q x⟫ ≤ K * ‖u‖ ^ 2 := by
    calc _ ≤ ‖u‖ * ‖condMean ε q q (x + u) - condMean ε q q x‖ := real_inner_le_norm _ _
      _ ≤ ‖u‖ * (K * ‖u‖) := by gcongr
      _ = _ := by ring
  rw [inner_sub_right] at h4
  linarith

/-- l. 9145: the last line is at most `C h² ∫ (1+|x|²)|V|² dq` -/
theorem exists_step_remainder (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (ε : Coeff) (ha : 0 < a) (M : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ gaussianSet V a M, ∀ p ∈ gaussianSet V a M, ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
      sinkhornDiv ε (step ε p h q) p - sinkhornDiv ε q p ≤
        -h * ∫ x, ‖velocity ε q p x‖ ^ 2 ∂q.meas + h ^ 2 / 2 * ∫ x, ‖velocity ε q p x‖ ^ 2 ∂q.meas +
          C * h ^ 2 * ∫ x, (1 + ‖x‖ ^ 2) * ‖velocity ε q p x‖ ^ 2 ∂q.meas ∧
      Integrable (fun x => (1 + ‖x‖ ^ 2) * ‖velocity ε q p x‖ ^ 2) q.meas ∧
      ∀ x, (1 + ‖x‖ ^ 2) * ‖velocity ε q p x‖ ^ 2 ≤ C * (1 + ‖x‖ ^ 2) ^ 2 := by
  obtain ⟨C, hC, H⟩ := velocity_growth V ε ha M
  obtain ⟨_, _, H2⟩ := exists_moment_bound (V := V) ha M 2
  set K := C * (1 + 2 * (1 + 2 * C) ^ 2) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨max (2 * K) (2 * C ^ 2), by positivity, fun q hq p hp h h0 h1 => ?_⟩
  have mV := measurable_velocity ε q p
  have hle (x : V) : (1 + ‖x‖ ^ 2) * ‖velocity ε q p x‖ ^ 2 ≤ 2 * C ^ 2 * (1 + ‖x‖ ^ 2) ^ 2 := by
    have h2 : ‖velocity ε q p x‖ ^ 2 ≤ (C * (1 + ‖x‖)) ^ 2 := by gcongr; exact (H q hq p hp x).1
    have h3 : (1 + ‖x‖) ^ 2 ≤ 2 * (1 + ‖x‖ ^ 2) := by nlinarith [sq_nonneg (‖x‖ - 1)]
    calc _ ≤ (1 + ‖x‖ ^ 2) * (C ^ 2 * (2 * (1 + ‖x‖ ^ 2))) := by
          gcongr
          exact h2.trans (by rw [mul_pow]; gcongr)
      _ = _ := by ring
  have i1 : Integrable (fun x => (1 + ‖x‖ ^ 2) * ‖velocity ε q p x‖ ^ 2) q.meas := by
    refine ((H2 q hq).1.const_mul (2 * C ^ 2)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hle x
  have rem (x : V) := selfPot_remainder ε q (K := K * (1 + ‖x‖ ^ 2)) x ((2 * h) • velocity ε q p x) fun y hy => by
    have g1 : ‖(2 * h) • velocity ε q p x‖ ≤ 2 * C * (1 + ‖x‖) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have := (H q hq p hp x).1
      calc 2 * h * ‖velocity ε q p x‖ ≤ 2 * 1 * (C * (1 + ‖x‖)) := by gcongr
        _ = _ := by ring
    have g2 : ‖y‖ ≤ (1 + 2 * C) * (1 + ‖x‖) := by linarith
    have g3 : ‖y‖ ^ 2 ≤ (1 + 2 * C) ^ 2 * (2 * (1 + ‖x‖ ^ 2)) := by
      calc ‖y‖ ^ 2 ≤ ((1 + 2 * C) * (1 + ‖x‖)) ^ 2 := by gcongr
        _ = (1 + 2 * C) ^ 2 * (1 + ‖x‖) ^ 2 := by ring
        _ ≤ _ := by gcongr; nlinarith [sq_nonneg (‖x‖ - 1)]
    have g4 := (H q hq p hp y).2
    calc ‖fderiv ℝ (condMean ε q q) y‖ ≤ C * (1 + ‖y‖ ^ 2) := by linarith [norm_nonneg (fderiv ℝ (velocity ε q p) y)]
      _ ≤ C * ((1 + ‖x‖ ^ 2) + (1 + 2 * C) ^ 2 * (2 * (1 + ‖x‖ ^ 2))) := by gcongr; nlinarith [sq_nonneg ‖x‖]
      _ = _ := by rw [hK]; ring
  have rem2 (x : V) : K * (1 + ‖x‖ ^ 2) * ‖(2 * h) • velocity ε q p x‖ ^ 2 =
      4 * K * h ^ 2 * ((1 + ‖x‖ ^ 2) * ‖velocity ε q p x‖ ^ 2) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  have iS := (integrable_inner_velocity ε q p q).const_mul (2 * h)
  have cφ := Lin.continuous_selfPot ε q
  have mB := measurable_condMean ε q q
  have i2 : Integrable (fun x => Lin.selfPot ε q (x + (2 * h) • velocity ε q p x) - Lin.selfPot ε q x -
      2 * h * ⟪velocity ε q p x, condMean ε q q x⟫) q.meas := by
    have := cφ.measurable
    refine (i1.const_mul (4 * K * h ^ 2)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x => ?_)
    have h3 := rem x
    rw [rem2, real_inner_smul_left] at h3
    rw [Real.norm_of_nonneg h3.1]
    exact h3.2
  have i3 : Integrable (fun x => Lin.selfPot ε q (x + (2 * h) • velocity ε q p x) - Lin.selfPot ε q x) q.meas :=
    (i2.add iS).congr (ae_of_all _ fun x => by simp)
  refine ⟨?_, i1, fun x => (hle x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  refine (sinkhornDiv_step_sub_le ε p q h i3).trans ?_
  refine add_le_add le_rfl ?_
  have h4 : ∫ x, (Lin.selfPot ε q (x + (2 * h) • velocity ε q p x) - Lin.selfPot ε q x -
      2 * h * ⟪velocity ε q p x, condMean ε q q x⟫) ∂q.meas ≤
      4 * K * h ^ 2 * ∫ x, (1 + ‖x‖ ^ 2) * ‖velocity ε q p x‖ ^ 2 ∂q.meas := by
    rw [← integral_const_mul]
    refine integral_mono i2 (i1.const_mul _) fun x => ?_
    have h3 := rem x
    rw [rem2, real_inner_smul_left] at h3
    exact h3.2
  have h5 : 0 ≤ ∫ x, (1 + ‖x‖ ^ 2) * ‖velocity ε q p x‖ ^ 2 ∂q.meas := integral_nonneg fun _ => by positivity
  calc _ ≤ 1 / 2 * (4 * K * h ^ 2 * ∫ x, (1 + ‖x‖ ^ 2) * ‖velocity ε q p x‖ ^ 2 ∂q.meas) := by gcongr
    _ = 2 * K * h ^ 2 * ∫ x, (1 + ‖x‖ ^ 2) * ‖velocity ε q p x‖ ^ 2 ∂q.meas := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) h5

/-- **(ng:inc)**, l. 9086: the constants depend only on the space, `ε` and the common moment -/
theorem descent_step (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (ε : Coeff) (ha : 0 < a) (M : ℝ≥0) :
    ∃ c₁ C h₀ : ℝ, 0 < c₁ ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ q ∈ gaussianSet V a M, ∀ p ∈ gaussianSet V a M,
      ∀ h ∈ Ioc 0 h₀, sinkhornDiv ε (step ε p h q) p - sinkhornDiv ε q p ≤
        -(h / 2) * ∫ x, ‖velocity ε q p x‖ ^ 2 ∂q.meas + C * h ^ 2 * Real.exp (-c₁ / h) := by
  obtain ⟨C, hC, H⟩ := exists_step_remainder V ε ha M
  obtain ⟨D, hD, H2⟩ := exists_tail_bound (V := V) ha M 2
  set δ2 : ℝ := 1 / (4 * (C + 1)) with hδ
  have hδ0 : 0 < δ2 := by positivity
  refine ⟨a * δ2 / 2, C * C * D + 1, 1 / (4 * (C + 1)), by positivity, by positivity, by positivity, ?_, ?_⟩
  · rw [div_le_one (by positivity)]; linarith
  rintro q hq p hp h ⟨h0, h1⟩
  have h1' : h ≤ 1 := h1.trans (by rw [div_le_one (by positivity)]; linarith)
  obtain ⟨e1, i1, e2⟩ := H q hq p hp h h0.le h1'
  obtain ⟨i2, e3⟩ := H2 q hq
  set R := √(δ2 / h) with hR
  have hR2 : R ^ 2 = δ2 / h := Real.sq_sqrt (by positivity)
  have hS : MeasurableSet {x : V | R ≤ ‖x‖} := measurableSet_le measurable_const measurable_norm
  have iv := (memLp_velocity ε q p).integrable_norm_pow two_ne_zero
  set v2 := ∫ x, ‖velocity ε q p x‖ ^ 2 ∂q.meas with hv
  have hv0 : 0 ≤ v2 := integral_nonneg fun _ => by positivity
  have key : ∫ x, (1 + ‖x‖ ^ 2) * ‖velocity ε q p x‖ ^ 2 ∂q.meas ≤
      (1 + R ^ 2) * v2 + C * (D * Real.exp (-(a * R ^ 2 / 2))) := by
    calc _ ≤ ∫ x, ((1 + R ^ 2) * ‖velocity ε q p x‖ ^ 2 +
          {x : V | R ≤ ‖x‖}.indicator (fun x => C * (1 + ‖x‖ ^ 2) ^ 2) x) ∂q.meas := by
          refine integral_mono i1 ((iv.const_mul _).add ((i2.const_mul C).indicator hS)) fun x => ?_
          simp only
          by_cases hx : R ≤ ‖x‖
          · rw [indicator_of_mem (by exact hx)]
            have := e2 x
            have : 0 ≤ (1 + R ^ 2) * ‖velocity ε q p x‖ ^ 2 := by positivity
            linarith
          · rw [indicator_of_notMem (by exact hx), add_zero]
            have : ‖x‖ ≤ R := (not_le.1 hx).le
            gcongr
      _ = (1 + R ^ 2) * v2 + C * ∫ x in {x : V | R ≤ ‖x‖}, (1 + ‖x‖ ^ 2) ^ 2 ∂q.meas := by
          rw [integral_add (iv.const_mul _) ((i2.const_mul C).indicator hS), integral_const_mul, integral_indicator hS,
            integral_const_mul]
      _ ≤ _ := by gcongr; exact e3 R (Real.sqrt_nonneg _)
  have hexp : Real.exp (-(a * R ^ 2 / 2)) = Real.exp (-(a * δ2 / 2) / h) := by
    rw [hR2]; congr 1; field_simp
  rw [hexp] at key
  set X := Real.exp (-(a * δ2 / 2) / h) with hX
  have hX0 : 0 < X := Real.exp_pos _
  have hcoef : h ^ 2 / 2 + C * h ^ 2 * (1 + R ^ 2) ≤ h / 2 := by
    have : C * h ^ 2 * (1 + R ^ 2) = h * (C * h + C * δ2) := by rw [hR2]; field_simp
    rw [this]
    have h3 : (C + 1) * h ≤ 1 / 4 := by
      calc (C + 1) * h ≤ (C + 1) * (1 / (4 * (C + 1))) := by gcongr
        _ = 1 / 4 := by field_simp
    have h4 : C * δ2 ≤ 1 / 4 := by
      calc C * δ2 ≤ (C + 1) * δ2 := by gcongr; linarith
        _ = 1 / 4 := by rw [hδ]; field_simp
    nlinarith
  calc _ ≤ _ := e1
    _ ≤ -h * v2 + h ^ 2 / 2 * v2 + C * h ^ 2 * ((1 + R ^ 2) * v2 + C * (D * X)) := by gcongr
    _ = -h * v2 + (h ^ 2 / 2 + C * h ^ 2 * (1 + R ^ 2)) * v2 + C * C * D * h ^ 2 * X := by ring
    _ ≤ -h * v2 + h / 2 * v2 + (C * C * D + 1) * h ^ 2 * X := by gcongr; linarith
    _ = _ := by ring

end SGF
