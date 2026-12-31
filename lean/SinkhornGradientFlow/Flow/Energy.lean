module
public import SinkhornGradientFlow.Flow.Laws
public import SinkhornGradientFlow.Plans.SelfFactor

/-! # The gradient of the divergence on the space of labels

(labelgradient) and (diss) of the manuscript (lines 2991–3014 and 3074–3078), with the Lipschitz bounds in `W₂`. The
payoffs are Fréchet differentiable on `L²` for every target of finite second moment. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

/-- a function with a continuous field of supporting slopes is differentiable -/
theorem hasFDerivAt_of_supporting {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {G : H → ℝ} {N : H → H}
    (h : ∀ X Z, ⟪Z - X, N X⟫ ≤ G Z - G X) {X : H} (hN : ContinuousAt N X) : HasFDerivAt G (innerSL ℝ (N X)) X := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.1 hN).eventually (gt_mem_nhds hc)] with Z hZ
  have h1 := h X Z
  have h2 := h Z X
  have e : innerSL ℝ (N X) (Z - X) = ⟪Z - X, N X⟫ := by rw [innerSL_apply_apply, real_inner_comm]
  have h3 : G Z - G X - ⟪Z - X, N X⟫ ≤ ⟪Z - X, N Z - N X⟫ := by
    have : ⟪X - Z, N Z⟫ = -⟪Z - X, N Z⟫ := by rw [← inner_neg_left, neg_sub]
    rw [inner_sub_right]
    linarith
  rw [e, Real.norm_of_nonneg (by linarith)]
  refine h3.trans ((real_inner_le_norm _ _).trans ?_)
  rw [mul_comm]
  gcongr

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {m : ℝ} {p : PTwo V}

theorem hasFDerivAt_payoff (ε : Coeff) (ν : PTwo V) (X : Lp V 2 P) :
    HasFDerivAt (fun Z : Lp V 2 P => payoff ε (lawOf Z) ν) (innerSL ℝ (condMeanLp ε ν X)) X :=
  hasFDerivAt_of_supporting (inner_condMeanLp_le_payoff_sub ε ν) (continuous_condMeanLp ε ν).continuousAt

theorem hasFDerivAt_payoff_self (ε : Coeff) (X : Lp V 2 P) :
    HasFDerivAt (fun Z : Lp V 2 P => payoff ε (lawOf Z) (lawOf Z) / 2) (innerSL ℝ (condMeanLp ε (lawOf X) X)) X :=
  hasFDerivAt_of_supporting (N := fun X => condMeanLp ε (lawOf X) X) (inner_selfMean_le_payoff_sub ε)
    (continuous_selfMean ε).continuousAt

/-- **(labelgradient)**: the gradient of `S_ε(·,p)` on the space of labels is minus the velocity -/
theorem hasFDerivAt_sinkhornDiv (ε : Coeff) (p : PTwo V) (X : Lp V 2 P) :
    HasFDerivAt (fun Z : Lp V 2 P => sinkhornDiv ε (lawOf Z) p) (-innerSL ℝ (drift ε p X)) X := by
  have h := ((hasFDerivAt_payoff_self ε X).add_const (payoff ε p p / 2)).sub (hasFDerivAt_payoff ε p X)
  have e : (-innerSL ℝ (drift ε p X) : Lp V 2 P →L[ℝ] ℝ) =
      innerSL ℝ (condMeanLp ε (lawOf X) X) - innerSL ℝ (condMeanLp ε p X) := by
    rw [drift, map_sub, neg_sub]
  rw [e]
  refine h.congr_of_eventuallyEq (.of_forall fun Z => ?_)
  simp only [Pi.sub_apply]
  exact sinkhornDiv_eq_payoff ε (lawOf Z) p

/-- the squared norm of the velocity on the space of labels -/
theorem norm_drift_sq (ε : Coeff) (p : PTwo V) (X : Lp V 2 P) :
    ‖drift ε p X‖ ^ 2 = ∫ x, ‖velocity ε (lawOf X) p x‖ ^ 2 ∂(lawOf X).meas := by
  have hv : Measurable (velocity ε (lawOf X) p) := measurable_velocity ε (lawOf X) p
  rw [norm_sq_eq_integral, lawOf_meas, integral_map (Lp.stronglyMeasurable X).measurable.aemeasurable
    (hv.norm.pow_const 2).aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_drift ε p X] with w hw
  rw [hw]

/-- **(diss)** along a characteristic curve with a coefficient depending on time, the coefficient of the divergence
being frozen -/
theorem IsCharacteristicCurve.hasDerivWithinAt_sinkhornDiv {ε : ℝ → Coeff} (hε : Continuous ε) {X : ℝ → Lp V 2 P}
    (h : IsCharacteristicCurve ε p X) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => sinkhornDiv (ε t) (lawOf (X s)) p) (-‖drift (ε t) p (X t)‖ ^ 2) (Ici 0) t := by
  have h1 := (hasFDerivAt_sinkhornDiv (ε t) p (X t)).comp_hasDerivWithinAt t (h.hasDerivWithinAt hε ht)
  have e : (-innerSL ℝ (drift (ε t) p (X t)) : Lp V 2 P →L[ℝ] ℝ) (drift (ε t) p (X t)) =
      -‖drift (ε t) p (X t)‖ ^ 2 := by
    change -(innerSL ℝ (drift (ε t) p (X t)) (drift (ε t) p (X t))) = _
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
  rw [e] at h1
  exact h1

/-- **(diss)** -/
theorem IsFlow.hasDerivWithinAt_sinkhornDiv {ε : Coeff} {q : ℝ → PTwo V} (hq : IsFlow (fun _ => ε) p q) {t : ℝ}
    (ht : 0 ≤ t) : HasDerivWithinAt (fun s => sinkhornDiv ε (q s) p)
      (-∫ x, ‖velocity ε (q t) p x‖ ^ 2 ∂(q t).meas) (Ici 0) t := by
  obtain ⟨Ω₁, _, P₁, _, X, hX, h⟩ := hq
  have h1 := hX.hasDerivWithinAt_sinkhornDiv continuous_const ht
  rw [norm_drift_sq, ← h t ht] at h1
  exact h1.congr (fun s hs => by rw [h s hs]) (by rw [h t ht])

/-- the divergence decreases along a flow -/
theorem IsFlow.antitoneOn_sinkhornDiv {ε : Coeff} {q : ℝ → PTwo V} (hq : IsFlow (fun _ => ε) p q) :
    AntitoneOn (fun s => sinkhornDiv ε (q s) p) (Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t ht => (hq.hasDerivWithinAt_sinkhornDiv ht).continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
  · rw [interior_Ici] at ht ⊢
    exact ((hq.hasDerivWithinAt_sinkhornDiv ht.le).mono Ioi_subset_Ici_self).differentiableWithinAt
  · rw [interior_Ici] at ht
    rw [((hq.hasDerivWithinAt_sinkhornDiv ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv]
    exact neg_nonpos.2 (integral_nonneg fun x => sq_nonneg _)

/-- Lipschitz bound for the payoff in the first law -/
theorem abs_payoff_sub_le (ε : Coeff) (ν q q' : PTwo V) :
    |payoff ε q ν - payoff ε q' ν| ≤ √(∫ y, ‖y‖ ^ 2 ∂ν.meas) * dist q q' := by
  obtain ⟨π, _, X, Y, -, -, -, rfl, rfl, hd⟩ := exists_isCoupling_norm_eq_dist q q'
  have key (X Y : Lp V 2 π) : payoff ε (lawOf X) ν - payoff ε (lawOf Y) ν ≤ √(∫ y, ‖y‖ ^ 2 ∂ν.meas) * ‖X - Y‖ := by
    have h1 := inner_condMeanLp_le_payoff_sub ε ν X Y
    have h2 : -⟪Y - X, condMeanLp ε ν X⟫ ≤ ‖X - Y‖ * ‖condMeanLp ε ν X‖ := by
      rw [← inner_neg_left, neg_sub]; exact real_inner_le_norm _ _
    nlinarith [norm_condMeanLp_le ε ν X, norm_nonneg (X - Y)]
  rw [← hd, abs_le]
  exact ⟨by have := key Y X; rw [norm_sub_rev] at this; linarith, key X Y⟩

/-- local Lipschitz bound for the self payoff -/
theorem abs_payoff_self_sub_le (ε : Coeff) (q q' : PTwo V) :
    |payoff ε q q / 2 - payoff ε q' q' / 2| ≤
      (√(∫ y, ‖y‖ ^ 2 ∂q.meas) + √(∫ y, ‖y‖ ^ 2 ∂q'.meas)) * dist q q' := by
  obtain ⟨π, _, X, Y, -, -, -, rfl, rfl, hd⟩ := exists_isCoupling_norm_eq_dist q q'
  have key (X Y : Lp V 2 π) : payoff ε (lawOf X) (lawOf X) / 2 - payoff ε (lawOf Y) (lawOf Y) / 2 ≤
      √(∫ y, ‖y‖ ^ 2 ∂(lawOf X).meas) * ‖X - Y‖ := by
    have h1 := inner_selfMean_le_payoff_sub ε X Y
    have h2 : -⟪Y - X, condMeanLp ε (lawOf X) X⟫ ≤ ‖X - Y‖ * ‖condMeanLp ε (lawOf X) X‖ := by
      rw [← inner_neg_left, neg_sub]; exact real_inner_le_norm _ _
    nlinarith [norm_condMeanLp_le ε (lawOf X) X, norm_nonneg (X - Y)]
  have n1 := mul_nonneg (Real.sqrt_nonneg (∫ y, ‖y‖ ^ 2 ∂(lawOf X).meas)) (norm_nonneg (X - Y))
  have n2 := mul_nonneg (Real.sqrt_nonneg (∫ y, ‖y‖ ^ 2 ∂(lawOf Y).meas)) (norm_nonneg (X - Y))
  have k1 := key X Y
  have k2 := key Y X
  rw [norm_sub_rev] at k2
  rw [← hd, abs_le, add_mul]
  exact ⟨by linarith, by linarith⟩

/-- the square root of the second moment is `1`-Lipschitz in `W₂` -/
theorem sqrt_integral_sq_le_add_dist (q q' : PTwo V) :
    √(∫ y, ‖y‖ ^ 2 ∂q.meas) ≤ √(∫ y, ‖y‖ ^ 2 ∂q'.meas) + dist q q' := by
  obtain ⟨π, _, X, Y, -, -, -, rfl, rfl, hd⟩ := exists_isCoupling_norm_eq_dist q q'
  rw [← hd, ← norm_sq_eq_integral_lawOf, ← norm_sq_eq_integral_lawOf, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]
  have := norm_add_le Y (X - Y)
  rwa [add_sub_cancel] at this

/-- the divergence is continuous in the first law -/
theorem continuous_sinkhornDiv (ε : Coeff) (p : PTwo V) : Continuous fun q => sinkhornDiv ε q p := by
  refine continuous_iff_continuousAt.2 fun q => tendsto_iff_dist_tendsto_zero.2 ?_
  set c := √(∫ y, ‖y‖ ^ 2 ∂q.meas)
  set c' := √(∫ y, ‖y‖ ^ 2 ∂p.meas)
  have hd : Tendsto (fun s : PTwo V => dist s q) (𝓝 q) (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 tendsto_id
  refine squeeze_zero (g := fun s => (2 * c + dist s q + c') * dist s q) (fun _ => dist_nonneg) (fun s => ?_)
    (by simpa using ((hd.const_add (2 * c)).add_const c').mul hd)
  have h1 := abs_le.1 (abs_payoff_sub_le ε p s q)
  have h2 := abs_le.1 (abs_payoff_self_sub_le ε s q)
  have h3 := mul_le_mul_of_nonneg_right (sqrt_integral_sq_le_add_dist s q) (dist_nonneg (x := s) (y := q))
  simp only [Real.dist_eq, sinkhornDiv_eq_payoff]
  rw [abs_le]
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

end SGF
