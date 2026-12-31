module
public import SinkhornGradientFlow.Flow.Energy
public import SinkhornGradientFlow.Flow.StationaryDensity

/-! # The distance travelled by the flow

(travel), manuscript line 4610: `W₂²(q_t, q_0) ≤ t (S_ε(q_0,p) - S_ε(q_t,p)) ≤ t S_ε(q_0,p)`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {p : PTwo V} {ε : Coeff}

/-- the Cauchy–Schwarz inequality for the integral of a norm over `[0,t]` -/
theorem norm_integral_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hD : ContinuousOn D (Icc 0 t)) : ‖∫ s in (0 : ℝ)..t, D s‖ ^ 2 ≤ t * ∫ s in (0 : ℝ)..t, ‖D s‖ ^ 2 := by
  have hi1 : IntervalIntegrable (fun s => ‖D s‖) volume 0 t :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht]; exact hD.norm)
  have hi2 : IntervalIntegrable (fun s => ‖D s‖ ^ 2) volume 0 t :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht]; exact hD.norm.pow 2)
  set a := ∫ s in (0 : ℝ)..t, ‖D s‖ with ha
  set b := ∫ s in (0 : ℝ)..t, ‖D s‖ ^ 2 with hb
  have h0 : ‖∫ s in (0 : ℝ)..t, D s‖ ≤ a := intervalIntegral.norm_integral_le_integral_norm ht
  have h1 : ‖∫ s in (0 : ℝ)..t, D s‖ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h0 2
  refine h1.trans ?_
  rcases ht.eq_or_lt with rfl | ht0
  · simp [ha]
  have h2 : 0 ≤ ∫ s in (0 : ℝ)..t, (t * ‖D s‖ - a) ^ 2 :=
    intervalIntegral.integral_nonneg ht fun s _ => sq_nonneg _
  have h3 : ∫ s in (0 : ℝ)..t, (t * ‖D s‖ - a) ^ 2 = t * (t * b - a ^ 2) := by
    have e : (fun s => (t * ‖D s‖ - a) ^ 2) = fun s => t ^ 2 * ‖D s‖ ^ 2 - 2 * t * a * ‖D s‖ + a ^ 2 := by
      funext s; ring
    rw [e, intervalIntegral.integral_add ((hi2.const_mul _).sub (hi1.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub (hi2.const_mul _) (hi1.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, ← ha, ← hb, smul_eq_mul]
    ring
  rw [h3] at h2
  linarith [(mul_nonneg_iff_of_pos_left ht0).1 h2]

/-- the integrated dissipation identity -/
theorem IsCharacteristicCurve.integral_norm_drift_sq {X : ℝ → Lp V 2 P} (h : IsCharacteristicCurve (fun _ => ε) p X)
    {t : ℝ} (ht : 0 ≤ t) : ∫ s in (0 : ℝ)..t, ‖drift ε p (X s)‖ ^ 2 =
      sinkhornDiv ε (lawOf (X 0)) p - sinkhornDiv ε (lawOf (X t)) p := by
  have hD : ContinuousOn (fun s => ‖drift ε p (X s)‖ ^ 2) (Icc 0 t) :=
    ((h.continuousOn_drift continuous_const).mono Icc_subset_Ici_self).norm.pow 2
  have hd (s : ℝ) (hs : 0 ≤ s) := h.hasDerivWithinAt_sinkhornDiv continuous_const hs
  have h1 := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f := fun s => -sinkhornDiv ε (lawOf (X s)) p)
    (f' := fun s => ‖drift ε p (X s)‖ ^ 2) ht
    (fun s hs => (((hd s hs.1).continuousWithinAt).mono Icc_subset_Ici_self).neg)
    (fun s hs => by
      have : HasDerivWithinAt (fun s => -sinkhornDiv ε (lawOf (X s)) p) (- -‖drift ε p (X s)‖ ^ 2) (Ioi s) s :=
        ((hd s hs.1.le).mono (Ioi_subset_Ici hs.1.le)).neg
      rwa [neg_neg] at this)
    (by rw [← uIcc_of_le ht] at hD; exact hD.intervalIntegrable)
  rw [h1]; ring

/-- **(travel)** -/
theorem IsFlow.dist_sq_le {q : ℝ → PTwo V} (hq : IsFlow (fun _ => ε) p q) {t : ℝ} (ht : 0 ≤ t) :
    dist (q t) (q 0) ^ 2 ≤ t * (sinkhornDiv ε (q 0) p - sinkhornDiv ε (q t) p) ∧
      t * (sinkhornDiv ε (q 0) p - sinkhornDiv ε (q t) p) ≤ t * sinkhornDiv ε (q 0) p := by
  refine ⟨?_, mul_le_mul_of_nonneg_left (sub_le_self _ (sinkhornDiv_nonneg _ _ _)) ht⟩
  obtain ⟨Ω₁, _, P₁, _, X, hX, hXq⟩ := hq
  rw [hXq t ht, hXq 0 le_rfl, ← hX.integral_norm_drift_sq ht]
  refine (pow_le_pow_left₀ dist_nonneg (dist_lawOf_le (X t) (X 0)) 2).trans ?_
  rw [hX.eq_add_integral ht, add_sub_cancel_left]
  exact norm_integral_sq_le ht ((hX.continuousOn_drift continuous_const).mono Icc_subset_Ici_self)

end SGF
