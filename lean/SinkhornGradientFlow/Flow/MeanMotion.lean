module
public import SinkhornGradientFlow.Flow.MaximalVariance

/-! # The mean along the flow

A claim in the running text of Section 3 of the manuscript, lines 3378–3389. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {p : PTwo V}

section labels
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem integral_lawOf_id (X : Lp V 2 P) : ∫ x, x ∂(lawOf X).meas = ∫ w, X w ∂P := by
  rw [lawOf_meas, integral_map (f := fun x : V => x) (Lp.stronglyMeasurable X).measurable.aemeasurable (by fun_prop)]

variable (V P) in
/-- the mean of square integrable labels, as a continuous linear map -/
def meanCLM : Lp V 2 P →L[ℝ] V :=
  LinearMap.mkContinuous
    { toFun := fun X => ∫ w, X w ∂P
      map_add' := fun X Y => by
        rw [← integral_add ((Lp.memLp X).integrable one_le_two) ((Lp.memLp Y).integrable one_le_two)]
        exact integral_congr_ae (Lp.coeFn_add X Y)
      map_smul' := fun c X => by
        rw [RingHom.id_apply, ← integral_smul]
        exact integral_congr_ae (Lp.coeFn_smul c X) } 1 fun X => by
    have h1 := (norm_integral_sub_le_dist (lawOf X) (lawOf (0 : Lp V 2 P))).trans (dist_lawOf_le X 0)
    have h2 : ∫ w, (0 : Lp V 2 P) w ∂P = 0 := by
      rw [integral_congr_ae (Lp.coeFn_zero V 2 P)]; simp
    rw [integral_lawOf_id, integral_lawOf_id, h2, sub_zero, sub_zero] at h1
    simpa using h1

theorem meanCLM_apply (X : Lp V 2 P) : meanCLM V P X = ∫ x, x ∂(lawOf X).meas := (integral_lawOf_id X).symm

/-- the mean of the drift is the difference of the means -/
theorem meanCLM_drift (ε : Coeff) (p : PTwo V) (X : Lp V 2 P) :
    meanCLM V P (drift ε p X) = ∫ y, y ∂p.meas - ∫ x, x ∂(lawOf X).meas := by
  have h (ν : PTwo V) : meanCLM V P (condMeanLp ε ν X) = ∫ y, y ∂ν.meas := by
    rw [meanCLM_apply, integral_lawOf_id, integral_congr_ae (coeFn_condMeanLp ε ν X), ← integral_condMean ε (lawOf X) ν,
      lawOf_meas, integral_map (Lp.stronglyMeasurable X).measurable.aemeasurable
        (measurable_condMean ε (lawOf X) ν).aestronglyMeasurable]
  rw [drift, map_sub, h, h]

end labels

variable {ε : ℝ → Coeff} {q : ℝ → PTwo V}

/-- **`ṁ_t = m_p - m_t`** (line 3381) -/
theorem IsFlow.hasDerivWithinAt_mean (hε : Continuous ε) (hq : IsFlow ε p q) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => ∫ x, x ∂(q t).meas) (∫ y, y ∂p.meas - ∫ x, x ∂(q t).meas) (Ici 0) t := by
  obtain ⟨Ω, _, P, _, X, hX, h⟩ := hq
  have h1 := (meanCLM V P).hasFDerivAt.comp_hasDerivWithinAt t (hX.hasDerivWithinAt hε ht)
  rw [meanCLM_drift, ← h t ht] at h1
  refine h1.congr (fun s hs => ?_) ?_
  · rw [Function.comp_apply, meanCLM_apply, ← h s hs]
  · rw [Function.comp_apply, meanCLM_apply, ← h t ht]

/-- the mean converges exponentially to the mean of the target -/
theorem IsFlow.mean_sub_eq (hε : Continuous ε) (hq : IsFlow ε p q) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, x ∂(q t).meas - ∫ y, y ∂p.meas = Real.exp (-t) • (∫ x, x ∂(q 0).meas - ∫ y, y ∂p.meas) := by
  have h1 := sub_exp_smul_eq (X := fun t => ∫ x, x ∂(q t).meas - ∫ y, y ∂p.meas)
    (F := fun s => ∫ y, y ∂p.meas - ∫ x, x ∂(q s).meas) ht
    (fun s hs => (continuousWithinAt_const.sub (hq.hasDerivWithinAt_mean hε hs.1).continuousWithinAt).mono Icc_subset_Ici_self)
    (fun s hs => (hq.hasDerivWithinAt_mean hε hs.1).sub_const _)
  have h2 (s : ℝ) : Real.exp s • ((∫ x, x ∂(q s).meas - ∫ y, y ∂p.meas) + (∫ y, y ∂p.meas - ∫ x, x ∂(q s).meas)) = 0 := by
    rw [sub_add_sub_cancel, sub_self, smul_zero]
  simp only [h2, intervalIntegral.integral_zero, smul_zero] at h1
  exact sub_eq_zero.1 h1

/-- the second moment about a point -/
theorem integral_norm_sub_sq_eq (q : PTwo V) (a : V) :
    ∫ x, ‖x - a‖ ^ 2 ∂q.meas = totalVar q + ‖∫ x, x ∂q.meas - a‖ ^ 2 := by
  have hi : Integrable (fun x : V => x) q.meas := q.memLp_id.integrable (by norm_num)
  have i2 : Integrable (fun x : V => ‖x‖ ^ 2) q.meas := q.memLp_id.integrable_norm_pow two_ne_zero
  have i3 : Integrable (fun x : V => 2 * ⟪x, a⟫) q.meas := (hi.inner_const a).const_mul 2
  have i4 : Integrable (fun x : V => ‖x‖ ^ 2 - 2 * ⟪x, a⟫) q.meas := i2.sub i3
  have h : ∫ x, ⟪x, a⟫ ∂q.meas = ⟪∫ x, x ∂q.meas, a⟫ := by
    rw [real_inner_comm, ← integral_inner hi]; simp only [real_inner_comm]
  rw [totalVar_eq, norm_sub_sq_real, ← h]
  simp_rw [norm_sub_sq_real]
  rw [integral_add i4 (integrable_const _), integral_sub i2 i3, integral_const_mul]
  simp
  ring

/-- **the time average of the second moment about the mean of the target** (lines 3382–3389) -/
theorem IsFlow.average_integral_norm_sub_sq_eq (hε : Continuous ε) (hq : IsFlow ε p q) {T : ℝ} (hT : 0 < T) :
    T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ x, ‖x - ∫ y, y ∂p.meas‖ ^ 2 ∂(q t).meas =
        T⁻¹ * ∫ t in (0 : ℝ)..T, (totalVar (q t) +
          Real.exp (-(2 * t)) * ‖∫ x, x ∂(q 0).meas - ∫ y, y ∂p.meas‖ ^ 2) ∧
      T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ x, ‖x - ∫ y, y ∂p.meas‖ ^ 2 ∂(q t).meas =
        T⁻¹ * (∫ t in (0 : ℝ)..T, totalVar (q t)) +
          (1 - Real.exp (-(2 * T))) / (2 * T) * ‖∫ x, x ∂(q 0).meas - ∫ y, y ∂p.meas‖ ^ 2 := by
  set D := ‖∫ x, x ∂(q 0).meas - ∫ y, y ∂p.meas‖ ^ 2 with hD
  have h1 : ∫ t in (0 : ℝ)..T, ∫ x, ‖x - ∫ y, y ∂p.meas‖ ^ 2 ∂(q t).meas =
      ∫ t in (0 : ℝ)..T, (totalVar (q t) + Real.exp (-(2 * t)) * D) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hT.le] at ht
    rw [integral_norm_sub_sq_eq, hq.mean_sub_eq hε ht.1, norm_smul, mul_pow, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← Real.exp_natCast_mul, hD]
    congr 3
    push_cast; ring
  have hqc : ContinuousOn q (Ici 0) := by
    obtain ⟨Ω, _, P, _, X, hX, h⟩ := hq
    have hl : Continuous fun X : Lp V 2 P => lawOf X := (LipschitzWith.of_dist_le_mul (K := 1) fun X Y : Lp V 2 P => by
      rw [NNReal.coe_one, one_mul, dist_eq_norm]; exact dist_lawOf_le X Y).continuous
    exact (hl.comp_continuousOn hX.continuousOn).congr fun t ht => h t ht
  have i1 : IntervalIntegrable (fun t => totalVar (q t)) volume 0 T :=
    ((continuous_totalVar.comp_continuousOn hqc).mono (by rw [uIcc_of_le hT.le]; exact Icc_subset_Ici_self)).intervalIntegrable
  have c2 : Continuous fun t : ℝ => Real.exp (-(2 * t)) := by fun_prop
  have h2 : ∫ t in (0 : ℝ)..T, Real.exp (-(2 * t)) = (1 - Real.exp (-(2 * T))) / 2 := by
    have h3 : ∀ t ∈ uIcc 0 T, HasDerivAt (fun t : ℝ => -(Real.exp (-(2 * t)) / 2)) (Real.exp (-(2 * t))) t := fun t _ => by
      have h4 : HasDerivAt (fun t : ℝ => -(2 * t)) (-2) t := by
        have h6 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
        exact h6.neg
      have h5 : HasDerivAt (fun t : ℝ => -(Real.exp (-(2 * t)) / 2)) (-(Real.exp (-(2 * t)) * -2 / 2)) t :=
        (h4.exp.div_const 2).neg
      rwa [show -(Real.exp (-(2 * t)) * -2 / 2) = Real.exp (-(2 * t)) by ring] at h5
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h3 (c2.intervalIntegrable _ _)]
    simp; ring
  refine ⟨by rw [h1], ?_⟩
  rw [h1, intervalIntegral.integral_add i1 ((c2.mul_const D).intervalIntegrable _ _), intervalIntegral.integral_mul_const, h2]
  field_simp

end SGF
