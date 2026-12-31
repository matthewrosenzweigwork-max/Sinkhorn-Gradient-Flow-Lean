module
public import SinkhornGradientFlow.Violation.TailEvent
import SinkhornGradientFlow.Violation.TailGap
import SinkhornGradientFlow.Empirical.SelfSystem

/-! # From one sample to the event on both sides

Manuscript, Appendix B, lines 12243–12247 and 12302–12314: the bounds for one realisation of the samples give the event for the laws and for their reflections. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

variable {l : ℕ} [NeZero l]

theorem negLaw_empirical (x : Fin l → ℝ) : negLaw (empirical x) = empirical fun i => -x i := by
  refine PTwo.ext_meas (Measure.ext fun s hs => ?_)
  have k1 := lintegral_empirical (fun i => -x i) (F := s.indicator 1) (measurable_one.indicator hs)
  have k2 := lintegral_empirical x (F := (Neg.neg ⁻¹' s).indicator 1) (measurable_one.indicator (measurable_neg hs))
  rw [lintegral_indicator_one hs] at k1
  rw [lintegral_indicator_one (measurable_neg hs)] at k2
  rw [negLaw_meas, Measure.map_apply measurable_neg hs, k1, k2]
  rfl

/-- the Gaussian moment of a sample from the integral -/
theorem empirical_moment (x : Fin l → ℝ) {a C : ℝ} (h : ∫ y, Real.exp (a * y ^ 2) ∂(empirical x).meas ≤ C) : GaussianMomentLE a C (empirical x).meas := by
  have hf : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (a * y ^ 2)) := by fun_prop
  have hi : Integrable (fun y : ℝ => Real.exp (a * y ^ 2)) (empirical x).meas := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => (Real.exp_pos _).le), lintegral_empirical x hf]
    exact ENNReal.mul_lt_top (by simp [NeZero.ne l, pos_iff_ne_zero]) (ENNReal.sum_lt_top.2 fun i _ => ENNReal.ofReal_lt_top)
  rw [GaussianMomentLE]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal h

/-- the largest observation carries an atom of mass at least `1/M`, and nothing lies above it -/
theorem empirical_top (x : Fin l → ℝ) : (empirical x).meas (Ioi (⨆ j, x j)) = 0 ∧ 1 / (l : ℝ) ≤ (empirical x).meas.real {⨆ j, x j} := by
  have fb : BddAbove (range x) := (finite_range x).bddAbove
  have : Nonempty (Fin l) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne l)⟩⟩
  constructor
  · have k := lintegral_empirical x (F := (Ioi (⨆ j, x j)).indicator 1) (measurable_one.indicator measurableSet_Ioi)
    rw [lintegral_indicator_one measurableSet_Ioi] at k
    rw [k, Finset.sum_eq_zero fun i _ => indicator_of_notMem (not_lt.2 (le_ciSup fb i)) _, mul_zero]
  · obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := x)
    have k := lintegral_empirical x (F := ({⨆ j, x j} : Set ℝ).indicator 1) (measurable_one.indicator (measurableSet_singleton _))
    rw [lintegral_indicator_one (measurableSet_singleton _)] at k
    have h : (l : ℝ≥0∞)⁻¹ ≤ (empirical x).meas {⨆ j, x j} := by
      rw [k]
      refine le_mul_of_one_le_right' ?_
      calc (1 : ℝ≥0∞) = ({⨆ j, x j} : Set ℝ).indicator 1 (x j) := by rw [hj]; simp
        _ ≤ _ := Finset.single_le_sum (f := fun i => ({⨆ j, x j} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) (x i)) (fun _ _ => zero_le) (Finset.mem_univ j)
    have := ENNReal.toReal_mono (measure_ne_top _ _) h
    simpa [Measure.real] using this

theorem log_size {ct C s : ℝ} (hct : 0 < ct) (hC : 1 / ct ^ 2 ≤ C) (h : ct * √(Real.log l) ≤ s) : Real.log l ≤ C * s ^ 2 := by
  have l0 : 0 ≤ Real.log l := Real.log_natCast_nonneg l
  have k := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, Real.sq_sqrt l0] at k
  calc Real.log l = 1 / ct ^ 2 * (ct ^ 2 * Real.log l) := by field_simp
    _ ≤ 1 / ct ^ 2 * s ^ 2 := by gcongr
    _ ≤ _ := by gcongr

/-- the event for the laws -/
theorem tailEvent_right {c C ct Ct zt z₀ ξ₀ τ : ℝ} {P q₀ : PTwo ℝ} (x : Fin l → ℝ) (τ0 : 0 < τ) (hct : 0 < ct) (h1 : 1 / ct ^ 2 ≤ C) (h2 : Ct ≤ C) (h3 : zt ≤ z₀)
    (mq : GaussianMomentLE (c * τ ^ 2) C q₀.meas) (mν : GaussianMomentLE (c * τ ^ 2) C (empirical x).meas) (g1 : 1 / τ ^ 30 ≤ ⨆ j, x j) (g2 : ct * √(Real.log l) ≤ τ * ⨆ j, x j)
    (g3 : ∀ z : ℝ, zt ≤ τ * z → z ≤ (1 - ξ₀) * ⨆ j, x j → P.meas.real (Ici z) / 2 ≤ (empirical x).meas.real (Ici z) ∧
      (∫ t, max (t - z) 0 ∂(empirical x).meas) ≤ Ct * P.meas.real (Ici z) / τ) : TailEvent c C z₀ ξ₀ τ P q₀ (empirical x) l (⨆ j, x j) := by
  refine ⟨mq, mν, ⟨Nat.pos_of_ne_zero (NeZero.ne l), empirical_top x⟩, ⟨g1, log_size hct h1 g2⟩, fun z hz hz' => ?_⟩
  obtain ⟨k1, k2⟩ := g3 z (h3.trans hz) hz'
  exact ⟨k1, k2.trans (by gcongr)⟩

theorem neg_iInf (x : Fin l → ℝ) : ⨆ j, -x j = -⨅ j, x j := by
  rw [iSup, iInf, Real.sInf_def, neg_neg]
  congr 1; ext t
  simp only [mem_range, Set.mem_neg]
  exact exists_congr fun i => neg_eq_iff_eq_neg

/-- the event for the reflected laws -/
theorem tailEvent_left {c C ct Ct zt z₀ ξ₀ τ : ℝ} {P q₀ : PTwo ℝ} (x : Fin l → ℝ) (τ0 : 0 < τ) (hct : 0 < ct) (h1 : 1 / ct ^ 2 ≤ C) (h2 : Ct ≤ C) (h3 : zt ≤ z₀)
    (mq : GaussianMomentLE (c * τ ^ 2) C q₀.meas) (mν : GaussianMomentLE (c * τ ^ 2) C (empirical x).meas) (g1 : (⨅ j, x j) ≤ -(1 / τ ^ 30)) (g2 : ct * √(Real.log l) ≤ -(τ * ⨅ j, x j))
    (g3 : ∀ z : ℝ, zt ≤ τ * z → (1 - ξ₀) * (⨅ j, x j) ≤ -z → P.meas.real (Iic (-z)) / 2 ≤ (empirical x).meas.real (Iic (-z)) ∧
      (∫ t, max (-z - t) 0 ∂(empirical x).meas) ≤ Ct * P.meas.real (Iic (-z)) / τ) :
    TailEvent c C z₀ ξ₀ τ (negLaw P) (negLaw q₀) (negLaw (empirical x)) l (⨆ j, -x j) := by
  have mν' := moment_neg mν
  have ici (q : PTwo ℝ) (z : ℝ) : (negLaw q).meas.real (Ici z) = q.meas.real (Iic (-z)) := by
    rw [negLaw_meas, map_measureReal_apply measurable_neg measurableSet_Ici]
    congr 1; ext t; exact le_neg
  have ex (q : PTwo ℝ) (z : ℝ) : ∫ t, max (t - z) 0 ∂(negLaw q).meas = ∫ t, max (-z - t) 0 ∂q.meas := by
    rw [negLaw_meas, integral_map (by fun_prop) (by fun_prop)]
    exact integral_congr_ae (ae_of_all _ fun t => by simp only; congr 1; ring)
  rw [negLaw_empirical] at mν' ⊢
  refine tailEvent_right (ct := ct) (Ct := Ct) (zt := zt) _ τ0 hct h1 h2 h3 (moment_neg mq) mν' (by rw [neg_iInf]; linarith) (by rw [neg_iInf]; linarith) fun z hz hz' => ?_
  rw [neg_iInf] at hz'
  rw [← negLaw_empirical, ici, ici, ex]
  exact g3 z hz (by linarith)

end RankData
end SGF
