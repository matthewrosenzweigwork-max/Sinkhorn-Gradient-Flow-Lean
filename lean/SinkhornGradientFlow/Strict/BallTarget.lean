module
public import SinkhornGradientFlow.Strict.MomentCompact
public import SinkhornGradientFlow.Flow.Empirical
public import Mathlib.Probability.ConditionalProbability

/-! # Restriction of a target to a large ball (Corollary 5.4, l. 6103–6111)

`p_R → p_*` in `W₂` as `R → ∞`, with a common Gaussian moment bound. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem iUnion_closedBall_zero : ⋃ R : ℝ, Metric.closedBall (0 : V) R = univ :=
  eq_univ_of_forall fun x => mem_iUnion.2 ⟨‖x‖, mem_closedBall_zero_iff.2 le_rfl⟩

theorem monotone_closedBall_zero : Monotone fun R : ℝ => Metric.closedBall (0 : V) R := fun _ _ h => Metric.closedBall_subset_closedBall h

theorem tendsto_measureReal_closedBall (p : PTwo V) : Tendsto (fun R : ℝ => p.meas.real (Metric.closedBall 0 R)) atTop (𝓝 1) := by
  have h := tendsto_measure_iUnion_atTop (μ := p.meas) (monotone_closedBall_zero (V := V))
  rw [iUnion_closedBall_zero, measure_univ] at h
  exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h

/-- the restricted and normalized law -/
theorem exists_ball_law (p : PTwo V) {R : ℝ} (hR : p.meas (Metric.closedBall 0 R) ≠ 0) :
    ∃ pR : PTwo V, pR.meas = p.meas[|Metric.closedBall 0 R] ∧ ∀ᵐ y ∂pR.meas, ‖y‖ ≤ R := by
  have hP : IsProbabilityMeasure (p.meas[|Metric.closedBall 0 R]) := cond_isProbabilityMeasure hR
  have hB := (Metric.isClosed_closedBall (x := (0 : V)) (ε := R)).measurableSet
  have hae : ∀ᵐ y ∂(p.meas[|Metric.closedBall 0 R]), ‖y‖ ≤ R := by
    filter_upwards [ae_cond_mem hB] with y hy
    simpa using hy
  have hM : HasFiniteMoment 2 (p.meas[|Metric.closedBall 0 R]) := hasFiniteMoment_iff_memLp_id.2 (MemLp.of_bound aestronglyMeasurable_id R hae)
  obtain ⟨pR, e⟩ : ∃ pR : PTwo V, pR.meas = p.meas[|Metric.closedBall 0 R] := ⟨WassersteinSpace.mk ⟨_, hP⟩ hM, PTwo.meas_mk _ _⟩
  exact ⟨pR, e, by rw [e]; exact hae⟩

theorem tendsto_integral_cond_closedBall (p : PTwo V) {φ : V → ℝ} (hφ : Integrable φ p.meas) :
    Tendsto (fun R : ℝ => ∫ x, φ x ∂(p.meas[|Metric.closedBall 0 R])) atTop (𝓝 (∫ x, φ x ∂p.meas)) := by
  have h1 := tendsto_setIntegral_of_monotone (μ := p.meas) (f := φ)
    (fun R : ℝ => (Metric.isClosed_closedBall (x := (0 : V)) (ε := R)).measurableSet) monotone_closedBall_zero
    (by rw [iUnion_closedBall_zero]; exact hφ.integrableOn)
  rw [iUnion_closedBall_zero, Measure.restrict_univ] at h1
  have h2 := ((tendsto_measureReal_closedBall p).inv₀ one_ne_zero).mul h1
  rw [inv_one, one_mul] at h2
  refine h2.congr fun R => ?_
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  rfl

/-- **the targets restricted to large balls** -/
theorem eventually_exists_ball_target {p : PTwo V} {b : ℝ} (hb : 0 < b) {K : ℝ≥0} (hp : p ∈ gaussianSet V b K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∃ pR : PTwo V, pR.meas = p.meas[|Metric.closedBall 0 R] ∧ (∀ᵐ y ∂pR.meas, ‖y‖ ≤ R) ∧ dist pR p < δ ∧
      pR ∈ gaussianSet V b (2 * K : ℝ≥0) ∧ 1 / 2 < p.meas.real (Metric.closedBall 0 R) := by
  obtain ⟨Φ, t, ht, hΦ⟩ := exists_finset_dist_lt (V := V) hb (M := (2 * K : ℝ≥0)) ENNReal.coe_ne_top hδ
  have hp2 : p ∈ gaussianSet V b (2 * K : ℝ≥0) :=
    le_trans hp (ENNReal.coe_le_coe.2 (le_mul_of_one_le_left K.2 (by norm_num)))
  have h1 : ∀ᶠ R : ℝ in atTop, ∀ φ ∈ Φ, |∫ x, φ x ∂(p.meas[|Metric.closedBall 0 R]) - ∫ x, φ x ∂p.meas| < t :=
    (Finset.eventually_all Φ).2 fun φ _ => (tendsto_integral_cond_closedBall p (φ.integrable _)).eventually (Metric.ball_mem_nhds _ ht)
  filter_upwards [h1, (tendsto_measureReal_closedBall p).eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with R hR1 hR2
  have hB := (Metric.isClosed_closedBall (x := (0 : V)) (ε := R)).measurableSet
  have hR3 : 1 / 2 ≤ p.meas (Metric.closedBall 0 R) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top p.meas (Metric.closedBall 0 R)), show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
      rw [ENNReal.ofReal_div_of_pos two_pos]; simp]
    exact ENNReal.ofReal_le_ofReal hR2.le
  obtain ⟨pR, h2, h3⟩ := exists_ball_law p (R := R) (ne_of_gt (lt_of_lt_of_le (by simp) hR3))
  have h4 : pR ∈ gaussianSet V b (2 * K : ℝ≥0) := by
    change ∫⁻ x, _ ∂pR.meas ≤ _
    rw [h2, ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
    push_cast
    refine mul_le_mul' ?_ ((lintegral_mono' Measure.restrict_le_self le_rfl).trans hp)
    exact (ENNReal.inv_le_inv.2 hR3).trans (by simp)
  exact ⟨pR, h2, h3, hΦ pR h4 p hp2 fun φ hφ => by rw [h2]; exact hR1 φ hφ, h4, hR2⟩

end SGF
