module
public import Mathlib
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-! # Weak convergence with varying integrands

Tool for Lemma 3.2 of the manuscript (line 1240). Uniformly bounded functions which converge continuously may be
integrated against weakly convergent probability measures. -/

public section
open MeasureTheory TauCeti Filter Topology Set
open scoped ENNReal BoundedContinuousFunction
namespace SGF
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {qn : ℕ → ProbabilityMeasure V} {q : ProbabilityMeasure V}

/-- a weakly convergent sequence has uniformly small mass outside a large ball -/
theorem exists_closedBall_compl_le (hq : Tendsto qn atTop (𝓝 q)) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n, (qn n : Measure V) (Metric.closedBall 0 R)ᶜ ≤ δ := by
  have := FiniteDimensional.completeSpace ℝ V
  obtain ⟨K, hK, hKδ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    (isTightMeasureSet_range_of_tendsto hq) δ hδ
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine ⟨|R|, abs_nonneg R, fun n => (measure_mono ?_).trans (hKδ _ ⟨n, rfl⟩)⟩
  exact compl_subset_compl.2 fun x hx => by simpa using (hR x hx).trans (le_abs_self R)

theorem tendsto_integral_varying (hq : Tendsto qn atTop (𝓝 q)) {H : ℕ → V → ℝ} {G : V →ᵇ ℝ} {M : ℝ}
    (hH : ∀ n, Measurable (H n)) (hM : ∀ n x, |H n x| ≤ M) (hGM : ∀ x, |G x| ≤ M)
    (hlim : ∀ x, Tendsto (fun p : ℕ × V => H p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (G x))) :
    Tendsto (fun n => ∫ x, H n x ∂(qn n : Measure V)) atTop (𝓝 (∫ x, G x ∂(q : Measure V))) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  have hunif : TendstoLocallyUniformlyOn H G atTop univ :=
    (isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn G.continuous.continuousOn).2
      fun x _ => hlim x
  have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hq G
  have h2 : Tendsto (fun n => ∫ x, H n x ∂(qn n : Measure V) - ∫ x, G x ∂(qn n : Measure V)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨R, -, hR⟩ := exists_closedBall_compl_le hq (δ := ENNReal.ofReal (δ / (4 * (M + 1))))
      (ENNReal.ofReal_pos.2 (by positivity))
    have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).1 hunif _ (subset_univ _)
      (isCompact_closedBall (0 : V) R)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hu (δ / 4) (by positivity))
    refine ⟨N, fun n hn => ?_⟩
    have hHi : Integrable (H n) (qn n : Measure V) :=
      (integrable_const M).mono' (hH n).aestronglyMeasurable (ae_of_all _ (hM n))
    have hA : MeasurableSet (Metric.closedBall (0 : V) R)ᶜ := measurableSet_closedBall.compl
    have hbd : ∀ x, ‖H n x - G x‖ ≤ δ / 4 + (Metric.closedBall (0 : V) R)ᶜ.indicator (fun _ => 2 * M) x := by
      intro x
      by_cases hx : x ∈ Metric.closedBall (0 : V) R
      · rw [indicator_of_notMem (by simpa using hx), add_zero, ← dist_eq_norm, dist_comm]
        exact (hN n hn x hx).le
      · rw [indicator_of_mem hx, Real.norm_eq_abs]
        have := abs_sub (H n x) (G x)
        linarith [hM n x, hGM x]
    have hI : Integrable (fun x => δ / 4 + (Metric.closedBall (0 : V) R)ᶜ.indicator (fun _ => 2 * M) x)
        (qn n : Measure V) := (integrable_const _).add ((integrable_const _).indicator hA)
    rw [dist_zero_right, ← integral_sub hHi (G.integrable _)]
    refine (norm_integral_le_of_norm_le hI (ae_of_all _ hbd)).trans_lt ?_
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hA), integral_indicator hA]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, measureReal_restrict_apply_univ]
    have h3 : (qn n : Measure V).real (Metric.closedBall 0 R)ᶜ ≤ δ / (4 * (M + 1)) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) (hR n)
    calc _ ≤ δ / 4 + δ / (4 * (M + 1)) * (2 * M) := by gcongr
      _ ≤ δ / 4 + δ / 2 := by
        gcongr
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      _ < δ := by linarith
  simpa using h2.add h1

end SGF
