module
public import SinkhornGradientFlow.Cooling.SmoothFlow
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Function.Jacobian

/-! # The change of variables for the characteristics of a coefficient with jumps (l. 10686–10693)

The maps are only continuous here; the formula is the limit of the formulas for continuous coefficients. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.CoolStart
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {e : ℝ → Coeff} {p : PTwo V} {q : ℝ → PTwo V}

/-- limits of diffeomorphisms with converging logarithms of the Jacobians -/
theorem map_withDensity_of_limit {Ψ : ℕ → V → V} {L : ℕ → V → ℝ} {Φ : V → V} {J : V → ℝ}
    (hΨ : ∀ n, ContDiff ℝ 1 (Ψ n) ∧ Function.Bijective (Ψ n) ∧ ∀ x, (fderiv ℝ (Ψ n) x).det = Real.exp (L n x))
    (h1 : ∀ x, Tendsto (fun n => Ψ n x) atTop (𝓝 (Φ x))) (h2 : ∀ x, Tendsto (fun n => L n x) atTop (𝓝 (J x))) {A : ℝ} (hA : 0 < A)
    (h3 : ∀ n x, 1 + ‖x‖ ≤ (1 + ‖Ψ n x‖) * A) (h4 : ∀ r : ℝ, ∃ B : ℝ, ∀ n x, ‖x‖ ≤ r → |L n x| ≤ B) (hΦ : Continuous Φ) (hJ : Measurable J) :
    (volume.withDensity fun x => ENNReal.ofReal (Real.exp (J x))).map Φ = volume := by
  have hΦ3 (x : V) : 1 + ‖x‖ ≤ (1 + ‖Φ x‖) * A :=
    ge_of_tendsto' ((((h1 x).norm).const_add 1).mul_const A) fun n => h3 n x
  have hJ4 (r : ℝ) : ∃ B : ℝ, ∀ x, ‖x‖ ≤ r → J x ≤ B := by
    obtain ⟨B, hB⟩ := h4 r
    exact ⟨B, fun x hx => le_of_tendsto' (h2 x) fun n => (le_abs_self _).trans (hB n x hx)⟩
  -- the image measure is finite on balls
  have hfin (r : ℝ) : (volume.withDensity fun x => ENNReal.ofReal (Real.exp (J x))).map Φ (Metric.closedBall 0 r) < ⊤ := by
    have hsub : Φ ⁻¹' Metric.closedBall 0 r ⊆ Metric.closedBall 0 ((1 + r) * A) := fun x hx => by
      have h5 : ‖Φ x‖ ≤ r := mem_closedBall_zero_iff.1 hx
      have h6 : (1 + ‖Φ x‖) * A ≤ (1 + r) * A := by gcongr
      exact mem_closedBall_zero_iff.2 (by linarith [hΦ3 x])
    obtain ⟨B, hB⟩ := hJ4 ((1 + r) * A)
    rw [Measure.map_apply hΦ.measurable Metric.isClosed_closedBall.measurableSet]
    refine (measure_mono hsub).trans_lt ?_
    rw [withDensity_apply _ Metric.isClosed_closedBall.measurableSet]
    refine (setLIntegral_mono (g := fun _ => ENNReal.ofReal (Real.exp B)) measurable_const fun x hx =>
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hB x (mem_closedBall_zero_iff.1 hx)))).trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall _ _).measure_lt_top
  have hfc : IsFiniteMeasureOnCompacts ((volume.withDensity fun x => ENNReal.ofReal (Real.exp (J x))).map Φ) := ⟨fun K hK => by
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
    exact (measure_mono hr).trans_lt (hfin r)⟩
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  have hf : Continuous f := f.continuous
  obtain ⟨M, hM⟩ := f.hasCompactSupport.exists_bound_of_continuous hf
  obtain ⟨r, hr⟩ := f.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  have hf0 (y : V) (hy : r < ‖y‖) : f y = 0 := by
    by_contra h
    exact (not_le.2 hy) (mem_closedBall_zero_iff.1 (hr (subset_tsupport _ h)))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  rw [integral_map hΦ.measurable.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  -- the formulas for the diffeomorphisms
  have hn (n : ℕ) : ∫ x, Real.exp (L n x) • f (Ψ n x) = ∫ y, f y := by
    obtain ⟨d1, d2, d3⟩ := hΨ n
    have := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
      (fun x _ => ((d1.differentiable one_ne_zero) x).hasFDerivAt.hasFDerivWithinAt) d2.1.injOn f
    rw [image_univ, d2.2.range_eq, setIntegral_univ, setIntegral_univ] at this
    rw [this]
    simp only [d3, abs_of_pos (Real.exp_pos _)]
  obtain ⟨B, hB⟩ := h4 ((1 + r) * A)
  have hlim : Tendsto (fun n => ∫ x, Real.exp (L n x) • f (Ψ n x)) atTop (𝓝 (∫ x, Real.exp (J x) • f (Φ x))) := by
    refine tendsto_integral_of_dominated_convergence ((Metric.closedBall (0 : V) ((1 + r) * A)).indicator fun _ => Real.exp B * M) (fun n => ?_) ?_
      (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · obtain ⟨d1, -, d3⟩ := hΨ n
      have : (fun x => Real.exp (L n x)) = fun x => (fderiv ℝ (Ψ n) x).det := funext fun x => (d3 x).symm
      rw [show (fun x => Real.exp (L n x) • f (Ψ n x)) = fun x => (fderiv ℝ (Ψ n) x).det • f (Ψ n x) from funext fun x => by rw [d3]]
      exact ((ContinuousLinearMap.continuous_det.comp (d1.continuous_fderiv one_ne_zero)).smul (hf.comp d1.continuous)).aestronglyMeasurable
    · exact (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
        (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
    · by_cases hx : x ∈ Metric.closedBall (0 : V) ((1 + r) * A)
      · rw [indicator_of_mem hx, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul (Real.exp_le_exp.2 ((le_abs_self _).trans (hB n x (mem_closedBall_zero_iff.1 hx)))) (hM _) (norm_nonneg _) (Real.exp_pos _).le
      · rw [indicator_of_notMem hx, hf0, smul_zero, norm_zero]
        by_contra h
        refine hx (mem_closedBall_zero_iff.2 ?_)
        have h6 : (1 + ‖Ψ n x‖) * A ≤ (1 + r) * A := by gcongr; exact not_lt.1 h
        linarith [h3 n x]
    · exact ((Real.continuous_exp.tendsto _).comp (h2 x)).smul ((hf.tendsto _).comp (h1 x))
  exact tendsto_nhds_unique hlim (by simp only [hn]; exact tendsto_const_nhds)

/-- **the change of variables** for the characteristics of a coefficient with jumps -/
theorem map_logJac (hp : HasGaussianMoment p.meas) (he : AntitoneOn (fun t => (e t).1) (Ici 0)) (hq : ContinuousOn q (Ici 0))
    {Φ : ℝ → V → V} (h0 : ∀ x, Φ 0 x = x) (hsol : ∀ T ≥ 0, ∀ x, Solves (curveVel e q p) T fun t => Φ t x) (hΦ : ContinuousOn (Function.uncurry Φ) (Ici 0 ×ˢ univ))
    {T : ℝ} (hT : 0 ≤ T) (hJ : Measurable (logJac (curveVel e q p) Φ T)) :
    (volume.withDensity fun x => ENNReal.ofReal (Real.exp (logJac (curveVel e q p) Φ T x))).map (Φ T) = volume := by
  obtain ⟨Ψ, L, h1, h2, h3, A, hA, h4, h5⟩ := exists_smooth_characteristics hp he hq h0 hsol hT
  exact map_withDensity_of_limit h1 h2 h3 hA h4 h5
    (hΦ.comp_continuous (f := fun x => (T, x)) (by fun_prop) fun x => ⟨hT, mem_univ x⟩) hJ

end SGF.CoolStart
