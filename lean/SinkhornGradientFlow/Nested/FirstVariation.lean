module
public import SinkhornGradientFlow.Linear.ScoreParts
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # l. 1378–1380: `f_H` is the first variation of `(Id + δH)_# p` -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {m L : ℝ} {p : PTwo V} {U : V → ℝ} {H : V → V}

/-- **l. 1378–1380**: `f_H` is the first variation of `(Id + δH)_# p` relative to `p`: for every `v ∈ C¹ ∩ L¹(p)` the derivative of
`∫ v d(Id + δH)_# p` at `δ = 0` is `∫ v f_H dp` -/
theorem first_variation (hU : IsPotential m L p U) (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) {v : V → ℝ} (hv : ContDiff ℝ 1 v)
    (hvi : Integrable v p.meas) :
    (∀ δ : ℝ, Integrable v (p.meas.map fun x => x + δ • H x)) ∧
      HasDerivAt (fun δ : ℝ => ∫ x, v x ∂(p.meas.map fun x => x + δ • H x)) (∫ x, v x * score U H x ∂p.meas) 0 := by
  have cH := hH.continuous
  have cv := hv.continuous
  have cDv : Continuous (fderiv ℝ v) := hv.continuous_fderiv (by norm_num)
  have hm : ∀ δ : ℝ, Measurable fun x => x + δ • H x := fun δ => by fun_prop
  have hi : ∀ δ : ℝ, Integrable (fun x => v (x + δ • H x)) p.meas := fun δ => by
    have h1 : Integrable (fun x => v (x + δ • H x) - v x) p.meas := by
      refine Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.intro hHc fun x hx => ?_)
      rw [image_eq_zero_of_notMem_tsupport hx, smul_zero, add_zero, sub_self]
    exact (h1.add hvi).congr (ae_of_all _ fun x => by simp)
  refine ⟨fun δ => (integrable_map_measure cv.aestronglyMeasurable (hm δ).aemeasurable).2 (hi δ), ?_⟩
  have e : (fun δ : ℝ => ∫ x, v x ∂(p.meas.map fun x => x + δ • H x)) = fun δ : ℝ => ∫ x, v (x + δ • H x) ∂p.meas := funext fun δ =>
    integral_map (hm δ).aemeasurable cv.aestronglyMeasurable
  rw [e, integral_mul_score hU hH hHc hv]
  -- a bound of the derivative on `[-1, 1]`
  have hK : IsCompact (Icc (-1 : ℝ) 1 ×ˢ tsupport H) := isCompact_Icc.prod hHc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := fun z : ℝ × V => fderiv ℝ v (z.2 + z.1 • H z.2) (H z.2))
    ((cDv.comp (by fun_prop : Continuous fun z : ℝ × V => z.2 + z.1 • H z.2)).clm_apply (by fun_prop)).continuousOn
  have hd : ∀ (x : V) (δ : ℝ), HasDerivAt (fun δ : ℝ => v (x + δ • H x)) (fderiv ℝ v (x + δ • H x) (H x)) δ := fun x δ => by
    have d1 : HasDerivAt (fun s : ℝ => x + s • H x) (H x) δ := by
      simpa using ((hasDerivAt_id δ).smul_const (H x)).const_add x
    exact ((hv.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt δ d1
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := p.meas) (F := fun (δ : ℝ) x => v (x + δ • H x))
    (F' := fun (δ : ℝ) x => fderiv ℝ v (x + δ • H x) (H x)) (bound := fun _ => max C 0) (x₀ := (0 : ℝ)) (s := Metric.ball 0 1)
    (Metric.ball_mem_nhds _ one_pos) (Eventually.of_forall fun δ => (hi δ).aestronglyMeasurable) (hi 0)
    ((cDv.comp (by fun_prop : Continuous fun x : V => x + (0 : ℝ) • H x)).clm_apply cH).aestronglyMeasurable
    (ae_of_all _ fun x δ hδ => ?_) (integrable_const _) (ae_of_all _ fun x δ _ => hd x δ)).2
  · simpa using h
  · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hδ
    by_cases hx : x ∈ tsupport H
    · exact (hC (δ, x) ⟨abs_le.1 hδ.le, hx⟩).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, map_zero, norm_zero]; exact le_max_right _ _

end SGF.Lin
