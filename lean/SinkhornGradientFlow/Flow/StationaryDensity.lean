module
public import SinkhornGradientFlow.Flow.AnalyticZero
public import SinkhornGradientFlow.Flow.Selection
public import SinkhornGradientFlow.Plans.SelfFactor
import TauCeti.Probability.Moments.LaplaceDeterminacy.InnerProduct

/-! # Uniqueness among stationary measures having a density

Subsection 3.3.1 of the manuscript (lines 3196–3243): a stationary measure having a density is the target, and one
limit having a density forces convergence. The singularity of the other stationary measures is the sharper form
stated at line 1599 and used at line 6012. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p q s ν : PTwo V} {f g : V → ℝ} {m : ℝ}

/-- the line of the conditional law at zero, tilted: `v · B_{q,ν}(ε t v)` is the derivative at `t` of its cumulant
generating function in the direction `v` -/
theorem IsDualPair.inner_condMean_smul (h : IsDualPair ε q ν f g) (hν : HasGaussianMoment ν.meas ∨ ν = q) (v : V)
    (t : ℝ) : ⟪v, condMean ε q ν ((ε.1 * t) • v)⟫ = deriv (cgf (fun y => ⟪v, y⟫) (rowLaw ε ν g 0)) t := by
  have hε := ε.2
  have hint : t ∈ interior (integrableExpSet (fun y => ⟪v, y⟫) (rowLaw ε ν g 0)) := by
    rw [h.integrableExpSet_eq_univ hν, interior_univ]; trivial
  have e1 : rowLaw ε ν g ((ε.1 * t) • v) = (rowLaw ε ν g 0).tilted fun y => t * ⟪v, y⟫ := by
    rw [rowLaw_eq_tilted (h.rowFinite hν 0).1 ((ε.1 * t) • v)]
    congr 1; funext y
    rw [sub_zero, smul_smul, real_inner_smul_left, inv_mul_cancel_left₀ hε.ne']
  have h2 : Integrable (fun y : V => y) (rowLaw ε ν g ((ε.1 * t) • v)) := by
    have := h.isProbabilityMeasure_rowLaw hν ((ε.1 * t) • v)
    exact (h.memLp_id_rowLaw hν _).integrable (by norm_num)
  rw [h.condMean_eq, ← integral_inner h2, e1]
  exact integral_tilted_mul_self hint

/-- the conditional means determine the conditional laws, and these determine the second marginal -/
theorem eq_of_condMean_eq {ν' : PTwo V} (hν : HasGaussianMoment ν.meas ∨ ν = q)
    (hν' : HasGaussianMoment ν'.meas ∨ ν' = q) (h : ∀ x, condMean ε q ν x = condMean ε q ν' x) : ν = ν' := by
  obtain ⟨f, g, hd⟩ := exists_isDualPair ε q ν
  obtain ⟨f', g', hd'⟩ := exists_isDualPair ε q ν'
  have p1 := hd.isProbabilityMeasure_rowLaw hν 0
  have p2 := hd'.isProbabilityMeasure_rowLaw hν' 0
  -- the Laplace transforms of the conditional laws at zero agree
  have hcgf (v : V) : cgf (fun y => ⟪v, y⟫) (rowLaw ε ν g 0) = cgf (fun y => ⟪v, y⟫) (rowLaw ε ν' g' 0) := by
    have hd1 : Differentiable ℝ (cgf (fun y => ⟪v, y⟫) (rowLaw ε ν g 0)) := fun t =>
      (analyticAt_cgf (by rw [hd.integrableExpSet_eq_univ hν, interior_univ]; trivial)).differentiableAt
    have hd2 : Differentiable ℝ (cgf (fun y => ⟪v, y⟫) (rowLaw ε ν' g' 0)) := fun t =>
      (analyticAt_cgf (by rw [hd'.integrableExpSet_eq_univ hν', interior_univ]; trivial)).differentiableAt
    refine eq_of_fderiv_eq hd1 hd2 (fun t => ?_) 0 (by simp)
    have : deriv (cgf (fun y => ⟪v, y⟫) (rowLaw ε ν g 0)) t = deriv (cgf (fun y => ⟪v, y⟫) (rowLaw ε ν' g' 0)) t := by
      rw [← hd.inner_condMean_smul hν, ← hd'.inner_condMean_smul hν', h]
    rw [← toSpanSingleton_deriv, ← toSpanSingleton_deriv, this]
  have hlap (v : V) : ∫ y, Real.exp ⟪v, y⟫ ∂(rowLaw ε ν g 0) = ∫ y, Real.exp ⟪v, y⟫ ∂(rowLaw ε ν' g' 0) := by
    have i1 := hd.integrable_exp_inner_rowLaw hν 0 v
    have i2 := hd'.integrable_exp_inner_rowLaw hν' 0 v
    have h1 := congrArg Real.exp (congrFun (hcgf v) 1)
    rw [exp_cgf (by simpa using i1), exp_cgf (by simpa using i2)] at h1
    simpa [mgf] using h1
  have h0 : rowLaw ε ν g 0 = rowLaw ε ν' g' 0 := Measure.ext_of_integral_exp_inner_eq
    (Eventually.of_forall fun v => hd.integrable_exp_inner_rowLaw hν 0 v) (Eventually.of_forall hlap)
  -- hence all the conditional laws agree
  have hrow (x : V) : rowLaw ε ν g x = rowLaw ε ν' g' x := by
    rw [rowLaw_eq_tilted (hd.rowFinite hν 0).1 x, rowLaw_eq_tilted (hd'.rowFinite hν' 0).1 x, h0]
  refine WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective (Measure.ext fun A hA => ?_))
  have hi : Measurable (A.indicator (1 : V → ℝ≥0∞)) := measurable_one.indicator hA
  have e1 := hd.lintegral_lintegral_rowLaw hi
  have e2 := hd'.lintegral_lintegral_rowLaw hi
  simp only [hrow] at e1
  rw [e1] at e2
  simpa [lintegral_indicator_one hA] using e2

/-- if the velocity vanishes identically, the measure is the target -/
theorem eq_of_velocity_eq_zero (hp : HasGaussianMoment p.meas) (h : ∀ x, velocity ε s p x = 0) : s = p :=
  (eq_of_condMean_eq (ε := ε) (q := s) (Or.inl hp) (Or.inr rfl) fun x => sub_eq_zero.1 (h x)).symm

/-- **every stationary measure different from the target is singular** (line 1599) -/
theorem IsStationary.mutuallySingular (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hs : IsStationary ε s p)
    (hne : s ≠ p) : s.meas ⟂ₘ volume := by
  have hp' := hp.hasGaussianMoment hm
  obtain ⟨x₀, hx₀⟩ : ∃ x, velocity ε s p x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (eq_of_velocity_eq_zero hp' hcon)
  have h1 := volume_setOf_analytic_eq_zero (analyticOnNhd_velocity ε s hp') hx₀
  have h2 : s.meas {x | velocity ε s p x = 0}ᶜ = 0 := ae_iff.1 ((isStationary_iff ε hp').1 hs)
  have hm' : MeasurableSet {x | velocity ε s p x = 0} := measurable_velocity ε s p (measurableSet_singleton 0)
  exact ⟨{x | velocity ε s p x = 0}ᶜ, hm'.compl, h2, by rwa [compl_compl]⟩

/-- **a stationary measure having a density is the target** (lines 3197–3228) -/
theorem IsStationary.eq_of_absolutelyContinuous (hm : 0 < m) (hp : IsStronglyLogConcave m p)
    (hs : IsStationary ε s p) (hac : s.meas ≪ volume) : s = p := by
  by_contra hne
  have h := Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hac (hs.mutuallySingular hm hp hne)
  exact IsProbabilityMeasure.ne_zero s.meas h

theorem sinkhornDiv_nonneg (ε : Coeff) (q ν : PTwo V) : 0 ≤ sinkhornDiv ε q ν := by
  obtain ⟨f, hf⟩ := exists_isDualPair_self ε q
  obtain ⟨g, hg⟩ := exists_isDualPair_self ε ν
  have hε := ε.2
  exact (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)).trans (hf.smoothFactor_sub_le hg).2

/-- **if one limit of the flow has a density, the flow converges to the target** (lines 3230–3243) -/
theorem IsFlow.tendsto_of_limit_absolutelyContinuous (hm : 0 < m) (hp : IsStronglyLogConcave m p) {q : ℝ → PTwo V}
    (hq : IsFlow (fun _ => ε) p q) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atTop)
    (hs : Tendsto (fun j => q (τ j)) atTop (𝓝 s)) (hac : s.meas ≪ volume) : Tendsto q atTop (𝓝 p) := by
  have hp' := hp.hasGaussianMoment hm
  have hsp : s = p := (hq.isStationary_of_mapClusterPt hm hp hp' (MapClusterPt.of_comp hτ hs.mapClusterPt)).eq_of_absolutelyContinuous
    hm hp hac
  subst hsp
  -- the divergence tends to zero
  have h1 : Tendsto (fun j => sinkhornDiv ε (q (τ j)) s) atTop (𝓝 0) := by
    have := ((continuous_sinkhornDiv ε s).tendsto s).comp hs
    rwa [sinkhornDiv_self] at this
  have hnn (t : ℝ) : 0 ≤ sinkhornDiv ε (q t) s := sinkhornDiv_nonneg ε (q t) s
  have h2 : Tendsto (fun t => sinkhornDiv ε (q t) s) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.2 fun η hη => ?_
    obtain ⟨j, hj, hj0⟩ := ((h1.eventually (gt_mem_nhds hη)).and (hτ.eventually_ge_atTop 0)).exists
    refine ⟨τ j, fun t ht => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn t)]
    exact (hq.antitoneOn_sinkhornDiv hj0 (hj0.trans ht) ht).trans_lt hj
  -- every limit is the target
  refine tendsto_of_subseq_tendsto fun σ hσ => ?_
  obtain ⟨r, -, k, hk, hr⟩ := (hq.isCompact_closure hp').tendsto_subseq' (x := fun n => q (σ n)) (by
    refine Eventually.frequently ?_
    filter_upwards [hσ.eventually_ge_atTop 0] with n hn using subset_closure (mem_image_of_mem q hn))
  refine ⟨k, ?_⟩
  have h3 : sinkhornDiv ε r s = 0 := tendsto_nhds_unique (((continuous_sinkhornDiv ε s).tendsto r).comp hr)
    (h2.comp (hσ.comp hk.tendsto_atTop))
  rw [(sinkhornDiv_eq_zero_iff ε r s).1 h3] at hr
  exact hr

end SGF
