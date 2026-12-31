module
public import SinkhornGradientFlow.Functional.Port.Talagrand
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.OptimalTransport.Brenier
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

/-!
# The HWI inequality for bounded log densities

First step of the HWI inequality used in the proof of Theorem 2.13 (manuscript, l. 9643). The
reference law is a Gibbs law `γ` of a strongly convex potential and the first law is
`γ.tilted φ` with `φ` of class `C¹`, bounded and with bounded gradient. Along the optimal map from
`γ.tilted φ` to `ν`, displacement convexity bounds the relative entropy from above, and the
Donsker-Varadhan inequality with test function `φ` bounds it from below. Dividing by the time and
letting it tend to zero gives the claim.
-/

public section

open MeasureTheory InformationTheory Set TauCeti Filter Topology SGF.Port
open scoped ENNReal Gradient InnerProductSpace RealInnerProductSpace

namespace SGF

section klDiv
variable {X : Type*} [MeasurableSpace X] {γ : Measure X} [IsProbabilityMeasure γ] {φ : X → ℝ}

/-- Relative entropy of an exponential tilt. -/
theorem klDiv_tilted_self_ne_top (hφ : Integrable (fun x => Real.exp (φ x)) γ)
    (hi : Integrable φ (γ.tilted φ)) : klDiv (γ.tilted φ) γ ≠ ∞ := by
  have := isProbabilityMeasure_tilted hφ
  refine klDiv_ne_top (tilted_absolutelyContinuous _ _) ?_
  refine (hi.sub (integrable_const (Real.log (∫ x, Real.exp (φ x) ∂γ)))).congr ?_
  exact ((tilted_absolutelyContinuous γ φ).ae_eq (log_rnDeriv_tilted_left_self hφ)).symm

theorem toReal_klDiv_tilted_self (hφ : Integrable (fun x => Real.exp (φ x)) γ)
    (hi : Integrable φ (γ.tilted φ)) :
    (klDiv (γ.tilted φ) γ).toReal =
      ∫ x, φ x ∂γ.tilted φ - Real.log (∫ x, Real.exp (φ x) ∂γ) := by
  have := isProbabilityMeasure_tilted hφ
  have hllr : llr (γ.tilted φ) γ =ᵐ[γ.tilted φ]
      fun x => φ x - Real.log (∫ x, Real.exp (φ x) ∂γ) :=
    (tilted_absolutelyContinuous γ φ).ae_eq (log_rnDeriv_tilted_left_self hφ)
  rw [toReal_klDiv_of_measure_eq (tilted_absolutelyContinuous _ _) (by simp),
    integral_congr_ae hllr,
    integral_sub hi (integrable_const _)]
  simp

end klDiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {V : E → ℝ} {κ : ℝ} {ν : Measure E} [IsProbabilityMeasure ν]

/-- **HWI for a bounded log density.** The conclusion is written with the explicit value of the
relative entropy of `γ.tilted φ`, see `toReal_klDiv_tilted_self`. -/
theorem hwi_tilted_of_bounded (hV : StrongConvexOn univ κ V) [IsProbabilityMeasure (gibbsMeasure V)]
    (h₂ : HasFiniteMoment 2 (gibbsMeasure V)) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) {B C : ℝ}
    (hB : ∀ x, |φ x| ≤ B) (hC : ∀ x, ‖∇ φ x‖ ≤ C) (hν : HasFiniteMoment 2 ν)
    (hl : klDiv ν (gibbsMeasure V) ≠ ∞) :
    (klDiv ((gibbsMeasure V).tilted φ) (gibbsMeasure V)).toReal -
        (klDiv ν (gibbsMeasure V)).toReal ≤
      (wassersteinEDist 2 ((gibbsMeasure V).tilted φ) ν).toReal *
          √(∫ x, ‖∇ φ x‖ ^ 2 ∂(gibbsMeasure V).tilted φ) -
        κ / 2 * (wassersteinEDist 2 ((gibbsMeasure V).tilted φ) ν).toReal ^ 2 := by
  set γ := gibbsMeasure V with hγ
  set μ := γ.tilted φ with hμdef
  have hφm : Measurable φ := hφ.continuous.measurable
  have hbdd {ρ : Measure E} [IsFiniteMeasure ρ] : Integrable φ ρ :=
    .of_bound hφm.aestronglyMeasurable B (.of_forall hB)
  have he : Integrable (fun x => Real.exp (φ x)) γ :=
    .of_bound hφm.exp.aestronglyMeasurable (Real.exp B) (.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (abs_le.1 (hB x)).2)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_tilted he
  have hμac : μ ≪ γ := tilted_absolutelyContinuous _ _
  have hk : klDiv μ γ ≠ ∞ := klDiv_tilted_self_ne_top he hbdd
  have hka := toReal_klDiv_tilted_self he hbdd
  -- second moment of `μ`
  have hμ : HasFiniteMoment 2 μ := by
    refine hasFiniteMoment_iff_memLp_id.2 ((memLp_two_iff_integrable_sq_norm
      aestronglyMeasurable_id).2 ((integrable_tilted_iff he _).2 ?_))
    refine Integrable.bdd_mul (c := Real.exp B) ((memLp_two_iff_integrable_sq_norm
      aestronglyMeasurable_id).1 (hasFiniteMoment_iff_memLp_id.1 h₂))
      hφm.exp.aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (abs_le.1 (hB x)).2
  -- the optimal map
  let M : WassersteinSpace 2 E := WassersteinSpace.mk ⟨μ, inferInstance⟩ hμ
  let N : WassersteinSpace 2 E := WassersteinSpace.mk ⟨ν, inferInstance⟩ hν
  have hM : ((M : ProbabilityMeasure E) : Measure E) = μ :=
    congrArg ProbabilityMeasure.toMeasure (WassersteinSpace.coe_mk _ _)
  have hN : ((N : ProbabilityMeasure E) : Measure E) = ν :=
    congrArg ProbabilityMeasure.toMeasure (WassersteinSpace.coe_mk _ _)
  have hfin := transportCost_norm_sub_sq_div_two_ne_top M N
  simp only [hM, hN] at hfin
  obtain ⟨f, hf, -, hb, hd, hT, hπ, -⟩ := exists_isKantorovichOptimalTransportMap_gradient
    (hμac.trans (gibbsMeasure_absolutelyContinuous V)) hfin
  set T := ∇ fun x => (f x).toReal with hTdef
  have ho := isOptimalCoupling_edist_rpow_two_of_norm_sub_sq_div_two ((hπ _).2 rfl)
  have hc := WassersteinSpace.dist_sq_eq_integral (ν₀ := M) (ν₁ := N) (π := graphPlan T μ)
    (by simpa only [hM, hN] using ho)
  have hdist := WassersteinSpace.dist_def M N
  simp only [hM, hN] at hdist
  rw [← hdist]
  have hlaw : ProbabilityTheory.HasLaw T ν μ := hT.toHasLaw
  have hTm : AEMeasurable T μ := hlaw.aemeasurable
  have hξ : MemLp (fun x => T x - x) 2 μ := by
    have h1 : MemLp T 2 μ := by
      have := hasFiniteMoment_iff_memLp_id.1 hν
      rw [← hlaw.map_eq] at this
      exact (memLp_map_measure_iff aestronglyMeasurable_id hTm).1 this
    exact h1.sub (hasFiniteMoment_iff_memLp_id.1 hμ)
  have hD : dist M N ^ 2 = ∫ x, ‖T x - x‖ ^ 2 ∂μ := by
    rw [hc, integral_graphPlan hTm (by fun_prop)]
    simp_rw [norm_sub_rev]
  -- upper bound from displacement convexity, lower bound from Donsker-Varadhan
  set a := (klDiv μ γ).toReal with ha
  set b := (klDiv ν γ).toReal with hb'
  have hφd : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hder := hasDerivAt_integral_comp_add_smul (V := φ) (C := C) hφd
    (fun x => (hC x).trans (le_mul_of_one_le_right hC0 (by linarith [norm_nonneg x])))
    (hasFiniteMoment_iff_memLp_id.1 hμ) hξ
  have hstep (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      ∫ x, φ (x + t • (T x - x)) ∂μ - ∫ x, φ x ∂μ ≤
        t * (b - a - κ / 2 * (1 - t) * dist M N ^ 2) := by
    have hu := StrongConvexOn.klDiv_map_smul_add_smul_gradient_gibbsMeasure_le hV hμ hν hk hl hf hb
      (hd.mono fun _ hx => mem_interior_iff_mem_nhds.mpr hx.1) hlaw (Ioo_subset_Icc_self ht)
    have hpt : (fun x => (1 - t) • x + t • T x) = fun x => x + t • (T x - x) := by
      funext x; module
    simp only [← hTdef, hpt, ← hc] at hu
    have hmap : AEMeasurable (fun x => x + t • (T x - x)) μ := by fun_prop
    have := (Measure.isProbabilityMeasure_map_iff hmap).2 inferInstance
    have hdv := ofReal_integral_sub_log_integral_exp_le_klDiv
      (μ := μ.map fun x => x + t • (T x - x)) (ν := γ) hbdd he
    rw [integral_map hmap hφm.aestronglyMeasurable] at hdv
    have h1 : ((∫ x, φ (x + t • (T x - x)) ∂μ - Real.log (∫ x, Real.exp (φ x) ∂γ) : ℝ) : EReal) ≤
        (klDiv (μ.map fun x => x + t • (T x - x)) γ : EReal) := by
      refine le_trans ?_ (EReal.coe_ennreal_le_coe_ennreal_iff.2 hdv)
      rw [EReal.coe_ennreal_ofReal]
      exact EReal.coe_le_coe_iff.2 (le_max_left _ _)
    have h2 := EReal.coe_le_coe_iff.1 (h1.trans hu)
    linarith
  -- let the time tend to zero
  have hlim := (hasDerivAt_iff_tendsto_slope.1 hder).mono_left
    (nhdsWithin_mono (0 : ℝ) (fun t (ht : t ∈ Ioi (0 : ℝ)) => ne_of_gt ht))
  have hrhs : Tendsto (fun t : ℝ => b - a - κ / 2 * (1 - t) * dist M N ^ 2) (𝓝[>] 0)
      (𝓝 (b - a - κ / 2 * dist M N ^ 2)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by ring)).mono_left nhdsWithin_le_nhds
  have hle : ∫ x, ⟪∇ φ x, T x - x⟫ ∂μ ≤ b - a - κ / 2 * dist M N ^ 2 := by
    refine le_of_tendsto_of_tendsto hlim hrhs ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    rw [slope_def_field, div_le_iff₀ (by simpa using ht.1)]
    have := hstep t ht
    simp only [zero_smul, add_zero, sub_zero]
    linarith
  -- Cauchy-Schwarz
  have hgc : Continuous (∇ φ) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)
  have hgr : MemLp (fun x => ‖∇ φ x‖) 2 μ :=
    MemLp.of_bound hgc.norm.aestronglyMeasurable C (.of_forall fun x => by simpa using hC x)
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (f := fun x => ‖∇ φ x‖) (g := fun x => ‖T x - x‖) (.of_forall fun _ => norm_nonneg _)
    (.of_forall fun _ => norm_nonneg _) (by simpa using hgr) (by simpa using hξ.norm)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, ← hD, Real.sqrt_sq dist_nonneg] at hcs
  have hlow : -(∫ x, ‖∇ φ x‖ * ‖T x - x‖ ∂μ) ≤ ∫ x, ⟪∇ φ x, T x - x⟫ ∂μ := by
    have hint : Integrable (fun x => ‖∇ φ x‖ * ‖T x - x‖) μ := hgr.integrable_mul hξ.norm
    rw [← integral_neg]
    refine integral_mono hint.neg (hint.mono'
      (hgc.aestronglyMeasurable.inner hξ.aestronglyMeasurable)
      (.of_forall fun x => norm_inner_le_norm _ _)) fun x => ?_
    exact neg_le_of_abs_le (abs_real_inner_le_norm _ _)
  linarith

end SGF
