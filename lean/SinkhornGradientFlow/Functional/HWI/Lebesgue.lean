module
public import SinkhornGradientFlow.Functional.HWI.Gibbs
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# The entropy form of the HWI inequality

The inequality obtained at l. 9657 of the manuscript: for a positive `C¹` density `r` with a finite
second moment and finite Fisher information, and a density `s` with a finite second moment and
finite entropy, `Ent(r) - Ent(s) ≤ W₂(r, s) √I(r)`. As in the source, the reference law is a
centred Gaussian whose variance tends to infinity. Here `c` is the inverse of the variance.
-/

public section

open MeasureTheory InformationTheory Set TauCeti Filter Topology SGF.Port
open scoped ENNReal Gradient RealInnerProductSpace

namespace SGF

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
theorem strongConvexOn_half_mul_norm_sq (c : ℝ) :
    StrongConvexOn univ c fun x : E => c / 2 * ‖x‖ ^ 2 := by
  rw [strongConvexOn_iff_convex]
  simpa using convexOn_const (0 : ℝ) (convex_univ (𝕜 := ℝ) (E := E))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
theorem mul_log_rnDeriv_ae [SigmaFinite (volume : Measure E)] {s : E → ℝ} (hs : Measurable s)
    (hs0 : ∀ x, 0 ≤ s x) :
    (fun x => (((volume : Measure E).withDensity fun x => ENNReal.ofReal (s x)).rnDeriv
      volume x).toReal * Real.log (((volume : Measure E).withDensity
        fun x => ENNReal.ofReal (s x)).rnDeriv volume x).toReal) =ᵐ[volume]
      fun x => s x * Real.log (s x) := by
  filter_upwards [Measure.rnDeriv_withDensity (volume : Measure E) hs.ennreal_ofReal] with x hx
  rw [hx, ENNReal.toReal_ofReal (hs0 x)]

/-- **HWI in entropy form.** -/
theorem integral_mul_log_sub_le {r s : E → ℝ} (hr : ContDiff ℝ 1 r) (hr0 : ∀ x, 0 < r x)
    [IsProbabilityMeasure ((volume : Measure E).withDensity fun x => ENNReal.ofReal (r x))]
    (hr₂ : HasFiniteMoment 2 ((volume : Measure E).withDensity fun x => ENNReal.ofReal (r x)))
    (hJ : Integrable (fun x => ‖∇ (fun y => Real.log (r y)) x‖ ^ 2)
      ((volume : Measure E).withDensity fun x => ENNReal.ofReal (r x)))
    (hs : Measurable s) (hs0 : ∀ x, 0 ≤ s x)
    [IsProbabilityMeasure ((volume : Measure E).withDensity fun x => ENNReal.ofReal (s x))]
    (hs₂ : HasFiniteMoment 2 ((volume : Measure E).withDensity fun x => ENNReal.ofReal (s x)))
    (hsl : Integrable fun x => s x * Real.log (s x)) :
    (Integrable fun x => r x * Real.log (r x)) ∧
    (∫ x, r x * Real.log (r x)) - (∫ x, s x * Real.log (s x)) ≤
      (wassersteinEDist 2 ((volume : Measure E).withDensity fun x => ENNReal.ofReal (r x))
          ((volume : Measure E).withDensity fun x => ENNReal.ofReal (s x))).toReal *
        √(∫ x, ‖∇ (fun y => Real.log (r y)) x‖ ^ 2
          ∂(volume : Measure E).withDensity fun x => ENNReal.ofReal (r x)) := by
  set μ := (volume : Measure E).withDensity fun x => ENNReal.ofReal (r x) with hμdef
  set ν := (volume : Measure E).withDensity fun x => ENNReal.ofReal (s x) with hνdef
  have hrm : Measurable r := hr.continuous.measurable
  have hμac : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have hνac : ν ≪ volume := withDensity_absolutelyContinuous _ _
  have hμsq : Integrable (fun x : E => ‖x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 (hasFiniteMoment_iff_memLp_id.1 hr₂)
  have hνsq : Integrable (fun x : E => ‖x‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 (hasFiniteMoment_iff_memLp_id.1 hs₂)
  have hlr : ContDiff ℝ 1 fun y => Real.log (r y) := hr.log fun x => (hr0 x).ne'
  set ξ : E → E := ∇ fun y => Real.log (r y) with hξdef
  have hξc : Continuous ξ :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hlr.continuous_fderiv one_ne_zero)
  have hξL : MemLp ξ 2 μ :=
    (memLp_two_iff_integrable_sq_norm hξc.aestronglyMeasurable).2 hJ
  have hin : Integrable (fun x => ⟪ξ x, x⟫) μ :=
    (hξL.norm.integrable_mul (hasFiniteMoment_iff_memLp_id.1 hr₂).norm).mono'
      (hξc.aestronglyMeasurable.inner aestronglyMeasurable_id)
      (.of_forall fun x => norm_inner_le_norm _ _)
  -- the entropy of `s` as a Boltzmann entropy
  have hsB : boltzmannEntropy volume ν = ((∫ x, s x * Real.log (s x) : ℝ) : EReal) := by
    have hae := mul_log_rnDeriv_ae hs hs0
    rw [boltzmannEntropy_of_integrable hνac (hsl.congr hae.symm), integral_congr_ae hae]
  -- the inequality for the reference with inverse variance `c`
  have key (c : ℝ) (hc : 0 < c) : (Integrable fun x => r x * Real.log (r x)) ∧
      (∫ x, r x * Real.log (r x)) - (∫ x, s x * Real.log (s x)) ≤
        (wassersteinEDist 2 μ ν).toReal * √(∫ x, ‖ξ x‖ ^ 2 ∂μ + 2 * c * ∫ x, ⟪ξ x, x⟫ ∂μ +
          c ^ 2 * ∫ x, ‖x‖ ^ 2 ∂μ) - c / 2 * (wassersteinEDist 2 μ ν).toReal ^ 2 -
          c / 2 * (∫ x, ‖x‖ ^ 2 ∂μ - ∫ x, ‖x‖ ^ 2 ∂ν) := by
    set V : E → ℝ := fun x => c / 2 * ‖x‖ ^ 2 with hVdef
    have hV : StrongConvexOn univ c V := strongConvexOn_half_mul_norm_sq c
    have hVC : ContDiff ℝ 1 V := contDiff_const.mul (contDiff_norm_sq ℝ)
    have hZi := StrongConvexOn.integrable_exp_neg hV hc volume
    set Z := ∫ x, Real.exp (-V x) with hZdef
    have hZ : 0 < Z := integral_exp_pos hZi
    set h : E → ℝ := fun x => r x * (Real.exp (V x) * Z) with hhdef
    have hhC : ContDiff ℝ 1 h := hr.mul (hVC.exp.mul contDiff_const)
    have hh0 (x : E) : 0 < h x := mul_pos (hr0 x) (mul_pos (Real.exp_pos _) hZ)
    have hμγ : (gibbsMeasure V).withDensity (fun x => ENNReal.ofReal (h x)) = μ := by
      rw [gibbsMeasure_def, Measure.tilted, ← withDensity_mul (volume : Measure E)
        (f := fun x => ENNReal.ofReal (Real.exp (-V x) / ∫ y, Real.exp (-V y)))
        (hVC.continuous.neg.rexp.measurable.div_const _).ennreal_ofReal
        hhC.continuous.measurable.ennreal_ofReal, hμdef]
      congr 1
      funext x
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      change Real.exp (-V x) / Z * (r x * (Real.exp (V x) * Z)) = r x
      rw [Real.exp_neg]
      field_simp
    have hgr (x : E) : ∇ (fun y => Real.log (h y)) x = ξ x + c • x := by
      have h1 : (fun y => Real.log (h y)) = fun y => Real.log (r y) + V y + Real.log Z := by
        funext y
        simp only [hhdef]
        rw [Real.log_mul (hr0 y).ne' (mul_pos (Real.exp_pos _) hZ).ne',
          Real.log_mul (Real.exp_pos _).ne' hZ.ne', Real.log_exp, add_assoc]
      rw [h1]
      refine HasGradientAt.gradient ?_
      rw [hasGradientAt_iff_hasFDerivAt, map_add, hξdef, toDual_gradient]
      have h2 := (hlr.differentiable one_ne_zero x).hasFDerivAt
      have h3 : HasFDerivAt V ((InnerProductSpace.toDual ℝ E) (c • x)) x := by
        refine ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (c / 2)).congr_fderiv ?_
        ext v
        simp [inner_smul_left]
        ring
      exact (h2.add h3).add_const _
    have hexp (x : E) : ‖ξ x + c • x‖ ^ 2 = ‖ξ x‖ ^ 2 + 2 * c * ⟪ξ x, x⟫ + c ^ 2 * ‖x‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
    have hi1 := hJ.add (hin.const_mul (2 * c))
    have hi2 := hμsq.const_mul (c ^ 2)
    have hJc : Integrable (fun x => ‖∇ (fun y => Real.log (h y)) x‖ ^ 2) μ := by
      simp_rw [hgr, hexp]; exact hi1.add hi2
    have hJv : ∫ x, ‖∇ (fun y => Real.log (h y)) x‖ ^ 2 ∂μ =
        ∫ x, ‖ξ x‖ ^ 2 ∂μ + 2 * c * ∫ x, ⟪ξ x, x⟫ ∂μ + c ^ 2 * ∫ x, ‖x‖ ^ 2 ∂μ := by
      simp_rw [hgr, hexp]
      have e0 := integral_add hi1 hi2
      simp only [Pi.add_apply] at e0
      rw [e0, integral_add hJ (hin.const_mul _), integral_const_mul, integral_const_mul]
    have hVμ : Integrable V μ := hμsq.const_mul _
    have hVν : Integrable V ν := hνsq.const_mul _
    have hνk := klDiv_gibbsMeasure_eq_boltzmannEntropy_add hZi hVν
    rw [hsB, ← EReal.coe_add] at hνk
    have hνfin : klDiv ν (gibbsMeasure V) ≠ ∞ := by
      intro htop
      rw [htop] at hνk
      exact EReal.coe_ne_top _ hνk.symm
    have hνv : (klDiv ν (gibbsMeasure V)).toReal =
        (∫ x, s x * Real.log (s x)) + (∫ x, V x ∂ν + Real.log Z) := by
      rw [← EReal.coe_ennreal_toReal hνfin] at hνk
      exact EReal.coe_eq_coe_iff.1 hνk
    have hint : ∫ x, h x ∂gibbsMeasure V = 1 := by
      have h1 : IsProbabilityMeasure ((gibbsMeasure V).withDensity fun x => ENNReal.ofReal (h x)) :=
        hμγ ▸ inferInstance
      have h2 := h1.measure_univ
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h2
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => (hh0 x).le)
        hhC.continuous.aestronglyMeasurable, h2, ENNReal.toReal_one]
    have hw := hwi_gibbsMeasure hV hc hhC hh0 hint (by rwa [hμγ]) (by rwa [hμγ]) hs₂ hνfin
    rw [hμγ, hJv, hνv] at hw
    obtain ⟨hμfin, hw⟩ := hw
    have hμB := boltzmannEntropy_eq_toReal_klDiv_gibbsMeasure_sub hVμ hμfin
    have hae := mul_log_rnDeriv_ae hrm fun x => (hr0 x).le
    have hri := (integrable_mul_log_iff_boltzmannEntropy_ne_top_and_ne_bot hμac).2
      ⟨by rw [hμB]; exact EReal.coe_ne_top _, by rw [hμB]; exact EReal.coe_ne_bot _⟩
    rw [boltzmannEntropy_of_integrable hμac hri, integral_congr_ae hae] at hμB
    have hμv := EReal.coe_eq_coe_iff.1 hμB
    refine ⟨hri.congr hae, ?_⟩
    have e1 : ∫ x, V x ∂μ = c / 2 * ∫ x, ‖x‖ ^ 2 ∂μ := integral_const_mul _ _
    have e2 : ∫ x, V x ∂ν = c / 2 * ∫ x, ‖x‖ ^ 2 ∂ν := integral_const_mul _ _
    rw [e1] at hμv
    rw [e2] at hw
    linarith
  refine ⟨(key 1 one_pos).1, ?_⟩
  -- the variance tends to infinity
  have hlim : Tendsto (fun c : ℝ => (wassersteinEDist 2 μ ν).toReal * √(∫ x, ‖ξ x‖ ^ 2 ∂μ +
      2 * c * ∫ x, ⟪ξ x, x⟫ ∂μ + c ^ 2 * ∫ x, ‖x‖ ^ 2 ∂μ) -
      c / 2 * (wassersteinEDist 2 μ ν).toReal ^ 2 -
      c / 2 * (∫ x, ‖x‖ ^ 2 ∂μ - ∫ x, ‖x‖ ^ 2 ∂ν)) (𝓝[>] 0)
      (𝓝 ((wassersteinEDist 2 μ ν).toReal * √(∫ x, ‖ξ x‖ ^ 2 ∂μ))) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with c hc using (key c hc).2

end SGF
