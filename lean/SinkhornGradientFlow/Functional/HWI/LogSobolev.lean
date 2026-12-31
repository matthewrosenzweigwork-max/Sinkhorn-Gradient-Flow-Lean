module
public import SinkhornGradientFlow.Functional.HWI.Base
public import TauCeti.Probability.Concentration.Poincare.LogSobolev
public import TauCeti.InformationTheory.FisherInformation.Relative
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Concentration.Poincare.CompactSupport
import TauCeti.Probability.Concentration.Poincare.RelativeEntropy

/-!
# The logarithmic Sobolev inequality for strongly convex potentials

The HWI inequality with second law `γ` gives the inequality for the densities `f² + δ`, with `f`
smooth of compact support. Letting `δ` tend to zero gives the inequality for `f`, and TauCeti's
extension theorem reaches every positive `C¹` probability density. This is the form (gaussLS)
(manuscript, l. 4057): neither finite relative entropy nor a second moment is assumed.
-/

public section

open MeasureTheory InformationTheory Set TauCeti Filter Topology SGF.Port
open scoped ENNReal Gradient InnerProductSpace RealInnerProductSpace ContDiff

namespace SGF

section LogSq
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {g : E → ℝ} {δ : ℝ}

/-- The log density `log (g² + δ)` attached to a compactly supported `g`. -/
theorem contDiff_log_sq_add (hg : ContDiff ℝ 1 g) (hδ : 0 < δ) :
    ContDiff ℝ 1 fun x => Real.log (g x ^ 2 + δ) :=
  ((hg.pow 2).add contDiff_const).log fun x => by positivity

theorem gradient_log_sq_add (hg : ContDiff ℝ 1 g) (hδ : 0 < δ) (x : E) :
    ∇ (fun x => Real.log (g x ^ 2 + δ)) x = (2 * g x / (g x ^ 2 + δ)) • ∇ g x := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt, map_smul, toDual_gradient]
  have h1 := (((hg.differentiable one_ne_zero) x).hasFDerivAt.pow 2).add_const δ
  refine (h1.log (by positivity)).congr_fderiv ?_
  ext v
  simp
  field_simp

theorem norm_sq_gradient_log_sq_add_mul_le (hg : ContDiff ℝ 1 g) (hδ : 0 < δ) (x : E) :
    ‖∇ (fun x => Real.log (g x ^ 2 + δ)) x‖ ^ 2 * (g x ^ 2 + δ) ≤ 4 * ‖∇ g x‖ ^ 2 := by
  have hp : 0 < g x ^ 2 + δ := by positivity
  rw [gradient_log_sq_add hg hδ, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have : (2 * g x / (g x ^ 2 + δ)) ^ 2 * (g x ^ 2 + δ) ≤ 4 := by
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (g x)]
  nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg ‖∇ g x‖)]

theorem exists_bounds_log_sq_add (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (hδ : 0 < δ) :
    ∃ B C : ℝ, (∀ x, |Real.log (g x ^ 2 + δ)| ≤ B) ∧
      ∀ x, ‖∇ (fun x => Real.log (g x ^ 2 + δ)) x‖ ≤ C := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hg.continuous
  obtain ⟨L, hL⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hg.continuous_fderiv one_ne_zero)
  have hM0 := (norm_nonneg _).trans (hM 0)
  refine ⟨max |Real.log δ| |Real.log (M ^ 2 + δ)|, 2 * M / δ * L, fun x => ?_, fun x => ?_⟩
  · have h1 : g x ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2
    exact abs_le_max_abs_abs (Real.log_le_log hδ (by nlinarith [sq_nonneg (g x)]))
      (Real.log_le_log (by positivity) (by linarith))
  · rw [gradient_log_sq_add hg hδ, norm_smul, norm_gradient_eq_norm_fderiv]
    refine mul_le_mul ?_ (hL x) (norm_nonneg _) (by positivity)
    rw [norm_div, norm_mul, Real.norm_two, Real.norm_of_nonneg (by positivity : 0 ≤ g x ^ 2 + δ)]
    exact div_le_div₀ (by positivity) (by linarith [hM x]) hδ (by nlinarith [sq_nonneg (g x)])

end LogSq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {V : E → ℝ} {κ : ℝ}

/-- A strongly convex Gibbs law has a finite second moment. -/
theorem hasFiniteMoment_two_gibbsMeasure (hV : StrongConvexOn univ κ V) (hκ : 0 < κ) :
    HasFiniteMoment 2 (gibbsMeasure V) :=
  hasFiniteMoment_iff_memLp_id.2 ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2
    (StrongConvexOn.integrable_norm_pow_gibbsMeasure hV hκ 2))

/-- The logarithmic Sobolev inequality for the density `g² + δ`, before normalisation. -/
theorem entropy_sq_add_le (hV : StrongConvexOn univ κ V) (hκ : 0 < κ) {g : E → ℝ}
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) {δ : ℝ} (hδ : 0 < δ) :
    (gibbsMeasure V).entropy (fun x => g x ^ 2 + δ) ≤
      2 * κ⁻¹ * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂gibbsMeasure V := by
  have := StrongConvexOn.isProbabilityMeasure_gibbsMeasure hV hκ
  have h₂ := hasFiniteMoment_two_gibbsMeasure hV hκ
  set γ := gibbsMeasure V
  set φ : E → ℝ := fun x => Real.log (g x ^ 2 + δ) with hφdef
  have hexp (x : E) : Real.exp (φ x) = g x ^ 2 + δ := Real.exp_log (by positivity)
  have hφ := contDiff_log_sq_add hg hδ
  obtain ⟨B, C, hB, hC⟩ := exists_bounds_log_sq_add hg hc hδ
  have hφc : Continuous φ := hφ.continuous
  have he : Integrable (fun x => Real.exp (φ x)) γ :=
    .of_bound hφc.rexp.aestronglyMeasurable (Real.exp B) (.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (abs_le.1 (hB x)).2)
  have := isProbabilityMeasure_tilted he
  have hbdd : Integrable φ (γ.tilted φ) :=
    .of_bound hφc.aestronglyMeasurable B (.of_forall hB)
  have h := hwi_tilted_of_bounded hV h₂ hφ hB hC (ν := γ) h₂
    (by change klDiv γ γ ≠ ⊤; simp)
  rw [klDiv_self, ENNReal.toReal_zero, sub_zero, toReal_klDiv_tilted_self he hbdd] at h
  set W := (wassersteinEDist 2 (γ.tilted φ) γ).toReal
  set J := ∫ x, ‖∇ φ x‖ ^ 2 ∂γ.tilted φ with hJdef
  have hJ : 0 ≤ J := integral_nonneg fun _ => by positivity
  set Z := ∫ x, Real.exp (φ x) ∂γ with hZdef
  have hZ : 0 < Z := integral_exp_pos he
  have hZ' : ∫ x, (g x ^ 2 + δ) ∂γ = Z := by simp_rw [hZdef, hexp]
  -- complete the square
  have h1 : ∫ x, φ x ∂γ.tilted φ - Real.log Z ≤ J / (2 * κ) := by
    refine h.trans ?_
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt hJ, sq_nonneg (κ * W - √J)]
  -- undo the normalisation
  have h2 : (∫ x, φ x ∂γ.tilted φ) * Z = ∫ x, (g x ^ 2 + δ) * Real.log (g x ^ 2 + δ) ∂γ := by
    rw [integral_tilted, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [smul_eq_mul, hexp, hZ']
    field_simp
    rfl
  have h3 : J * Z ≤ 4 * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂γ := by
    rw [hJdef, integral_tilted, ← integral_mul_const, ← integral_const_mul]
    have hi : Integrable (fun x => 4 * ‖fderiv ℝ g x‖ ^ 2) γ :=
      ((hg.continuous_fderiv one_ne_zero).norm.memLp_of_hasCompactSupport
        (hc.fderiv ℝ).norm).integrable_sq.const_mul 4
    refine integral_mono_of_nonneg (.of_forall fun x => by positivity) hi (.of_forall fun x => ?_)
    simp only [smul_eq_mul, hexp, hZ']
    have := norm_sq_gradient_log_sq_add_mul_le hg hδ x
    rw [norm_gradient_eq_norm_fderiv g] at this
    calc _ = ‖∇ φ x‖ ^ 2 * (g x ^ 2 + δ) := by field_simp
      _ ≤ _ := this
  have h4 := mul_le_mul_of_nonneg_right h1 hZ.le
  rw [Measure.entropy_def, ← h2]
  rw [hZ']
  calc _ = (∫ x, φ x ∂γ.tilted φ - Real.log Z) * Z := by ring
    _ ≤ J / (2 * κ) * Z := h4
    _ = J * Z / (2 * κ) := by ring
    _ ≤ (4 * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂γ) / (2 * κ) := by gcongr
    _ = _ := by field_simp; ring

/-- **The logarithmic Sobolev inequality** for the Gibbs law of a `κ`-strongly convex potential. -/
theorem logSobolevInequality_gibbsMeasure (hV : StrongConvexOn univ κ V) (hκ : 0 < κ) :
    (gibbsMeasure V).LogSobolevInequality κ⁻¹ := by
  have := StrongConvexOn.isProbabilityMeasure_gibbsMeasure hV hκ
  rw [Measure.logSobolevInequality_iff_forall_hasCompactSupport]
  intro f hf hc
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hf.continuous
  have hsq (x : E) : f x ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2
  -- let `δ` tend to zero
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M ^ 2 + 1)).exists_bound_of_continuousOn
    Real.continuous_mul_log.continuousOn
  have hI1 : Tendsto (fun δ : ℝ => ∫ x, (f x ^ 2 + δ) * Real.log (f x ^ 2 + δ) ∂gibbsMeasure V)
      (𝓝[>] 0) (𝓝 (∫ x, f x ^ 2 * Real.log (f x ^ 2) ∂gibbsMeasure V)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => K)
      (.of_forall fun δ => (Real.continuous_mul_log.comp
        ((hf.continuous.pow 2).add continuous_const)).aestronglyMeasurable) ?_
      (integrable_const _) (.of_forall fun x => ?_)
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ
      exact .of_forall fun x => hK _ ⟨by nlinarith [sq_nonneg (f x), hδ.1], by linarith [hsq x, hδ.2]⟩
    · exact ((Real.continuous_mul_log.comp (continuous_const.add continuous_id)).tendsto' 0 _
        (by simp)).mono_left nhdsWithin_le_nhds
  have hint : Integrable (fun x => f x ^ 2) (gibbsMeasure V) :=
    (hf.continuous.memLp_of_hasCompactSupport hc).integrable_sq
  have hI2 (δ : ℝ) : ∫ x, (f x ^ 2 + δ) ∂gibbsMeasure V = ∫ x, f x ^ 2 ∂gibbsMeasure V + δ := by
    rw [integral_add hint (integrable_const _)]; simp
  have hlim : Tendsto (fun δ : ℝ => (gibbsMeasure V).entropy fun x => f x ^ 2 + δ) (𝓝[>] 0)
      (𝓝 ((gibbsMeasure V).entropy fun x => f x ^ 2)) := by
    simp only [Measure.entropy_def, hI2]
    refine hI1.sub ?_
    exact ((Real.continuous_mul_log.comp (continuous_const.add continuous_id)).tendsto' 0 _
        (by simp)).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ using entropy_sq_add_le hV hκ hf1 hc hδ

/-- **Logarithmic Sobolev inequality in divergence form.** For a positive `C¹` probability density
`h` relative to the Gibbs law `γ` of a `κ`-strongly convex potential,
`KL(hγ | γ) ≤ (2κ)⁻¹ ∫ ‖∇ log h‖² h dγ`. The right side may be infinite; when it is finite, so is
the relative entropy. -/
theorem klDiv_withDensity_gibbsMeasure_le (hV : StrongConvexOn univ κ V) (hκ : 0 < κ) {h : E → ℝ}
    (hh : ContDiff ℝ 1 h) (hpos : ∀ x, 0 < h x) (hint : ∫ x, h x ∂gibbsMeasure V = 1) :
    klDiv ((gibbsMeasure V).withDensity fun x => ENNReal.ofReal (h x)) (gibbsMeasure V) ≤
      ENNReal.ofReal (1 / (2 * κ)) * ∫⁻ x, ENNReal.ofReal (‖∇ (fun y => Real.log (h y)) x‖ ^ 2)
        ∂(gibbsMeasure V).withDensity fun x => ENNReal.ofReal (h x) := by
  have := StrongConvexOn.isProbabilityMeasure_gibbsMeasure hV hκ
  have := (logSobolevInequality_gibbsMeasure hV hκ).klDiv_withDensity_le_relativeFisherInformation
    hh hpos hint
  rw [Measure.relativeFisherInformation_eq_lintegral_gradient_log _
    (hh.differentiable one_ne_zero)] at this
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  convert this using 3
  field_simp

end SGF
