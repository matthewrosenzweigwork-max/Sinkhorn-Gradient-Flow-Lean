module
public import SinkhornGradientFlow.Defs.Basic
public import SinkhornGradientFlow.Functional.Moments
public import SinkhornGradientFlow.Functional.Port.Poincare
public import SinkhornGradientFlow.Functional.Port.Talagrand
public import SinkhornGradientFlow.Functional.HWI.LogSobolev
import TauCeti.Analysis.Convex.Strong
import TauCeti.Probability.Concentration.Poincare.Herbst

/-!
# Poincaré, covariance and transport bounds for strongly log-concave laws

Corollaries of the ported theorems in the notions of the project. The Brascamp-Lieb inequality is
used in the manuscript for linear functions of the conditional laws (l. 2897 and 9751) and for the
function `Pu` (l. 5145); the transport inequality is used at l. 9777 for a law whose negative
logarithmic density is only known to be uniformly convex. The general statements are therefore for
the tilt of Lebesgue measure by `-W`, with `W` strongly convex and no smoothness.
-/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF InformationTheory
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {W : V → ℝ} {m : ℝ}

theorem isProbabilityMeasure_tilted_neg (hW : StrongConvexOn univ m W) (hm : 0 < m) :
    IsProbabilityMeasure (volume.tilted fun x : V => -W x) := by
  have := Port.StrongConvexOn.isProbabilityMeasure_gibbsMeasure hW hm
  rwa [Port.gibbsMeasure_def] at this

theorem memLp_id_tilted_neg (hW : StrongConvexOn univ m W) (hm : 0 < m) :
    MemLp id 2 (volume.tilted fun x : V => -W x) := by
  have := Port.StrongConvexOn.integrable_norm_pow_gibbsMeasure hW hm 2
  rw [Port.gibbsMeasure_def] at this
  exact (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 this

/-- Poincaré inequality with constant `1/m`, for smooth square-integrable functions with
square-integrable derivative. -/
theorem variance_tilted_neg_le (hW : StrongConvexOn univ m W) (hm : 0 < m) {f : V → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf₂ : MemLp f 2 (volume.tilted fun x : V => -W x))
    (hdf : MemLp (fun x => ‖fderiv ℝ f x‖) 2 (volume.tilted fun x : V => -W x)) :
    variance f (volume.tilted fun x : V => -W x) ≤
      m⁻¹ * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂volume.tilted fun x : V => -W x := by
  have := Port.StrongConvexOn.poincareInequality_gibbsMeasure hW hm
  rw [Port.gibbsMeasure_def] at this
  exact this.apply f hf hf₂ hdf

/-- The covariance is at most `1/m`. -/
theorem variance_inner_tilted_neg_le (hW : StrongConvexOn univ m W) (hm : 0 < m) (v : V) :
    variance (fun x => ⟪v, x⟫) (volume.tilted fun x : V => -W x) ≤ ‖v‖ ^ 2 / m := by
  have := isProbabilityMeasure_tilted_neg hW hm
  have hd (x : V) : fderiv ℝ (fun x => ⟪v, x⟫) x = innerSL ℝ v := (innerSL ℝ v).fderiv
  refine (variance_tilted_neg_le hW hm (innerSL ℝ v).contDiff
    ((memLp_id_tilted_neg hW hm).const_inner v) ?_).trans_eq ?_
  · exact (memLp_const ‖v‖).congr_norm (by
      change AEStronglyMeasurable (fun x => ‖fderiv ℝ (fun x => ⟪v, x⟫) x‖) _
      simp_rw [hd]; exact aestronglyMeasurable_const) (.of_forall fun x => by
        change ‖‖v‖‖ = ‖‖fderiv ℝ (fun x => ⟪v, x⟫) x‖‖
        rw [hd, innerSL_apply_norm])
  · change m⁻¹ * ∫ x, ‖fderiv ℝ (fun x => ⟪v, x⟫) x‖ ^ 2 ∂_ = _
    simp_rw [hd, innerSL_apply_norm]
    rw [integral_const, probReal_univ, one_smul, div_eq_inv_mul]

/-- The logarithmic Laplace transform bound at l. 2905. -/
theorem integral_exp_inner_sub_tilted_neg_le (hW : StrongConvexOn univ m W) (hm : 0 < m) (v : V) :
    ∫ x, Real.exp (⟪v, x⟫ - ∫ y, ⟪v, y⟫ ∂volume.tilted fun x : V => -W x)
      ∂(volume.tilted fun x : V => -W x) ≤ Real.exp (‖v‖ ^ 2 / (2 * m)) := by
  have := isProbabilityMeasure_tilted_neg hW hm
  have h := logSobolevInequality_gibbsMeasure hW hm
  rw [Port.gibbsMeasure_def] at h
  have hl : LipschitzWith ‖v‖₊ fun x : V => ⟪v, x⟫ := by
    have := (innerSL ℝ v).lipschitz
    rwa [show ‖innerSL ℝ v‖₊ = ‖v‖₊ from NNReal.eq (innerSL_apply_norm ℝ v)] at this
  have h1 := (h.hasSubgaussianMGF_of_lipschitzWith hl).mgf_le 1
  simp only [mgf, one_mul, NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm,
    Real.coe_toNNReal _ (inv_nonneg.2 hm.le)] at h1
  refine h1.trans_eq (congrArg _ ?_)
  field_simp

/-- Transport inequality without smoothness of the potential. -/
theorem wassersteinEDist_sq_le_tilted_neg (hW : StrongConvexOn univ m W) (hm : 0 < m)
    (ν : Measure V) [IsProbabilityMeasure ν] :
    wassersteinEDist 2 ν (volume.tilted fun x : V => -W x) ^ 2 ≤
      ENNReal.ofReal (2 / m) * klDiv ν (volume.tilted fun x : V => -W x) := by
  have := Port.wassersteinEDist_sq_le_klDiv_gibbsMeasure hm hW ν
  rwa [Port.gibbsMeasure_def] at this

/-! ### Laws in `PTwo V` -/

variable {p : PTwo V}

theorem IsStronglyLogConcave.exists_strongConvexOn (hp : IsStronglyLogConcave m p) :
    ∃ U : V → ℝ, ContDiff ℝ 2 U ∧ StrongConvexOn univ m U ∧ p.meas = volume.tilted fun x => -U x :=
  let ⟨U, hU, h, hpU⟩ := hp
  ⟨U, hU, h.strongConvexOn hU, hpU⟩

/-- Poincaré inequality for a strongly log-concave law. -/
theorem IsStronglyLogConcave.variance_le (hp : IsStronglyLogConcave m p) (hm : 0 < m) {f : V → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf₂ : MemLp f 2 p.meas)
    (hdf : MemLp (fun x => ‖fderiv ℝ f x‖) 2 p.meas) :
    variance f p.meas ≤ m⁻¹ * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂p.meas := by
  obtain ⟨U, -, hU, hpU⟩ := hp.exists_strongConvexOn
  rw [hpU] at hf₂ hdf ⊢
  exact variance_tilted_neg_le hU hm hf hf₂ hdf

theorem IsStronglyLogConcave.variance_inner_le (hp : IsStronglyLogConcave m p) (hm : 0 < m)
    (v : V) : variance (fun x => ⟪v, x⟫) p.meas ≤ ‖v‖ ^ 2 / m := by
  obtain ⟨U, -, hU, hpU⟩ := hp.exists_strongConvexOn
  rw [hpU]
  exact variance_inner_tilted_neg_le hU hm v

/-- Transport inequality for a strongly log-concave law. -/
theorem IsStronglyLogConcave.ofReal_dist_sq_le (hp : IsStronglyLogConcave m p) (hm : 0 < m)
    (q : PTwo V) :
    ENNReal.ofReal (dist q p ^ 2) ≤ ENNReal.ofReal (2 / m) * klDiv q.meas p.meas := by
  obtain ⟨U, -, hU, hpU⟩ := hp.exists_strongConvexOn
  rw [ENNReal.ofReal_pow dist_nonneg, ← edist_dist, WassersteinSpace.edist_def]
  have := wassersteinEDist_sq_le_tilted_neg hU hm q.meas
  rwa [← hpU] at this

theorem IsStronglyLogConcave.dist_sq_le (hp : IsStronglyLogConcave m p) (hm : 0 < m) {q : PTwo V}
    (hq : klDiv q.meas p.meas ≠ ⊤) :
    dist q p ^ 2 ≤ 2 / m * (klDiv q.meas p.meas).toReal := by
  have := hp.ofReal_dist_sq_le hm q
  rw [← ENNReal.ofReal_toReal hq, ← ENNReal.ofReal_mul (by positivity)] at this
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this

/-! ### Conditional laws -/

/-- The row law of a strongly log-concave target with a convex potential `g` is the tilt of
Lebesgue measure by minus a strongly convex function. -/
theorem exists_rowLaw_eq_tilted_neg (hp : IsStronglyLogConcave m p) (hm : 0 < m) (ε : Coeff)
    {g : V → ℝ} (hg : ConvexOn ℝ univ g) (x : V) :
    ∃ W : V → ℝ, StrongConvexOn univ m W ∧ rowLaw ε p g x = volume.tilted fun y => -W y := by
  obtain ⟨U, -, hU, hpU⟩ := hp.exists_strongConvexOn
  refine ⟨fun y => U y + (g y - ⟪x, y⟫) / ε.1, ?_, ?_⟩
  · have hl : ConcaveOn ℝ univ fun y : V => ⟪x, y⟫ := (innerSL ℝ x).toLinearMap.concaveOn convex_univ
    have := (hg.sub hl).smul (inv_nonneg.2 ε.2.le)
    have h2 := _root_.StrongConvexOn.add_convexOn hU this
    convert h2 using 1
    funext y
    simp [div_eq_inv_mul]
  · rw [rowLaw, hpU, tilted_tilted (Port.StrongConvexOn.integrable_exp_neg hU hm volume)]
    congr 1
    funext y
    simp only [Pi.add_apply]
    ring

/-- Covariance bound for the conditional laws (l. 2908). -/
theorem variance_inner_rowLaw_le (hp : IsStronglyLogConcave m p) (hm : 0 < m) (ε : Coeff)
    {g : V → ℝ} (hg : ConvexOn ℝ univ g) (x v : V) :
    variance (fun y => ⟪v, y⟫) (rowLaw ε p g x) ≤ ‖v‖ ^ 2 / m := by
  obtain ⟨W, hW, h⟩ := exists_rowLaw_eq_tilted_neg hp hm ε hg x
  rw [h]
  exact variance_inner_tilted_neg_le hW hm v

end SGF
