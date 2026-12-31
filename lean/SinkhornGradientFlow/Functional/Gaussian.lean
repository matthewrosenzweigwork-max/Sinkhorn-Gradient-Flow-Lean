module
public import SinkhornGradientFlow.Functional.HWI.LogSobolev
public import TauCeti.Probability.Distributions.Gaussian.Density
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Distributions.Gaussian.HeatKernel

/-!
# Transport and logarithmic Sobolev inequalities for Gaussian laws

The two inequalities quoted at l. 9577 of the manuscript for the law `N(x, h I)`, and the
logarithmic Sobolev inequality at l. 4061 for a Gaussian law with diagonal covariance. As in the
source, the last one follows from the standard case by an affine change of variables. Neither
finite entropy nor a second moment of the first law is assumed.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set TauCeti SGF.Port
open scoped ENNReal NNReal Gradient RealInnerProductSpace MatrixOrder

noncomputable section

namespace SGF

section Generic

variable {E : Type*} [MeasurableSpace E]

/-- A probability measure whose density is a multiple of `exp (-V)` is the tilt by `-V`. -/
theorem withDensity_const_mul_exp_eq_tilted {ν : Measure E} {V : E → ℝ} (hV : Measurable V)
    {c : ℝ} (hc : 0 < c)
    [hμ : IsProbabilityMeasure (ν.withDensity fun x => ENNReal.ofReal (c * Real.exp (-V x)))] :
    (ν.withDensity fun x => ENNReal.ofReal (c * Real.exp (-V x))) = ν.tilted fun x => -V x := by
  have h1 := hμ.measure_univ
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
  have h2 : ∫ x, c * Real.exp (-V x) ∂ν = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => by positivity)
      (by fun_prop), h1, ENNReal.toReal_one]
  rw [integral_const_mul] at h2
  rw [Measure.tilted]
  congr 1
  funext x
  rw [eq_div_of_mul_eq (right_ne_zero_of_mul (h2.trans_ne one_ne_zero)) h2]
  congr 1
  ring

end Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem strongConvexOn_norm_sub_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : E) (h : ℝ) : StrongConvexOn univ h⁻¹ fun y : E => ‖y - m‖ ^ 2 / (2 * h) := by
  rw [strongConvexOn_iff_convex]
  have h1 : ConvexOn ℝ univ fun y : E => (innerSL ℝ (-(h⁻¹ • m))) y + ‖m‖ ^ 2 / (2 * h) :=
    ((innerSL ℝ (-(h⁻¹ • m))).toLinearMap.convexOn convex_univ).add_const _
  convert h1 using 2 with y
  rw [norm_sub_sq_real, innerSL_apply_apply, inner_neg_left, inner_smul_left,
    real_inner_comm]
  simp only [conj_trivial]
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · field_simp
    ring

/-- `N(m, h I)` as the Gibbs law of a strongly convex quadratic potential. -/
theorem multivariateGaussian_smul_one_eq_gibbsMeasure (m : EuclideanSpace ℝ ι) {h : ℝ}
    (hh : 0 < h) :
    multivariateGaussian m (h • 1) = gibbsMeasure fun y => ‖y - m‖ ^ 2 / (2 * h) := by
  have hS : (h • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hh
  have hd := Probability.multivariateGaussian_eq_withDensity (m := m) hS
  set c := (4 * Real.pi * (h / 2)) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) / 2) with hcdef
  have hc : 0 < c := by positivity
  have he : Probability.multivariateGaussianPDF m (h • (1 : Matrix ι ι ℝ)) =
      fun y => ENNReal.ofReal (c * Real.exp (-(‖y - m‖ ^ 2 / (2 * h)))) := by
    funext y
    rw [Probability.multivariateGaussianPDF_def]
    dsimp only
    rw [Probability.multivariateGaussianPDFReal_smul_one hh, heatKernel_apply, hcdef]
    congr 3
    ring
  rw [he] at hd
  have : IsProbabilityMeasure (volume.withDensity
      fun y => ENNReal.ofReal (c * Real.exp (-(‖y - m‖ ^ 2 / (2 * h))))) := hd ▸ inferInstance
  rw [gibbsMeasure_def, hd]
  exact withDensity_const_mul_exp_eq_tilted (by fun_prop) hc

/-- Gaussian transport inequality for `N(m, h I)`. -/
theorem wassersteinEDist_sq_le_multivariateGaussian (m : EuclideanSpace ℝ ι) {h : ℝ} (hh : 0 < h)
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν] :
    wassersteinEDist 2 ν (multivariateGaussian m (h • 1)) ^ 2 ≤
      ENNReal.ofReal (2 * h) * klDiv ν (multivariateGaussian m (h • 1)) := by
  rw [multivariateGaussian_smul_one_eq_gibbsMeasure m hh]
  simpa using wassersteinEDist_sq_le_klDiv_gibbsMeasure (inv_pos.2 hh)
    (strongConvexOn_norm_sub_sq m h) ν

/-- Gaussian logarithmic Sobolev inequality for `N(m, h I)`. -/
theorem klDiv_withDensity_multivariateGaussian_smul_one_le (m : EuclideanSpace ℝ ι) {h : ℝ}
    (hh : 0 < h) {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 1 f) (hpos : ∀ x, 0 < f x)
    (hint : ∫ x, f x ∂multivariateGaussian m (h • 1) = 1) :
    klDiv ((multivariateGaussian m (h • 1)).withDensity fun x => ENNReal.ofReal (f x))
        (multivariateGaussian m (h • 1)) ≤
      ENNReal.ofReal (h / 2) * ∫⁻ x, ENNReal.ofReal (‖∇ (fun y => Real.log (f y)) x‖ ^ 2)
        ∂(multivariateGaussian m (h • 1)).withDensity fun x => ENNReal.ofReal (f x) := by
  rw [multivariateGaussian_smul_one_eq_gibbsMeasure m hh] at hint ⊢
  have := klDiv_withDensity_gibbsMeasure_le (strongConvexOn_norm_sub_sq m h) (inv_pos.2 hh)
    hf hpos hint
  rwa [show 1 / (2 * h⁻¹) = h / 2 by field_simp] at this

/-- **Gaussian logarithmic Sobolev inequality** for an arbitrary covariance `S`. -/
theorem klDiv_withDensity_multivariateGaussian_le (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 1 f) (hpos : ∀ x, 0 < f x)
    (hint : ∫ x, f x ∂multivariateGaussian m S = 1) :
    klDiv ((multivariateGaussian m S).withDensity fun x => ENNReal.ofReal (f x))
        (multivariateGaussian m S) ≤
      ENNReal.ofReal (1 / 2) * ∫⁻ x, ENNReal.ofReal
          ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) S (∇ (fun y => Real.log (f y)) x),
            ∇ (fun y => Real.log (f y)) x⟫
        ∂(multivariateGaussian m S).withDensity fun x => ENNReal.ofReal (f x) := by
  set A := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt S) with hA
  set T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun x => m + A x with hT
  have hTC : ContDiff ℝ 1 T := contDiff_const.add A.contDiff
  have hTm : Measurable T := hTC.continuous.measurable
  have hG : multivariateGaussian m S = (stdGaussian (EuclideanSpace ℝ ι)).map T := by
    rw [multivariateGaussian]
  have h0 : stdGaussian (EuclideanSpace ℝ ι) = multivariateGaussian 0 ((1 : ℝ) • 1) := by simp
  have hfm : Measurable fun x => ENNReal.ofReal (f x) := hf.continuous.measurable.ennreal_ofReal
  have hmap : ((stdGaussian (EuclideanSpace ℝ ι)).map T).withDensity
      (fun x => ENNReal.ofReal (f x)) =
      ((stdGaussian (EuclideanSpace ℝ ι)).withDensity fun x => ENNReal.ofReal (f (T x))).map T := by
    ext s hs
    rw [withDensity_apply _ hs, Measure.map_apply hTm hs, withDensity_apply _ (hTm hs),
      setLIntegral_map hs hfm hTm]
  have hsa : ∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫ := by
    have h1 : ContinuousLinearMap.adjoint A = A := by
      rw [← ContinuousLinearMap.star_eq_adjoint, hA, ← map_star,
        (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg S)).star_eq]
    intro u v
    rw [← ContinuousLinearMap.adjoint_inner_right, h1]
  have hAA : ∀ u, A (A u) = Matrix.toEuclideanCLM (𝕜 := ℝ) S u := by
    intro u
    change (A * A) u = _
    rw [hA, ← map_mul, CFC.sqrt_mul_sqrt_self S hS.nonneg]
  have hgr (z : EuclideanSpace ℝ ι) : ∇ (fun y => Real.log (f (T y))) z =
      A (∇ (fun y => Real.log (f y)) (T z)) := by
    have h1 : DifferentiableAt ℝ (fun y => Real.log (f y)) (T z) :=
      ((hf.log fun x => (hpos x).ne').differentiable one_ne_zero).differentiableAt
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (h1.hasFDerivAt.comp z (A.hasFDerivAt.const_add m)).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, hsa]
    rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply]
  rw [hG] at hint ⊢
  rw [integral_map hTm.aemeasurable hf.continuous.aestronglyMeasurable] at hint
  have : IsFiniteMeasure ((stdGaussian (EuclideanSpace ℝ ι)).withDensity
      fun x => ENNReal.ofReal (f (T x))) :=
    isFiniteMeasure_withDensity_ofReal
      (Integrable.of_integral_ne_zero (hint.trans_ne one_ne_zero)).2
  rw [hmap]
  refine (klDiv_map_le _ _ hTm).trans ?_
  have key := klDiv_withDensity_multivariateGaussian_smul_one_le (ι := ι) 0 one_pos
    (hf.comp hTC) (fun x => hpos (T x)) (by rw [← h0]; exact hint)
  rw [← h0] at key
  refine key.trans_eq ?_
  have hgm : Measurable (∇ fun y => Real.log (f y)) := by
    refine Continuous.measurable ?_
    exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp
      ((hf.log fun x => (hpos x).ne').continuous_fderiv one_ne_zero)
  rw [lintegral_map (by fun_prop) hTm]
  congr 1
  refine lintegral_congr fun z => ?_
  change ENNReal.ofReal (‖∇ (fun y => Real.log (f (T y))) z‖ ^ 2) = _
  rw [hgr, ← real_inner_self_eq_norm_sq, hsa, real_inner_comm, hAA]

/-- The inequality at l. 4061: diagonal covariance `diag b`. -/
theorem klDiv_withDensity_multivariateGaussian_diagonal_le (m : EuclideanSpace ℝ ι) {b : ι → ℝ}
    (hb : ∀ i, 0 < b i) {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 1 f) (hpos : ∀ x, 0 < f x)
    (hint : ∫ x, f x ∂multivariateGaussian m (Matrix.diagonal b) = 1) :
    klDiv ((multivariateGaussian m (Matrix.diagonal b)).withDensity fun x => ENNReal.ofReal (f x))
        (multivariateGaussian m (Matrix.diagonal b)) ≤
      ENNReal.ofReal (1 / 2) * ∑ i, ENNReal.ofReal (b i) * ∫⁻ x, ENNReal.ofReal
          (fderiv ℝ (fun y => Real.log (f y)) x (EuclideanSpace.single i 1) ^ 2)
        ∂(multivariateGaussian m (Matrix.diagonal b)).withDensity
          fun x => ENNReal.ofReal (f x) := by
  refine (klDiv_withDensity_multivariateGaussian_le m
    (Matrix.PosDef.diagonal hb).posSemidef hf hpos hint).trans_eq ?_
  congr 1
  have hfd : Continuous (fderiv ℝ fun y => Real.log (f y)) :=
    (hf.log fun x => (hpos x).ne').continuous_fderiv one_ne_zero
  have hme (i : ι) : Measurable fun x => ENNReal.ofReal
      (fderiv ℝ (fun y => Real.log (f y)) x (EuclideanSpace.single i 1) ^ 2) :=
    ((hfd.clm_apply continuous_const).pow 2).measurable.ennreal_ofReal
  simp_rw [← lintegral_const_mul _ (hme _)]
  rw [← lintegral_finsetSum _ fun i _ => (hme i).const_mul _]
  refine lintegral_congr fun x => ?_
  simp_rw [← ENNReal.ofReal_mul (hb _).le]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hb i).le (sq_nonneg _)]
  congr 1
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : fderiv ℝ (fun y => Real.log (f y)) x (EuclideanSpace.single i 1) =
      ∇ (fun y => Real.log (f y)) x i := by
    rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply, real_inner_comm,
      EuclideanSpace.inner_single_left]
    simp
  rw [h1]
  simp [Matrix.mulVec_diagonal]
  ring

end SGF
