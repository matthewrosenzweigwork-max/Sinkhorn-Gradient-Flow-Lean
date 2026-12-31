module
public import SinkhornGradientFlow.GaussianTarget.BridgeDensity
public import SinkhornGradientFlow.GaussianTarget.CrossEntropy
public import SinkhornGradientFlow.GaussianTarget.SelfSquare
import SinkhornGradientFlow.GaussianTarget.CrossSquare
import SinkhornGradientFlow.Functional.Gaussian
import SinkhornGradientFlow.Plans.OptimalPlanSpec
import TauCeti.Statistics.ExponentialFamily.LogPartition

/-! # An entropy estimate for the self plan

The logarithmic derivative of `dμ/dγ` at `M`, the bound for `KL(μ | γ)`, and (self-entropy) of the manuscript
(lines 4160-4208). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {d : ℕ} {ε : Coeff} {β ρ : Fin d → ℝ} {γ : PTwo (E d)} {q : PTwo (E d)} {f : E d → ℝ}

/-- `Z ↦ M` is invertible, so both variables generate the same σ-algebra -/
theorem comap_midM (hρ : ∀ i, 0 < ρ i) : MeasurableSpace.comap (midM ε ρ) inferInstance =
    MeasurableSpace.comap (smoothMidpoint ε : (E d × E d) × E d → E d) inferInstance := by
  have h1 : midM ε ρ = midScale ρ ∘ smoothMidpoint ε := rfl
  have h2 : MeasurableSpace.comap (midScale ρ) (inferInstance : MeasurableSpace (E d)) =
      (inferInstance : MeasurableSpace (E d)) := by
    refine le_antisymm (measurable_midScale ρ).comap_le fun A hA => ?_
    have hm : Measurable (scalePoint (fun i => (1 + ρ i) / (2 * √(ρ i))) : E d → E d) := by
      unfold scalePoint; fun_prop
    refine ⟨_, hm hA, ?_⟩
    ext z
    have : scalePoint (fun i => (1 + ρ i) / (2 * √(ρ i))) (midScale ρ z) = z := by
      ext i
      have h3 : 0 < √(ρ i) := Real.sqrt_pos.2 (hρ i)
      have h4 := hρ i
      simp only [midScale, scalePoint]
      field_simp
    simp only [mem_preimage, this]
  rw [h1, ← MeasurableSpace.comap_comp, h2]

section
variable (h : IsDualPair ε q q f f) (hρ : ∀ i, IsCorrelation ε (β i) (ρ i))
  (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
include h hρ hγ

/-- **the first identity of (middle-rows)** -/
theorem IsDualPair.condDistrib_midM :
    condDistrib (fun w : (E d × E d) × E d => w.1.1) (midM ε ρ) (midSpace ε q)
      =ᵐ[(midSpace ε q).map (midM ε ρ)] bridgeRow ε β ρ q f := by
  have := h.isMarkovKernel_bridgeRow hρ hγ
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (by fun_prop) (by fun_prop)
    (Measure.ext_of_lintegral _ fun F hF => ?_)
  rw [lintegral_map hF (by fun_prop), h.lintegral_bridge_pair hρ hγ hF, Measure.lintegral_compProd hF,
    h.map_midM_eq hρ hγ, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF.lintegral_kernel_prod_right']
  refine lintegral_congr fun z => ?_
  have hr : Measurable fun x => halfDensity β ρ z x := by unfold halfDensity; fun_prop
  have hF' : Measurable fun x => F (z, x) := hF.comp measurable_prodMk_left
  rw [Pi.mul_apply, bridgeRow, Kernel.withDensity_apply _ measurable_bridgeRow_density, Kernel.const_apply,
    lintegral_withDensity_eq_lintegral_mul _ (hr.const_mul _) hF']
  simp only [Pi.mul_apply, mul_assoc]
  rw [lintegral_const_mul (bridgeMass ε β ρ q f z)⁻¹ (f := fun x => halfDensity β ρ z x * F (z, x)) (hr.mul hF')]
  set A := ∫⁻ x, halfDensity β ρ z x * F (z, x) ∂bridgeWeight ε ρ q f
  calc _ = bridgeMass ε β ρ q f z * (bridgeMass ε β ρ q f z * (bridgeMass ε β ρ q f z)⁻¹) * A := by
        rw [ENNReal.mul_inv_cancel (h.bridgeMass_ne_zero hρ hγ z) (h.bridgeMass_ne_top hρ hγ z), mul_one]
    _ = _ := by ring

/-- `E[X | M] = w(Z)` -/
theorem IsDualPair.midMean_eq (i : Fin d) :
    midMean ε q (EuclideanSpace.basisFun (Fin d) ℝ i) =ᵐ[midSpace ε q]
      fun w => ∫ x, x i ∂bridgeRow ε β ρ q f (midM ε ρ w) := by
  have h1 := condExp_ae_eq_integral_condDistrib (μ := midSpace ε q) (measurable_midM ε ρ)
    (Y := fun w : (E d × E d) × E d => w.1.1) (f := fun x => ⟪x, EuclideanSpace.basisFun (Fin d) ℝ i⟫)
    (by fun_prop) (by fun_prop) ((memLp_midX q ε _).integrable (by norm_num))
  rw [comap_midM fun i => (hρ i).pos] at h1
  refine EventuallyEq.trans h1 ?_
  filter_upwards [ae_of_ae_map (by fun_prop) (h.condDistrib_midM hρ hγ)] with w hw
  rw [hw]
  simp only [inner_basisFun]

/-- the gradient of `log h` -/
theorem IsDualPair.fderiv_bridgeLog (z : E d) (i : Fin d) :
    fderiv ℝ (bridgeLog ε β ρ q f) z (EuclideanSpace.single i 1) =
      √(ρ i) / (β i * (1 - ρ i)) * (∫ x, x i ∂bridgeRow ε β ρ q f z - √(ρ i) * z i) := by
  have hz := h.mem_interior_bridge hρ hγ z
  have h1 := hasFDerivAt_logPartition hz
  have h2 : HasFDerivAt (bridgeQuad β ρ : E d → ℝ) (fderiv ℝ (bridgeQuad β ρ) z) z := by
    have : ContDiff ℝ 1 (bridgeQuad β ρ : E d → ℝ) := by unfold bridgeQuad; fun_prop
    exact (this.differentiable (by norm_num) z).hasFDerivAt
  have h3 := ((h2.neg.sub_const ((∑ i, Real.log (1 - ρ i)) / 2)).add h1).fderiv
  have h4 : bridgeLog ε β ρ q f = (fun z => -bridgeQuad β ρ z - (∑ i, Real.log (1 - ρ i)) / 2) +
      logPartition (bridgeBase ε β ρ q f) (scalePoint (bridgeCoef β ρ)) := rfl
  have h5 : fderiv ℝ (bridgeQuad β ρ) z (EuclideanSpace.single i 1) = 2 * (ρ i / (2 * β i * (1 - ρ i))) * z i :=
    fderiv_sum_sq _ z i
  have h6 := (memLp_exponentialFamilyMeasure hz 1).integrable (by simp)
  have h7 : (∫ x, scalePoint (bridgeCoef β ρ) x ∂exponentialFamilyMeasure (bridgeBase ε β ρ q f)
      (scalePoint (bridgeCoef β ρ)) z) i = bridgeCoef β ρ i * ∫ x, x i ∂bridgeRow ε β ρ q f z := by
    have := (EuclideanSpace.proj (𝕜 := ℝ) i : E d →L[ℝ] ℝ).integral_comp_comm h6
    rw [h.bridgeRow_apply hρ hγ, ← integral_const_mul]
    exact this.symm
  rw [h4]
  refine (congrArg (fun L : E d →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) h3).trans ?_
  simp only [_root_.add_apply, _root_.neg_apply, innerSL_apply_apply]
  rw [h5, ← EuclideanSpace.basisFun_apply, inner_basisFun, h7, bridgeCoef]
  have h8 := (hρ i).var_pos
  have h9 : 0 < 1 - ρ i := by linarith [(hρ i).lt_one]
  have h10 := Real.sq_sqrt (hρ i).pos.le
  field_simp
  linear_combination z i * h10

/-- the logarithmic derivative of `dμ/dγ = h²` at `M` -/
theorem IsDualPair.score_midM (i : Fin d) (w : (E d × E d) × E d) :
    2 * fderiv ℝ (bridgeLog ε β ρ q f) (midM ε ρ w) (EuclideanSpace.single i 1) =
      2 / (ε.1 * √(ρ i)) * ((1 + ρ i) * ∫ x, x i ∂bridgeRow ε β ρ q f (midM ε ρ w) -
        2 * ρ i * smoothMidpoint ε w i) := by
  have hε := ε.2
  have h1 := (hρ i).var_pos
  have h2 : 0 < 1 - ρ i := by linarith [(hρ i).lt_one]
  have h3 := Real.sq_sqrt (hρ i).pos.le
  have h4 := (hρ i).pos
  have h5 : 0 < √(ρ i) := Real.sqrt_pos.2 h4
  have h6 : √(ρ i) / (β i * (1 - ρ i)) = (1 + ρ i) / (ε.1 * √(ρ i)) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination ε.1 * h3 - (hρ i).eq
  rw [h.fderiv_bridgeLog hρ hγ, h6]
  simp only [midM, midScale, scalePoint]
  field_simp
  rw [h3]

theorem IsDualPair.isProbabilityMeasure_bridgeLaw : IsProbabilityMeasure ((midSpace ε q).map (midM ε ρ)) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- `μ = e^{2 log h} γ` -/
theorem IsDualPair.map_midM_eq_exp : (midSpace ε q).map (midM ε ρ) = γ.meas.withDensity fun z =>
    ENNReal.ofReal (Real.exp (2 * bridgeLog ε β ρ q f z)) := by
  rw [h.map_midM_eq hρ hγ]
  congr 1; funext z
  rw [h.bridgeMass_eq hρ hγ, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  norm_num

/-- `KL(μ | γ) ≤ (2/ε²) ∑ β_i D_{s,i} < ∞` -/
theorem IsDualPair.klDiv_bridge_le (hβ : ∀ i, 0 < β i) : klDiv ((midSpace ε q).map (midM ε ρ)) γ.meas ≤
    ENNReal.ofReal (2 / ε.1 ^ 2 * ∑ i, β i * selfDefect ε q (EuclideanSpace.basisFun (Fin d) ℝ i) (ρ i)) := by
  have hε := ε.2
  have hL := h.contDiff_bridgeLog hρ hγ
  have hP := h.isProbabilityMeasure_bridgeLaw hρ hγ
  have hc : ContDiff ℝ 1 fun z => Real.exp (2 * bridgeLog ε β ρ q f z) := by
    have e1 : ContDiff ℝ 1 (bridgeLog ε β ρ q f) := hL.of_le (by simp)
    fun_prop
  have hint : ∫ z, Real.exp (2 * bridgeLog ε β ρ q f z) ∂multivariateGaussian 0 (Matrix.diagonal β) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (Real.exp_pos _).le) hc.continuous.aestronglyMeasurable,
      ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hγ, ← h.map_midM_eq_exp hρ hγ, measure_univ,
      ENNReal.toReal_one]
  have h1 := klDiv_withDensity_multivariateGaussian_diagonal_le 0 hβ hc (fun y => Real.exp_pos _) hint
  rw [← hγ, ← h.map_midM_eq_exp hρ hγ] at h1
  refine h1.trans_eq ?_
  have h2 (z : E d) (i : Fin d) : fderiv ℝ (fun y => Real.log (Real.exp (2 * bridgeLog ε β ρ q f y))) z
      (EuclideanSpace.single i 1) = 2 * fderiv ℝ (bridgeLog ε β ρ q f) z (EuclideanSpace.single i 1) := by
    simp only [Real.log_exp]
    rw [((hL.differentiable (by simp) z).hasFDerivAt.const_mul (2 : ℝ)).fderiv]
    simp only [smul_apply, smul_eq_mul]
  have hD (i) : 0 ≤ selfDefect ε q (EuclideanSpace.basisFun (Fin d) ℝ i) (ρ i) := by
    unfold selfDefect
    exact mul_nonneg (inv_nonneg.2 (hρ i).pos.le) (integral_nonneg fun z => sq_nonneg _)
  have h3 (i : Fin d) : ∫⁻ z, ENNReal.ofReal (fderiv ℝ (fun y => Real.log (Real.exp (2 * bridgeLog ε β ρ q f y))) z
      (EuclideanSpace.single i 1) ^ 2) ∂(midSpace ε q).map (midM ε ρ) =
      ENNReal.ofReal (4 / ε.1 ^ 2 * selfDefect ε q (EuclideanSpace.basisFun (Fin d) ℝ i) (ρ i)) := by
    have hr := (hρ i).pos
    have hr2 := Real.sq_sqrt hr.le
    have hr3 : 0 < √(ρ i) := Real.sqrt_pos.2 hr
    have hm : Measurable fun z => ENNReal.ofReal ((2 * fderiv ℝ (bridgeLog ε β ρ q f) z
        (EuclideanSpace.single i 1)) ^ 2) := by
      have : Continuous (fderiv ℝ (bridgeLog ε β ρ q f)) := hL.continuous_fderiv (by simp)
      fun_prop
    simp only [h2]
    rw [lintegral_map hm (by fun_prop)]
    set e := EuclideanSpace.basisFun (Fin d) ℝ i with he
    have hi : Integrable (fun w => ((1 + ρ i) * midMean ε q e w - 2 * ρ i * ⟪smoothMidpoint ε w, e⟫) ^ 2)
        (midSpace ε q) :=
      (((memLp_midMean q ε e).const_mul (1 + ρ i)).sub ((memLp_midZ q ε e).const_mul (2 * ρ i))).integrable_sq
    have h4 : 4 / ε.1 ^ 2 * selfDefect ε q e (ρ i) = ∫ w, 4 / (ε.1 ^ 2 * ρ i) *
        ((1 + ρ i) * midMean ε q e w - 2 * ρ i * ⟪smoothMidpoint ε w, e⟫) ^ 2 ∂midSpace ε q := by
      rw [integral_const_mul]
      simp only [selfDefect, midMean, midSpace]
      field_simp
    rw [h4, ofReal_integral_eq_lintegral_ofReal (hi.const_mul _) (ae_of_all _ fun w => by positivity)]
    refine lintegral_congr_ae ?_
    filter_upwards [h.midMean_eq hρ hγ i] with w hw
    rw [h.score_midM hρ hγ, hw, he, inner_basisFun]
    congr 1
    rw [mul_pow, div_pow, mul_pow, hr2]
    norm_num
  simp only [h3]
  simp only [← ENNReal.ofReal_mul (hβ _).le]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hβ i).le (mul_nonneg (by positivity) (hD i)),
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **(self-entropy)**: `ε ℓ_q ≤ (ε/2) KL(μ | γ) ≤ (1/ε) ∑ β_i D_{s,i}` -/
theorem IsDualPair.self_entropy (hβ : ∀ i, 0 < β i) :
    ε.1 * selfExcess ε ρ q ≤ ε.1 / 2 * (klDiv ((midSpace ε q).map (midM ε ρ)) γ.meas).toReal ∧
    ε.1 / 2 * (klDiv ((midSpace ε q).map (midM ε ρ)) γ.meas).toReal ≤
      1 / ε.1 * ∑ i, β i * selfDefect ε q (EuclideanSpace.basisFun (Fin d) ℝ i) (ρ i) := by
  have hε := ε.2
  have hP := h.isProbabilityMeasure_bridgeLaw hρ hγ
  have hf := h.measurable_left
  have hg : Measurable (gaussPot ε ρ : E d → ℝ) := measurable_gaussPot
  have hLm : Measurable (bridgeLog ε β ρ q f) := (h.contDiff_bridgeLog hρ hγ).continuous.measurable
  have hK := h.klDiv_bridge_le hρ hγ hβ
  have hKf : klDiv ((midSpace ε q).map (midM ε ρ)) γ.meas ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hK
  have hD (i) : 0 ≤ selfDefect ε q (EuclideanSpace.basisFun (Fin d) ℝ i) (ρ i) := by
    unfold selfDefect
    exact mul_nonneg (inv_nonneg.2 (hρ i).pos.le) (integral_nonneg fun z => sq_nonneg _)
  have hS : 0 ≤ ∑ i, β i * selfDefect ε q (EuclideanSpace.basisFun (Fin d) ℝ i) (ρ i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hβ i).le (hD i)
  -- `log h ∈ L¹(μ)` and `KL(μ|γ) = 2 ∫ log h dμ`
  have hac : (midSpace ε q).map (midM ε ρ) ≪ γ.meas := (klDiv_ne_top_iff.1 hKf).1
  have hllr : llr ((midSpace ε q).map (midM ε ρ)) γ.meas =ᵐ[γ.meas] fun z => 2 * bridgeLog ε β ρ q f z := by
    have := llr_withDensity_exp (R := γ.meas) (f := fun z => 2 * bridgeLog ε β ρ q f z)
      (hLm.const_mul 2).aemeasurable
    rwa [← h.map_midM_eq_exp hρ hγ] at this
  have hi2 : Integrable (fun z => 2 * bridgeLog ε β ρ q f z) ((midSpace ε q).map (midM ε ρ)) :=
    (klDiv_ne_top_iff.1 hKf).2.congr (hac.ae_le hllr)
  have hKe : (klDiv ((midSpace ε q).map (midM ε ρ)) γ.meas).toReal =
      ∫ z, 2 * bridgeLog ε β ρ q f z ∂(midSpace ε q).map (midM ε ρ) := by
    have := (klDiv_withDensity_exp (by fun_prop) (h.map_midM_eq_exp hρ hγ) hi2).2 hKf
    rw [klDiv_self, ENNReal.toReal_zero] at this
    linarith
  have hi1 : Integrable (bridgeLog ε β ρ q f) ((midSpace ε q).map (midM ε ρ)) :=
    (hi2.const_mul 2⁻¹).congr (ae_of_all _ fun z => by ring)
  -- the joint law of `(X, M)` against `q(dx) R(x,dz)`
  set Q : Measure (E d × E d) := (q.meas.prod γ.meas).withDensity fun p => halfDensity β ρ p.1 p.2 with hQ
  have hQ1 : IsProbabilityMeasure Q := ⟨by
    rw [hQ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_prod _ (by fun_prop)]
    have (x : E d) : ∫⁻ z, halfDensity β ρ x z ∂γ.meas = 1 := by
      rw [hγ, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← halfRow_eq hρ, measure_univ]
    simp only [this, lintegral_one, measure_univ]⟩
  set φ : E d × E d → ℝ := fun p => (gaussPot ε ρ p.1 - f p.1) / ε.1 + bridgeLog ε β ρ q f p.2 with hφ
  have hφm : Measurable φ := by fun_prop
  set J := (midSpace ε q).map fun w => (w.1.1, midM ε ρ w) with hJ
  have hJ1 : IsProbabilityMeasure J := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hJQ : J = Q.withDensity fun p => ENNReal.ofReal (Real.exp (φ p)) := by
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    have hb : Measurable fun x => ENNReal.ofReal (Real.exp ((gaussPot ε ρ x - f x) / ε.1)) := by fun_prop
    have hr (z : E d) : Measurable fun x => halfDensity β ρ z x := by unfold halfDensity; fun_prop
    rw [hJ, lintegral_map hF (by fun_prop), h.lintegral_bridge_pair hρ hγ (F := fun p => F (p.2, p.1)) (by fun_prop),
      hQ, ← withDensity_mul _ (by fun_prop) (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF,
      lintegral_prod_symm _ (by fun_prop)]
    refine lintegral_congr fun z => ?_
    have hF' : Measurable fun x => F (x, z) := by fun_prop
    change bridgeMass ε β ρ q f z * ∫⁻ x, ((fun x => halfDensity β ρ z x) * fun x => F (x, z)) x
      ∂bridgeWeight ε ρ q f = _
    rw [bridgeWeight, lintegral_withDensity_eq_lintegral_mul _ hb ((hr z).mul hF'),
      ← lintegral_const_mul _ (hb.mul ((hr z).mul hF'))]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply, hφ]
    rw [h.bridgeMass_eq hρ hγ, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, halfDensity_comm x z]
    ring
  have hfst : MeasurePreserving (fun w : (E d × E d) × E d => w.1.1) (midSpace ε q) q.meas :=
    (isCoupling_optimalPlan ε q q).measurePreserving_fst.comp (measurePreserving_pair q ε)
  have hi3 : Integrable (fun x => (gaussPot ε ρ x - f x) / ε.1) q.meas :=
    ((integrable_gaussPot q).sub h.integrable.1).div_const _
  have hi4 : Integrable (fun w : (E d × E d) × E d => (gaussPot ε ρ w.1.1 - f w.1.1) / ε.1) (midSpace ε q) :=
    hfst.integrable_comp_of_integrable hi3
  have hi5 : Integrable (fun w => bridgeLog ε β ρ q f (midM ε ρ w)) (midSpace ε q) :=
    hi1.comp_measurable (measurable_midM ε ρ)
  have hiφ : Integrable φ J := by
    rw [hJ, integrable_map_measure hφm.aestronglyMeasurable (by fun_prop)]
    exact hi4.add hi5
  have hval : ∫ p, φ p ∂J = -selfExcess ε ρ q + 2⁻¹ * (klDiv ((midSpace ε q).map (midM ε ρ)) γ.meas).toReal := by
    rw [hJ, integral_map (by fun_prop) hφm.aestronglyMeasurable]
    simp only [hφ]
    rw [integral_add hi4 hi5, hKe, integral_const_mul, integral_map (by fun_prop) hLm.aestronglyMeasurable,
      selfExcess_eq h]
    have e1 : ∫ w, (gaussPot ε ρ w.1.1 - f w.1.1) / ε.1 ∂midSpace ε q =
        ∫ x, (gaussPot ε ρ x - f x) / ε.1 ∂q.meas := by
      rw [← hfst.map_eq, integral_map (by fun_prop) (by fun_prop)]
    have e2 : ∫ x, (f x - gaussPot ε ρ x) ∂q.meas = -∫ x, (gaussPot ε ρ x - f x) ∂q.meas := by
      rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun x => by ring)
    rw [e1, integral_div, e2]
    ring
  have hpos : 0 ≤ ∫ p, φ p ∂J := by
    obtain ⟨k1, k2⟩ := klDiv_withDensity_exp hφm hJQ hiφ
    rw [klDiv_self] at k1 k2
    have k3 := k2 (k1.not.1 (by simp))
    have : 0 ≤ (klDiv J Q).toReal := ENNReal.toReal_nonneg
    rw [ENNReal.toReal_zero] at k3
    linarith
  rw [hval] at hpos
  constructor
  · nlinarith
  · have h5 := ENNReal.toReal_le_of_le_ofReal (by positivity) hK
    calc _ ≤ ε.1 / 2 * (2 / ε.1 ^ 2 * ∑ i, β i * selfDefect ε q (EuclideanSpace.basisFun (Fin d) ℝ i) (ρ i)) := by
          gcongr
      _ = _ := by field_simp

end
end SGF
