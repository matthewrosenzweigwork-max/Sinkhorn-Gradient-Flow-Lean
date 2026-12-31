module
public import SinkhornGradientFlow.DefsB.Rest1
import SinkhornGradientFlow.GaussianTarget.CrossMean
import SinkhornGradientFlow.GaussianTarget.PlanMoments
import SinkhornGradientFlow.GaussianTarget.SelfSquare
import TauCeti.Probability.Distributions.Gaussian.Density
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # The cross square for a Gaussian target, and the first identity of Proposition 4.1

(gibp) of the manuscript and the displays after it (lines 4003-4028). The manuscript integrates by parts with a cutoff;
here the cutoff is inside Mathlib's integration by parts for integrable products. -/

public section
open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {d : ℕ} {ε : Coeff} {β : Fin d → ℝ} {γ : PTwo (E d)}

/-- the coordinate `i` is the inner product with the basis vector -/
theorem inner_basisFun (x : E d) (i : Fin d) : ⟪x, EuclideanSpace.basisFun (Fin d) ℝ i⟫ = x i := by
  rw [real_inner_comm, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]; simp

theorem volume_absolutelyContinuous_gaussian (hβ : ∀ i, 0 < β i) :
    (volume : Measure (E d)) ≪ multivariateGaussian 0 (Matrix.diagonal β) :=
  multivariateGaussian_absolutelyContinuous' (Matrix.PosDef.diagonal hβ) 0

/-- Gaussian integration by parts in a coordinate direction -/
theorem integral_fderiv_gaussian (hβ : ∀ i, 0 < β i) (i : Fin d) {φ : E d → ℝ} (hφ : ContDiff ℝ 1 φ)
    (h1 : Integrable φ (multivariateGaussian 0 (Matrix.diagonal β)))
    (h2 : Integrable (fun y => y i * φ y) (multivariateGaussian 0 (Matrix.diagonal β)))
    (h3 : Integrable (fun y => fderiv ℝ φ y (EuclideanSpace.basisFun (Fin d) ℝ i))
      (multivariateGaussian 0 (Matrix.diagonal β))) :
    ∫ y, fderiv ℝ φ y (EuclideanSpace.basisFun (Fin d) ℝ i) ∂multivariateGaussian 0 (Matrix.diagonal β) =
      (β i)⁻¹ * ∫ y, y i * φ y ∂multivariateGaussian 0 (Matrix.diagonal β) := by
  have hS := Matrix.PosDef.diagonal hβ
  set e := EuclideanSpace.basisFun (Fin d) ℝ i with he
  set G := multivariateGaussianPDFReal (0 : E d) (Matrix.diagonal β) with hG
  have hG0 (y) : 0 < G y := multivariateGaussianPDFReal_pos hS.det_pos 0 y
  have hGm : Measurable G := by
    have : Continuous G := by rw [hG, multivariateGaussianPDFReal_def]; fun_prop
    exact this.measurable
  have hw : multivariateGaussian (0 : E d) (Matrix.diagonal β) = volume.withDensity fun y => ENNReal.ofReal (G y) := by
    rw [multivariateGaussian_eq_withDensity hS 0]; congr 1; funext y; rw [multivariateGaussianPDF_def]
  have hint (F : E d → ℝ) : Integrable F (multivariateGaussian 0 (Matrix.diagonal β)) →
      Integrable (fun y => F y * G y) volume := by
    intro hF
    rw [hw, integrable_withDensity_iff_integrable_smul' hGm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      at hF
    refine hF.congr (ae_of_all _ fun y => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hG0 y).le, mul_comm]
  have hval (F : E d → ℝ) : ∫ y, F y ∂multivariateGaussian 0 (Matrix.diagonal β) = ∫ y, F y * G y := by
    rw [hw, integral_withDensity_eq_integral_toReal_smul hGm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hG0 y).le, mul_comm]
  have hd (y : E d) : HasFDerivAt G (G y • innerSL ℝ (-(Matrix.diagonal β)⁻¹.toEuclideanLin (y - 0))) y := by
    have h4 := (hasGradientAt_log_multivariateGaussianPDFReal hS 0 y).hasFDerivAt.exp
    simp only [← hG, Real.exp_log (hG0 _)] at h4
    exact h4
  have hdi (y : E d) : fderiv ℝ G y e = -((β i)⁻¹ * (y i * G y)) := by
    rw [(hd y).fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    have hinv : (Matrix.diagonal β)⁻¹ = Matrix.diagonal fun i => (β i)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext j; exact mul_inv_cancel₀ (hβ j).ne'
    rw [he, inner_basisFun, sub_zero, hinv]
    simp only [PiLp.neg_apply, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    ring
  rw [hval, hval]
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (E d))) (f := φ) (g := G)
    (v := e) (hint _ h3) (by
      refine ((hint _ h2).const_mul (-(β i)⁻¹)).congr (ae_of_all _ fun y => ?_)
      simp only [hdi]; ring) (hint _ h1) (fun y _ => hφ.differentiable (by norm_num) y)
      (fun y _ => (hd y).differentiableAt)
  rw [← neg_eq_iff_eq_neg] at key
  rw [← key, ← integral_const_mul, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [hdi]; ring

theorem memLp_coord (q : PTwo (E d)) (i : Fin d) : MemLp (fun x : E d => x i) 2 q.meas := by
  have : MemLp (fun x : E d => ⟪x, EuclideanSpace.basisFun (Fin d) ℝ i⟫) 2 q.meas := q.memLp_id.inner_const _
  simpa only [id_eq, inner_basisFun] using this

/-- **(gibp)**: `E X_i² - E g_i(Y)² = ε ∫ ∂_i g_i dγ = (ε/β_i) ∫ y_i g_i(y) dγ(y) = (ε/β_i) E[X_i Y_i]` -/
theorem gibp (hβ : ∀ i, 0 < β i) (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β)) (q : PTwo (E d))
    (i : Fin d) :
    ∫ x, x i ^ 2 ∂q.meas - ∫ y, condMean ε γ q y i ^ 2 ∂γ.meas =
      ε.1 * ∫ y, fderiv ℝ (condMean ε γ q) y (EuclideanSpace.basisFun (Fin d) ℝ i) i ∂γ.meas ∧
    ε.1 * ∫ y, fderiv ℝ (condMean ε γ q) y (EuclideanSpace.basisFun (Fin d) ℝ i) i ∂γ.meas =
      ε.1 / β i * ∫ y, y i * condMean ε γ q y i ∂γ.meas ∧
    ε.1 / β i * ∫ y, y i * condMean ε γ q y i ∂γ.meas =
      ε.1 / β i * ∫ z, z.1 i * z.2 i ∂optimalPlan ε q γ := by
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q γ
  have hε := ε.2
  have hp : (volume : Measure (E d)) ≪ γ.meas := hγ ▸ volume_absolutelyContinuous_gaussian hβ
  set e := EuclideanSpace.basisFun (Fin d) ℝ i with he
  obtain ⟨v1, v2⟩ := h.swap.integral_variance_rowLaw e
  have hv (y : E d) : variance (fun x => ⟪x, e⟫) (rowLaw ε q f y) = ε.1 * fderiv ℝ (condMean ε γ q) y e i := by
    have h1 := h.fderiv_condMean_right hp y e e
    have h2 := h.isProbabilityMeasure_right hp y
    have h3 : (fun x => ⟪e, x⟫) = fun x : E d => ⟪x, e⟫ := funext fun x => real_inner_comm _ _
    rw [h3, covariance_self (by fun_prop)] at h1
    rw [← h1, he, inner_basisFun]
  simp only [hv] at v1 v2
  simp only [he, inner_basisFun] at v1 v2
  rw [integral_const_mul] at v2
  have hD : Integrable (fun y => fderiv ℝ (condMean ε γ q) y e i) γ.meas := by
    refine (v1.const_mul ε.1⁻¹).congr (ae_of_all _ fun y => ?_)
    simp only [he]; field_simp
  have hB := memLp_inner_condMean ε γ q e
  simp only [he, inner_basisFun] at hB
  have hC := h.contDiff_condMean_right hp
  refine ⟨v2.symm, ?_, ?_⟩
  · have hφ : ContDiff ℝ 1 fun y => condMean ε γ q y i := by fun_prop
    have hφ' (y : E d) : fderiv ℝ (fun y => condMean ε γ q y i) y e = fderiv ℝ (condMean ε γ q) y e i := by
      have h1 : HasFDerivAt (condMean ε γ q) (fderiv ℝ (condMean ε γ q) y) y :=
        (hC.differentiable (by norm_num) y).hasFDerivAt
      have h2 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp y h1
      have h3 : fderiv ℝ (fun y => condMean ε γ q y i) y =
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (condMean ε γ q) y) := h2.fderiv
      rw [h3]; rfl
    have := integral_fderiv_gaussian hβ i hφ (hγ ▸ hB.integrable (by norm_num))
      (hγ ▸ (memLp_coord γ i).integrable_mul hB) (by simp only [← he, hφ']; exact hγ ▸ hD)
    simp only [← he, hφ', ← hγ] at this
    rw [this]; ring
  · congr 1
    have h1 := integral_mul_snd_optimalPlan ε γ q (memLp_coord γ i) e
    simp only [he, inner_basisFun] at h1
    rw [← h1, ← map_swap_optimalPlan ε q γ, integral_map measurable_swap.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [Prod.fst_swap, Prod.snd_swap, mul_comm]

/-- `∫ y_i² dγ = β_i` -/
theorem integral_coord_sq (hβ : ∀ i, 0 < β i) (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β)) (i : Fin d) :
    ∫ y, y i ^ 2 ∂γ.meas = β i := by
  have h1 := covariance_eval_multivariateGaussian (μ := (0 : E d)) (Matrix.PosDef.diagonal hβ).posSemidef i i
  have h0 : ∫ y : E d, y i ∂multivariateGaussian 0 (Matrix.diagonal β) = 0 := by
    have := integral_id_multivariateGaussian (μ := (0 : E d)) (S := Matrix.diagonal β)
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
      (IsGaussian.integrable_id (μ := multivariateGaussian (0 : E d) (Matrix.diagonal β)))
    simp only [id_eq] at h2 this
    rw [this] at h2
    simpa using h2
  rw [covariance_self (by fun_prop), variance_of_integral_eq_zero (by fun_prop) h0, Matrix.diagonal_apply_eq] at h1
  rw [hγ, ← h1]

/-- `D_{c,i} = ρ_i² β_i + E X_i² - (ρ_i + ρ_i⁻¹) E[X_i Y_i]` -/
theorem crossDefect_eq (hβ : ∀ i, 0 < β i) (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (q : PTwo (E d)) (i : Fin d) {r : ℝ} (hr : IsCorrelation ε (β i) r) :
    crossDefect ε q γ (EuclideanSpace.basisFun (Fin d) ℝ i) r 0 =
      r ^ 2 * β i + ∫ x, x i ^ 2 ∂q.meas - (r + r⁻¹) * ∫ z, z.1 i * z.2 i ∂optimalPlan ε q γ ∧
    crossDefect ε q γ (EuclideanSpace.basisFun (Fin d) ℝ i) r 0 =
      ∫ y, (r * y i - condMean ε γ q y i) ^ 2 ∂γ.meas := by
  obtain ⟨r0, r1, r2⟩ := hr
  have hc := isCoupling_optimalPlan ε q γ
  have hB := memLp_inner_condMean ε γ q (EuclideanSpace.basisFun (Fin d) ℝ i)
  simp only [inner_basisFun] at hB
  have hBm : Measurable fun y => condMean ε γ q y i := by
    have := measurable_condMean ε γ q; fun_prop
  have e1 : crossDefect ε q γ (EuclideanSpace.basisFun (Fin d) ℝ i) r 0 =
      ∫ y, (r * y i - condMean ε γ q y i) ^ 2 ∂γ.meas := by
    have hm : Measurable fun y : E d => (r * y i - condMean ε γ q y i) ^ 2 :=
      ((measurable_const.mul (by fun_prop)).sub hBm).pow_const 2
    refine Eq.trans ?_ (hc.integral_comp_snd hm.aestronglyMeasurable)
    rw [crossDefect]
    refine integral_congr_ae ?_
    filter_upwards [condExp_fst_optimalPlan ε q γ (EuclideanSpace.basisFun (Fin d) ℝ i)] with z hz
    rw [hz]
    simp only [inner_basisFun, Pi.zero_apply, inner_zero_left, mul_zero, add_zero]
  refine ⟨?_, e1⟩
  obtain ⟨g1, g2, g3⟩ := gibp (ε := ε) hβ hγ q i
  have g4 : ∫ y, (r ^ 2 * y i ^ 2 + -(2 * r) * (y i * condMean ε γ q y i) + 1 * condMean ε γ q y i ^ 2) ∂γ.meas =
      r ^ 2 * ∫ y, y i ^ 2 ∂γ.meas + -(2 * r) * ∫ y, y i * condMean ε γ q y i ∂γ.meas +
        1 * ∫ y, condMean ε γ q y i ^ 2 ∂γ.meas :=
    (integral_comb (memLp_coord γ i).integrable_sq ((memLp_coord γ i).integrable_mul hB) hB.integrable_sq
      (r ^ 2) (-(2 * r)) 1).2
  have g5 : ∫ y, (r * y i - condMean ε γ q y i) ^ 2 ∂γ.meas =
      ∫ y, (r ^ 2 * y i ^ 2 + -(2 * r) * (y i * condMean ε γ q y i) + 1 * condMean ε γ q y i ^ 2) ∂γ.meas :=
    integral_congr_ae (ae_of_all _ fun y => by ring)
  rw [g4] at g5
  rw [integral_coord_sq hβ hγ] at g5
  have hb := hβ i
  have g6 : ∫ y, y i * condMean ε γ q y i ∂γ.meas = ∫ z, z.1 i * z.2 i ∂optimalPlan ε q γ := by
    have := ε.2
    exact mul_left_cancel₀ (by positivity) g3
  have g7 : ∫ y, condMean ε γ q y i ^ 2 ∂γ.meas = ∫ x, x i ^ 2 ∂q.meas -
      ε.1 / β i * ∫ z, z.1 i * z.2 i ∂optimalPlan ε q γ := by linarith
  have g8 : ε.1 / β i = r⁻¹ - r := by field_simp; linarith
  rw [e1, g5, g6, g7, g8]
  ring

/-- `D_{s,i} = (ρ_i + ρ_i⁻¹) E[X_i X'_i] - 2 E X_i² + ε ρ_i` -/
theorem selfDefect_eq (q : PTwo (E d)) (i : Fin d) {r : ℝ} (hr : r ≠ 0) :
    selfDefect ε q (EuclideanSpace.basisFun (Fin d) ℝ i) r =
      (r + r⁻¹) * ∫ z, z.1 i * z.2 i ∂optimalPlan ε q q - 2 * ∫ x, x i ^ 2 ∂q.meas + ε.1 * r := by
  have := self_square q ε (EuclideanSpace.basisFun (Fin d) ℝ i) (OrthonormalBasis.norm_eq_one _ i) hr
  simp only [inner_basisFun] at this
  rw [← this]
  simp only [selfDefect, midMean, midSpace, inner_basisFun]

/-- **the first identity of Proposition 4.1** -/
theorem selfDefect_add_crossDefect (hβ : ∀ i, 0 < β i) (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (q : PTwo (E d)) (i : Fin d) {r : ℝ} (hr : IsCorrelation ε (β i) r) :
    selfDefect ε q (EuclideanSpace.basisFun (Fin d) ℝ i) r +
      crossDefect ε q γ (EuclideanSpace.basisFun (Fin d) ℝ i) r 0 =
      β i - ∫ x, x i ^ 2 ∂q.meas - (r + r⁻¹) * ∫ x, x i * velocity ε q γ x i ∂q.meas := by
  rw [selfDefect_eq q i hr.1.ne', (crossDefect_eq hβ hγ q i hr).1]
  have h (p : PTwo (E d)) : ∫ z, z.1 i * z.2 i ∂optimalPlan ε q p = ∫ x, x i * condMean ε q p x i ∂q.meas := by
    have := integral_mul_snd_optimalPlan ε q p (memLp_coord q i) (EuclideanSpace.basisFun (Fin d) ℝ i)
    simpa only [inner_basisFun] using this
  have hi (p : PTwo (E d)) : Integrable (fun x => x i * condMean ε q p x i) q.meas := by
    have := memLp_inner_condMean ε q p (EuclideanSpace.basisFun (Fin d) ℝ i)
    simp only [inner_basisFun] at this
    exact (memLp_coord q i).integrable_mul this
  have h1 : ∫ x, x i * velocity ε q γ x i ∂q.meas =
      ∫ x, x i * condMean ε q γ x i ∂q.meas - ∫ x, x i * condMean ε q q x i ∂q.meas := by
    rw [← integral_sub (hi γ) (hi q)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [velocity, PiLp.sub_apply]; ring
  rw [h, h, h1]
  linear_combination -hr.2.2

end SGF
