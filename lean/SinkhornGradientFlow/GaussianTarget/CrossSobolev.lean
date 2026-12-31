module
public import SinkhornGradientFlow.GaussianTarget.CrossEntropy
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.GaussianTarget.CrossMean
import SinkhornGradientFlow.GaussianTarget.CrossSquare
import SinkhornGradientFlow.Functional.Gaussian
import SinkhornGradientFlow.Plans.OptimalPlanSpec

/-! # The logarithmic Sobolev inequality for the rows of the cross plan

(cross-score) and (cross-entropy) of the manuscript (lines 4061-4090). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {d : ℕ} {ε : Coeff} {β ρ : Fin d → ℝ} {γ : PTwo (E d)}

theorem contDiff_gaussPot : ContDiff ℝ ω (gaussPot ε ρ : E d → ℝ) := by unfold gaussPot; fun_prop

/-- `∂_i f_γ(y) = ρ_i y_i` -/
theorem fderiv_gaussPot (y : E d) (i : Fin d) :
    fderiv ℝ (gaussPot ε ρ) y (EuclideanSpace.single i 1) = ρ i * y i := by
  have h1 (j : Fin d) : HasFDerivAt (fun y : E d => ρ j * y j ^ 2)
      (ρ j • ((2 * y j) • (EuclideanSpace.proj (𝕜 := ℝ) j : E d →L[ℝ] ℝ))) y := by
    have h2 : HasFDerivAt (fun y : E d => y j) (EuclideanSpace.proj (𝕜 := ℝ) j : E d →L[ℝ] ℝ) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
    simpa using (h2.pow 2).const_mul (ρ j)
  have h3 := (((HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => h1 j).mul_const (2⁻¹ : ℝ)).add_const
    (ε.1 / 4 * ∑ i, Real.log (1 - ρ i ^ 2)))
  have h4 : (gaussPot ε ρ : E d → ℝ) = fun y => (∑ j, ρ j * y j ^ 2) * 2⁻¹ + ε.1 / 4 * ∑ i, Real.log (1 - ρ i ^ 2) := by
    funext y; rw [gaussPot, div_eq_mul_inv]
  rw [h4, h3.fderiv]
  simp only [smul_apply, sum_apply, smul_eq_mul, PiLp.proj_apply, PiLp.single_apply]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

section row
variable {q : PTwo (E d)} {f g : E d → ℝ}

/-- the density of the row at `x` with respect to `P(x,·)` -/
def rowRatio (ε : Coeff) (ρ : Fin d → ℝ) (q : PTwo (E d)) (f : E d → ℝ) (x y : E d) : ℝ :=
  Real.exp ((gaussPot ε ρ x + gaussPot ε ρ y - f x - rightPot ε q f y) / ε.1)

/-- for almost every `x`, `π_{q,γ}(·|x) = h_x P(x,·)` -/
theorem rowLaw_eq_rowRatio (h : IsDualPair ε q γ f g) (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) (hm : Measurable (rightPot ε q f)) :
    ∀ᵐ x ∂q.meas, rowLaw ε γ g x = (gaussRow ε ρ x).withDensity fun y => ENNReal.ofReal (rowRatio ε ρ q f x y) := by
  have hg : Measurable (gaussPot ε ρ : E d → ℝ) := measurable_gaussPot
  filter_upwards [h.ae_rowLaw_eq] with x hx
  rw [hx, gausskernel hρ, ← hγ, ← withDensity_mul _ (by fun_prop) (by unfold rowRatio; fun_prop)]
  refine withDensity_congr_ae ?_
  filter_upwards [h.ae_eq_rightPot] with y hy
  rw [Pi.mul_apply, rowRatio, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hy]
  congr 2; ring

/-- **(cross-score)**: `ε ∂_{y_i} log (dπ_{q,γ}(·|x)/dP(x,·))(y) = ρ_i y_i - g_i(y)` -/
theorem cross_score (h : IsDualPair ε q γ f g) (hp : (volume : Measure (E d)) ≪ γ.meas) (x y : E d) (i : Fin d) :
    ε.1 * fderiv ℝ (fun y => Real.log (rowRatio ε ρ q f x y)) y (EuclideanSpace.single i 1) =
      ρ i * y i - condMean ε γ q y i := by
  have hε := ε.2
  have h1 : (fun y => Real.log (rowRatio ε ρ q f x y)) =
      fun y => ε.1⁻¹ * (gaussPot ε ρ y - rightPot ε q f y) + (gaussPot ε ρ x - f x) / ε.1 := by
    funext y; rw [rowRatio, Real.log_exp]; ring
  have h2 : HasFDerivAt (gaussPot ε ρ) (fderiv ℝ (gaussPot ε ρ) y) y :=
    (contDiff_gaussPot.differentiable (by simp) y).hasFDerivAt
  have h3 := (((h2.sub (h.hasFDerivAt_rightPot hp y)).const_mul ε.1⁻¹).add_const ((gaussPot ε ρ x - f x) / ε.1)).fderiv
  simp only [Pi.sub_apply] at h3
  rw [h1, h3]
  simp only [smul_apply, _root_.sub_apply, smul_eq_mul]
  rw [fderiv_gaussPot, innerSL_apply_apply, ← EuclideanSpace.basisFun_apply, inner_basisFun]
  field_simp

/-- **(cross-entropy)**: `ε ℋ(q,γ) ≤ (1/2) ∑ ρ_i D_{c,i}`, in `[0,∞]` -/
theorem crossEntropy_le (hβ : ∀ i, 0 < β i) (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) (q : PTwo (E d)) :
    ENNReal.ofReal ε.1 * crossEntropy ε ρ q γ ≤
      ENNReal.ofReal (∑ i, ρ i / 2 * crossDefect ε q γ (EuclideanSpace.basisFun (Fin d) ℝ i) (ρ i) 0) := by
  have hε := ε.2
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q γ
  have hp : (volume : Measure (E d)) ≪ γ.meas := hγ ▸ volume_absolutelyContinuous_gaussian hβ
  have hζ := h.contDiff_rightPot hp
  have hB := measurable_condMean ε γ q
  set F : Fin d → E d → ℝ≥0∞ := fun i y => ENNReal.ofReal ((ε.1⁻¹ * (ρ i * y i - condMean ε γ q y i)) ^ 2) with hF
  have hFm (i) : Measurable (F i) := by rw [hF]; fun_prop
  have h1 : crossEntropy ε ρ q γ = ∫⁻ x, klDiv (rowLaw ε γ g x) (gaussRow ε ρ x) ∂q.meas := by
    rw [crossEntropy_eq, h.optimalPlan_eq_compProd]
    exact klDiv_compProd_right (μ := q.meas) (κ := rowKernel ε γ h.measurable_right) (η := gaussRowKernel ε ρ)
  have h2 : ∀ᵐ x ∂q.meas, klDiv (rowLaw ε γ g x) (gaussRow ε ρ x) ≤
      ENNReal.ofReal (1 / 2) * ∑ i, ENNReal.ofReal (ε.1 * ρ i) * ∫⁻ y, F i y ∂rowLaw ε γ g x := by
    filter_upwards [rowLaw_eq_rowRatio h hγ hρ hζ.continuous.measurable, h.ae_isProbabilityMeasure_rowLaw] with x hx hx'
    have hc : ContDiff ℝ 1 (rowRatio ε ρ q f x) := by
      have e1 : ContDiff ℝ 1 (gaussPot ε ρ : E d → ℝ) := contDiff_gaussPot.of_le (by simp)
      have e2 : ContDiff ℝ 1 (rightPot ε q f) := hζ.of_le (by simp)
      unfold rowRatio; fun_prop
    have hint : ∫ y, rowRatio ε ρ q f x y ∂gaussRow ε ρ x = 1 := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => by
        rw [rowRatio]; positivity) hc.continuous.aestronglyMeasurable, ← setLIntegral_univ,
        ← withDensity_apply _ MeasurableSet.univ, ← hx, measure_univ, ENNReal.toReal_one]
    have h3 := klDiv_withDensity_multivariateGaussian_diagonal_le (scalePoint ρ x) (b := fun i => ε.1 * ρ i)
      (fun i => mul_pos hε (hρ i).1) hc (fun y => Real.exp_pos _) hint
    have h4 (i : Fin d) (y : E d) : fderiv ℝ (fun y => Real.log (rowRatio ε ρ q f x y)) y (EuclideanSpace.single i 1) =
        ε.1⁻¹ * (ρ i * y i - condMean ε γ q y i) := by
      rw [← cross_score h hp x y i]; field_simp
    simp only [h4] at h3
    rw [← gaussRow, ← hx] at h3
    exact h3
  have h5 (i) : ∫⁻ x, ∫⁻ y, F i y ∂rowLaw ε γ g x ∂q.meas = ENNReal.ofReal (ε.1⁻¹ ^ 2 *
      crossDefect ε q γ (EuclideanSpace.basisFun (Fin d) ℝ i) (ρ i) 0) := by
    have hBi := memLp_inner_condMean ε γ q (EuclideanSpace.basisFun (Fin d) ℝ i)
    simp only [inner_basisFun] at hBi
    have hi : Integrable (fun y : E d => (ρ i * y i - condMean ε γ q y i) ^ 2) γ.meas :=
      (((memLp_coord γ i).const_mul (ρ i)).sub hBi).integrable_sq
    rw [h.lintegral_lintegral_rowLaw (hFm i), (crossDefect_eq hβ hγ q i (hρ i)).2, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal (hi.const_mul _) (ae_of_all _ fun y => by positivity)]
    refine lintegral_congr fun y => ?_
    rw [hF]; simp only [mul_pow]
  have hκ (i) : Measurable fun x => ∫⁻ y, F i y ∂rowLaw ε γ g x :=
    Measurable.lintegral_kernel (κ := rowKernel ε γ h.measurable_right) (hFm i)
  have hD (i) : 0 ≤ crossDefect ε q γ (EuclideanSpace.basisFun (Fin d) ℝ i) (ρ i) 0 := by
    rw [(crossDefect_eq hβ hγ q i (hρ i)).2]; exact integral_nonneg fun y => sq_nonneg _
  have h6 : crossEntropy ε ρ q γ ≤ ENNReal.ofReal (1 / 2) * ∑ i, ENNReal.ofReal (ε.1 * ρ i) *
      ENNReal.ofReal (ε.1⁻¹ ^ 2 * crossDefect ε q γ (EuclideanSpace.basisFun (Fin d) ℝ i) (ρ i) 0) := by
    rw [h1]
    refine (lintegral_mono_ae h2).trans_eq ?_
    rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun i _ => (hκ i).const_mul _),
      lintegral_finsetSum _ fun i _ => (hκ i).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lintegral_const_mul _ (hκ i), h5]
  refine (mul_le_mul_right h6 _).trans_eq ?_
  have h7 (i) : 0 ≤ ε.1 * ρ i * (ε.1⁻¹ ^ 2 * crossDefect ε q γ (EuclideanSpace.basisFun (Fin d) ℝ i) (ρ i) 0) :=
    mul_nonneg (mul_pos hε (hρ i).1).le (mul_nonneg (by positivity) (hD i))
  simp only [← ENNReal.ofReal_mul (mul_pos hε (hρ _).1).le]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => h7 i, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul hε.le]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

end row
end SGF
