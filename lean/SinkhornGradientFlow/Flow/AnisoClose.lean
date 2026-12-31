module
public import SinkhornGradientFlow.Defs.Shared
import SinkhornGradientFlow.Foundation.WassersteinDistance

/-! # A Gaussian with one larger variance

Manuscript, l. 8810–8814: the Gaussian with covariance `diag(1+η, 1, …, 1)` is the image of the standard one under the scaling of one
coordinate, which gives the bound of the distance. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.StartText
variable {d : ℕ}

/-- the coordinatewise scaling of the standard Gaussian -/
theorem map_scale_stdGaussian (c : Fin d → ℝ) :
    (stdGaussian (E d)).map (fun x => (WithLp.toLp 2 fun i => c i * x i : E d)) = multivariateGaussian 0 (Matrix.diagonal fun i => c i ^ 2) := by
  have hS : (Matrix.diagonal fun i => c i ^ 2).PosSemidef := Matrix.PosSemidef.diagonal fun i => sq_nonneg _
  have hm : Measurable fun x : E d => (WithLp.toLp 2 fun i => c i * x i : E d) := by fun_prop
  have : IsProbabilityMeasure ((stdGaussian (E d)).map fun x => (WithLp.toLp 2 fun i => c i * x i : E d)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have h1 : charFun ((stdGaussian (E d)).map fun x => (WithLp.toLp 2 fun i => c i * x i : E d)) t =
      charFun (stdGaussian (E d)) (WithLp.toLp 2 fun i => c i * t i) := by
    rw [charFun_apply, charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have e : ⟪(WithLp.toLp 2 fun i => c i * x i : E d), t⟫ = ⟪x, (WithLp.toLp 2 fun i => c i * t i : E d)⟫ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [e]
  rw [h1, charFun_stdGaussian, charFun_multivariateGaussian hS]
  congr 1
  have h2 : ‖(WithLp.toLp 2 fun i => c i * t i : E d)‖ ^ 2 = t ⬝ᵥ (Matrix.diagonal fun i => c i ^ 2).mulVec t := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [← h2]
  simp [neg_div]

theorem lintegral_coord_sq_stdGaussian (i : Fin d) : ∫⁻ x : E d, ENNReal.ofReal (x i ^ 2) ∂stdGaussian (E d) = 1 := by
  have hm : MemLp (id : E d → E d) 2 (stdGaussian (E d)) := IsGaussian.memLp_two_id
  have h1 := covarianceBilin_apply hm (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
  rw [covarianceBilin_stdGaussian] at h1
  have h2 : ∀ x : E d, ⟪(EuclideanSpace.single i (1 : ℝ) : E d), x⟫ = x i := fun x => by simp [EuclideanSpace.inner_single_left]
  simp only [id_eq, integral_id_stdGaussian, sub_zero, h2] at h1
  have h4 : innerSL ℝ (EuclideanSpace.single i (1 : ℝ) : E d) (EuclideanSpace.single i 1) = 1 := by
    rw [innerSL_apply_apply, h2]; simp
  rw [h4] at h1
  have hi : Integrable (fun x : E d => x i ^ 2) (stdGaussian (E d)) := by
    have : MemLp (fun x : E d => x i) 2 (stdGaussian (E d)) := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hm
    exact this.integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => sq_nonneg _)]
  simp only [← pow_two] at h1
  rw [← h1, ENNReal.ofReal_one]

/-- **l. 8810–8814**: the Gaussian with covariance `diag(1+η, 1, …, 1)` is within `√(1+η) - 1` of `γ_d` -/
theorem aniso_close {η : ℝ} (hη : 0 ≤ η) (i₀ : Fin d) {γ γ' : PTwo (E d)} (hγ : γ.meas = stdGaussian (E d))
    (hγ' : γ'.meas = multivariateGaussian 0 (Matrix.diagonal fun i => if i = i₀ then 1 + η else 1)) :
    dist γ' γ ≤ √(1 + η) - 1 := by
  set c : Fin d → ℝ := fun i => if i = i₀ then √(1 + η) else 1 with hc
  have h1 : 1 ≤ √(1 + η) := Real.one_le_sqrt.2 (by linarith)
  set T : E d → E d := fun x => WithLp.toLp 2 fun i => c i * x i with hT
  have hTm : Measurable T := by fun_prop
  have e : γ'.meas = γ.meas.map T := by
    rw [hγ, map_scale_stdGaussian, hγ']
    congr 2
    funext i
    simp only [hc]
    split_ifs
    · rw [Real.sq_sqrt (by linarith)]
    · simp
  have mp : MeasurePreserving T γ.meas γ'.meas := ⟨hTm, e.symm⟩
  have h2 := (dist_sq_isLeast γ' γ).2 _ (isCoupling_map_prodMk_of_measurePreserving mp (MeasurePreserving.id _))
  rw [lintegral_map (by fun_prop) (by fun_prop)] at h2
  have h3 : ∀ x : E d, ‖T x - id x‖ₑ ^ 2 = ENNReal.ofReal ((√(1 + η) - 1) ^ 2) * ENNReal.ofReal (x i₀ ^ 2) := fun x => by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity), EuclideanSpace.norm_sq_eq]
    congr 1
    rw [Finset.sum_eq_single i₀]
    · simp only [hT, hc, id_eq, PiLp.sub_apply, ite_true, Real.norm_eq_abs, sq_abs]; ring
    · intro i _ hi
      simp [hT, hc, hi]
    · simp
  simp only [h3] at h2
  rw [lintegral_const_mul _ (by fun_prop), hγ, lintegral_coord_sq_stdGaussian, mul_one, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  exact (pow_le_pow_iff_left₀ dist_nonneg (by linarith) two_ne_zero).1 h2

end SGF.StartText
