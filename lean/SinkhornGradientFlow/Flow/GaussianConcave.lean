module
public import SinkhornGradientFlow.Flow.GaussianEntropy
public import SinkhornGradientFlow.Flow.IsometryFlow

/-! # Gaussian targets are strongly log-concave -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {d : ℕ} {b : E d} {S : Matrix (Fin d) (Fin d) ℝ} {γ q : PTwo (E d)}

theorem contDiff_gaussLog {n : ℕ∞ω} : ContDiff ℝ n (gaussLog b S) := by
  have : ContDiff ℝ n (S⁻¹.toEuclideanLin.toContinuousLinearMap) := ContinuousLinearMap.contDiff _
  exact contDiff_const.sub (((contDiff_id.sub contDiff_const).inner ℝ
    (this.comp (contDiff_id.sub contDiff_const))).div_const _)

theorem hasPotential_gaussLog (hS : S.PosDef) (hγ : γ.meas = multivariateGaussian b S) :
    HasPotential γ fun x => -gaussLog b S x := by
  have h := gaussian_eq_withDensity hS hγ
  have h1 : ∫⁻ x, ENNReal.ofReal (Real.exp (gaussLog b S x)) = 1 := by
    have : γ.meas univ = 1 := measure_univ
    rwa [h, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at this
  have h2 : ∫ x, Real.exp (gaussLog b S x) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (Real.exp_pos _).le)
      continuous_gaussLog.measurable.exp.aestronglyMeasurable, h1, ENNReal.toReal_one]
  rw [HasPotential, h, Measure.tilted]
  simp only [neg_neg, h2, div_one]

/-- the Hessian of the potential of `N(b,S)` is `S⁻¹` -/
theorem hessian_gaussLog (x v : E d) :
    iteratedFDeriv ℝ 2 (fun x => -gaussLog b S x) x ![v, v] = ⟪v, S⁻¹.toEuclideanLin v⟫ := by
  set L : E d →L[ℝ] E d := S⁻¹.toEuclideanLin.toContinuousLinearMap with hL
  have hLe (y : E d) : S⁻¹.toEuclideanLin y = L y := rfl
  set c := Real.log ((2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2))
  set f : E d → ℝ := fun x => -gaussLog b S x with hf
  have hs (x : E d) : HasFDerivAt (fun x : E d => x - b) (ContinuousLinearMap.id ℝ (E d)) x :=
    (hasFDerivAt_id x).sub_const b
  -- the first derivative
  have h1 (y w : E d) : fderiv ℝ f y w = (⟪L (y - b), w⟫ + ⟪y - b, L w⟫) / 2 := by
    have h2 := (((hs y).inner ℝ (L.hasFDerivAt.comp y (hs y))).const_mul (2⁻¹ : ℝ)).sub_const c
    have h3 : f = fun x => 2⁻¹ * ⟪x - b, (L ∘ fun x => x - b) x⟫ - c := funext fun x => by
      simp only [hf, gaussLog, hLe, Function.comp_apply]
      ring
    rw [h3, h2.fderiv]
    simp [real_inner_comm]
    ring
  have hC : ContDiff ℝ 2 f := contDiff_gaussLog.neg
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hC.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) x
  have h4 : fderiv ℝ (fun y => fderiv ℝ f y v) x v = fderiv ℝ (fderiv ℝ f) x v v := by
    rw [fderiv_clm_apply hd (differentiableAt_const v)]; simp
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← h4, funext fun y => h1 y v]
  have h5 := (((L.hasFDerivAt.comp x (hs x)).inner ℝ (hasFDerivAt_const v x)).add
    ((hs x).inner ℝ (hasFDerivAt_const (L v) x))).const_mul (2⁻¹ : ℝ)
  have h6 : (fun y => (⟪L (y - b), v⟫ + ⟪y - b, L v⟫) / 2) = fun y => 2⁻¹ * ((fun y => ⟪(L ∘ fun x => x - b) y, v⟫) +
      fun y => ⟪y - b, L v⟫) y := funext fun y => by
    simp only [Function.comp_apply, Pi.add_apply]; ring
  rw [h6, h5.fderiv, hLe]
  simp [real_inner_comm]
  ring

theorem inner_inv_pos (hS : S.PosDef) {v : E d} (hv : v ≠ 0) : 0 < ⟪v, S⁻¹.toEuclideanLin v⟫ := by
  have h := hS.inv.dotProduct_mulVec_pos (x := WithLp.ofLp v) (fun h => hv (by ext i; exact congrFun h i))
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  exact h

theorem isStronglyLogConcave_gaussian (hS : S.PosDef) (hγ : γ.meas = multivariateGaussian b S) {m : ℝ}
    (hm : ∀ v : E d, m * ‖v‖ ^ 2 ≤ ⟪v, S⁻¹.toEuclideanLin v⟫) : IsStronglyLogConcave m γ :=
  ⟨_, contDiff_gaussLog.neg, fun x v => by rw [hessian_gaussLog]; exact hm v, hasPotential_gaussLog hS hγ⟩

/-- **a nondegenerate Gaussian law is strongly log-concave** -/
theorem exists_isStronglyLogConcave_gaussian (hS : S.PosDef) (hγ : γ.meas = multivariateGaussian b S) :
    ∃ m > 0, IsStronglyLogConcave m γ := by
  have hc : Continuous fun v : E d => ⟪v, S⁻¹.toEuclideanLin v⟫ := by
    have : Continuous S⁻¹.toEuclideanLin := LinearMap.continuous_of_finiteDimensional _
    fun_prop
  obtain ⟨m, hm, hmv⟩ : ∃ m > 0, ∀ v : E d, m * ‖v‖ ^ 2 ≤ ⟪v, S⁻¹.toEuclideanLin v⟫ := by
    rcases (Metric.sphere (0 : E d) 1).eq_empty_or_nonempty with h0 | hne
    · refine ⟨1, one_pos, fun v => ?_⟩
      have : v = 0 := by
        by_contra hv
        have : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E d) 1 := by simp [norm_smul, norm_ne_zero_iff.2 hv]
        rw [h0] at this; exact this
      simp [this]
    · obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : E d) 1).exists_isMinOn hne hc.continuousOn
      have hu0 : u ≠ 0 := by rintro rfl; simp at hu
      refine ⟨_, inner_inv_pos hS hu0, fun v => ?_⟩
      by_cases hv : v = 0
      · simp [hv]
      have hn := norm_pos_iff.2 hv
      have h1 : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E d) 1 := by simp [norm_smul, hn.ne']
      have h2 : ⟪u, S⁻¹.toEuclideanLin u⟫ ≤ ⟪‖v‖⁻¹ • v, S⁻¹.toEuclideanLin (‖v‖⁻¹ • v)⟫ := hmin h1
      rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at h2
      calc _ ≤ ‖v‖⁻¹ * (‖v‖⁻¹ * ⟪v, S⁻¹.toEuclideanLin v⟫) * ‖v‖ ^ 2 := by gcongr
        _ = _ := by field_simp
  exact ⟨m, hm, isStronglyLogConcave_gaussian hS hγ hmv⟩

end SGF
