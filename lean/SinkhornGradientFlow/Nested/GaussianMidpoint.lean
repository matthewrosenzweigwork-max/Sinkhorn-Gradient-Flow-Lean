module
public import Mathlib
public import SinkhornGradientFlow.GaussianTarget.GaussianMean
public import SinkhornGradientFlow.GaussianTarget.SelfEntropy
public import SinkhornGradientFlow.GaussianTarget.SelfExcess
public import SinkhornGradientFlow.GaussianTarget.GaussianComparison
public import SinkhornGradientFlow.GaussianTarget.CrossSobolev
public import SinkhornGradientFlow.GaussianTarget.CrossSquare
public import SinkhornGradientFlow.GaussianTarget.Optimality

/-! # N079: the case `q = γ` -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set InformationTheory SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {d : ℕ} {ε : Coeff} {β ρ : Fin d → ℝ} {γ : PTwo (E d)} {q : PTwo (E d)} {f : E d → ℝ}

theorem bridgeWeight_gaussian : bridgeWeight ε ρ γ (gaussPot ε ρ) = γ.meas := by
  simp [bridgeWeight]
theorem bridgeMass_gaussian (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) (z : E d) : bridgeMass ε β ρ γ (gaussPot ε ρ) z = 1 := by
  unfold bridgeMass
  rw [bridgeWeight_gaussian, hγ, ← setLIntegral_univ, ← withDensity_apply _ .univ, ← halfRow_eq hρ z]
  exact measure_univ
theorem isGaussian_optimalPlan (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) : IsGaussian (optimalPlan ε γ γ) ∧
      IsGaussian ((midSpace ε γ).map fun w => (w.1.1, smoothMidpoint ε w)) := by
  have g1 : IsGaussian γ.meas := hγ ▸ inferInstance
  let L : E d →L[ℝ] E d := LinearMap.toContinuousLinearMap
    { toFun := scalePoint ρ
      map_add' := fun x y => by ext i; simp [scalePoint, mul_add]
      map_smul' := fun c x => by ext i; simp [scalePoint]; ring }
  let T : (E d × E d) →L[ℝ] (E d × E d) := (ContinuousLinearMap.fst ℝ _ _).prod
    (L.comp (ContinuousLinearMap.fst ℝ _ _) + ContinuousLinearMap.snd ℝ _ _)
  let N : Measure (E d) := multivariateGaussian 0 (Matrix.diagonal fun i => ε.1 * ρ i)
  have k1 (x : E d) : gaussRow ε ρ x = N.map fun y => L x + y := by
    change multivariateGaussian (scalePoint ρ x) _ = _
    simp only [N, multivariateGaussian]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext y; simp [L]
  have k2 : optimalPlan ε γ γ = (γ.meas.prod N).map T := by
    rw [optimalPlan_gaussian hγ hρ]
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    rw [Measure.lintegral_compProd hF, lintegral_map hF T.continuous.measurable,
      lintegral_prod (fun a => F (T a)) (hF.comp T.continuous.measurable).aemeasurable]
    refine lintegral_congr fun x => ?_
    rw [gaussRowKernel_apply, k1, lintegral_map (by fun_prop) (by fun_prop)]; rfl
  have g2 : IsGaussian (optimalPlan ε γ γ) := k2 ▸ inferInstance
  refine ⟨g2, ?_⟩
  let T' : ((E d × E d) × E d) →L[ℝ] (E d × E d) := ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((2⁻¹ : ℝ) • ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _) +
      (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _) + √ε.1 • ContinuousLinearMap.snd ℝ _ _))
  have : IsGaussian (midSpace ε γ) := by unfold midSpace; infer_instance
  exact (inferInstance : IsGaussian ((midSpace ε γ).map T'))
theorem gaussian_midpoint (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) :
    (∀ i, ∫ z, z.1 i * z.2 i ∂optimalPlan ε γ γ = ρ i * β i ∧
      ∫ w, w.1.1 i * smoothMidpoint ε w i ∂midSpace ε γ = (1 + ρ i) / 2 * β i ∧
      ∫ w, smoothMidpoint ε w i ^ 2 ∂midSpace ε γ = (1 + ρ i) ^ 2 / (4 * ρ i) * β i) ∧
    (midSpace ε γ).map (midM ε ρ) = γ.meas ∧
    (∀ i, midMean ε γ (EuclideanSpace.basisFun (Fin d) ℝ i) =ᵐ[midSpace ε γ] fun w => √(ρ i) * midM ε ρ w i) ∧
    (∀ i w, √(ρ i) * midM ε ρ w i = 2 * ρ i / (1 + ρ i) * smoothMidpoint ε w i) ∧
    ∀ i y, condMean ε γ γ y i = ρ i * y i := by
  have hβ : ∀ i, 0 < β i := fun i => (hρ i).var_pos
  have h := isDualPair_gaussPot hγ hρ
  have hc : ∀ i y, condMean ε γ γ y i = ρ i * y i := fun i y => by rw [condMean_gaussian hγ hρ y]; rfl
  have m1 : ∀ i, ∫ z, z.1 i * z.2 i ∂optimalPlan ε γ γ = ρ i * β i := fun i => by
    have := integral_mul_snd_optimalPlan ε γ γ (memLp_coord γ i) (EuclideanSpace.basisFun (Fin d) ℝ i)
    simp only [inner_basisFun, hc] at this
    rw [this, ← integral_coord_sq hβ hγ i, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by ring)
  refine ⟨fun i => ⟨m1 i, ?_, ?_⟩, ?_, fun i => ?_, fun i w => ?_, hc⟩
  · have := integral_midX_mul_midZ γ ε (EuclideanSpace.basisFun (Fin d) ℝ i)
    simp only [inner_basisFun] at this
    rw [this, integral_coord_sq hβ hγ i, m1 i]; ring
  · have := integral_midZ_sq γ ε (EuclideanSpace.basisFun (Fin d) ℝ i)
    simp only [inner_basisFun] at this
    have h0 := (hρ i).pos
    have h1 := (hρ i).eq
    rw [this, integral_coord_sq hβ hγ i, m1 i, (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i]
    field_simp
    linear_combination (-2 : ℝ) * h1
  · rw [h.map_midM_eq hρ hγ]
    simp [bridgeMass_gaussian hγ hρ]
  · filter_upwards [h.midMean_eq hρ hγ i] with w hw
    rw [hw]
    have e1 : bridgeRow ε β ρ γ (gaussPot ε ρ) (midM ε ρ w) =
        multivariateGaussian (scalePoint (fun i => √(ρ i)) (midM ε ρ w)) (Matrix.diagonal fun i => β i * (1 - ρ i)) := by
      rw [bridgeRow, Kernel.withDensity_apply _ measurable_bridgeRow_density, Kernel.const_apply, bridgeWeight_gaussian,
        halfRow_eq hρ, hγ]
      simp [bridgeMass_gaussian hγ hρ]
    rw [e1]
    have e2 := (IsGaussian.integrable_id (μ := multivariateGaussian (scalePoint (fun i => √(ρ i)) (midM ε ρ w)) (Matrix.diagonal fun i => β i * (1 - ρ i))))
    have e3 := integral_inner (𝕜 := ℝ) e2 (EuclideanSpace.basisFun (Fin d) ℝ i)
    simp only [id, real_inner_comm _ (EuclideanSpace.basisFun (Fin d) ℝ i), inner_basisFun] at e3
    have e4 := integral_id_multivariateGaussian (μ := scalePoint (fun i => √(ρ i)) (midM ε ρ w)) (S := Matrix.diagonal fun i => β i * (1 - ρ i))
    rw [e3]; erw [e4]; rfl
  · have h0 := (hρ i).pos
    change √(ρ i) * (2 * √(ρ i) / (1 + ρ i) * _) = _
    have := Real.mul_self_sqrt h0.le
    field_simp
    linear_combination (smoothMidpoint ε w i) * this

end SGF
