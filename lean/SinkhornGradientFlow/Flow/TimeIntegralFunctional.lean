module
public import SinkhornGradientFlow.Flow.TimeIntegral
public import SinkhornGradientFlow.GaussianTarget.CrossEntropy
public import SinkhornGradientFlow.GaussianTarget.SelfExcess

/-! # The time integral of the divergence: the entropy functional

N097 (manuscript lines 4389–4393), N098 (lines 4394–4400), N100 (lines 4416–4424) and N100a (lines 4425–4426). -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF
variable {d : ℕ} {ε : Coeff} {β ρ : Fin d → ℝ} {γ : PTwo (E d)}
def entFunctional (ε : Coeff) (ρ : Fin d → ℝ) (γ q : PTwo (E d)) : ℝ :=
  ε.1 * negEntropy q.meas + 2⁻¹ * ∑ i, aCoeff (ρ i) * ∫ x, x i ^ 2 ∂q.meas - payoff ε q γ - payoff ε q q / 2
theorem IsFlow.integral_defect (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) {q : ℝ → PTwo (E d)} (hq : IsFlow (fun _ => ε) γ q)
    (hKL : InformationTheory.klDiv (q 0).meas γ.meas ≠ ⊤) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t => defect ε (q t) γ (EuclideanSpace.basisFun (Fin d) ℝ) ρ 0) volume 0 T ∧
    ∫ t in (0 : ℝ)..T, defect ε (q t) γ (EuclideanSpace.basisFun (Fin d) ℝ) ρ 0 =
      (∫ t in (0 : ℝ)..T, (∑ i, β i - ∫ x, ‖x‖ ^ 2 ∂(q t).meas)) -
        2⁻¹ * ∑ i, aCoeff (ρ i) * (∫ x, x i ^ 2 ∂(q T).meas - ∫ x, x i ^ 2 ∂(q 0).meas) ∧
    ∫ t in (0 : ℝ)..T, defect ε (q t) γ (EuclideanSpace.basisFun (Fin d) ℝ) ρ 0 =
      entFunctional ε ρ γ (q 0) - entFunctional ε ρ γ (q T)
  := by
  have hβ : ∀ i, 0 < β i := fun i => (hρ i).var_pos
  have hS : (Matrix.diagonal β).PosDef := Matrix.PosDef.diagonal hβ
  have hp : HasGaussianMoment γ.meas := by
    rw [hγ]
    obtain ⟨C, hC, hi⟩ := IsGaussian.exists_integrable_exp_sq (multivariateGaussian (0 : E d) (Matrix.diagonal β))
    exact ⟨C, hC, hi⟩
  have hd (t : ℝ) (ht : t ≥ 0) := hq.hasDerivWithinAt_weighted_moment hγ hρ ht
  have i2 := hq.intervalIntegrable_sq hT
  have i3 : IntervalIntegrable (fun _ : ℝ => ∑ i, β i) volume 0 T := intervalIntegrable_const
  have i1 : IntervalIntegrable (fun t => defect ε (q t) γ (EuclideanSpace.basisFun (Fin d) ℝ) ρ 0) volume 0 T := by
    obtain ⟨Ω₁, _, P₁, _, X, hX, h⟩ := hq
    have hc : ContinuousOn X (Ici 0) := fun s hs => (hX.hasDerivWithinAt continuous_const hs).continuousWithinAt
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hT]
    exact (((continuous_defect_lawOf hγ hρ).comp_continuousOn hc).mono Icc_subset_Ici_self).congr fun s hs => by
      simp only [Function.comp, h s hs.1]
  have k := ftc_Ici hd hT ((i3.sub i2).sub i1)
  rw [intervalIntegral.integral_sub (i3.sub i2) i1] at k
  have m : 2⁻¹ * ∑ i, aCoeff (ρ i) * (∫ x, x i ^ 2 ∂(q T).meas - ∫ x, x i ^ 2 ∂(q 0).meas) =
      2⁻¹ * ∑ i, aCoeff (ρ i) * ∫ x, x i ^ 2 ∂(q T).meas - 2⁻¹ * ∑ i, aCoeff (ρ i) * ∫ x, x i ^ 2 ∂(q 0).meas := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]; simp only [mul_sub]
  have first := (sub_eq_iff_eq_add.1 k)
  have second := hq.entropy_second_moments (ε := ε) hp hS hγ hKL hT
  have tr : ∫ y, ‖y‖ ^ 2 ∂γ.meas = ∑ i, β i := by
    rw [← Finset.sum_congr rfl fun i _ => integral_coord_sq hβ hγ i,
      ← integral_finsetSum _ fun i _ => (memLp_coord γ i).integrable_sq]
    exact integral_congr_ae (ae_of_all _ fun x => by simp [EuclideanSpace.norm_sq_eq])
  rw [tr, intervalIntegral.integral_sub i2 i3] at second
  rw [intervalIntegral.integral_sub i3 i2] at first
  refine ⟨i1, ?_, ?_⟩
  · rw [m, intervalIntegral.integral_sub i3 i2]; linarith
  · unfold entFunctional; linarith

theorem integral_gaussLog_diagonal (hβ : ∀ i, 0 < β i) :
    ∃ c : ℝ, ∀ q : PTwo (E d), ∫ x, gaussLog 0 (Matrix.diagonal β) x ∂q.meas = c - 2⁻¹ * ∑ i, 1 / β i * ∫ x, x i ^ 2 ∂q.meas := by
  refine ⟨Real.log ((2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * (Matrix.diagonal β).det ^ (-(1 : ℝ) / 2)), fun q => ?_⟩
  have e (x : E d) : gaussLog 0 (Matrix.diagonal β) x =
      Real.log ((2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * (Matrix.diagonal β).det ^ (-(1 : ℝ) / 2)) -
        2⁻¹ * ∑ i, 1 / β i * x i ^ 2 := by
    have hinv : (Matrix.diagonal β)⁻¹ = Matrix.diagonal fun i => 1 / β i := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext i; exact mul_one_div_cancel (hβ i).ne'
    unfold gaussLog
    rw [hinv, sub_zero, PiLp.inner_apply, div_eq_inv_mul]
    have h (i : Fin d) : ⟪x i, ((Matrix.toEuclideanLin (Matrix.diagonal fun i => 1 / β i)) x) i⟫ = 1 / β i * x i ^ 2 := by
      simp [Matrix.toEuclideanLin, Matrix.mulVec_diagonal]; ring
    simp only [h]; ring
  have hi (i : Fin d) : Integrable (fun x : E d => 1 / β i * x i ^ 2) q.meas := (memLp_coord q i).integrable_sq.const_mul _
  simp only [e]
  rw [integral_sub (integrable_const _) ((integrable_finsetSum _ fun i _ => hi i).const_mul _), integral_const_mul,
    integral_finsetSum _ fun i _ => hi i]
  simp [integral_const_mul]

theorem entFunctional_split (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) {q : PTwo (E d)} (hKL : InformationTheory.klDiv q.meas γ.meas ≠ ⊤) :
    entFunctional ε ρ γ q - entFunctional ε ρ γ γ = ε.1 * (negEntropy q.meas - negEntropy γ.meas) +
      ε.1 / 2 * ∑ i, 1 / β i * (∫ x, x i ^ 2 ∂q.meas - ∫ x, x i ^ 2 ∂γ.meas) +
        ε.1 * ((crossEntropy ε ρ q γ).toReal - selfExcess ε ρ q) ∧
    entFunctional ε ρ γ q - entFunctional ε ρ γ γ = ε.1 * ((InformationTheory.klDiv q.meas γ.meas).toReal +
      (crossEntropy ε ρ q γ).toReal - selfExcess ε ρ q)
  := by
  have hβ : ∀ i, 0 < β i := fun i => (hρ i).var_pos
  have hS : (Matrix.diagonal β).PosDef := Matrix.PosDef.diagonal hβ
  have hγγ : InformationTheory.klDiv γ.meas γ.meas ≠ ⊤ := by simp
  obtain ⟨c, hc⟩ := integral_gaussLog_diagonal (β := β) hβ
  have k1 := (crossEntropy_spec (q := q) hγ hρ hγγ).2.2
  have a1 := (klDiv_gaussian_ne_top_iff (q := q) hS hγ).1 hKL
  have a2 := (klDiv_gaussian_ne_top_iff (q := γ) hS hγ).1 hγγ
  have k2 := toReal_klDiv_gaussian (q := q) hS hγ a1.1 a1.2
  have k3 := toReal_klDiv_gaussian (q := γ) hS hγ a2.1 a2.2
  rw [hc] at k2 k3
  simp only [InformationTheory.klDiv_self, ENNReal.toReal_zero, mul_zero, zero_add] at k1 k3
  have s0 := sinkhornDiv_split hγ hρ γ
  have b (r : PTwo (E d)) : ∫ x, gaussPot ε ρ x ∂r.meas =
      2⁻¹ * ∑ i, ρ i * ∫ x, x i ^ 2 ∂r.meas + ε.1 / 4 * ∑ i, Real.log (1 - ρ i ^ 2) := by
    have hi (i : Fin d) : Integrable (fun x : E d => ρ i * x i ^ 2) r.meas := (memLp_coord r i).integrable_sq.const_mul _
    unfold gaussPot
    rw [integral_add ((integrable_finsetSum _ fun i _ => hi i).div_const _) (integrable_const _), integral_div,
      integral_finsetSum _ fun i _ => hi i]
    simp [integral_const_mul]; ring
  have p0 : payoff ε γ γ = 2 * ∫ x, gaussPot ε ρ x ∂γ.meas := by
    rw [(payoff_spec ε γ γ).1 _ _ (isDualPair_gaussPot hγ hρ)]; ring
  have e2 (r : PTwo (E d)) : 2⁻¹ * ∑ i, aCoeff (ρ i) * ∫ x, x i ^ 2 ∂r.meas =
      ∑ i, ρ i * ∫ x, x i ^ 2 ∂r.meas + ε.1 / 2 * ∑ i, 1 / β i * ∫ x, x i ^ 2 ∂r.meas := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (hρ i).inv_sub
    unfold aCoeff
    rw [show (ρ i)⁻¹ = ρ i + ε.1 / β i by linarith]; ring
  have se : ε.1 * selfExcess ε ρ q = payoff ε q q / 2 - ∫ x, gaussPot ε ρ x ∂q.meas := by
    unfold selfExcess; rw [mul_inv_cancel_left₀ ε.2.ne']
  have m (F G : Fin d → ℝ) : ∑ i, 1 / β i * (F i - G i) = ∑ i, 1 / β i * F i - ∑ i, 1 / β i * G i := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have first : entFunctional ε ρ γ q - entFunctional ε ρ γ γ = ε.1 * (negEntropy q.meas - negEntropy γ.meas) +
      ε.1 / 2 * ∑ i, 1 / β i * (∫ x, x i ^ 2 ∂q.meas - ∫ x, x i ^ 2 ∂γ.meas) +
        ε.1 * ((crossEntropy ε ρ q γ).toReal - selfExcess ε ρ q) := by
    unfold entFunctional
    rw [m, e2, e2]
    have b1 := b q; have b2 := b γ
    linear_combination (-1) * k1 + se + (3/2) * p0 - 2 * b1 + 2 * b2
  refine ⟨first, first.trans ?_⟩
  rw [m, k2]
  linear_combination ε.1 * k3

theorem two_mul_selfExcess_eq (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) {q : PTwo (E d)} (hKL : InformationTheory.klDiv q.meas γ.meas ≠ ⊤) :
    2 * selfExcess ε ρ q = (InformationTheory.klDiv q.meas γ.meas).toReal - (crossEntropy ε ρ q q).toReal
  := by
  have h1 := (crossEntropy_spec (q := q) hγ hρ hKL).2.2
  have h2 : ε.1 ≠ 0 := ε.2.ne'
  unfold selfExcess
  field_simp
  linarith

end SGF
