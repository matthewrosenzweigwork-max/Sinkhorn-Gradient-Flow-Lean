module
public import SinkhornGradientFlow.Flow.TimeIntegralFunctional
public import SinkhornGradientFlow.Flow.GaussianConcave
public import SinkhornGradientFlow.Flow.Realize
public import SinkhornGradientFlow.GaussianTarget.GaussianMean

/-! # The time integral of the divergence: the bounds of the entropy functional

N100b (manuscript lines 4433–4453) and N099, (coercive) (lines 4402–4408). -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF
variable {d : ℕ} {ε : Coeff} {β ρ : Fin d → ℝ} {γ : PTwo (E d)}

/-- the potential of a diagonal Gaussian target is `1/βs`-convex -/
theorem isStronglyLogConcave_diagonal (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β)) (hβ : ∀ i, 0 < β i)
    {βs : ℝ} (hβs : IsGreatest (range β) βs) : IsStronglyLogConcave (1 / βs) γ := by
  refine isStronglyLogConcave_gaussian (Matrix.PosDef.diagonal hβ) hγ fun v => ?_
  have hinv : (Matrix.diagonal β)⁻¹ = Matrix.diagonal fun i => 1 / β i := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; exact mul_one_div_cancel (hβ i).ne'
  rw [hinv, EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : ⟪v i, ((Matrix.toEuclideanLin (Matrix.diagonal fun i => 1 / β i)) v) i⟫ = 1 / β i * v i ^ 2 := by
    simp [Matrix.toEuclideanLin, Matrix.mulVec_diagonal]; ring
  rw [h, Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (hβ i) (hβs.2 (mem_range_self i))) (sq_nonneg _)

/-- the first inequality of N100b: a competitor from an optimal coupling of `q` and `γ` -/
theorem crossEntropy_le_mul_dist_sq (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) {ρs : ℝ} (hρs : IsGreatest (range ρ) ρs) (q : PTwo (E d)) :
    (crossEntropy ε ρ q γ).toReal ≤ ρs / (2 * ε.1) * dist q γ ^ 2 := by
  have hε := ε.2
  have k1 := (crossEntropy_spec (q := q) hγ hρ (r := γ) (by simp)).2.2
  have p0 : payoff ε γ γ = ∫ x, gaussPot ε ρ x ∂γ.meas + ∫ x, gaussPot ε ρ x ∂γ.meas :=
    (payoff_spec ε γ γ).1 _ _ (isDualPair_gaussPot hγ hρ)
  obtain ⟨π, hP, X, W, hπ, hX, hW, hlX, hlW, hd⟩ := exists_isCoupling_norm_eq_dist q γ
  have hs := inner_condMeanLp_le_payoff_sub ε γ W X
  rw [hlX, hlW] at hs
  have hN := coeFn_condMeanLp ε γ W
  rw [hlW] at hN
  have hiq := hπ.integrable_comp_fst (integrable_gaussPot (ε := ε) (ρ := ρ) q)
  have hig := hπ.integrable_comp_snd (integrable_gaussPot (ε := ε) (ρ := ρ) γ)
  have hin := L2.integrable_inner (𝕜 := ℝ) (X - W) (condMeanLp ε γ W)
  have hsq : Integrable (fun z => ‖(X - W) z‖ ^ 2) π := (Lp.memLp (X - W)).integrable_norm_pow two_ne_zero
  have hd2 : dist q γ ^ 2 = ∫ z, ‖(X - W) z‖ ^ 2 ∂π := by
    rw [← hd, ← real_inner_self_eq_norm_sq, L2.inner_def]; simp only [real_inner_self_eq_norm_sq]
  have hle : ∫ z, (gaussPot ε ρ z.1 - gaussPot ε ρ z.2 - ⟪(X - W) z, condMeanLp ε γ W z⟫) ∂π ≤
      ∫ z, ρs / 2 * ‖(X - W) z‖ ^ 2 ∂π := by
    refine integral_mono_ae ((hiq.sub hig).sub hin) (hsq.const_mul _) ?_
    filter_upwards [Lp.coeFn_sub X W, hX, hW, hN] with z h1 h2 h3 h4
    simp only
    rw [h1, Pi.sub_apply, h4, h2, h3, condMean_gaussian hγ hρ]
    simp only [gaussPot, scalePoint, PiLp.inner_apply, EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs,
      sq_abs, Finset.mul_sum]
    rw [show ∀ a b c e : ℝ, a / 2 + c - (b / 2 + c) - e = (a - b) / 2 - e from fun a b c e => by ring,
      ← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h5 := mul_le_mul_of_nonneg_right (hρs.2 (mem_range_self i)) (sq_nonneg (z.1 i - z.2 i))
    have h6 : ⟪z.1 i - z.2 i, ρ i * z.2 i⟫ = (z.1 i - z.2 i) * (ρ i * z.2 i) := by simp [mul_comm]
    rw [h6]
    linarith
  have hi12 : Integrable (fun z : E d × E d => gaussPot ε ρ z.1 - gaussPot ε ρ z.2) π := hiq.sub hig
  rw [integral_sub hi12 hin, integral_sub hiq hig, integral_const_mul, ← hd2, ← L2.inner_def,
    hπ.integral_comp_fst (integrable_gaussPot q).1, hπ.integral_comp_snd (integrable_gaussPot γ).1] at hle
  simp only [InformationTheory.klDiv_self, ENNReal.toReal_zero, mul_zero, zero_add] at k1
  have h7 : ε.1 * (crossEntropy ε ρ q γ).toReal ≤ ρs / 2 * dist q γ ^ 2 := by linarith
  rw [← mul_le_mul_iff_right₀ hε]
  refine h7.trans_eq ?_
  field_simp

theorem crossEntropy_le_dist_sq (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) {βs ρs : ℝ} (hβs : IsGreatest (range β) βs) (hρs : IsGreatest (range ρ) ρs)
    (q : PTwo (E d)) :
    (crossEntropy ε ρ q γ).toReal ≤ ρs / (2 * ε.1) * dist q γ ^ 2 ∧
    ENNReal.ofReal (dist q γ ^ 2) ≤ ENNReal.ofReal (2 * βs) * InformationTheory.klDiv q.meas γ.meas := by
  have hβ : ∀ i, 0 < β i := fun i => (hρ i).var_pos
  have hβs0 : 0 < βs := by obtain ⟨i, rfl⟩ := hβs.1; exact hβ i
  refine ⟨crossEntropy_le_mul_dist_sq hγ hρ hρs q, ?_⟩
  have h := (isStronglyLogConcave_diagonal hγ hβ hβs).ofReal_dist_sq_le (one_div_pos.2 hβs0) q
  rwa [div_div_eq_mul_div, div_one] at h

theorem entFunctional_coercive (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) {βs ρs : ℝ} (hβs : IsGreatest (range β) βs) (hρs : IsGreatest (range ρ) ρs)
    {q : PTwo (E d)} (hKL : InformationTheory.klDiv q.meas γ.meas ≠ ⊤) :
    ε.1 / 2 * (InformationTheory.klDiv q.meas γ.meas).toReal ≤ entFunctional ε ρ γ q - entFunctional ε ρ γ γ ∧
    entFunctional ε ρ γ q - entFunctional ε ρ γ γ ≤
      (ε.1 + ρs * βs) * (InformationTheory.klDiv q.meas γ.meas).toReal
  := by
  have hβ : ∀ i, 0 < β i := fun i => (hρ i).var_pos
  have h1 := (entFunctional_split hγ hρ hKL).2
  have h2 := two_mul_selfExcess_eq hγ hρ hKL
  have h3 := selfExcess_nonneg hβ hρ q
  obtain ⟨h4, h5⟩ := crossEntropy_le_dist_sq hγ hρ hβs hρs q
  have hε := ε.2
  have k1 : 0 ≤ (crossEntropy ε ρ q γ).toReal := ENNReal.toReal_nonneg
  have k2 : 0 ≤ (crossEntropy ε ρ q q).toReal := ENNReal.toReal_nonneg
  obtain ⟨i, rfl⟩ := hβs.1
  obtain ⟨j, rfl⟩ := hρs.1
  have h6 : dist q γ ^ 2 ≤ 2 * β i * (InformationTheory.klDiv q.meas γ.meas).toReal := by
    rw [← ENNReal.ofReal_toReal hKL, ← ENNReal.ofReal_mul (by linarith [hβ i])] at h5
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith [hβ i]) ENNReal.toReal_nonneg)).1 h5
  have h7 : ε.1 * (crossEntropy ε ρ q γ).toReal ≤ ρ j * β i * (InformationTheory.klDiv q.meas γ.meas).toReal := by
    calc _ ≤ ε.1 * (ρ j / (2 * ε.1) * (2 * β i * (InformationTheory.klDiv q.meas γ.meas).toReal)) :=
          mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h6
            (div_nonneg (hρ j).pos.le (by linarith)))) hε.le
      _ = _ := by field_simp
  rw [h1]
  constructor
  · nlinarith [mul_nonneg hε.le k1, mul_nonneg hε.le k2]
  · nlinarith [mul_nonneg hε.le h3]

end SGF
