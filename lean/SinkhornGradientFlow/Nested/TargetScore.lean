module
public import SinkhornGradientFlow.GaussianTarget.GaussianComparison
public import SinkhornGradientFlow.GaussianTarget.CrossSobolev
public import SinkhornGradientFlow.Strict.TargetBounds
public import SinkhornGradientFlow.Functional.Gaussian
public import SinkhornGradientFlow.Plans.OptimalPlanSpec
public import SinkhornGradientFlow.Nested.TargetMinimiser
public import SinkhornGradientFlow.GaussianTarget.CrossSquare
public import SinkhornGradientFlow.Flow.GaussianEntropy
public import SinkhornGradientFlow.GaussianTarget.SelfSquare

/-! # N114 (static), l. 4989, with its steps, l. 4970–4983 and 5004–5017 -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {d : ℕ} {ε : Coeff} {β ρ : Fin d → ℝ} {γ p : PTwo (E d)} {U : E d → ℝ} {m L : ℝ}

/-- integration by parts against a law with density proportional to `e^{-U}` -/
theorem HasPotential.integral_fderiv {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {p : PTwo V} {U : V → ℝ} (hp : HasPotential p U) (hU : ContDiff ℝ 1 U) {φ : V → ℝ}
    (hφ : ContDiff ℝ 1 φ) (v : V) (h1 : Integrable φ p.meas) (h2 : Integrable (fun y => φ y * fderiv ℝ U y v) p.meas)
    (h3 : Integrable (fun y => fderiv ℝ φ y v) p.meas) :
    ∫ y, fderiv ℝ φ y v ∂p.meas = ∫ y, φ y * fderiv ℝ U y v ∂p.meas := by
  have hI : Integrable fun x => Real.exp (-U x) := by
    by_contra h
    have : IsProbabilityMeasure p.meas := inferInstance
    rw [hp, tilted_of_not_integrable h] at this
    exact absurd this.measure_univ (by simp)
  have hd : Differentiable ℝ U := hU.differentiable (by norm_num)
  have tr : ∀ g : V → ℝ, Integrable g p.meas → Integrable (fun y => Real.exp (-U y) * g y) := fun g hg => by
    have := (integrable_tilted_iff hI g).1 (hp ▸ hg)
    simpa using this
  have e2 : ∀ g : V → ℝ, ∫ y, g y ∂p.meas = (∫ y, Real.exp (-U y) * g y) / ∫ z, Real.exp (-U z) := fun g => by
    rw [hp, integral_tilted, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [smul_eq_mul]; ring
  have hE : ∀ y, fderiv ℝ (fun y => Real.exp (-U y)) y v = -(Real.exp (-U y) * fderiv ℝ U y v) := fun y => by
    have : HasFDerivAt (fun y => Real.exp (-U y)) (Real.exp (-U y) • -fderiv ℝ U y) y := (hd y).hasFDerivAt.neg.exp
    rw [this.fderiv]; simp
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure V)) (v := v)
    (f := φ) (g := fun y => Real.exp (-U y)) ((tr _ h3).congr (ae_of_all _ fun y => by ring))
    ((tr _ h2).neg.congr (ae_of_all _ fun y => by simp only [hE, Pi.neg_apply]; ring))
    ((tr _ h1).congr (ae_of_all _ fun y => by ring))
    (fun y _ => hφ.differentiable (by norm_num) y) (fun y _ => (hd y).neg.exp)
  rw [e2, e2]
  congr 1
  have h' : ∫ y, φ y * fderiv ℝ (fun y => Real.exp (-U y)) y v = -∫ y, Real.exp (-U y) * (φ y * fderiv ℝ U y v) := by
    rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun y => by simp only [hE]; ring)
  rw [h'] at h
  rw [neg_injective h]
  exact integral_congr_ae (ae_of_all _ fun y => by ring)

/-- `ψ = ∇ log (p/γ) = Σ⁻¹y - ∇U(y)`, l. 4970, in an eigenbasis of `Σ = diag(β)` -/
def relScore (β : Fin d → ℝ) (U : E d → ℝ) (y : E d) : E d := WithLp.toLp 2 fun i => (β i)⁻¹ * y i - gradient U y i

/-- `J = ∑ J_i`, `J_i = ∫ ψ_i² dp`, l. 4971 -/
def relFisher (β : Fin d → ℝ) (U : E d → ℝ) (p : PTwo (E d)) : ℝ := ∑ i, ∫ y, relScore β U y i ^ 2 ∂p.meas

theorem relScore_apply (y : E d) (i : Fin d) : relScore β U y i = (β i)⁻¹ * y i - gradient U y i := rfl

theorem gradient_apply (y : E d) (i : Fin d) : gradient U y i = fderiv ℝ U y (EuclideanSpace.basisFun (Fin d) ℝ i) := by
  rw [← inner_basisFun, gradient, InnerProductSpace.toDual_symm_apply]

theorem memLp_gradient_potential (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (q : PTwo (E d)) : MemLp (gradient U) 2 q.meas := by
  obtain ⟨x₀, hx, -⟩ := existsUnique_isMinOn_target hm hU h1
  have hf := target_first_order hm (hm.trans_le hmL) hU h1 h2 hx
  have cf : Continuous (gradient U) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp (hU.continuous_fderiv (by norm_num))
  have k : MemLp (fun y : E d => L * ‖y - x₀‖) 2 q.meas := (q.memLp_id.sub (memLp_const x₀)).norm.const_mul L
  refine k.mono' cf.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [gradient, LinearIsometryEquiv.norm_map]
  exact (hf y).2.2.2

theorem memLp_relScore (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (q : PTwo (E d)) (i : Fin d) : MemLp (fun y => relScore β U y i) 2 q.meas := by
  have h := (memLp_gradient_potential hm hmL hU h1 h2 q).inner_const (𝕜 := ℝ) (EuclideanSpace.basisFun (Fin d) ℝ i)
  simp only [inner_basisFun] at h
  exact ((memLp_coord q i).const_mul _).sub h

/-- `p = e^v γ` with `∇v = ψ`, and `KL(p|γ) < ∞`, l. 4970–4975 -/
theorem exists_relative_potential (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hp : HasPotential p U) (hβ : ∀ i, 0 < β i) (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β)) :
    (∃ v : E d → ℝ, ContDiff ℝ 2 v ∧ (∀ y, HasGradientAt v (relScore β U y) y) ∧
      p.meas = γ.meas.withDensity fun y => ENNReal.ofReal (Real.exp (v y))) ∧
    MemLp (relScore β U) 2 p.meas ∧ klDiv p.meas γ.meas ≠ ⊤ := by
  have hS : (Matrix.diagonal β).PosDef := Matrix.PosDef.diagonal hβ
  have hI := (target_moments hm hU h1).1
  have hZ : 0 < ∫ z, Real.exp (-U z) := integral_exp_pos hI
  have hd : Differentiable ℝ U := hU.differentiable (by norm_num)
  set c := Real.log ((2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * (Matrix.diagonal β).det ^ (-(1 : ℝ) / 2)) with hc
  have eg (x : E d) : gaussLog 0 (Matrix.diagonal β) x = c - 2⁻¹ * ∑ i, (β i)⁻¹ * x i ^ 2 := by
    have hinv : (Matrix.diagonal β)⁻¹ = Matrix.diagonal fun i => (β i)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext i; exact mul_inv_cancel₀ (hβ i).ne'
    unfold gaussLog
    rw [hinv, sub_zero, PiLp.inner_apply]
    have h (i : Fin d) : ⟪x i, ((Matrix.toEuclideanLin (Matrix.diagonal fun i => (β i)⁻¹)) x) i⟫ = (β i)⁻¹ * x i ^ 2 := by
      simp [Matrix.toEuclideanLin, Matrix.mulVec_diagonal]; ring
    simp only [h, ← hc]; ring
  set v : E d → ℝ := fun y => -U y - Real.log (∫ z, Real.exp (-U z)) - (c - 2⁻¹ * ∑ i, (β i)⁻¹ * y i ^ 2) with hv
  have hvc : ContDiff ℝ 2 v := by rw [hv]; fun_prop
  have hpv : p.meas = γ.meas.withDensity fun y => ENNReal.ofReal (Real.exp (v y)) := by
    rw [gaussian_eq_withDensity hS hγ, ← withDensity_mul _ (continuous_gaussLog.rexp.measurable.ennreal_ofReal)
      (hvc.continuous.rexp.measurable.ennreal_ofReal)]
    rw [hp, Measure.tilted]
    congr 1; funext y
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, eg, hv]
    congr 1
    rw [show c - 2⁻¹ * ∑ i, (β i)⁻¹ * y i ^ 2 + (-U y - Real.log (∫ z, Real.exp (-U z)) - (c - 2⁻¹ * ∑ i, (β i)⁻¹ * y i ^ 2)) =
      -U y - Real.log (∫ z, Real.exp (-U z)) by ring, Real.exp_sub, Real.exp_log hZ]
  have hs : MemLp (relScore β U) 2 p.meas := by
    have : relScore β U = fun y => ∑ i, relScore β U y i • EuclideanSpace.basisFun (Fin d) ℝ i := by
      funext y
      exact ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (relScore β U y)).symm
    rw [this]
    exact memLp_finsetSum _ fun i _ => (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.basisFun (Fin d) ℝ i)).comp_memLp' (memLp_relScore hm hmL hU h1 h2 p i)
  refine ⟨⟨v, hvc, fun y => ?_, hpv⟩, hs, ?_⟩
  · have k1 : HasFDerivAt (fun y : E d => ∑ i, (β i)⁻¹ * y i ^ 2)
        (∑ i, (β i)⁻¹ • ((2 * y i) • (EuclideanSpace.proj (𝕜 := ℝ) i : E d →L[ℝ] ℝ))) y := by
      refine HasFDerivAt.fun_sum fun i _ => ?_
      have h2 : HasFDerivAt (fun y : E d => y i) (EuclideanSpace.proj (𝕜 := ℝ) i : E d →L[ℝ] ℝ) y :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
      simpa using (h2.pow 2).const_mul (β i)⁻¹
    have k2 := ((hd y).hasFDerivAt.neg.sub_const (Real.log (∫ z, Real.exp (-U z)))).sub ((k1.const_mul 2⁻¹).const_sub c)
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (k2 : HasFDerivAt v _ y).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun w => ?_
    have a1 : fderiv ℝ U y w = ∑ i, gradient U y i * w i := by
      have : fderiv ℝ U y w = ⟪gradient U y, w⟫ := by rw [gradient, InnerProductSpace.toDual_symm_apply]
      rw [this, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
    have a2 : InnerProductSpace.toDual ℝ (E d) (relScore β U y) w = ∑ i, relScore β U y i * w i := by
      rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
    rw [a2]
    simp only [_root_.sub_apply, _root_.neg_apply, smul_apply, sum_apply, smul_eq_mul, PiLp.proj_apply, a1, relScore_apply]
    rw [Finset.mul_sum, sub_neg_eq_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · obtain ⟨x₀, hx, -⟩ := existsUnique_isMinOn_target hm hU h1
    have hL := hm.trans_le hmL
    have hf := target_first_order hm hL hU h1 h2 hx
    have i2 : Integrable (fun y : E d => ‖y - x₀‖ ^ 2) p.meas :=
      (p.memLp_id.sub (memLp_const x₀)).integrable_norm_pow (by norm_num)
    have iU : Integrable U p.meas := by
      refine ((i2.const_mul (L / 2)).add (integrable_const |U x₀|)).mono' hU.continuous.aestronglyMeasurable (ae_of_all _ fun y => ?_)
      obtain ⟨a1, a2, -⟩ := hf y
      have a3 : 0 ≤ m / 2 * ‖y - x₀‖ ^ 2 := by positivity
      have a4 : 0 ≤ L / 2 * ‖y - x₀‖ ^ 2 := by positivity
      rw [Real.norm_eq_abs, Pi.add_apply]
      exact abs_le.2 ⟨by linarith [neg_abs_le (U x₀)], by linarith [le_abs_self (U x₀)]⟩
    have iv : Integrable v p.meas := (iU.neg.sub (integrable_const _)).sub ((integrable_const c).sub
      ((integrable_finsetSum _ fun i _ => (memLp_coord p i).integrable_sq.const_mul _).const_mul _))
    have := (klDiv_withDensity_exp (π := p.meas) hvc.continuous.measurable hpv iv).1
    rw [klDiv_self] at this
    exact this.not.1 (by simp)

theorem exists_gaussian_PTwo (β : Fin d → ℝ) : ∃ γ : PTwo (E d), γ.meas = multivariateGaussian 0 (Matrix.diagonal β) := by
  have hG : HasFiniteMoment 2 (multivariateGaussian (0 : E d) (Matrix.diagonal β)) :=
    hasFiniteMoment_iff_memLp_id.2 IsGaussian.memLp_two_id
  exact ⟨.mk ⟨multivariateGaussian 0 (Matrix.diagonal β), inferInstance⟩ hG, PTwo.meas_mk _ _⟩

/-- the variances of a target with a density are positive, so that `β` and `ρ` as in the text exist -/
theorem integral_coord_sq_pos (hU : ContDiff ℝ 2 U) (hm : 0 < m) (h1 : HessianGE m U) (hp : HasPotential p U) (i : Fin d) :
    0 < ∫ y, y i ^ 2 ∂p.meas := by
  refine (integral_nonneg fun y => sq_nonneg _).lt_of_ne fun h0 => ?_
  have h := (integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg _) (memLp_coord p i).integrable_sq).1 h0.symm
  have hac : (volume : Measure (E d)) ≪ p.meas := by
    rw [hp]; exact absolutelyContinuous_tilted (target_moments hm hU h1).1
  have h3 : {y : E d | y i ≠ 0} = ∅ := by
    refine (IsOpen.measure_eq_zero_iff (isOpen_ne_fun (by fun_prop) continuous_const) (μ := (volume : Measure (E d)))).1 ?_
    refine (ae_iff (p := fun y : E d => y i = 0)).1 ?_
    filter_upwards [hac.ae_le h] with y hy
    simpa using hy
  have h4 : (EuclideanSpace.single i 1 : E d) ∈ {y : E d | y i ≠ 0} := by simp
  rw [h3] at h4; exact h4

/-- (gibp) for the target `p`, l. 5004–5009: `E X_i² - E g_i(Y)² = ε E[g_i(Y) ∂_iU(Y)] = (ε/β_i) E[X_iY_i] - ε E[g_i(Y)ψ_i(Y)]`,
`E[Y_iψ_i(Y)] = β_i⁻¹ E Y_i² - E[Y_i ∂_iU(Y)]` and `E[Y_i ∂_iU(Y)] = 1`; `g = B_{p,q}` -/
theorem gibp_target (ε : Coeff) (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hp : HasPotential p U) (q : PTwo (E d)) (i : Fin d) :
    ∫ x, x i ^ 2 ∂q.meas - ∫ y, condMean ε p q y i ^ 2 ∂p.meas = ε.1 * ∫ y, condMean ε p q y i * gradient U y i ∂p.meas ∧
    ε.1 * ∫ y, condMean ε p q y i * gradient U y i ∂p.meas =
      ε.1 / β i * ∫ z, z.1 i * z.2 i ∂optimalPlan ε q p - ε.1 * ∫ y, condMean ε p q y i * relScore β U y i ∂p.meas ∧
    ∫ y, y i * relScore β U y i ∂p.meas = (β i)⁻¹ * ∫ y, y i ^ 2 ∂p.meas - ∫ y, y i * gradient U y i ∂p.meas ∧
    ∫ y, y i * gradient U y i ∂p.meas = 1 := by
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q p
  have hε := ε.2
  have hac : (volume : Measure (E d)) ≪ p.meas := by
    rw [hp]; exact absolutelyContinuous_tilted (target_moments hm hU h1).1
  set e := EuclideanSpace.basisFun (Fin d) ℝ i with he
  obtain ⟨v1, v2⟩ := h.swap.integral_variance_rowLaw e
  have hv (y : E d) : variance (fun x => ⟪x, e⟫) (rowLaw ε q f y) = ε.1 * fderiv ℝ (condMean ε p q) y e i := by
    have h1 := h.fderiv_condMean_right hac y e e
    have h2 := h.isProbabilityMeasure_right hac y
    have h3 : (fun x => ⟪e, x⟫) = fun x : E d => ⟪x, e⟫ := funext fun x => real_inner_comm _ _
    rw [h3, covariance_self (by fun_prop)] at h1
    rw [← h1, he, inner_basisFun]
  simp only [hv] at v1 v2
  simp only [he, inner_basisFun] at v1 v2
  rw [integral_const_mul] at v2
  have hD : Integrable (fun y => fderiv ℝ (condMean ε p q) y e i) p.meas := by
    refine (v1.const_mul ε.1⁻¹).congr (ae_of_all _ fun y => ?_)
    simp only [he]; field_simp
  have hB := memLp_inner_condMean ε p q e
  simp only [he, inner_basisFun] at hB
  have hC := h.contDiff_condMean_right hac
  have hG := (memLp_gradient_potential hm hmL hU h1 h2 p).inner_const (𝕜 := ℝ) e
  simp only [he, inner_basisFun] at hG
  have hφ : ContDiff ℝ 1 fun y => condMean ε p q y i := by fun_prop
  have hφ' (y : E d) : fderiv ℝ (fun y => condMean ε p q y i) y e = fderiv ℝ (condMean ε p q) y e i := by
    have h1 : HasFDerivAt (condMean ε p q) (fderiv ℝ (condMean ε p q) y) y := (hC.differentiable (by norm_num) y).hasFDerivAt
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp y h1
    have h3 : fderiv ℝ (fun y => condMean ε p q y i) y = (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (condMean ε p q) y) := h2.fderiv
    rw [h3]; rfl
  have b1 : ∫ y, fderiv ℝ (condMean ε p q) y e i ∂p.meas = ∫ y, condMean ε p q y i * gradient U y i ∂p.meas := by
    have := hp.integral_fderiv (hU.of_le (by norm_num)) hφ e (hB.integrable (by norm_num))
      ((hB.integrable_mul hG).congr (ae_of_all _ fun y => by simp only [Pi.mul_apply, gradient_apply, he]))
      (by simpa only [hφ'] using hD)
    simp only [hφ'] at this
    simpa only [gradient_apply, he] using this
  have b2 : ∫ y, y i * condMean ε p q y i ∂p.meas = ∫ z, z.1 i * z.2 i ∂optimalPlan ε q p := by
    have h1 := integral_mul_snd_optimalPlan ε p q (memLp_coord p i) e
    simp only [he, inner_basisFun] at h1
    rw [← h1, ← map_swap_optimalPlan ε q p, integral_map measurable_swap.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [Prod.fst_swap, Prod.snd_swap, mul_comm]
  have hR := memLp_relScore (β := β) hm hmL hU h1 h2 p i
  have j1 : Integrable (fun y : E d => y i * condMean ε p q y i) p.meas := (memLp_coord p i).integrable_mul hB
  have j2 : Integrable (fun y : E d => condMean ε p q y i * gradient U y i) p.meas := hB.integrable_mul hG
  have j3 : Integrable (fun y : E d => y i * gradient U y i) p.meas := (memLp_coord p i).integrable_mul hG
  refine ⟨by rw [← b1]; exact v2.symm, ?_, ?_, ?_⟩
  · have k : ∫ y, condMean ε p q y i * relScore β U y i ∂p.meas =
        (β i)⁻¹ * ∫ y, y i * condMean ε p q y i ∂p.meas - ∫ y, condMean ε p q y i * gradient U y i ∂p.meas := by
      rw [← integral_const_mul, ← integral_sub (j1.const_mul _) j2]
      exact integral_congr_ae (ae_of_all _ fun y => by simp only [relScore_apply]; ring)
    rw [k, b2]; ring
  · rw [← integral_const_mul, ← integral_sub ((memLp_coord p i).integrable_sq.const_mul _) j3]
    exact integral_congr_ae (ae_of_all _ fun y => by simp only [relScore_apply]; ring)
  · have hc : ContDiff ℝ 1 fun y : E d => y i := by fun_prop
    have hc' (y : E d) : fderiv ℝ (fun y : E d => y i) y e = 1 := by
      have : fderiv ℝ (fun y : E d => y i) y = (EuclideanSpace.proj (𝕜 := ℝ) i : E d →L[ℝ] ℝ) := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.fderiv
      rw [this, he]; simp
    have := hp.integral_fderiv (hU.of_le (by norm_num)) hc e ((memLp_coord p i).integrable (by norm_num))
      (((memLp_coord p i).integrable_mul hG).congr (ae_of_all _ fun y => by simp only [Pi.mul_apply, gradient_apply, he]))
      (by simp only [hc']; exact integrable_const _)
    simp only [hc', integral_const, probReal_univ, smul_eq_mul, mul_one] at this
    simpa only [gradient_apply, he] using this.symm

/-- `D_{c,i} = E|L_i(Y)|²` with `L_i = ρ_iy_i - g_i + (ε/2)ψ_i`, l. 4980–4983, and its value, l. 5012–5017 -/
theorem crossDefect_target (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hp : HasPotential p U) (hβ : ∀ i, ∫ y, y i ^ 2 ∂p.meas = β i) (q : PTwo (E d)) (i : Fin d) {r : ℝ}
    (hr : IsCorrelation ε (β i) r) :
    crossDefect ε q p (EuclideanSpace.basisFun (Fin d) ℝ i) r (relScore β U) =
      ∫ y, (r * y i - condMean ε p q y i + ε.1 / 2 * relScore β U y i) ^ 2 ∂p.meas ∧
    crossDefect ε q p (EuclideanSpace.basisFun (Fin d) ℝ i) r (relScore β U) =
      r ^ 2 * β i - 2 * r * ∫ z, z.1 i * z.2 i ∂optimalPlan ε q p + ∫ y, condMean ε p q y i ^ 2 ∂p.meas -
        ε.1 * ∫ y, condMean ε p q y i * relScore β U y i ∂p.meas + ε.1 ^ 2 / 4 * ∫ y, relScore β U y i ^ 2 ∂p.meas ∧
    crossDefect ε q p (EuclideanSpace.basisFun (Fin d) ℝ i) r (relScore β U) =
      r ^ 2 * β i + ∫ x, x i ^ 2 ∂q.meas - aCoeff r * ∫ z, z.1 i * z.2 i ∂optimalPlan ε q p +
        ε.1 ^ 2 / 4 * ∫ y, relScore β U y i ^ 2 ∂p.meas := by
  have hc := isCoupling_optimalPlan ε q p
  have hB := memLp_inner_condMean ε p q (EuclideanSpace.basisFun (Fin d) ℝ i)
  simp only [inner_basisFun] at hB
  have hBm : Measurable fun y => condMean ε p q y i := by
    have := measurable_condMean ε p q; fun_prop
  have hRm : Measurable fun y => relScore β U y i := by
    have : Continuous (gradient U) := by
      unfold gradient
      exact (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp (hU.continuous_fderiv (by norm_num))
    simp only [relScore_apply]
    have := this.measurable
    fun_prop
  have hR := memLp_relScore (β := β) hm hmL hU h1 h2 p i
  have hY := memLp_coord p i
  have e1 : crossDefect ε q p (EuclideanSpace.basisFun (Fin d) ℝ i) r (relScore β U) =
      ∫ y, (r * y i - condMean ε p q y i + ε.1 / 2 * relScore β U y i) ^ 2 ∂p.meas := by
    have hm : Measurable fun y : E d => (r * y i - condMean ε p q y i + ε.1 / 2 * relScore β U y i) ^ 2 :=
      (((measurable_const.mul (by fun_prop)).sub hBm).add (measurable_const.mul hRm)).pow_const 2
    refine Eq.trans ?_ (hc.integral_comp_snd hm.aestronglyMeasurable)
    rw [crossDefect]
    refine integral_congr_ae ?_
    filter_upwards [condExp_fst_optimalPlan ε q p (EuclideanSpace.basisFun (Fin d) ℝ i)] with z hz
    rw [hz]
    simp only [inner_basisFun]
  obtain ⟨g1, g2, g3, g4⟩ := gibp_target (β := β) ε hm hmL hU h1 h2 hp q i
  have b2 : ∫ y, y i * condMean ε p q y i ∂p.meas = ∫ z, z.1 i * z.2 i ∂optimalPlan ε q p := by
    have h1 := integral_mul_snd_optimalPlan ε p q (memLp_coord p i) (EuclideanSpace.basisFun (Fin d) ℝ i)
    simp only [inner_basisFun] at h1
    rw [← h1, ← map_swap_optimalPlan ε q p, integral_map measurable_swap.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [Prod.fst_swap, Prod.snd_swap, mul_comm]
  have hb := hr.var_pos
  rw [hβ, inv_mul_cancel₀ hb.ne', g4, sub_self] at g3
  have e2 : ∫ y, (r * y i - condMean ε p q y i + ε.1 / 2 * relScore β U y i) ^ 2 ∂p.meas =
      r ^ 2 * β i - 2 * r * ∫ z, z.1 i * z.2 i ∂optimalPlan ε q p + ∫ y, condMean ε p q y i ^ 2 ∂p.meas -
        ε.1 * ∫ y, condMean ε p q y i * relScore β U y i ∂p.meas + ε.1 ^ 2 / 4 * ∫ y, relScore β U y i ^ 2 ∂p.meas := by
    have i1 := (integral_comb hY.integrable_sq (hY.integrable_mul hB) hB.integrable_sq (r ^ 2) (-(2 * r)) 1)
    have i2 := (integral_comb (hB.integrable_mul hR) hR.integrable_sq (hY.integrable_mul hR) (-ε.1) (ε.1 ^ 2 / 4) (r * ε.1))
    simp only [Pi.mul_apply] at i1 i2
    rw [hβ, b2] at i1
    rw [g3] at i2
    have i3 := integral_add i1.1 i2.1
    rw [i1.2, i2.2] at i3
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) (i3.trans ?_)
    · ring
    · ring
  refine ⟨e1, e1.trans e2, (e1.trans e2).trans ?_⟩
  have g8 : ε.1 / β i = r⁻¹ - r := hr.inv_sub.symm
  rw [g8] at g2
  unfold aCoeff
  linear_combination -g1 - g2

/-- **(static)**, l. 4989, for one coordinate -/
theorem defect_target (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hp : HasPotential p U) (hβ : ∀ i, ∫ y, y i ^ 2 ∂p.meas = β i) (q : PTwo (E d)) (i : Fin d) {r : ℝ}
    (hr : IsCorrelation ε (β i) r) :
    selfDefect ε q (EuclideanSpace.basisFun (Fin d) ℝ i) r +
      crossDefect ε q p (EuclideanSpace.basisFun (Fin d) ℝ i) r (relScore β U) =
      β i - ∫ x, x i ^ 2 ∂q.meas - aCoeff r * ∫ x, x i * velocity ε q p x i ∂q.meas +
        ε.1 ^ 2 / 4 * ∫ y, relScore β U y i ^ 2 ∂p.meas := by
  rw [selfDefect_eq q i hr.1.ne', (crossDefect_target hm hmL hU h1 h2 hp hβ q i hr).2.2]
  have h (p : PTwo (E d)) : ∫ z, z.1 i * z.2 i ∂optimalPlan ε q p = ∫ x, x i * condMean ε q p x i ∂q.meas := by
    have := integral_mul_snd_optimalPlan ε q p (memLp_coord q i) (EuclideanSpace.basisFun (Fin d) ℝ i)
    simpa only [inner_basisFun] using this
  have hi (p : PTwo (E d)) : Integrable (fun x => x i * condMean ε q p x i) q.meas := by
    have := memLp_inner_condMean ε q p (EuclideanSpace.basisFun (Fin d) ℝ i)
    simp only [inner_basisFun] at this
    exact (memLp_coord q i).integrable_mul this
  have h1 : ∫ x, x i * velocity ε q p x i ∂q.meas =
      ∫ x, x i * condMean ε q p x i ∂q.meas - ∫ x, x i * condMean ε q q x i ∂q.meas := by
    rw [← integral_sub (hi p) (hi q)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [velocity, PiLp.sub_apply]; ring
  rw [h, h, h1]
  unfold aCoeff
  linear_combination -hr.2.2

end SGF
