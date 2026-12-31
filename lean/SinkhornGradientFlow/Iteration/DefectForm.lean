module
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.GaussianTarget.Reference
import SinkhornGradientFlow.Nested.TargetComparison
public import SinkhornGradientFlow.Nested.TargetScore
import SinkhornGradientFlow.Iteration.CommonMoment
import SinkhornGradientFlow.GaussianTarget.SelfSquare
import SinkhornGradientFlow.GaussianTarget.PlanMoments
import SinkhornGradientFlow.Flow.IsometryFlow

/-! # The defect in an eigenbasis of the covariance

Manuscript, Section 7.2: (static) and (point) of Section 4.4 (lines 5024–5075, `Nested/TargetScore` and
`Nested/TargetComparison`) for an arbitrary eigenbasis `e` of `Σ`, as used from line 9280 on. The coordinates `x ↦ (x·e_i)` are an
isometry, and every quantity is invariant under it. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF

section general
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ε : Coeff}

/-- the cross square as an integral over the target, in any direction -/
theorem crossDefect_eq_integral (ε : Coeff) (q p : PTwo V) (u : V) (ρ : ℝ) {ψ : V → V} (hψ : Measurable ψ) :
    crossDefect ε q p u ρ ψ = ∫ y, (ρ * ⟪y, u⟫ - ⟪condMean ε p q y, u⟫ + ε.1 / 2 * ⟪ψ y, u⟫) ^ 2 ∂p.meas := by
  have hc := isCoupling_optimalPlan ε q p
  have hB := measurable_condMean ε p q
  have hm : Measurable fun y => (ρ * ⟪y, u⟫ - ⟪condMean ε p q y, u⟫ + ε.1 / 2 * ⟪ψ y, u⟫) ^ 2 := by fun_prop
  refine Eq.trans ?_ (hc.integral_comp_snd hm.aestronglyMeasurable)
  rw [crossDefect]
  refine integral_congr_ae ?_
  filter_upwards [condExp_fst_optimalPlan ε q p u] with z hz
  rw [hz]

/-- the self square through the self mean -/
theorem selfDefect_eq_integral (ε : Coeff) (q : PTwo V) {u : V} (hu : ‖u‖ = 1) {ρ : ℝ} (hρ : ρ ≠ 0) :
    selfDefect ε q u ρ = (ρ + ρ⁻¹) * ∫ x, ⟪x, u⟫ * ⟪condMean ε q q x, u⟫ ∂q.meas - 2 * ∫ x, ⟪x, u⟫ ^ 2 ∂q.meas + ε.1 * ρ := by
  rw [← integral_mul_snd_optimalPlan ε q q (q.memLp_id.inner_const u) u]
  exact self_square q ε u hu hρ
end general

variable {d : ℕ} {ε : Coeff} {p : PTwo (E d)} {U : E d → ℝ} {e : OrthonormalBasis (Fin d) ℝ (E d)} {β ρ : Fin d → ℝ}

theorem measurable_relativeScore (hU : ContDiff ℝ 1 U) : Measurable (relativeScore e β U) := by
  have cf : Continuous (gradient U) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp (hU.continuous_fderiv (by norm_num))
  have : Continuous (relativeScore e β U) := by unfold relativeScore; fun_prop
  exact this.measurable

theorem inner_relativeScore (y : E d) (i : Fin d) :
    ⟪relativeScore e β U y, e i⟫ = ⟪y, e i⟫ / β i - ⟪gradient U y, e i⟫ := by
  rw [relativeScore, inner_sub_left, sum_inner]
  congr 1
  simp only [real_inner_smul_left, OrthonormalBasis.inner_eq_ite, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [real_inner_comm]

/-- the eigenvalues are the second moments in the eigenbasis -/
theorem IsMatchedTarget.integral_sq_eigen (h : IsMatchedTarget ε p U) (he : IsEigenbasis p e β) (i : Fin d) :
    ∫ y, ⟪y, e i⟫ ^ 2 ∂p.meas = β i := by
  have h1 := he i i
  rw [if_pos rfl, covarianceBilin_self p.memLp_id, variance_eq_sub (p.memLp_id.const_inner (e i))] at h1
  have h2 : ∫ y, ⟪e i, y⟫ ∂p.meas = 0 := by
    rw [integral_inner (p.memLp_id.integrable one_le_two), h.centred, inner_zero_right]
  rw [h2] at h1
  simp only [Pi.pow_apply] at h1
  rw [← h1]
  simp only [real_inner_comm]
  ring

theorem IsMatchedTarget.eigen_bounds (h : IsMatchedTarget ε p U) (he : IsEigenbasis p e β) (i : Fin d) :
    1 / 2 ≤ β i ∧ β i ≤ 2 := by
  have h1 := he i i
  have h2 := h.cov (e i)
  rw [h1, if_pos rfl, e.norm_eq_one] at h2
  constructor <;> linarith [h2.1, h2.2]

/-- the coordinates in the basis `e` -/
@[expose] def eigenIso (e : OrthonormalBasis (Fin d) ℝ (E d)) : E d ≃ᵃⁱ[ℝ] E d := e.repr.toAffineIsometryEquiv

theorem eigenIso_apply (x : E d) (i : Fin d) : eigenIso e x i = ⟪x, e i⟫ := by
  rw [real_inner_comm]; exact e.repr_apply_apply x i

theorem eigenIso_linear (x : E d) : (eigenIso e).linearIsometryEquiv x = eigenIso e x := rfl

theorem relScore_eigenIso (hU : ContDiff ℝ 1 U) (y : E d) (i : Fin d) :
    relScore β (fun z => U ((eigenIso e).symm z)) (eigenIso e y) i = ⟪relativeScore e β U y, e i⟫ := by
  rw [relScore_apply, inner_relativeScore, eigenIso_apply, gradient_apply]
  have h1 : HasFDerivAt U (fderiv ℝ U y) ((eigenIso e).symm (eigenIso e y)) := by
    rw [AffineIsometryEquiv.symm_apply_apply]
    exact ((hU.differentiable (by norm_num)) y).hasFDerivAt
  have h2 : HasFDerivAt (fun z => (eigenIso e).symm z) (e.repr.symm.toContinuousLinearEquiv : E d →L[ℝ] E d) (eigenIso e y) :=
    e.repr.symm.toContinuousLinearEquiv.hasFDerivAt
  have h3 : fderiv ℝ (fun z => U ((eigenIso e).symm z)) (eigenIso e y) = _ := (h1.comp _ h2).fderiv
  rw [h3, gradient, InnerProductSpace.toDual_symm_apply]
  have h4 : e.repr.symm (EuclideanSpace.basisFun (Fin d) ℝ i) = e i := by
    rw [EuclideanSpace.basisFun_apply]; exact e.repr_symm_single i
  change (β i)⁻¹ * _ - fderiv ℝ U y (e.repr.symm (EuclideanSpace.basisFun (Fin d) ℝ i)) = _
  rw [h4]
  ring

theorem selfDefect_nonneg (ε : Coeff) (q : PTwo (E d)) (u : E d) {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ selfDefect ε q u ρ :=
  mul_nonneg (inv_nonneg.2 hρ) (integral_nonneg fun _ => sq_nonneg _)

theorem crossDefect_nonneg (ε : Coeff) (q p : PTwo (E d)) (u : E d) (ρ : ℝ) (ψ : E d → E d) :
    0 ≤ crossDefect ε q p u ρ ψ := integral_nonneg fun _ => sq_nonneg _

theorem defect_nonneg (ε : Coeff) (q p : PTwo (E d)) {ψ : E d → E d} (hρ : ∀ i, 0 ≤ ρ i) : 0 ≤ defect ε q p e ρ ψ :=
  Finset.sum_nonneg fun i _ => add_nonneg (selfDefect_nonneg ε q _ (hρ i)) (crossDefect_nonneg ε q p _ _ _)

theorem memLp_relativeScore (h : IsMatchedTarget ε p U) (q : PTwo (E d)) : MemLp (relativeScore e β U) 2 q.meas := by
  have h1 := memLp_gradient_potential (by norm_num) (by norm_num) h.contDiff h.lower h.upper q
  have h2 : MemLp (fun y : E d => ∑ i, (⟪e i, y⟫ / β i) • e i) 2 q.meas :=
    memLp_finsetSum _ fun i _ => by
      have k : MemLp (fun y : E d => ⟪e i, y⟫ / β i) 2 q.meas := (q.memLp_id.const_inner (e i)).mul_const (β i)⁻¹
      have := (ContinuousLinearMap.toSpanSingleton ℝ (e i)).comp_memLp' k
      simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply] using this
  exact h2.sub h1

/-- `J = ∑ J_i` -/
theorem integral_norm_relativeScore_sq (h : IsMatchedTarget ε p U) :
    ∫ y, ‖relativeScore e β U y‖ ^ 2 ∂p.meas = ∑ i, ∫ y, ⟪relativeScore e β U y, e i⟫ ^ 2 ∂p.meas := by
  rw [← integral_finsetSum _ fun i _ => ((memLp_relativeScore h p).inner_const (e i)).integrable_sq]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  rw [← e.sum_sq_norm_inner_right (relativeScore e β U y)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm, Real.norm_eq_abs, sq_abs]

/-- **(static)** and **(point)** in an eigenbasis of `Σ` -/
theorem defect_eigen [NeZero d] (h : IsMatchedTarget ε p U) (he : IsEigenbasis p e β) (hρ : ∀ i, IsCorrelation ε (β i) (ρ i))
    (q : PTwo (E d)) :
    (∀ i, selfDefect ε q (e i) (ρ i) + crossDefect ε q p (e i) (ρ i) (relativeScore e β U) =
      β i - ∫ x, ⟪x, e i⟫ ^ 2 ∂q.meas - aCoeff (ρ i) * ∫ x, ⟪x, e i⟫ * ⟪velocity ε q p x, e i⟫ ∂q.meas +
        ε.1 ^ 2 / 4 * ∫ y, ⟪relativeScore e β U y, e i⟫ ^ 2 ∂p.meas) ∧
    sinkhornDiv ε q p ≤ 2 / ε.1 * defect ε q p e ρ (relativeScore e β U) +
      ε.1 ^ 2 / 4 * ∫ y, ‖relativeScore e β U y‖ ^ 2 ∂p.meas := by
  have hε := ε.2
  set T := eigenIso e with hT
  set U' : E d → ℝ := fun z => U (T.symm z) with hU'
  have hU : ContDiff ℝ 2 U := h.contDiff
  have hU1 : ContDiff ℝ 1 U := h.contDiff
  have c1 : ContDiff ℝ 2 U' := hU.comp (contDiff_isometry T.symm)
  have c2 := hessianGE_comp_isometry_symm T hU h.lower
  have c3 := hessianLE_comp_isometry_symm T hU h.upper
  have c4 := hasPotential_mapIso T hU.continuous.measurable h.potential
  have hβ' (i : Fin d) : ∫ y, y i ^ 2 ∂(PTwo.mapIso T p).meas = β i := by
    rw [integral_mapIso T p fun y => y i ^ 2, ← h.integral_sq_eigen he i]
    simp only [hT, eigenIso_apply]
  have hψ := measurable_relativeScore (e := e) (β := β) hU1
  have hψ' : Measurable (relScore β U') := by
    have cf : Continuous (gradient U') := by
      unfold gradient
      exact (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp (c1.continuous_fderiv (by norm_num))
    have : Continuous (relScore β U') := by
      unfold relScore
      exact (PiLp.continuous_toLp 2 _).comp (by fun_prop)
    exact this.measurable
  have eJ (i : Fin d) : ∫ y, relScore β U' y i ^ 2 ∂(PTwo.mapIso T p).meas =
      ∫ y, ⟪relativeScore e β U y, e i⟫ ^ 2 ∂p.meas := by
    rw [integral_mapIso T p fun y => relScore β U' y i ^ 2]
    simp only [hT, hU', relScore_eigenIso hU1]
  have eB (q p : PTwo (E d)) (i : Fin d) : ∀ᵐ x ∂q.meas, condMean ε (PTwo.mapIso T q) (PTwo.mapIso T p) (T x) i =
      ⟪condMean ε q p x, e i⟫ := by
    filter_upwards [ae_condMean_mapIso T ε q p] with x hx
    rw [hx, hT, eigenIso_apply]
  have eS (i : Fin d) : selfDefect ε (PTwo.mapIso T q) (EuclideanSpace.basisFun (Fin d) ℝ i) (ρ i) =
      selfDefect ε q (e i) (ρ i) := by
    rw [selfDefect_eq_integral _ _ ((EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one i) (hρ i).1.ne',
      selfDefect_eq_integral _ _ (e.norm_eq_one i) (hρ i).1.ne']
    simp only [inner_basisFun]
    rw [integral_mapIso T q fun y => y i * condMean ε (PTwo.mapIso T q) (PTwo.mapIso T q) y i,
      integral_mapIso T q fun y => y i ^ 2]
    have : ∫ x, T x i * condMean ε (PTwo.mapIso T q) (PTwo.mapIso T q) (T x) i ∂q.meas =
        ∫ x, ⟪x, e i⟫ * ⟪condMean ε q q x, e i⟫ ∂q.meas := by
      refine integral_congr_ae ?_
      filter_upwards [eB q q i] with x hx
      rw [hx, hT, eigenIso_apply]
    rw [this]
    simp only [hT, eigenIso_apply]
  have eC (i : Fin d) : crossDefect ε (PTwo.mapIso T q) (PTwo.mapIso T p) (EuclideanSpace.basisFun (Fin d) ℝ i) (ρ i)
      (relScore β U') = crossDefect ε q p (e i) (ρ i) (relativeScore e β U) := by
    rw [crossDefect_eq_integral _ _ _ _ _ hψ', crossDefect_eq_integral _ _ _ _ _ hψ]
    simp only [inner_basisFun]
    rw [integral_mapIso T p fun y => (ρ i * y i - condMean ε (PTwo.mapIso T p) (PTwo.mapIso T q) y i +
      ε.1 / 2 * relScore β U' y i) ^ 2]
    refine integral_congr_ae ?_
    filter_upwards [eB p q i] with y hy
    rw [hy]
    simp only [hT, hU', relScore_eigenIso hU1, eigenIso_apply]
  have eD : defect ε (PTwo.mapIso T q) (PTwo.mapIso T p) (EuclideanSpace.basisFun (Fin d) ℝ) ρ (relScore β U') =
      defect ε q p e ρ (relativeScore e β U) := by
    unfold defect
    exact Finset.sum_congr rfl fun i _ => by rw [eS, eC]
  obtain ⟨k1, k2, k3⟩ := target_comparison (ε := ε) (by norm_num) (by norm_num) c1 c2 c3 c4 hβ' hρ (PTwo.mapIso T q)
  simp only [eS, eC, eJ] at k1 k2 k3
  refine ⟨fun i => ?_, ?_⟩
  · rw [k1 i, integral_mapIso T q fun y => y i ^ 2,
      integral_mapIso T q fun y => y i * velocity ε (PTwo.mapIso T q) (PTwo.mapIso T p) y i]
    have : ∫ x, T x i * velocity ε (PTwo.mapIso T q) (PTwo.mapIso T p) (T x) i ∂q.meas =
        ∫ x, ⟪x, e i⟫ * ⟪velocity ε q p x, e i⟫ ∂q.meas := by
      refine integral_congr_ae ?_
      filter_upwards [ae_velocity_mapIso T ε q p] with x hx
      rw [hx, hT, eigenIso_linear, eigenIso_apply, eigenIso_apply]
    rw [this]
    simp only [hT, eigenIso_apply]
  · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ β Finset.univ_nonempty
    have k4 := k3 (β i₀) ⟨⟨i₀, rfl⟩, by rintro _ ⟨i, rfl⟩; exact hi₀ i (Finset.mem_univ i)⟩
    rw [eD, relFisher, Finset.sum_congr rfl fun i _ => eJ i, ← integral_norm_relativeScore_sq h] at k4
    rw [sinkhornDiv_mapIso] at k2
    refine (k2.trans k4).trans ?_
    have := (h.eigen_bounds he i₀).2
    have := defect_nonneg (e := e) (ψ := relativeScore e β U) ε q p fun i => (hρ i).1.le
    gcongr

end SGF
