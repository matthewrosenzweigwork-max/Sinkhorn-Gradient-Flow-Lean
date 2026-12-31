module
public import SinkhornGradientFlow.Flow.MeanDivergence
public import SinkhornGradientFlow.Empirical.ConditionalCovariance
public import SinkhornGradientFlow.DefsB.Keys

/-! # Statements of the introduction and Section 2

N019 (l. 1092–1098, (s2:trace) before the trace) and N025 (l. 1363): the covariance identity at a stationary measure as an identity of
bilinear forms, and the covariance gap at a strict finite equilibrium. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {s p : PTwo V}

theorem symm_fderiv_condMean (ε : Coeff) {q ν : PTwo V} (hν : HasGaussianMoment ν.meas ∨ ν = q) (x v w : V) :
    ⟪fderiv ℝ (condMean ε q ν) x v, w⟫ = ⟪fderiv ℝ (condMean ε q ν) x w, v⟫ := by
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q ν
  have h1 := (h.inner_fderiv_condMean_eq_covariance hν x v w).2
  have h2 := (h.inner_fderiv_condMean_eq_covariance hν x w v).2
  rw [covariance_comm, ← h2] at h1
  exact mul_left_cancel₀ ε.2.ne' h1

theorem fderiv_velocity_sub (ε : Coeff) (s : PTwo V) (hp : HasGaussianMoment p.meas) (x : V) :
    fderiv ℝ (velocity ε s p) x = fderiv ℝ (condMean ε s p) x - fderiv ℝ (condMean ε s s) x :=
  fderiv_sub (analyticOnNhd_condMean _ (Or.inl hp) x (mem_univ _)).differentiableAt
    (analyticOnNhd_condMean _ (Or.inr rfl) x (mem_univ _)).differentiableAt

/-- the derivative of the velocity at a stationary measure, integrated, as a bilinear form -/
theorem IsStationary.integral_inner_fderiv_velocity_bilin (hp : HasGaussianMoment p.meas) (hs : IsStationary ε s p) (v w : V) :
    Integrable (fun x => ⟪fderiv ℝ (velocity ε s p) x v, w⟫) s.meas ∧
      ε.1 * ∫ x, ⟪fderiv ℝ (velocity ε s p) x v, w⟫ ∂s.meas = covarianceBilin p.meas v w - covarianceBilin s.meas v w := by
  set D : V → V → V → ℝ := fun v w x => ⟪fderiv ℝ (velocity ε s p) x v, w⟫ with hD
  have sym (v w x : V) : D v w x = D w v x := by
    simp only [hD, fderiv_velocity_sub ε s hp, _root_.sub_apply, inner_sub_left]
    rw [symm_fderiv_condMean ε (.inl hp), symm_fderiv_condMean ε (.inr rfl)]
  have pol (x : V) : D v w x = (D (v + w) (v + w) x - D v v x - D w w x) / 2 := by
    have := sym v w x
    simp only [hD, map_add, inner_add_left, inner_add_right] at this ⊢
    linarith
  have diag (v : V) : Integrable (D v v) s.meas ∧ ε.1 * ∫ x, D v v x ∂s.meas = covarianceBilin p.meas v v - covarianceBilin s.meas v v := by
    have i1 := (integral_inner_fderiv_condMean (q := s) (ν := p) ε (Or.inl hp) v).1
    have i2 := (integral_inner_fderiv_condMean (q := s) (ν := s) ε (Or.inr rfl) v).1
    have h := hs.integral_inner_fderiv_velocity_eq hp v
    simp only [real_inner_comm _ v] at h
    refine ⟨(i1.sub i2).congr (ae_of_all _ fun x => ?_), ?_⟩
    · simp only [hD, fderiv_velocity_sub ε s hp, _root_.sub_apply, inner_sub_left, Pi.sub_apply, real_inner_comm v]
    · rw [covarianceBilin_self p.memLp_id, covarianceBilin_self s.memLp_id]
      simp only [real_inner_comm _ v]
      exact h
  obtain ⟨a1, b1⟩ := diag (v + w)
  obtain ⟨a2, b2⟩ := diag v
  obtain ⟨a3, b3⟩ := diag w
  refine ⟨(((a1.sub a2).sub a3).div_const 2).congr (ae_of_all _ fun x => (pol x).symm), ?_⟩
  change ε.1 * ∫ x, D v w x ∂s.meas = _
  simp only [pol]
  have e3 : ∫ x, (D (v + w) (v + w) x - D v v x - D w w x) ∂s.meas = ∫ x, D (v + w) (v + w) x ∂s.meas - ∫ x, D v v x ∂s.meas - ∫ x, D w w x ∂s.meas := by
    rw [← integral_sub a1 a2]; exact integral_sub (a1.sub a2) a3
  rw [integral_div, e3]
  have c (q : PTwo V) : covarianceBilin q.meas w v = covarianceBilin q.meas v w := covarianceBilin_comm _ _
  simp only [map_add, _root_.add_apply, c] at b1
  linarith

/-- **l. 1092–1098, (s2:trace)**: the covariance identity at a stationary measure as an identity of bilinear forms. The trace of it is `IsStationary.integral_divergence_eq` -/
theorem stationary_covariance (ε : Coeff) {s p : PTwo V} (hp : HasGaussianMoment p.meas) (hs : IsStationary ε s p) {f g f' g' : V → ℝ}
    (h : IsDualPair ε s p f g) (h' : IsDualPair ε s s f' g') (v w : V) :
    let K : V → ℝ := fun x => cov[fun y => ⟪y, v⟫, fun y => ⟪y, w⟫; rowLaw ε p g x] - cov[fun y => ⟪y, v⟫, fun y => ⟪y, w⟫; rowLaw ε s g' x]
    Integrable K s.meas ∧ covarianceBilin p.meas v w - covarianceBilin s.meas v w = ∫ x, K x ∂s.meas ∧
      ∫ x, K x ∂s.meas = ε.1 * ∫ x, ⟪fderiv ℝ (velocity ε s p) x v, w⟫ ∂s.meas := by
  intro K
  have e (x : V) : K x = ε.1 * ⟪fderiv ℝ (velocity ε s p) x v, w⟫ := by
    simp only [K]
    rw [fderiv_velocity_sub ε s hp, _root_.sub_apply, inner_sub_left, mul_sub, (h.inner_fderiv_condMean_eq_covariance (.inl hp) x v w).2,
      (h'.inner_fderiv_condMean_eq_covariance (.inr rfl) x v w).2]
  obtain ⟨i, j⟩ := hs.integral_inner_fderiv_velocity_bilin hp v w
  have e' : ∫ x, K x ∂s.meas = ε.1 * ∫ x, ⟪fderiv ℝ (velocity ε s p) x v, w⟫ ∂s.meas := by rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ e)
  exact ⟨(i.const_mul ε.1).congr (ae_of_all _ fun x => (e x).symm), by rw [e', j], e'⟩

/-- **l. 1363**: a strict finite equilibrium has larger covariance than the target, `Cov(s) - Cov(p) ⪰ εκ I` -/
theorem strict_covariance_gap (ε : Coeff) {s p : PTwo V} (hp : HasGaussianMoment p.meas) {n : ℕ} {z : Fin n → V} {a : Fin n → ℝ} {κ : ℝ}
    (h : IsStrictEquilibrium ε p z a s κ) (v : V) : ε.1 * κ * ‖v‖ ^ 2 ≤ covarianceBilin s.meas v v - covarianceBilin p.meas v v := by
  have hz {P : V → Prop} (hP : ∀ i, P (z i)) : ∀ᵐ x ∂s.meas, P x := by
    rw [h.law, ← Measure.sum_fintype, Measure.ae_sum_iff]
    exact fun i => Measure.ae_smul_measure (by rw [ae_dirac_eq]; exact hP i) _
  have hs : IsStationary ε s p := (isStationary_iff ε hp).2 (hz h.zero)
  obtain ⟨i, j⟩ := hs.integral_inner_fderiv_velocity_bilin hp v v
  have h1 : ∫ x, ⟪fderiv ℝ (velocity ε s p) x v, v⟫ ∂s.meas ≤ ∫ _, -κ * ‖v‖ ^ 2 ∂s.meas :=
    integral_mono_ae i (integrable_const _) (hz fun i => h.strict i v)
  rw [integral_const, probReal_univ, one_smul] at h1
  have := mul_le_mul_of_nonneg_left h1 ε.2.le
  linarith

end SGF
