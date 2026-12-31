module
public import SinkhornGradientFlow.Strict.RowPotential
public import SinkhornGradientFlow.Strict.CenterMean
public import SinkhornGradientFlow.Flow.Field
import SinkhornGradientFlow.Empirical.ConditionalCovariance
import SinkhornGradientFlow.Empirical.Hessian

/-! # The derivative of the velocities at the centers

`J = D𝒱(z)` is self-adjoint for `⟨·,·⟩_a`, lies below the block diagonal operator with entries `D_x V_{s,p}(z_i)`, and is
bounded by `Λ(s)`; manuscript l. 5584–5612. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q p : PTwo V} {n : ℕ} {a : Weights n} {z : Fin n → V}

theorem hasFDerivAt_velocity (ε : Coeff) (q : PTwo V) (hp : HasGaussianMoment p.meas) (x : V) :
    HasFDerivAt (velocity ε q p) (fderiv ℝ (velocity ε q p) x) x :=
  (differentiable_velocity ε q hp x).hasFDerivAt

/-- `D_x V_{q,p}` is self-adjoint -/
theorem inner_fderiv_velocity_comm (ε : Coeff) (q : PTwo V) (hp : HasGaussianMoment p.meas) (x v w : V) :
    ⟪fderiv ℝ (velocity ε q p) x v, w⟫ = ⟪v, fderiv ℝ (velocity ε q p) x w⟫ := by
  have key : ∀ (ν : PTwo V), HasGaussianMoment ν.meas ∨ ν = q →
      ⟪fderiv ℝ (condMean ε q ν) x v, w⟫ = ⟪v, fderiv ℝ (condMean ε q ν) x w⟫ := fun ν hν => by
    obtain ⟨f, g, h⟩ := exists_isDualPair ε q ν
    refine mul_left_cancel₀ ε.2.ne' ?_
    rw [real_inner_comm _ v, (h.inner_fderiv_condMean_eq_covariance hν x v w).1,
      (h.inner_fderiv_condMean_eq_covariance hν x w v).1, mul_comm ⟪condMean ε q ν x, v⟫]
    simp only [mul_comm]
  have e : fderiv ℝ (velocity ε q p) x = fderiv ℝ (condMean ε q p) x - fderiv ℝ (condMean ε q q) x :=
    fderiv_sub (analyticOnNhd_condMean ε (.inl hp) x (mem_univ x)).differentiableAt
      (analyticOnNhd_condMean ε (.inr rfl) x (mem_univ x)).differentiableAt
  rw [e, sub_apply, sub_apply, inner_sub_left, inner_sub_right, key p (.inl hp), key q (.inr rfl)]

theorem hasFDerivAt_centerVelocity (ε : Coeff) (p : PTwo V) (ha : ∀ i, 0 < a.1 i) (z : Fin n → V) :
    HasFDerivAt (centerVelocity ε p a) (fderiv ℝ (centerVelocity ε p a) z) z :=
  ((contDiff_centerVelocity ε p ha).differentiable one_ne_zero z).hasFDerivAt

/-- `D𝒱(z)` is self-adjoint for `⟨·,·⟩_a` -/
theorem weightedForm_fderiv_comm (ε : Coeff) (p : PTwo V) (ha : ∀ i, 0 < a.1 i) (z b c : Fin n → V) :
    weightedForm V a (fderiv ℝ (centerVelocity ε p a) z b) c = weightedForm V a (fderiv ℝ (centerVelocity ε p a) z c) b := by
  have h1 : HasFDerivAt (fun u => -weightedForm V a (centerVelocity ε p a u))
      (-(weightedForm V a).comp (fderiv ℝ (centerVelocity ε p a) z)) z :=
    ((weightedForm V a).hasFDerivAt.comp z (hasFDerivAt_centerVelocity ε p ha z)).neg
  have h2 := second_derivative_symmetric_of_eventually
    (Eventually.of_forall fun u => hasFDerivAt_sinkhornDiv_discrete ε p a u) h1 b c
  simpa using h2

/-- comparison with the derivatives of the velocity field of the fixed law -/
theorem weightedForm_fderiv_le (ε : Coeff) (hp : HasGaussianMoment p.meas) (ha : ∀ i, 0 < a.1 i) (z b : Fin n → V) :
    weightedForm V a (fderiv ℝ (centerVelocity ε p a) z b) b ≤
      ∑ i, a.1 i * ⟪fderiv ℝ (velocity ε (discrete a z) p) (z i) (b i), b i⟫ := by
  set s := discrete a z with hs
  obtain ⟨f, hf⟩ := exists_isDualPair_self ε s
  obtain ⟨φ, g, h⟩ := exists_isDualPair ε s p
  set H : V → ℝ := fun x => rowPotential ε s f x - rowPotential ε p g x with hH
  have dH : ∀ x, HasFDerivAt H (-innerSL ℝ (velocity ε s p x)) x := fun x =>
    ((hf.hasFDerivAt_rowPotential (.inr rfl) x).sub (h.hasFDerivAt_rowPotential (.inl hp) x)).congr_fderiv (by
      rw [velocity, map_sub, neg_sub])
  set ψ : ℝ → ℝ := fun t => sinkhornDiv ε (discrete a (z + t • b)) p - ∑ i, a.1 i * H (z i + t • b i) with hψ
  set ψ' : ℝ → ℝ := fun t => -weightedForm V a (centerVelocity ε p a (z + t • b)) b +
    ∑ i, a.1 i * ⟪velocity ε s p (z i + t • b i), b i⟫ with hψ'
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => z + t • b) b t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const b).const_add z
  have hli : ∀ i (t : ℝ), HasDerivAt (fun t : ℝ => z i + t • b i) (b i) t := fun i t => by
    simpa using ((hasDerivAt_id t).smul_const (b i)).const_add (z i)
  have h1 : ∀ t, HasDerivAt ψ (ψ' t) t := fun t => by
    have k1 := (hasFDerivAt_sinkhornDiv_discrete ε p a (z + t • b)).comp_hasDerivAt t (hl t)
    have k2 : HasDerivAt (fun t : ℝ => ∑ i, a.1 i * H (z i + t • b i))
        (∑ i, a.1 i * (-innerSL ℝ (velocity ε s p (z i + t • b i))) (b i)) t :=
      HasDerivAt.fun_sum fun i _ => (HasFDerivAt.comp_hasDerivAt (l := H) (f := fun t : ℝ => z i + t • b i) t
        (dH (z i + t • b i)) (hli i t)).const_mul (a.1 i)
    refine (k1.sub k2).congr_deriv ?_
    simp only [hψ', neg_apply, innerSL_apply_apply, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
  have h2 : HasDerivAt ψ' (-weightedForm V a (fderiv ℝ (centerVelocity ε p a) z b) b +
      ∑ i, a.1 i * ⟪fderiv ℝ (velocity ε s p) (z i) (b i), b i⟫) 0 := by
    have k0 := hasFDerivAt_centerVelocity ε p ha (z + (0 : ℝ) • b)
    have k1 := k0.comp_hasDerivAt (0 : ℝ) (hl 0)
    have k2 := (((weightedForm V a).flip b).hasFDerivAt (x := centerVelocity ε p a (z + (0 : ℝ) • b))).comp_hasDerivAt
      (0 : ℝ) k1
    have k3 : HasDerivAt (fun t : ℝ => ∑ i, a.1 i * ⟪velocity ε s p (z i + t • b i), b i⟫)
        (∑ i, a.1 i * ⟪fderiv ℝ (velocity ε s p) (z i + (0 : ℝ) • b i) (b i), b i⟫) 0 :=
      HasDerivAt.fun_sum fun i _ => by
        have k4 := (hasFDerivAt_velocity ε s hp (z i + (0 : ℝ) • b i)).comp_hasDerivAt (0 : ℝ) (hli i 0)
        have k5 := k4.inner ℝ (hasDerivAt_const (0 : ℝ) (b i))
        simp only [inner_zero_right, zero_add] at k5
        exact k5.const_mul (a.1 i)
    refine (k2.neg.add k3).congr_deriv ?_
    simp only [zero_smul, add_zero, ContinuousLinearMap.flip_apply]
  have h3 : ∀ t, ψ 0 ≤ ψ t := fun t => by
    have k1 : ∑ i, a.1 i * f (z i) = ∑ i, a.1 i * rowPotential ε s f (z i) := by
      rw [← integral_discrete, ← integral_discrete]
      exact (integral_congr_ae hf.rowPotential_ae_eq).symm
    have k2 : ∑ i, a.1 i * φ (z i) = ∑ i, a.1 i * rowPotential ε p g (z i) := by
      rw [← integral_discrete, ← integral_discrete]
      exact (integral_congr_ae h.rowPotential_ae_eq).symm
    have e0 : ψ 0 = payoff ε p p / 2 - ∫ y, g y ∂p.meas := by
      have k3 := (payoff_spec ε s s).1 f f hf
      have k4 := (payoff_spec ε s p).1 φ g h
      rw [hs, integral_discrete, ← hs, k1] at k3
      rw [hs, integral_discrete, ← hs, k2] at k4
      simp only [hψ, hH, zero_smul, add_zero, sinkhornDiv_eq_payoff, ← hs, k3, k4, mul_sub, Finset.sum_sub_distrib]
      ring
    have k5 := hf.le_payoff_discrete_self a (z + t • b)
    have k6 := payoff_discrete_le h.measurable_right h.integrable.2 (fun x => (h.rowFinite (.inl hp) x).1) a (z + t • b)
    rw [e0]
    simp only [hψ, hH, sinkhornDiv_eq_payoff, mul_sub, Finset.sum_sub_distrib]
    simp only [Pi.add_apply, Pi.smul_apply] at k5 k6
    linarith
  have := nonneg_of_hasDerivAt_of_min h1 h2 h3
  linarith

theorem weightedNorm_nonneg (a : Weights n) (b : Fin n → V) : 0 ≤ weightedNorm a b := Real.sqrt_nonneg _

theorem weightedNorm_sq (a : Weights n) (b : Fin n → V) : weightedNorm a b ^ 2 = ∑ i, a.1 i * ‖b i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_nonneg (a.2.1 i) (sq_nonneg _))

theorem weightedForm_self (a : Weights n) (b : Fin n → V) : weightedForm V a b b = weightedNorm a b ^ 2 := by
  rw [weightedForm_apply, weightedNorm_sq]; simp only [real_inner_self_eq_norm_sq]

theorem abs_weightedForm_le (a : Weights n) (b c : Fin n → V) : |weightedForm V a b c| ≤ weightedNorm a b * weightedNorm a c := by
  have h := abs_real_inner_le_norm (labelMap a b) (labelMap a c)
  rwa [norm_labelMap, norm_labelMap] at h

/-- a coordinate is bounded by the weighted norm -/
theorem norm_le_weightedNorm (ha : ∀ i, 0 < a.1 i) (b : Fin n → V) (i : Fin n) :
    ‖b i‖ ≤ (√(a.1 i))⁻¹ * weightedNorm a b := by
  have h0 := Real.sqrt_pos.2 (ha i)
  rw [inv_mul_eq_div, le_div_iff₀ h0, weightedNorm, ← Real.sqrt_sq (norm_nonneg (b i)), ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_comm]
  exact Finset.single_le_sum (f := fun i => a.1 i * ‖b i‖ ^ 2) (fun j _ => mul_nonneg (a.2.1 j) (sq_nonneg _)) (Finset.mem_univ i)

theorem norm_le_mul_weightedNorm (ha : ∀ i, 0 < a.1 i) (b : Fin n → V) :
    ‖b‖ ≤ (∑ i, (√(a.1 i))⁻¹) * weightedNorm a b := by
  have h0 : ∀ i, 0 ≤ (√(a.1 i))⁻¹ := fun i => inv_nonneg.2 (Real.sqrt_nonneg _)
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ => h0 i) (weightedNorm_nonneg a b))).2 fun i => ?_
  exact (norm_le_weightedNorm ha b i).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun i => (√(a.1 i))⁻¹) (fun j _ => h0 j) (Finset.mem_univ i)) (weightedNorm_nonneg a b))

theorem weightedNorm_le (a : Weights n) (b : Fin n → V) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, ‖b i‖ ≤ C) : weightedNorm a b ≤ C := by
  refine Real.sqrt_le_iff.2 ⟨hC, ?_⟩
  calc _ ≤ ∑ i, a.1 i * C ^ 2 := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h i) 2) (a.2.1 i)
    _ = C ^ 2 := by rw [← Finset.sum_mul, a.2.2, one_mul]

theorem weightedNorm_add_le (a : Weights n) (b c : Fin n → V) : weightedNorm a (b + c) ≤ weightedNorm a b + weightedNorm a c := by
  rw [← norm_labelMap, ← norm_labelMap, ← norm_labelMap, map_add]; exact norm_add_le _ _

theorem weightedNorm_smul (a : Weights n) (t : ℝ) (b : Fin n → V) : weightedNorm a (t • b) = |t| * weightedNorm a b := by
  rw [← norm_labelMap, ← norm_labelMap, map_smul, norm_smul, Real.norm_eq_abs]

/-- `‖J‖_{a→a} ≤ Λ(s)` -/
theorem weightedNorm_fderiv_le (ε : Coeff) (p : PTwo V) (ha : ∀ i, 0 < a.1 i) (z b : Fin n → V) :
    weightedNorm a (fderiv ℝ (centerVelocity ε p a) z b) ≤ forceBound ε p a z * weightedNorm a b := by
  set J := fderiv ℝ (centerVelocity ε p a) z
  have hB : BddAbove {c | ∃ b : Fin n → V, weightedNorm a b ≤ 1 ∧ c = weightedNorm a (J b)} := by
    have h0 : 0 ≤ ∑ i, (√(a.1 i))⁻¹ := Finset.sum_nonneg fun i _ => inv_nonneg.2 (Real.sqrt_nonneg _)
    refine ⟨‖J‖ * ∑ i, (√(a.1 i))⁻¹, ?_⟩
    rintro c ⟨b, hb, rfl⟩
    refine weightedNorm_le a _ (by positivity) fun i => (norm_le_pi_norm (J b) i).trans ((J.le_opNorm b).trans ?_)
    refine mul_le_mul_of_nonneg_left ((norm_le_mul_weightedNorm ha b).trans ?_) (norm_nonneg _)
    exact mul_le_of_le_one_right h0 hb
  rcases (weightedNorm_nonneg a b).eq_or_lt with h | h
  · have hb : b = 0 := norm_le_zero_iff.1 ((norm_le_mul_weightedNorm ha b).trans (by rw [← h, mul_zero]))
    rw [← h, mul_zero, hb, map_zero]
    simp [weightedNorm]
  · have h1 : weightedNorm a (J ((weightedNorm a b)⁻¹ • b)) ≤ forceBound ε p a z :=
      (le_csSup hB ⟨_, by rw [weightedNorm_smul, abs_of_pos (inv_pos.2 h), inv_mul_cancel₀ h.ne'], rfl⟩).trans (le_max_left _ _)
    rwa [map_smul, weightedNorm_smul, abs_of_pos (inv_pos.2 h), inv_mul_le_iff₀ h, mul_comm] at h1

theorem norm_fderiv_velocity_le (ε : Coeff) (p : PTwo V) (a : Weights n) (z : Fin n → V) (i : Fin n) :
    ‖fderiv ℝ (velocity ε (discrete a z) p) (z i)‖ ≤ forceBound ε p a z :=
  (le_ciSup (f := fun i => ‖fderiv ℝ (velocity ε (discrete a z) p) (z i)‖) (Finite.bddAbove_range _) i).trans (le_max_right _ _)

end SGF
