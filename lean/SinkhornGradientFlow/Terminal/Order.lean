module
public import SinkhornGradientFlow.Terminal.Scaled
import SinkhornGradientFlow.Empirical.Descent
import SinkhornGradientFlow.Empirical.Hessian
import SinkhornGradientFlow.Empirical.Labels
import SinkhornGradientFlow.Plans.SelfFactor

/-! # The upper Hessian bound and the preservation of strict order

Manuscript, Section 6.2: (sc:hessian), lines 8204–8208, and "Preservation of strict order", lines 8308–8334. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

section hessian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {N : ℕ} [NeZero N]

/-- **(sc:hessian)**: `D²E(X)[H,H] ≤ ½ D²_X A(q_X,q_X)[H,H] ≤ L_N ‖H‖₂²` -/
theorem energy_hessian_le (ε : Coeff) {ν : PTwo V} (hν : ν.meas.support.Finite) (X H : Fin N → V) :
    iteratedFDeriv ℝ 2 (fun X : Fin N → V => sinkhornDiv ε (empirical X) ν) X ![H, H] ≤
        iteratedFDeriv ℝ 2 (fun X : Fin N → V => payoff ε (empirical X) (empirical X) / 2) X ![H, H] ∧
      iteratedFDeriv ℝ 2 (fun X : Fin N → V => payoff ε (empirical X) (empirical X) / 2) X ![H, H] ≤
        descentConst N * avgNorm H ^ 2 := by
  refine ⟨?_, by rw [avgNorm_sq]; exact ((empirical_descent ε ν).1.2 X H).2⟩
  have hs := contDiff_payoff_empirical_self (N := N) (V := V) ε
  have hc : ContDiff ℝ 2 fun X : Fin N → V => payoff ε (empirical X) ν := contDiff_iff_contDiffAt.2 fun X =>
    (analyticOnNhd_payoff_empirical (N := N) ε hν X (mem_univ X)).contDiffAt
  have he : ContDiff ℝ 2 fun X : Fin N → V => sinkhornDiv ε (empirical X) ν := contDiff_iff_contDiffAt.2 fun X =>
    (analyticOnNhd_sinkhornDiv_empirical (N := N) ε hν X (mem_univ X)).contDiffAt
  obtain ⟨c1, c2⟩ := hasDerivAt_line hc X H
  obtain ⟨s1, s2⟩ := hasDerivAt_line hs X H
  obtain ⟨e1, e2⟩ := hasDerivAt_line he X H
  replace c2 := c2 0
  replace s2 := s2 0
  replace e2 := e2 0
  -- the cross payoff is convex
  set l := (N : ℝ)⁻¹ * ∑ i, ⟪H i, condMean ε (empirical X) ν (X i)⟫ with hl
  have hmin : ∀ t : ℝ, payoff ε (empirical (X + (0 : ℝ) • H)) ν - id (0 : ℝ) * l ≤ payoff ε (empirical (X + t • H)) ν - id t * l :=
    fun t => by
      have h1 := average_inner_le_payoff_sub ε ν X (X + t • H)
      have h2 : (N : ℝ)⁻¹ * ∑ i, ⟪(X + t • H) i - X i, condMean ε (empirical X) ν (X i)⟫ = t * l := by
        rw [hl, mul_left_comm, Finset.mul_sum (s := Finset.univ) (a := t)]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, real_inner_smul_left]
      rw [h2] at h1
      simp only [zero_smul, add_zero, id, zero_mul, sub_zero]
      linarith
  have h2 := nonneg_of_hasDerivAt_of_min (fun t => (c1 t).sub ((hasDerivAt_id t).mul_const l))
    (c2.sub (hasDerivAt_const (0 : ℝ) (1 * l))) hmin
  -- the energy is the self payoff minus the cross payoff
  have e3 : (fun t : ℝ => sinkhornDiv ε (empirical (X + t • H)) ν) = fun t : ℝ =>
      payoff ε (empirical (X + t • H)) (empirical (X + t • H)) / 2 - payoff ε (empirical (X + t • H)) ν + payoff ε ν ν / 2 :=
    funext fun t => by rw [sinkhornDiv_eq_payoff]; ring
  have e4 : (fun t : ℝ => fderiv ℝ (fun X : Fin N → V => sinkhornDiv ε (empirical X) ν) (X + t • H) H) = fun t : ℝ =>
      fderiv ℝ (fun X : Fin N → V => payoff ε (empirical X) (empirical X) / 2) (X + t • H) H -
        fderiv ℝ (fun X : Fin N → V => payoff ε (empirical X) ν) (X + t • H) H := funext fun t => by
    have h3 := e1 t
    rw [e3] at h3
    exact h3.unique (((s1 t).fun_sub (c1 t)).add_const _)
  rw [e4] at e2
  have h3 := e2.unique (s2.fun_sub c2)
  rw [zero_smul, add_zero] at h2 h3
  linarith

omit [NeZero N] in
theorem sum_inner_swap {i j : Fin N} (hij : i ≠ j) (X F : Fin N → V) :
    ∑ k, ⟪X k - X (Equiv.swap i j k), F k⟫ = ⟪X i - X j, F i - F j⟫ := by
  classical
  rw [Finset.sum_eq_add i j hij (fun k _ hk => by rw [Equiv.swap_apply_of_ne_of_ne hk.1 hk.2, sub_self, inner_zero_left])
    (fun h => absurd (Finset.mem_univ i) h) (fun h => absurd (Finset.mem_univ j) h), Equiv.swap_apply_left,
    Equiv.swap_apply_right, inner_sub_right, ← neg_sub (X i) (X j), inner_neg_left, ← sub_eq_add_neg]

theorem empirical_comp_perm (X : Fin N → V) (σ : Equiv.Perm (Fin N)) : (empirical fun k => X (σ k)) = empirical X := by
  refine PTwo.ext_meas ?_
  rw [empirical_meas, empirical_meas, empiricalMeasure, empiricalMeasure]
  congr 1
  exact Equiv.sum_comp σ fun k => Measure.dirac (X k)

/-- the gradient inequality between a configuration and a transposition of two labels, l. 8312–8322; the target is
arbitrary -/
theorem neg_le_inner_posVelocity_sub (ε : Coeff) (ν : PTwo V) (X : Fin N → V) (i j : Fin N) :
    -(descentConst N * ‖X i - X j‖ ^ 2) ≤ ⟪X i - X j, posVelocity ε ν X i - posVelocity ε ν X j⟫ := by
  classical
  rcases eq_or_ne i j with rfl | hij
  · simp
  have hN : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  set Z : Fin N → V := fun k => X (Equiv.swap i j k) with hZ
  have hZe : empirical Z = empirical X := empirical_comp_perm X _
  -- the cross payoff
  have h1 := average_inner_le_payoff_sub ε ν X Z
  rw [hZe, sub_self] at h1
  have e1 : ∑ k, ⟪Z k - X k, condMean ε (empirical X) ν (X k)⟫ =
      -⟪X i - X j, condMean ε (empirical X) ν (X i) - condMean ε (empirical X) ν (X j)⟫ := by
    rw [← sum_inner_swap hij X fun k => condMean ε (empirical X) ν (X k), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [← inner_neg_left, neg_sub]
  rw [e1] at h1
  have h1' : 0 ≤ ⟪X i - X j, condMean ε (empirical X) ν (X i) - condMean ε (empirical X) ν (X j)⟫ := by
    by_contra h
    push Not at h
    nlinarith
  -- the self payoff
  obtain ⟨-, f2⟩ := hasDerivAt_line (contDiff_payoff_empirical_self (N := N) (V := V) ε) Z (X - Z)
  have d1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => descentConst N * avgNorm (X - Z) ^ 2 * t -
      fderiv ℝ (fun X : Fin N → V => payoff ε (empirical X) (empirical X) / 2) (Z + t • (X - Z)) (X - Z))
      (descentConst N * avgNorm (X - Z) ^ 2 -
        iteratedFDeriv ℝ 2 (fun X : Fin N → V => payoff ε (empirical X) (empirical X) / 2) (Z + t • (X - Z)) ![X - Z, X - Z]) t :=
    fun t => by simpa using ((hasDerivAt_id t).const_mul (descentConst N * avgNorm (X - Z) ^ 2)).fun_sub (f2 t)
  have m1 := monotone_of_deriv_nonneg (fun t => (d1 t).differentiableAt) fun t => by
    rw [(d1 t).deriv, sub_nonneg, avgNorm_sq]; exact ((empirical_descent ε ν).1.2 _ _).2
  have h2 := m1 (zero_le_one (α := ℝ))
  simp only [mul_zero, zero_smul, add_zero, mul_one, one_smul, add_sub_cancel, (self_payoff_gradient ε _ _).1] at h2
  have e2 : ∑ k, ⟪(X - Z) k, condMean ε (empirical X) (empirical X) (X k)⟫ =
      ⟪X i - X j, condMean ε (empirical X) (empirical X) (X i) - condMean ε (empirical X) (empirical X) (X j)⟫ :=
    sum_inner_swap hij X fun k => condMean ε (empirical X) (empirical X) (X k)
  have e3 : ∑ k, ⟪(X - Z) k, condMean ε (empirical Z) (empirical Z) (Z k)⟫ =
      -⟪X i - X j, condMean ε (empirical X) (empirical X) (X i) - condMean ε (empirical X) (empirical X) (X j)⟫ := by
    rw [hZe]
    refine (sum_inner_swap hij X fun k => condMean ε (empirical X) (empirical X) (Z k)).trans ?_
    simp only [hZ, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [← inner_neg_right, neg_sub]
  have e4 : avgNorm (X - Z) ^ 2 = (N : ℝ)⁻¹ * (2 * ‖X i - X j‖ ^ 2) := by
    rw [avgNorm_sq]
    congr 1
    simp only [← real_inner_self_eq_norm_sq]
    refine (sum_inner_swap hij X fun k => X k - Z k).trans ?_
    simp only [hZ, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [show X i - X j - (X j - X i) = (2 : ℝ) • (X i - X j) by rw [two_smul]; abel, real_inner_smul_right]
  rw [e2, e3, e4] at h2
  have h3 : ⟪X i - X j, condMean ε (empirical X) (empirical X) (X i) - condMean ε (empirical X) (empirical X) (X j)⟫ ≤
      descentConst N * ‖X i - X j‖ ^ 2 := by
    refine le_of_mul_le_mul_left ?_ (mul_pos two_pos hN)
    linarith
  have e5 : posVelocity ε ν X i - posVelocity ε ν X j =
      condMean ε (empirical X) ν (X i) - condMean ε (empirical X) ν (X j) -
        (condMean ε (empirical X) (empirical X) (X i) - condMean ε (empirical X) (empirical X) (X j)) := by
    simp only [posVelocity, velocity]; abel
  rw [e5, inner_sub_right]
  linarith

theorem support_empirical (X : Fin N → V) : (empirical X).meas.support = range X := by
  refine Subset.antisymm (Measure.support_subset_of_isClosed (finite_range X).isClosed ?_) ?_
  · rw [mem_ae_iff, empirical_meas, empiricalMeasure]
    simp [(finite_range X).measurableSet.compl]
  · rintro _ ⟨i, rfl⟩
    exact forall_of_ae_empirical (x := X) (p := fun y => y ∈ (empirical X).meas.support) Measure.support_mem_ae i

/-- the atoms of the law of distinct positions have mass at most `1/N` -/
theorem empirical_singleton_le {X : Fin N → V} (hX : Function.Injective X) (y : V) :
    (empirical X).meas {y} ≤ (N : ℝ≥0∞)⁻¹ := by
  classical
  have h1 := lintegral_empirical X (F := indicator {y} 1) (measurable_one.indicator (measurableSet_singleton y))
  rw [lintegral_indicator_one (measurableSet_singleton y)] at h1
  rw [h1]
  refine mul_le_of_le_one_right' ?_
  by_cases h : ∃ i, X i = y
  · obtain ⟨i, rfl⟩ := h
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [hX.ne hk]) (by simp)]
    simp
  · push Not at h
    simp [h]
end hessian

section line
variable {N : ℕ} [NeZero N] (ε : Coeff) (ν : PTwo ℝ)

/-- one step keeps strict order, with the factor `1 - h L_N` (l. 8324) -/
theorem sub_le_particleStep_sub {h : ℝ} (hh : 0 ≤ h) (X : Fin N → ℝ) {i j : Fin N} (hij : X j < X i) :
    (1 - h * descentConst N) * (X i - X j) ≤ particleStep ε ν h X i - particleStep ε ν h X j := by
  have h1 := neg_le_inner_posVelocity_sub ε ν X i j
  rw [Real.norm_eq_abs, sq_abs, real_inner_eq_re_inner, RCLike.inner_apply] at h1
  simp only [RCLike.re_to_real, conj_trivial] at h1
  have h0 : 0 < X i - X j := sub_pos.2 hij
  have h2 : -(descentConst N * (X i - X j)) ≤ posVelocity ε ν X i - posVelocity ε ν X j := by
    refine le_of_mul_le_mul_right ?_ h0
    linarith
  rw [particleStep_eq]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left h2 hh]

/-- **distinct labels stay ordered**, discrete time (l. 8330): `X_i^k - X_j^k ≥ (1 - h L_N)^k (X_i^0 - X_j^0) > 0` -/
theorem order_step {h : ℝ} (hh : 0 < h) (hh' : h < (descentConst N)⁻¹) {X : ℕ → Fin N → ℝ}
    (hX : ∀ k, X (k + 1) = particleStep ε ν h (X k)) {i j : Fin N} (hij : X 0 j < X 0 i) (k : ℕ) :
    0 < (1 - h * descentConst N) ^ k * (X 0 i - X 0 j) ∧
      (1 - h * descentConst N) ^ k * (X 0 i - X 0 j) ≤ X k i - X k j := by
  have hL : 0 < 1 - h * descentConst N := by
    have hp : 0 < descentConst N := inv_pos.1 (hh.trans hh')
    have := mul_lt_mul_of_pos_right hh' hp
    rw [inv_mul_cancel₀ hp.ne'] at this
    linarith
  have h0 : ∀ k, 0 < (1 - h * descentConst N) ^ k * (X 0 i - X 0 j) := fun k => mul_pos (pow_pos hL k) (sub_pos.2 hij)
  refine ⟨h0 k, ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hX, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hL.le).trans (sub_le_particleStep_sub ε ν hh.le _ (sub_pos.1 ((h0 k).trans_le ih)))

/-- **distinct labels stay ordered**, continuous time (l. 8326 and 8331): `d(X_i - X_j)/dt ≥ -L_N (X_i - X_j)` and
`X_i(t) - X_j(t) ≥ e^{-L_N t} (X_i^0 - X_j^0) > 0` -/
theorem order_flow {x : ℝ → Fin N → ℝ} (hx : ∀ t ≥ 0, HasDerivWithinAt x (posVelocity ε ν (x t)) (Ici 0) t)
    {i j : Fin N} (hij : x 0 j < x 0 i) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => x t i - x t j) (posVelocity ε ν (x t) i - posVelocity ε ν (x t) j) (Ici 0) t ∧
      -(descentConst N * (x t i - x t j)) ≤ posVelocity ε ν (x t) i - posVelocity ε ν (x t) j ∧
      0 < Real.exp (-(descentConst N * t)) * (x 0 i - x 0 j) ∧
      Real.exp (-(descentConst N * t)) * (x 0 i - x 0 j) ≤ x t i - x t j := by
  set L := descentConst N with hL
  set w : ℝ → ℝ := fun t => x t i - x t j with hw
  have hw0 : 0 < w 0 := sub_pos.2 hij
  have d : ∀ t ≥ 0, HasDerivWithinAt w (posVelocity ε ν (x t) i - posVelocity ε ν (x t) j) (Ici 0) t := fun t ht =>
    (hasDerivWithinAt_pi.1 (hx t ht) i).fun_sub (hasDerivWithinAt_pi.1 (hx t ht) j)
  have h1 : ∀ t, -(L * w t ^ 2) ≤ (posVelocity ε ν (x t) i - posVelocity ε ν (x t) j) * w t := fun t => by
    have h1 := neg_le_inner_posVelocity_sub ε ν (x t) i j
    rw [Real.norm_eq_abs, sq_abs, real_inner_eq_re_inner, RCLike.inner_apply] at h1
    simpa only [RCLike.re_to_real, conj_trivial] using h1
  -- `e^{2Lt} w²` is nondecreasing
  have d2 : ∀ t ≥ 0, HasDerivWithinAt (fun t => (Real.exp (L * t) * w t) ^ 2)
      (2 * (Real.exp (L * t) * w t) * (Real.exp (L * t) * L * w t +
        Real.exp (L * t) * (posVelocity ε ν (x t) i - posVelocity ε ν (x t) j))) (Ici 0) t := fun t ht => by
    have h2 : HasDerivWithinAt (fun t => Real.exp (L * t)) (Real.exp (L * t) * L) (Ici 0) t := by
      simpa using (((hasDerivAt_id t).const_mul L).exp).hasDerivWithinAt
    simpa using (h2.fun_mul (d t ht)).fun_pow 2
  have m2 : MonotoneOn (fun t => (Real.exp (L * t) * w t) ^ 2) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (fun t ht => (d2 t ht).continuousWithinAt)
      (fun t ht => (d2 t (interior_subset ht)).mono interior_subset) fun t _ => ?_
    have h3 : 2 * (Real.exp (L * t) * w t) * (Real.exp (L * t) * L * w t +
        Real.exp (L * t) * (posVelocity ε ν (x t) i - posVelocity ε ν (x t) j)) =
        2 * Real.exp (L * t) ^ 2 * (L * w t ^ 2 + (posVelocity ε ν (x t) i - posVelocity ε ν (x t) j) * w t) := by ring
    rw [h3]
    exact mul_nonneg (by positivity) (by linarith [h1 t])
  have h2 : ∀ t ≥ 0, w 0 ^ 2 ≤ (Real.exp (L * t) * w t) ^ 2 := fun t ht => by
    simpa using m2 self_mem_Ici ht ht
  have hpos : ∀ t ≥ 0, 0 < w t := fun t ht => by
    by_contra hneg
    push Not at hneg
    obtain ⟨s, hs, hs0⟩ := isPreconnected_Icc.intermediate_value₂ (right_mem_Icc.2 ht) (left_mem_Icc.2 ht)
      (fun s hs => (d s hs.1).continuousWithinAt.mono Icc_subset_Ici_self) (continuousOn_const (c := (0 : ℝ))) hneg hw0.le
    have := h2 s hs.1
    rw [hs0, mul_zero] at this
    nlinarith
  refine ⟨d t ht, ?_, mul_pos (Real.exp_pos _) hw0, ?_⟩
  · refine le_of_mul_le_mul_right ?_ (hpos t ht)
    linarith [h1 t]
  · have h3 := abs_le_of_sq_le_sq' (h2 t ht) (mul_nonneg (Real.exp_pos _).le (hpos t ht).le)
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    exact h3.2

/-- the update is strictly increasing on the occupied sites -/
theorem strictMonoOn_step {h : ℝ} (hh : 0 < h) (hh' : h < (descentConst N)⁻¹) (X : Fin N → ℝ) :
    StrictMonoOn (fun y => y + h * velocity ε (empirical X) ν y) (empirical X).meas.support := by
  rw [support_empirical]
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
  have h1 := order_step ε ν hh hh' (X := fun k => (particleStep ε ν h)^[k] X)
    (fun k => Function.iterate_succ_apply' _ _ _) (i := j) (j := i) hij 1
  exact sub_pos.1 (h1.1.trans_le h1.2)

end line
end SGF
