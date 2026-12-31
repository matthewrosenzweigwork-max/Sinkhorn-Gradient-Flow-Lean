module
public import SinkhornGradientFlow.Strict.Softmax
public import SinkhornGradientFlow.Strict.Labels
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! # The conditional means at the centers are continuously differentiable

For fixed positive weights and `s_u = ∑ a_i δ_{u_i}`, the map `u ↦ (B_{s_u,ν}(u_i))_i` is `C¹`, by the implicit function
theorem for the logarithms `b_i` of the first factor; manuscript l. 5542–5583. Only the second moment of `ν` is used. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {n : ℕ} {ε : Coeff} {ν : PTwo V}

/-- `(u,b) ↦ (b_i + u_i·y/ε)_i` -/
def exponentMap (n : ℕ) (ε : Coeff) (y : V) : (Fin n → V) × (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  .pi fun i => (ε.1)⁻¹ • (innerSL ℝ y).comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => V) i).comp
      (.fst ℝ (Fin n → V) (Fin n → ℝ))) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp (.snd ℝ (Fin n → V) (Fin n → ℝ))

theorem exponentMap_apply (ε : Coeff) (y : V) (z : (Fin n → V) × (Fin n → ℝ)) (i : Fin n) :
    exponentMap n ε y z i = ⟪z.1 i, y⟫ / ε.1 + z.2 i := by
  change (ε.1)⁻¹ * ⟪y, z.1 i⟫ + z.2 i = _
  rw [real_inner_comm]; ring

theorem norm_exponentMap_le (n : ℕ) (ε : Coeff) (y : V) : ‖exponentMap n ε y‖ ≤ ((ε.1)⁻¹ + 1) * (1 + ‖y‖) := by
  have hε := inv_pos.2 ε.2
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [exponentMap_apply, div_eq_inv_mul]
  have h1 : ‖z.1 i‖ ≤ ‖z‖ := (norm_le_pi_norm z.1 i).trans (norm_fst_le z)
  have h2 : ‖z.2 i‖ ≤ ‖z‖ := (norm_le_pi_norm z.2 i).trans (norm_snd_le z)
  have h3 : ‖(ε.1)⁻¹ * ⟪z.1 i, y⟫‖ ≤ (ε.1)⁻¹ * (‖z‖ * ‖y‖) := by
    rw [norm_mul, Real.norm_of_nonneg hε.le]
    exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))) hε.le
  refine (norm_add_le _ _).trans ((add_le_add h3 h2).trans ?_)
  nlinarith [mul_nonneg hε.le (norm_nonneg z), mul_nonneg (norm_nonneg y) (norm_nonneg z)]

theorem continuous_exponentMap (n : ℕ) (ε : Coeff) : Continuous (exponentMap n ε : V → _) := by
  refine continuous_clm_apply.2 fun z => continuous_pi fun i => ?_
  simp only [exponentMap_apply]
  fun_prop

/-- the conditional probabilities of the labels given `y` -/
def labelProb (ε : Coeff) (z : (Fin n → V) × (Fin n → ℝ)) (y : V) : Fin n → ℝ := softmax (exponentMap n ε y z)

theorem labelProb_pos (ε : Coeff) (z : (Fin n → V) × (Fin n → ℝ)) (y : V) (i : Fin n) : 0 < labelProb ε z y i := softmax_pos _ i

theorem labelProb_le_one (ε : Coeff) (z : (Fin n → V) × (Fin n → ℝ)) (y : V) (i : Fin n) : labelProb ε z y i ≤ 1 :=
  softmax_le_one _ i

/-- the equations `∫ w_i dν = a_i` together with the normalization `∑ b_i = 0` -/
def labelSystem (ε : Coeff) (ν : PTwo V) (a : Weights n) (z : (Fin n → V) × (Fin n → ℝ)) (i : Fin n) : ℝ :=
  ∫ y, labelProb ε z y i • (1 : ℝ) ∂ν.meas - a.1 i + a.1 i * ∑ j, z.2 j

theorem contDiff_labelSystem (ε : Coeff) (ν : PTwo V) (a : Weights n) : ContDiff ℝ 1 (labelSystem ε ν a) := by
  refine contDiff_pi.2 fun i => ?_
  have h1 := (contDiff_integral_softmax ν (continuous_exponentMap n ε) (norm_exponentMap_le n ε) (k := fun _ => (1 : ℝ))
    continuous_const (fun y => by simp) i).1
  have h2 : ContDiff ℝ 1 fun z : (Fin n → V) × (Fin n → ℝ) => ∑ j, z.2 j :=
    ContDiff.sum fun j _ => contDiff_pi.1 contDiff_snd j
  exact (h1.sub contDiff_const).add (contDiff_const.mul h2)

theorem contDiff_integral_labelProb (ε : Coeff) (ν : PTwo V) (i : Fin n) :
    ContDiff ℝ 1 fun z : (Fin n → V) × (Fin n → ℝ) => ∫ y, labelProb ε z y i • y ∂ν.meas :=
  (contDiff_integral_softmax ν (continuous_exponentMap n ε) (norm_exponentMap_le n ε) (k := fun y => y)
    continuous_id (fun y => by simp) i).1

theorem continuous_labelProb (ε : Coeff) (z : (Fin n → V) × (Fin n → ℝ)) (i : Fin n) : Continuous fun y => labelProb ε z y i :=
  (continuous_softmax i).comp ((continuous_exponentMap n ε).clm_apply continuous_const)

theorem integrable_labelProb_mul (ε : Coeff) (z : (Fin n → V) × (Fin n → ℝ)) (i : Fin n) {F : V → ℝ} (hF : Continuous F)
    {C : ℝ} (hC : ∀ y, |F y| ≤ C) : Integrable (fun y => labelProb ε z y i * F y) ν.meas :=
  Integrable.of_bound ((continuous_labelProb ε z i).mul hF).aestronglyMeasurable C (ae_of_all _ fun y => by
    rw [norm_mul, Real.norm_of_nonneg (labelProb_pos ε z y i).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (labelProb_le_one ε z y i)).trans (hC y))

theorem labelSystem_eq_zero [NeZero n] {a : Weights n} {z : (Fin n → V) × (Fin n → ℝ)} (h : labelSystem ε ν a z = 0) (i : Fin n) :
    ∫ y, labelProb ε z y i ∂ν.meas = a.1 i := by
  have h1 : ∀ i, ∫ y, labelProb ε z y i ∂ν.meas - a.1 i + a.1 i * ∑ j, z.2 j = 0 := fun i => by
    simpa [labelSystem] using congrFun h i
  have h2 : ∑ i, ∫ y, labelProb ε z y i ∂ν.meas = 1 := by
    rw [← integral_finsetSum _ fun i _ => by
      simpa using integrable_labelProb_mul (ν := ν) ε z i (F := fun _ => 1) continuous_const (C := 1) (fun _ => by simp)]
    simp [labelProb, sum_softmax]
  have h3 : ∑ i, (∫ y, labelProb ε z y i ∂ν.meas - a.1 i + a.1 i * ∑ j, z.2 j) = 0 := Finset.sum_eq_zero fun i _ => h1 i
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h2, a.2.2, ← Finset.sum_mul, a.2.2, one_mul, sub_self, zero_add] at h3
  have := h1 i
  rw [h3] at this
  linarith

theorem fderiv_labelSystem_inr (ε : Coeff) (ν : PTwo V) (a : Weights n) (z : (Fin n → V) × (Fin n → ℝ)) (c : Fin n → ℝ) (i : Fin n) :
    (fderiv ℝ (labelSystem ε ν a) z ∘L .inr ℝ (Fin n → V) (Fin n → ℝ)) c i =
      ∫ y, labelProb ε z y i * (c i - ∑ j, labelProb ε z y j * c j) ∂ν.meas + a.1 i * ∑ j, c j := by
  obtain ⟨h1, h2⟩ := contDiff_integral_softmax ν (continuous_exponentMap n ε) (norm_exponentMap_le n ε) (k := fun _ => (1 : ℝ))
    continuous_const (fun y => by simp) i
  have d1 := (h1.differentiable one_ne_zero z).hasFDerivAt
  have d2 : HasFDerivAt (fun z : (Fin n → V) × (Fin n → ℝ) => ∑ j, z.2 j)
      (∑ j, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp (.snd ℝ (Fin n → V) (Fin n → ℝ))) z :=
    HasFDerivAt.fun_sum fun j _ => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
      (.snd ℝ (Fin n → V) (Fin n → ℝ))).hasFDerivAt
  have d3 := (d1.sub_const (a.1 i)).add (d2.const_mul (a.1 i))
  have d4 : HasFDerivAt (fun z => labelSystem ε ν a z i) ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
      (fderiv ℝ (labelSystem ε ν a) z)) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt.comp z
      (((contDiff_labelSystem ε ν a).differentiable one_ne_zero) z).hasFDerivAt
  have e := congrArg (fun L => L ((0 : Fin n → V), c)) (d4.unique d3)
  have e1 : ∀ y, exponentMap n ε y ((0 : Fin n → V), c) = c := fun y => funext fun j => by simp [exponentMap_apply]
  refine Eq.trans e ?_
  rw [add_apply, h2]
  simp only [e1, softmaxDeriv_apply, smul_eq_mul, mul_one, smul_apply, sum_apply]
  rfl

theorem isInvertible_fderiv_labelSystem [NeZero n] (ε : Coeff) (ν : PTwo V) (a : Weights n)
    (z : (Fin n → V) × (Fin n → ℝ)) :
    (fderiv ℝ (labelSystem ε ν a) z ∘L .inr ℝ (Fin n → V) (Fin n → ℝ)).IsInvertible := by
  set A := fderiv ℝ (labelSystem ε ν a) z ∘L .inr ℝ (Fin n → V) (Fin n → ℝ) with hA
  have hinj : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun c hc => ?_
    have h1 : ∀ i, ∫ y, labelProb ε z y i * (c i - ∑ j, labelProb ε z y j * c j) ∂ν.meas + a.1 i * ∑ j, c j = 0 := fun i => by
      rw [← fderiv_labelSystem_inr, ← hA, hc]; rfl
    set m : V → ℝ := fun y => ∑ j, labelProb ε z y j * c j with hm
    have hs : ∀ y, ∑ i, labelProb ε z y i = 1 := fun y => sum_softmax _
    have hp : ∀ y i, 0 < labelProb ε z y i := fun y i => softmax_pos _ i
    have hmc : Continuous m := continuous_finsetSum _ fun j _ => (continuous_labelProb ε z j).mul continuous_const
    have hmb : ∀ y, |m y| ≤ ‖c‖ := fun y => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ j, labelProb ε z y j * ‖c‖ := Finset.sum_le_sum fun j _ => by
            rw [abs_mul, abs_of_pos (hp y j)]
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm c j) (hp y j).le
        _ = ‖c‖ := by rw [← Finset.sum_mul, hs, one_mul]
    have hi : ∀ i, Integrable (fun y => labelProb ε z y i * (c i - m y)) ν.meas := fun i =>
      integrable_labelProb_mul ε z i (by fun_prop) (C := ‖c‖ + ‖c‖) fun y =>
        (abs_sub _ _).trans (add_le_add (norm_le_pi_norm c i) (hmb y))
    -- the sum of the equations
    have h2 : ∑ j, c j = 0 := by
      have h3 : ∑ i, (∫ y, labelProb ε z y i * (c i - m y) ∂ν.meas + a.1 i * ∑ j, c j) = 0 :=
        Finset.sum_eq_zero fun i _ => h1 i
      rw [Finset.sum_add_distrib, ← integral_finsetSum _ fun i _ => hi i, ← Finset.sum_mul, a.2.2, one_mul] at h3
      have h4 : ∀ y, ∑ i, labelProb ε z y i * (c i - m y) = 0 := fun y => by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
        exact sub_self _
      simpa [h4] using h3
    -- the variance vanishes
    have h5 : ∫ y, ∑ i, labelProb ε z y i * (c i - m y) ^ 2 ∂ν.meas = 0 := by
      have h6 : ∀ y, ∑ i, labelProb ε z y i * (c i - m y) ^ 2 = ∑ i, c i * (labelProb ε z y i * (c i - m y)) := fun y => by
        have h7 : ∑ i, m y * (labelProb ε z y i * (c i - m y)) = 0 := by
          rw [← Finset.mul_sum]
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
          rw [show ∑ i, labelProb ε z y i * c i = m y from rfl]; ring
        rw [← sub_zero (∑ i, c i * _), ← h7, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp only [h6]
      rw [integral_finsetSum _ fun i _ => (hi i).const_mul _]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_const_mul]
      have := h1 i
      rw [h2, mul_zero, add_zero] at this
      rw [this, mul_zero]
    have h8 : ∀ y, 0 ≤ ∑ i, labelProb ε z y i * (c i - m y) ^ 2 := fun y =>
      Finset.sum_nonneg fun i _ => mul_nonneg (hp y i).le (sq_nonneg _)
    have h9 : Integrable (fun y => ∑ i, labelProb ε z y i * (c i - m y) ^ 2) ν.meas :=
      integrable_finsetSum _ fun i _ => integrable_labelProb_mul ε z i (by fun_prop) (C := (‖c‖ + ‖c‖) ^ 2) fun y => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (norm_le_pi_norm c i) (hmb y))) 2
    obtain ⟨y, hy⟩ := ((integral_eq_zero_iff_of_nonneg h8 h9).1 h5).exists
    have h10 : ∀ i, c i = m y := fun i => by
      have h11 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hp y i).le (sq_nonneg (c i - m y))).1 hy i
        (Finset.mem_univ i)
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h11).resolve_left (hp y i).ne'))
    have h12 : (n : ℝ) * m y = 0 := by
      rw [← h2, Finset.sum_congr rfl fun i _ => h10 i]; simp
    have h13 : m y = 0 := (mul_eq_zero.1 h12).resolve_left (Nat.cast_ne_zero.2 (NeZero.ne n))
    exact funext fun i => by rw [h10, h13]; rfl
  exact ⟨(LinearEquiv.ofInjectiveEndo A.toLinearMap hinj).toContinuousLinearEquiv, ContinuousLinearMap.ext fun d => rfl⟩

end SGF
