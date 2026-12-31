module
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Ring.Units

/-! # The operator `-ε Q* (1 - (S S*)²)⁻¹ Q`

The linearized operator in terms of the smoothing operator `S` (restricted to functions of mean zero) and its gradient `Q`; compare the
formula `A = -ε D (1 - P²)⁻¹ div` of l. 5197–5215. Symmetry, sign and compactness are visible in this form. -/

public section
open Filter Topology Set
open scoped InnerProductSpace RealInnerProductSpace InnerProduct
noncomputable section
namespace SGF.Lin
variable {F Z G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [CompleteSpace Z] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- `1 - T²` is bijective for a contraction `T` -/
theorem exists_inverse_one_sub_sq {T : F →L[ℝ] F} (hT : ‖T‖ < 1) :
    ∃ R : F →L[ℝ] F, (∀ x, R x - T (T (R x)) = x) ∧ ∀ x, R (x - T (T x)) = x := by
  have h1 : ‖T * T‖ < 1 := (norm_mul_le T T).trans_lt (by nlinarith [norm_nonneg T])
  set u := Units.oneSub (T * T) h1
  refine ⟨((u⁻¹ : (F →L[ℝ] F)ˣ) : F →L[ℝ] F), fun x => ?_, fun x => ?_⟩
  · exact congrArg (fun A : F →L[ℝ] F => A x) u.mul_inv
  · exact congrArg (fun A : F →L[ℝ] F => A x) u.inv_mul

theorem norm_adjoint_comp_lt_one {S : F →L[ℝ] Z} (hS : ‖S‖ < 1) : ‖S† ∘L S‖ < 1 ∧ ‖S ∘L S†‖ < 1 := by
  have h : ‖S†‖ = ‖S‖ := LinearIsometryEquiv.norm_map _ S
  have h1 := ContinuousLinearMap.opNorm_comp_le (S†) S
  have h2 := ContinuousLinearMap.opNorm_comp_le S (S†)
  rw [h] at h1 h2
  constructor <;> nlinarith [norm_nonneg S]

theorem exists_solution {S : F →L[ℝ] Z} (hS : ‖S‖ < 1) (f : F) : ∃ u : F, u - (S†) (S ((S†) (S u))) = f := by
  obtain ⟨R, hR, -⟩ := exists_inverse_one_sub_sq (norm_adjoint_comp_lt_one hS).1
  exact ⟨R f, hR f⟩

/-- **the operator** -/
theorem exists_generator {S : F →L[ℝ] Z} (hS : ‖S‖ < 1) {Q : G →L[ℝ] Z} (hQ : IsCompactOperator Q) (hQi : ∀ H, Q H = 0 → H = 0)
    {e : ℝ} (he : 0 < e) :
    ∃ A : G →L[ℝ] G, IsCompactOperator A ∧ (∀ H K, ⟪A H, K⟫ = ⟪H, A K⟫) ∧ (∀ H, ⟪A H, H⟫ ≤ 0) ∧ (∀ H, A H = 0 → H = 0) ∧
      ∀ H f u, S f = Q H → u - (S†) (S ((S†) (S u))) = f → ∀ K, ⟪A H, K⟫ = -e * ⟪S u, Q K⟫ := by
  have hT := (norm_adjoint_comp_lt_one hS).2
  set T : Z →L[ℝ] Z := S ∘L S† with hTdef
  have hsT : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫ := fun x y => by
    rw [hTdef, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_left]
  obtain ⟨R, hR, hR'⟩ := exists_inverse_one_sub_sq hT
  have hsR : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫ := fun x y => by
    conv_lhs => rw [← hR y]
    conv_rhs => rw [← hR x]
    rw [inner_sub_right, inner_sub_left, ← hsT, ← hsT]
  have hpR : ∀ x, 0 ≤ ⟪R x, x⟫ ∧ (⟪R x, x⟫ = 0 → x = 0) := fun x => by
    have e1 : ⟪R x, x⟫ = ‖R x‖ ^ 2 - ‖T (R x)‖ ^ 2 := by
      conv_lhs => rw [← hR x]
      rw [hR', inner_sub_right, ← hsT, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have h1 : ‖T (R x)‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖R x‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
    have h2 : 0 < 1 - ‖T‖ ^ 2 := by nlinarith [norm_nonneg T]
    have h3 : (1 - ‖T‖ ^ 2) * ‖R x‖ ^ 2 ≤ ⟪R x, x⟫ := by rw [e1]; linarith
    refine ⟨(mul_nonneg h2.le (sq_nonneg _)).trans h3, fun h0 => ?_⟩
    rw [h0] at h3
    have h4 : ‖R x‖ = 0 := by
      by_contra h5
      have : 0 < ‖R x‖ ^ 2 := by positivity
      nlinarith
    rw [← hR x, norm_eq_zero.1 h4]; simp
  set A : G →L[ℝ] G := (-e) • (Q† ∘L (R ∘L Q)) with hA
  have hAi : ∀ H K, ⟪A H, K⟫ = -e * ⟪R (Q H), Q K⟫ := fun H K => by
    rw [hA, smul_apply, real_inner_smul_left, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]; rfl
  refine ⟨A, ?_, fun H K => ?_, fun H => ?_, fun H h => ?_, fun H f u hf hu K => ?_⟩
  · have h1 : IsCompactOperator (R ∘L Q) := hQ.clm_comp R
    have h2 : IsCompactOperator (Q† ∘L (R ∘L Q)) := h1.clm_comp (Q†)
    exact h2.smul (-e)
  · rw [hAi, real_inner_comm (A K) H, hAi, hsR, real_inner_comm]
  · rw [hAi]; have := (hpR (Q H)).1; nlinarith
  · have h1 := hAi H H
    rw [h, inner_zero_left] at h1
    have h2 : ⟪R (Q H), Q H⟫ = 0 := by
      rcases mul_eq_zero.1 h1.symm with h3 | h3
      · linarith
      · exact h3
    exact hQi H ((hpR _).2 h2)
  · have h1 : R (Q H) = S u := by
      rw [← hf, ← hu, map_sub]
      exact hR' (S u)
    rw [hAi, h1]

end SGF.Lin
