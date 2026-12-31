module
public import Mathlib

/-! # Contraction of an explicit step

A self-adjoint operator `J` with `-Λ ≤ J ≤ -κ` and `h Λ < 2` gives `‖1 + h J‖ ≤ 1 - c h` with one constant `c` for all steps up to
`h_*`; manuscript l. 5613–5630. The inner product is read off through a linear map `S`, so that the statement applies to the
weighted inner product on the centers. -/

@[expose] public section
open scoped RealInnerProductSpace
noncomputable section
namespace SGF

variable {X H : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- the norm of a symmetric operator is bounded by its quadratic form -/
theorem norm_map_le_of_abs_inner_le (S : X →ₗ[ℝ] H) (T : X →ₗ[ℝ] X) (hT : ∀ x y, ⟪S (T x), S y⟫ = ⟪S (T y), S x⟫) {M : ℝ}
    (hM : 0 < M) (hb : ∀ x, |⟪S (T x), S x⟫| ≤ M * ‖S x‖ ^ 2) (x : X) : ‖S (T x)‖ ≤ M * ‖S x‖ := by
  set y := M⁻¹ • T x with hy
  have e : S y = M⁻¹ • S (T x) := by rw [hy, map_smul]
  have h1 := (le_abs_self _).trans (hb (x + y))
  have h2 := (neg_abs_le _).trans' (neg_le_neg (hb (x - y)))
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right] at h1 h2
  rw [hT y x] at h1 h2
  have h3 : ⟪S (T x), S y⟫ = M⁻¹ * ‖S (T x)‖ ^ 2 := by rw [e, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have h4 : ‖S x + S y‖ ^ 2 + ‖S x - S y‖ ^ 2 = 2 * (‖S x‖ ^ 2 + ‖S y‖ ^ 2) := by
    have := parallelogram_law_with_norm ℝ (S x) (S y); nlinarith
  have h5 : ‖S y‖ ^ 2 = M⁻¹ ^ 2 * ‖S (T x)‖ ^ 2 := by
    rw [e, norm_smul, Real.norm_of_nonneg (inv_pos.2 hM).le, mul_pow]
  have h6 : 4 * (M⁻¹ * ‖S (T x)‖ ^ 2) ≤ M * (2 * (‖S x‖ ^ 2 + M⁻¹ ^ 2 * ‖S (T x)‖ ^ 2)) := by
    rw [← h5, ← h4, ← h3]; linarith
  have h7 : M * (M⁻¹ ^ 2 * ‖S (T x)‖ ^ 2) = M⁻¹ * ‖S (T x)‖ ^ 2 := by field_simp
  have h8 : M⁻¹ * ‖S (T x)‖ ^ 2 ≤ M * ‖S x‖ ^ 2 := by nlinarith
  rw [inv_mul_le_iff₀ hM] at h8
  exact le_of_sq_le_sq (by nlinarith) (by positivity)

/-- the rate `c` for steps up to `h_*` -/
def gapRate (κ Λ hs : ℝ) : ℝ := min κ (2 / hs - Λ) / 2

theorem gapRate_pos {κ Λ hs : ℝ} (hκ : 0 < κ) (hh : 0 < hs) (h2 : hs * Λ < 2) : 0 < gapRate κ Λ hs := by
  have : 0 < 2 / hs - Λ := by rw [sub_pos, lt_div_iff₀ hh, mul_comm]; exact h2
  exact half_pos (lt_min hκ this)

theorem gapRate_mul_lt_one {κ Λ hs h : ℝ} (hΛ : 0 < Λ) (hh : 0 < hs) (h0 : 0 < h) (h1 : h ≤ hs) : gapRate κ Λ hs * h < 1 := by
  have h3 : gapRate κ Λ hs ≤ (2 / hs - Λ) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
  calc _ ≤ (2 / hs - Λ) / 2 * h := mul_le_mul_of_nonneg_right h3 h0.le
    _ < 1 / hs * h := mul_lt_mul_of_pos_right (by rw [sub_div, div_div, mul_comm hs 2, ← div_div, div_self two_ne_zero]; linarith) h0
    _ ≤ 1 / hs * hs := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 := by field_simp

/-- one explicit step contracts -/
theorem norm_add_smul_le (S : X →ₗ[ℝ] H) (J : X →ₗ[ℝ] X) (hJ : ∀ x y, ⟪S (J x), S y⟫ = ⟪S (J y), S x⟫) {κ Λ hs h : ℝ}
    (hκ0 : 0 < κ) (hΛ : 0 < Λ) (hh : 0 < hs) (h2 : hs * Λ < 2) (hκ : ∀ x, ⟪S (J x), S x⟫ ≤ -κ * ‖S x‖ ^ 2) (hL : ∀ x, ‖S (J x)‖ ≤ Λ * ‖S x‖)
    (h0 : 0 < h) (h1 : h ≤ hs) (x : X) :
    ‖S (x + h • J x)‖ ≤ (1 - gapRate κ Λ hs * h) * ‖S x‖ := by
  have hM := sub_pos.2 (gapRate_mul_lt_one (κ := κ) hΛ hh h0 h1)
  refine norm_map_le_of_abs_inner_le S (.id + h • J) (fun x y => ?_) hM (fun x => ?_) x
  · simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, map_add, map_smul, inner_add_left,
      real_inner_smul_left, hJ x y, real_inner_comm (S x) (S y)]
  · simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, map_add, map_smul, inner_add_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    have h5 : -(Λ * ‖S x‖ ^ 2) ≤ ⟪S (J x), S x⟫ := by
      have := neg_le_of_abs_le (abs_real_inner_le_norm (S (J x)) (S x))
      nlinarith [mul_le_mul_of_nonneg_right (hL x) (norm_nonneg (S x))]
    have h3 : gapRate κ Λ hs ≤ κ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    have h4 : gapRate κ Λ hs ≤ (2 / hs - Λ) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    set c := gapRate κ Λ hs
    have h6 : h * c ≤ h * κ := mul_le_mul_of_nonneg_left (by linarith) h0.le
    have h7 : h * (Λ + c) ≤ 2 := by
      have h8 : Λ < 2 / hs := by rw [lt_div_iff₀ hh, mul_comm]; exact h2
      calc _ ≤ h * (2 / hs) := mul_le_mul_of_nonneg_left (by linarith) h0.le
        _ ≤ hs * (2 / hs) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 2 := by field_simp
    have h9 := mul_le_mul_of_nonneg_left (hκ x) h0.le
    have h10 := mul_le_mul_of_nonneg_left h5 h0.le
    have h11 := mul_le_mul_of_nonneg_right h6 (sq_nonneg ‖S x‖)
    have h12 := mul_le_mul_of_nonneg_right h7 (sq_nonneg ‖S x‖)
    rw [abs_le]
    constructor <;> nlinarith

end SGF
