module
public import SinkhornGradientFlow.Independent.SincDefs
public import SinkhornGradientFlow.Independent.SincParts

/-! # The profile of `j₀` and the kernels `k_b`

Manuscript, l. 9910–9925: up to a constant, the transform of `j₀` is the fourfold convolution of `1_{[-1,1]}` times `1 + 2 cos(πξ/2)`; `kS b` has this transform
multiplied by `e^{bξ²/2}`. -/

public section
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace SGF.CancelText

/-- the factor `2 (1 + 2 cos(πr/2))` -/
@[expose] def hS (r : ℝ) : ℝ := 2 * (1 + 2 * Real.cos (Real.pi / 2 * r))
/-- the fourfold convolution of the uniform law on `[-1,1]` -/
@[expose] def bump (r : ℝ) : ℝ := max (4 - |r|) 0 ^ 3 / 96 - max (2 - |r|) 0 ^ 3 / 24
/-- the profile -/
@[expose] def phi (r : ℝ) : ℝ := hS r * bump r
/-- the kernel with the transform `phi(r) e^{br²/2}` -/
@[expose] def kS (b x : ℝ) : ℝ := ∫ r in (0 : ℝ)..4, phi r * Real.exp (b * r ^ 2 / 2) * Real.cos (x * r)

theorem contDiff_hS : ContDiff ℝ ∞ hS := by unfold hS; fun_prop
theorem continuous_phi : Continuous phi := by have := contDiff_hS.continuous; unfold phi bump; fun_prop

theorem phi_neg (r : ℝ) : phi (-r) = phi r := by simp [phi, hS, bump]

theorem phi_eq_zero {r : ℝ} (h : 4 ≤ |r|) : phi r = 0 := by
  rw [phi, bump, max_eq_right (by linarith), max_eq_right (by linarith)]; simp

theorem deriv_hS : deriv hS 0 = 0 := by
  have h : HasDerivAt hS (2 * (2 * (-Real.sin (Real.pi / 2 * 0) * (Real.pi / 2)))) 0 := by
    have h1 : HasDerivAt (fun r : ℝ => Real.pi / 2 * r) (Real.pi / 2) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (Real.pi / 2)
    exact ((h1.cos.const_mul 2).const_add 1).const_mul 2
  rw [h.deriv]; simp

theorem continuous_kS (b : ℝ) : Continuous (kS b) := by
  have := continuous_phi
  unfold kS
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun x r : ℝ => phi r * Real.exp (b * r ^ 2 / 2) * Real.cos (x * r))
    (by unfold Function.uncurry; fun_prop) 0 4

theorem kS_eq (b x : ℝ) : kS b x = piece 4 hS b x / 96 - piece 2 hS b x / 24 := by
  have ch := contDiff_hS.continuous
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun r => max (2 - r) 0 ^ 3 * hS r * Real.exp (b * r ^ 2 / 2) * Real.cos (x * r) := ⟨_, rfl⟩
  have cF : Continuous F := by rw [hF]; fun_prop
  have e2 : piece 2 hS b x = ∫ r in (0 : ℝ)..4, F r := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (cF.intervalIntegrable 0 2) (cF.intervalIntegrable 2 4)]
    have z : ∫ r in (2 : ℝ)..4, F r = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun r hr => ?_).trans (by simp)
      rw [uIcc_of_le (by norm_num)] at hr
      rw [hF]; simp only [max_eq_right (by linarith [hr.1] : 2 - r ≤ 0)]; ring
    rw [z, add_zero, piece]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le (by norm_num)] at hr
    rw [hF]; simp only [max_eq_left (by linarith [hr.2] : 0 ≤ 2 - r)]
  rw [e2, piece, kS, ← intervalIntegral.integral_div, ← intervalIntegral.integral_div,
    ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le (by norm_num)] at hr
  rw [hF]
  simp only [phi, bump, abs_of_nonneg hr.1, max_eq_left (by linarith [hr.2] : 0 ≤ 4 - r)]
  ring

/-- the bound for `k_b`, l. 9917–9921 -/
theorem kS_bound : ∃ C, 0 ≤ C ∧ ∀ b x : ℝ, 0 ≤ b → (1 + |x| ^ 4) * |kS b x| ≤ C * (1 + b) ^ 4 * Real.exp (8 * b) := by
  obtain ⟨A, A0, hA⟩ := piece_bound contDiff_hS deriv_hS (c := 4) (by norm_num) le_rfl
  obtain ⟨B, B0, hB⟩ := piece_bound contDiff_hS deriv_hS (c := 2) (by norm_num) (by norm_num)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 4) continuous_phi.continuousOn
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, by norm_num⟩)
  refine ⟨4 * M + A + B, by positivity, fun b x hb => ?_⟩
  have X := Real.exp_pos (8 * b)
  have b1 : 1 ≤ (1 + b) ^ 4 := one_le_pow₀ (by linarith)
  have h1 : |kS b x| ≤ 4 * M * (1 + b) ^ 4 * Real.exp (8 * b) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 4) (f := fun r => phi r * Real.exp (b * r ^ 2 / 2) * Real.cos (x * r)) (C := M * Real.exp (8 * b)) fun r hr => by
      rw [uIoc_of_le (by norm_num)] at hr
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_exp]
      refine (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans ?_
      refine mul_le_mul (hM r ⟨hr.1.le, hr.2⟩) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le M0
      have : r ^ 2 ≤ 16 := by nlinarith [hr.1, hr.2]
      nlinarith
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at this
    refine this.trans ?_
    have : 0 ≤ M * Real.exp (8 * b) := by positivity
    nlinarith
  have h2 : |x| ^ 4 * |kS b x| ≤ (A + B) * (1 + b) ^ 4 * Real.exp (8 * b) := by
    rw [← abs_pow, ← abs_mul, kS_eq]
    have e : x ^ 4 * (piece 4 hS b x / 96 - piece 2 hS b x / 24) =
        (x ^ 4 * piece 4 hS b x - 3 * 4 ^ 2 * hS 0 * x ^ 2) / 96 - (x ^ 4 * piece 2 hS b x - 3 * 2 ^ 2 * hS 0 * x ^ 2) / 24 := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 96), abs_of_pos (by norm_num : (0 : ℝ) < 24)]
    have p1 : 0 ≤ A * (1 + b) ^ 4 * Real.exp (8 * b) := by positivity
    have p2 : 0 ≤ B * (1 + b) ^ 4 * Real.exp (8 * b) := by positivity
    have q1 := hA b x hb
    have q2 := hB b x hb
    have q3 : (A + B) * (1 + b) ^ 4 * Real.exp (8 * b) = A * (1 + b) ^ 4 * Real.exp (8 * b) + B * (1 + b) ^ 4 * Real.exp (8 * b) := by ring
    rw [q3]
    generalize A * (1 + b) ^ 4 * Real.exp (8 * b) = T₁ at *
    generalize B * (1 + b) ^ 4 * Real.exp (8 * b) = T₂ at *
    generalize |x ^ 4 * piece 4 hS b x - 3 * 4 ^ 2 * hS 0 * x ^ 2| = S₁ at *
    generalize |x ^ 4 * piece 2 hS b x - 3 * 2 ^ 2 * hS 0 * x ^ 2| = S₂ at *
    linarith
  linarith

/-- the explicit piece for the constant function -/
theorem piece_one (c x : ℝ) : x ^ 4 * piece c (fun _ => 1) 0 x = 3 * c ^ 2 * x ^ 2 - 6 + 6 * Real.cos (x * c) := by
  have ds (r : ℝ) : HasDerivAt (fun r => Real.sin (x * r)) (x * Real.cos (x * r)) r :=
    (((hasDerivAt_id r).const_mul x).sin).congr_deriv (by simp [mul_comm])
  have dc (r : ℝ) : HasDerivAt (fun r => Real.cos (x * r)) (-(x * Real.sin (x * r))) r :=
    (((hasDerivAt_id r).const_mul x).cos).congr_deriv (by simp [mul_comm])
  have d0 (r : ℝ) : HasDerivAt (fun r : ℝ => c - r) (-1) r := by simpa using (hasDerivAt_id r).const_sub c
  have d3 (r : ℝ) : HasDerivAt (fun r : ℝ => (c - r) ^ 3) (-3 * (c - r) ^ 2) r := ((d0 r).fun_pow 3).congr_deriv (by push_cast; ring)
  have d2 (r : ℝ) : HasDerivAt (fun r : ℝ => (c - r) ^ 2) (-2 * (c - r)) r := ((d0 r).fun_pow 2).congr_deriv (by push_cast; ring)
  obtain ⟨B, hB⟩ : ∃ B : ℝ → ℝ, B = fun r => x ^ 3 * ((c - r) ^ 3 * Real.sin (x * r)) - 3 * x ^ 2 * ((c - r) ^ 2 * Real.cos (x * r)) - 6 * x * ((c - r) * Real.sin (x * r)) +
      6 * Real.cos (x * r) := ⟨_, rfl⟩
  have dB (r : ℝ) : HasDerivAt B (x ^ 4 * ((c - r) ^ 3 * Real.cos (x * r))) r := by
    rw [hB]
    refine ((((((d3 r).mul (ds r)).const_mul (x ^ 3)).sub (((d2 r).mul (dc r)).const_mul (3 * x ^ 2))).sub (((d0 r).mul (ds r)).const_mul (6 * x))).add ((dc r).const_mul 6)).congr_deriv ?_
    ring
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := c) (fun r _ => dB r) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_const_mul] at ftc
  have e : piece c (fun _ => 1) 0 x = ∫ r in (0 : ℝ)..c, (c - r) ^ 3 * Real.cos (x * r) := by rw [piece]; simp
  rw [e, ftc, hB]
  simp only [sub_self, mul_zero, Real.sin_zero, Real.cos_zero]
  ring

theorem piece_one_zero (c : ℝ) : piece c (fun _ => 1) 0 0 = c ^ 4 / 4 := by
  have d0 (r : ℝ) : HasDerivAt (fun r : ℝ => c - r) (-1) r := by simpa using (hasDerivAt_id r).const_sub c
  have d (r : ℝ) : HasDerivAt (fun r : ℝ => -((c - r) ^ 4 / 4)) ((c - r) ^ 3) r := (((d0 r).fun_pow 4).div_const 4).neg.congr_deriv (by push_cast; ring)
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := c) (fun r _ => d r) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [piece]
  simp only [mul_one, zero_mul, zero_div, Real.exp_zero, Real.cos_zero]
  rw [ftc]; ring

theorem sinc_pow_four (x : ℝ) : Real.sinc x ^ 4 = 2 * (piece 4 (fun _ => 1) 0 x / 96 - piece 2 (fun _ => 1) 0 x / 24) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [piece_one_zero, piece_one_zero, Real.sinc_zero]; norm_num
  · refine mul_left_cancel₀ (pow_ne_zero 4 hx) ?_
    have e : x ^ 4 * Real.sinc x ^ 4 = Real.sin x ^ 4 := by
      rw [Real.sinc_of_ne_zero hx, ← mul_pow, mul_div_cancel₀ _ hx]
    have h4 := piece_one 4 x
    have h2 := piece_one 2 x
    have c2 : Real.cos (x * 2) = 1 - 2 * Real.sin x ^ 2 := by rw [mul_comm, Real.cos_two_mul, Real.cos_sq']; ring
    have c4 : Real.cos (x * 4) = 2 * (1 - 2 * Real.sin x ^ 2) ^ 2 - 1 := by rw [← c2, show x * 4 = 2 * (x * 2) by ring, Real.cos_two_mul]
    rw [c4] at h4
    rw [c2] at h2
    rw [e]
    linear_combination (-(1 / 48)) * h4 + (1 / 12) * h2

theorem piece_hS (c x : ℝ) : piece c hS 0 x = 2 * (piece c (fun _ => 1) 0 x + piece c (fun _ => 1) 0 (x + Real.pi / 2) + piece c (fun _ => 1) 0 (x - Real.pi / 2)) := by
  simp only [piece]
  rw [← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun r _ => ?_
  simp only [hS, add_mul, sub_mul, Real.cos_add, Real.cos_sub]
  ring

/-- `k_0 = j₀` -/
theorem kS_zero (x : ℝ) : kS 0 x = j₀ x := by
  rw [kS_eq, piece_hS, piece_hS, j₀, sinc_pow_four, sinc_pow_four, sinc_pow_four]
  ring

end SGF.CancelText
