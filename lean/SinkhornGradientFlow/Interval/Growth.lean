module
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The size of the losses

Manuscript lines 11826-11880: factors polynomial in `R + |y|` and `exp(C (L + √(n log(2+n+L))))` with `n ≤ C L²` are at most
`exp(C (R + |y|) √(log (2 + R + |y|)))`. -/

public section
namespace SGF

theorem one_le_log {L : ℝ} (hL : 2 ≤ L) : 1 ≤ Real.log (2 + L) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

theorem loss_le {M L : ℝ} (hM : 1 ≤ M) (hL : 2 ≤ L) {n : ℕ} (hn : (n : ℝ) ≤ M * L ^ 2) :
    L + √(n * Real.log (2 + n + L)) ≤ (1 + √(M * (Real.log M + 2))) * (L * √(Real.log (2 + L))) := by
  have h1 := one_le_log hL
  have hM0 : 0 ≤ Real.log M := Real.log_nonneg hM
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : Real.log (2 + n + L) ≤ (Real.log M + 2) * Real.log (2 + L) := by
    have h3 : 2 + n + L ≤ M * (2 + L) ^ 2 := by nlinarith
    calc _ ≤ Real.log (M * (2 + L) ^ 2) := Real.log_le_log (by linarith) h3
      _ = Real.log M + 2 * Real.log (2 + L) := by
        rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]; norm_num
      _ ≤ _ := by nlinarith
  have h4 : L ≤ L * √(Real.log (2 + L)) := le_mul_of_one_le_right (by linarith) (Real.one_le_sqrt.2 h1)
  have h5 : √(n * Real.log (2 + n + L)) ≤ √(M * (Real.log M + 2)) * (L * √(Real.log (2 + L))) := by
    have h6 : (n : ℝ) * Real.log (2 + n + L) ≤ (M * (Real.log M + 2)) * (L ^ 2 * Real.log (2 + L)) := by
      calc _ ≤ (M * L ^ 2) * ((Real.log M + 2) * Real.log (2 + L)) := by
            refine mul_le_mul hn h2 (Real.log_nonneg (by linarith)) (by positivity)
        _ = _ := by ring
    refine (Real.sqrt_le_sqrt h6).trans_eq ?_
    rw [Real.sqrt_mul (by positivity : 0 ≤ M * (Real.log M + 2)), Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq (by linarith : 0 ≤ L)]
  rw [add_mul, one_mul]
  exact add_le_add h4 h5

/-- all factors together -/
theorem exists_growth (C A M : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A) (hM : 1 ≤ M) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (R y : ℝ) (n : ℕ), 2 ≤ R → (n : ℝ) ≤ M * R ^ 2 →
    A * ((R + 2 + |y|) * (1 + n) ^ 3 * Real.exp (2 * (C * (R + 2 + |y| + √(n * Real.log (2 + n + (R + 2 + |y|))))))) ≤
      Real.exp (C' * (R + |y|) * √(Real.log (2 + R + |y|))) := by
  set D := 1 + √(M * (Real.log M + 2)) with hD
  have hM0 : 0 ≤ Real.log M := Real.log_nonneg hM
  have hD0 : 0 ≤ D := by positivity
  refine ⟨4 * (A + 8 * M ^ 3 * 5040 + 1 + 2 * (C * D)), by positivity, fun R y n hR hn => ?_⟩
  set L := R + 2 + |y| with hLdef
  have hy := abs_nonneg y
  have hL : 2 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hnL : (n : ℝ) ≤ M * L ^ 2 := hn.trans (by gcongr; linarith)
  have h1 := one_le_log hL
  have hs : 1 ≤ √(Real.log (2 + L)) := Real.one_le_sqrt.2 h1
  set φ := L * √(Real.log (2 + L)) with hφ
  have hLφ : L ≤ φ := le_mul_of_one_le_right hL0.le hs
  -- the polynomial factor
  have h2 : L * (1 + (n : ℝ)) ^ 3 ≤ 8 * M ^ 3 * 5040 * Real.exp L := by
    have h3 : 1 + (n : ℝ) ≤ 2 * M * L ^ 2 := by nlinarith
    have h4 := Real.pow_div_factorial_le_exp L hL0.le 7
    rw [div_le_iff₀ (by positivity)] at h4
    have h5 : ((Nat.factorial 7 : ℕ) : ℝ) = 5040 := by norm_num [Nat.factorial]
    rw [h5] at h4
    calc L * (1 + (n : ℝ)) ^ 3 ≤ L * (2 * M * L ^ 2) ^ 3 := by gcongr
      _ = 8 * M ^ 3 * L ^ 7 := by ring
      _ ≤ 8 * M ^ 3 * (Real.exp L * 5040) := by gcongr
      _ = _ := by ring
  have h3 := loss_le hM hL hnL
  have hexp {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.exp (x * φ) := by
    have h5 : x ≤ x * φ := le_mul_of_one_le_right hx (by linarith)
    linarith [Real.add_one_le_exp (x * φ)]
  -- the exponent
  have h4 : φ ≤ 4 * ((R + |y|) * √(Real.log (2 + R + |y|))) := by
    have h5 : L ≤ 2 * (R + |y|) := by linarith
    have h6 := one_le_log (L := R + |y|) (by linarith)
    rw [← add_assoc] at h6
    have h7 : Real.log (2 + L) ≤ 4 * Real.log (2 + R + |y|) := by
      calc _ ≤ Real.log (2 * (2 + R + |y|)) := Real.log_le_log (by linarith) (by linarith)
        _ = Real.log 2 + Real.log (2 + R + |y|) := Real.log_mul two_ne_zero (by linarith)
        _ ≤ _ := by linarith [Real.log_two_lt_d9]
    have h8 : √(Real.log (2 + L)) ≤ 2 * √(Real.log (2 + R + |y|)) := by
      refine (Real.sqrt_le_sqrt h7).trans_eq ?_
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
    calc φ ≤ (2 * (R + |y|)) * (2 * √(Real.log (2 + R + |y|))) := by rw [hφ]; gcongr
      _ = _ := by ring
  have hM3 : 0 ≤ 8 * M ^ 3 * 5040 := by positivity
  have h5 : L * (1 + (n : ℝ)) ^ 3 ≤ Real.exp (8 * M ^ 3 * 5040 * φ) * Real.exp φ :=
    h2.trans (mul_le_mul (hexp hM3) (Real.exp_le_exp.2 hLφ) (Real.exp_pos _).le (Real.exp_pos _).le)
  calc _ ≤ Real.exp (A * φ) * (Real.exp (8 * M ^ 3 * 5040 * φ) * Real.exp φ * Real.exp (2 * (C * (D * φ)))) := by
        refine mul_le_mul (hexp hA) (mul_le_mul h5 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)) (by positivity) (Real.exp_pos _).le
        gcongr
    _ = Real.exp ((A + 8 * M ^ 3 * 5040 + 1 + 2 * (C * D)) * φ) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp ((A + 8 * M ^ 3 * 5040 + 1 + 2 * (C * D)) * (4 * ((R + |y|) * √(Real.log (2 + R + |y|))))) := by gcongr
    _ = _ := by congr 1; ring

theorem absorb_le {A B a b L n n' q E k : ℝ} (hB : 0 ≤ B) (hb : 0 ≤ b) (hL : 0 ≤ L) (hn : 0 ≤ n) (hn' : 0 ≤ n')
    (hnn : n' ≤ n) (hq : 0 ≤ q) (hqE : q ≤ b * E) (hE : 1 ≤ E) (hk : 0 ≤ k) (hka : k ≤ a) (hA : B * 9 * a * (1 + b) ≤ A) :
    B * L * (3 * n) ^ 2 * (k * E) * (1 + n' * q) ≤ A * (L * (1 + n) ^ 3 * (E * E)) := by
  have ha : 0 ≤ a := hk.trans hka
  have hE0 : 0 ≤ E := by linarith
  have h1 : 1 + n' * q ≤ (1 + b) * (1 + n) * E := by
    have h2 : n' * q ≤ n * (b * E) := mul_le_mul hnn hqE hq hn
    have h3 : 0 ≤ (b + n) * E := by positivity
    nlinarith
  have h2 : (3 * n) ^ 2 ≤ 9 * (1 + n) ^ 2 := by nlinarith
  calc _ ≤ B * L * (9 * (1 + n) ^ 2) * (a * E) * ((1 + b) * (1 + n) * E) := by gcongr
    _ = B * 9 * a * (1 + b) * (L * (1 + n) ^ 3 * (E * E)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hA (by positivity)

end SGF
