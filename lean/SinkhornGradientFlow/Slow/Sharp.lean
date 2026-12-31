module

public import SinkhornGradientFlow.Slow.Pairing

/-! # Proposition C.11: the sharp estimates, (ng:eq:sharp), and the energy at slow times (l. 17909–17956) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.SlowText

/-- the algebra of the sharp estimates, with `x = √t` and `k = 1/c` -/
theorem sharp_algebra {x k P a W lR l0 l1 lA V : ℝ} (x0 : 0 < x) (x1 : x ≤ 1) (k0 : 0 < k) (P1 : 1 ≤ P) (a0 : 0 ≤ a) (R0 : 0 ≤ lR) (V0 : 0 ≤ V)
    (h1 : x ^ 62 * a ^ 2 + W ^ 2 ≤ k * P * (x ^ 96 * V * a + (l1 + x ^ 62 * a) * a ^ 2)) (h2 : a ≤ P * x ^ 17) (h3 : l1 ≤ P * x ^ 71) (h4 : lR ≤ P * (x ^ 96 * V + l1 * a))
    (h5 : l0 ≤ P * (x ^ 96 * V + x ^ 62 * a + l1 + lR)) (h6 : l1 ≤ P * (x ^ 23 * W + lR)) (hA : lA ≤ l0 + l1) (s1 : k * P ^ 2 * x ^ 8 ≤ 1 / 4) (s2 : P ^ 3 * x ^ 8 ≤ 1 / 2) :
    let A := 2 * (P + 2 * k * P ^ 4)
    let B := P * (2 * k * P + A)
    a ≤ 2 * k * P * x ^ 34 * V ∧ W ≤ 2 * k * P * x ^ 65 * V ∧ lR ≤ A * x ^ 96 * V ∧ lA ≤ (P * (1 + 2 * k * P + A + B) + B) * x ^ 88 * V := by
  intro A B
  have P0 : 0 ≤ P := by linarith
  have x00 := x0.le
  have mono : ∀ {m n : ℕ}, n ≤ m → x ^ m ≤ x ^ n := fun h => pow_le_pow_of_le_one x00 x1 h
  have p62 : 0 < x ^ 62 := pow_pos x0 _
  -- absorption
  have e1 : k * P * ((l1 + x ^ 62 * a) * a ^ 2) ≤ 1 / 2 * (x ^ 62 * a ^ 2) := by
    have b1 : l1 + x ^ 62 * a ≤ 2 * P * x ^ 8 * x ^ 62 := by
      have c1 : P * x ^ 71 ≤ P * x ^ 70 := mul_le_mul_of_nonneg_left (mono (by norm_num)) P0
      have c2 : x ^ 62 * a ≤ x ^ 62 * (P * x ^ 8) := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left (mono (by norm_num)) P0)) p62.le
      have e : x ^ 70 = x ^ 8 * x ^ 62 := by ring
      rw [e] at c1
      linarith
    calc _ ≤ k * P * ((2 * P * x ^ 8 * x ^ 62) * a ^ 2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b1 (sq_nonneg _)) (by positivity)
      _ = 2 * (k * P ^ 2 * x ^ 8) * (x ^ 62 * a ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have e2 : 1 / 2 * (x ^ 62 * a ^ 2) + W ^ 2 ≤ k * P * (x ^ 96 * V * a) := by
    rw [mul_add] at h1; linarith
  have ha : a ≤ 2 * k * P * x ^ 34 * V := by
    rcases a0.eq_or_lt with h | h
    · rw [← h]; positivity
    · have b1 : 1 / 2 * (x ^ 62 * a ^ 2) ≤ k * P * (x ^ 96 * V * a) := by linarith [sq_nonneg W]
      have b2 : (x ^ 62 * a) * a ≤ (x ^ 62 * a) * (2 * k * P * x ^ 34 * V) := by
        calc _ = 2 * (1 / 2 * (x ^ 62 * a ^ 2)) := by ring
          _ ≤ 2 * (k * P * (x ^ 96 * V * a)) := by linarith
          _ = _ := by ring
      exact le_of_mul_le_mul_left b2 (mul_pos p62 h)
  have hW : W ≤ 2 * k * P * x ^ 65 * V := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
    have b1 : W ^ 2 ≤ k * P * (x ^ 96 * V * a) := by
      have : 0 ≤ x ^ 62 * a ^ 2 := by positivity
      linarith
    refine b1.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha (by positivity)) (by positivity)).trans ?_)
    have : 0 ≤ k ^ 2 * P ^ 2 * x ^ 130 * V ^ 2 := by positivity
    calc _ = 2 * (k ^ 2 * P ^ 2 * x ^ 130 * V ^ 2) := by ring
      _ ≤ 4 * (k ^ 2 * P ^ 2 * x ^ 130 * V ^ 2) := by linarith
      _ = _ := by ring
  have A0 : 0 ≤ A := by positivity
  have B0 : 0 ≤ B := by positivity
  have hR : lR ≤ A * x ^ 96 * V := by
    have b1 : l1 * a ≤ P * (x ^ 23 * (2 * k * P * x ^ 65 * V)) * (P * x ^ 17) + P * lR * (P * x ^ 8) := by
      have c1 : l1 * a ≤ P * (x ^ 23 * W + lR) * a := mul_le_mul_of_nonneg_right h6 a0
      have c2 : P * (x ^ 23 * W) * a ≤ P * (x ^ 23 * (2 * k * P * x ^ 65 * V)) * (P * x ^ 17) := mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW (by positivity)) P0) h2 a0 (by positivity)
      have c3 : P * lR * a ≤ P * lR * (P * x ^ 8) := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left (mono (by norm_num)) P0)) (by positivity)
      calc _ ≤ _ := c1
        _ = P * (x ^ 23 * W) * a + P * lR * a := by ring
        _ ≤ _ := add_le_add c2 c3
    have b2 : lR ≤ P * (x ^ 96 * V) + 2 * k * P ^ 4 * (x ^ 105 * V) + P ^ 3 * x ^ 8 * lR := by
      calc _ ≤ P * (x ^ 96 * V + (P * (x ^ 23 * (2 * k * P * x ^ 65 * V)) * (P * x ^ 17) + P * lR * (P * x ^ 8))) := h4.trans (mul_le_mul_of_nonneg_left (by linarith) P0)
        _ = _ := by ring
    have b3 : x ^ 105 * V ≤ x ^ 96 * V := mul_le_mul_of_nonneg_right (mono (by norm_num)) V0
    have b4 : 2 * k * P ^ 4 * (x ^ 105 * V) ≤ 2 * k * P ^ 4 * (x ^ 96 * V) := mul_le_mul_of_nonneg_left b3 (by positivity)
    have b5 : P ^ 3 * x ^ 8 * lR ≤ 1 / 2 * lR := mul_le_mul_of_nonneg_right s2 R0
    calc lR ≤ 2 * (P * (x ^ 96 * V) + 2 * k * P ^ 4 * (x ^ 96 * V)) := by linarith
      _ = _ := by ring
  have m1 : A * x ^ 96 * V ≤ A * x ^ 88 * V := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mono (by norm_num)) A0) V0
  have h1' : l1 ≤ B * x ^ 88 * V := by
    calc l1 ≤ P * (x ^ 23 * (2 * k * P * x ^ 65 * V) + A * x ^ 88 * V) := h6.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hW (by positivity)) (hR.trans m1)) P0)
      _ = _ := by ring
  refine ⟨ha, hW, hR, ?_⟩
  have m2 : x ^ 96 * V ≤ x ^ 88 * V := mul_le_mul_of_nonneg_right (mono (by norm_num)) V0
  have m3 : x ^ 62 * a ≤ 2 * k * P * (x ^ 88 * V) := by
    calc _ ≤ x ^ 62 * (2 * k * P * x ^ 34 * V) := mul_le_mul_of_nonneg_left ha p62.le
      _ = 2 * k * P * (x ^ 96 * V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left m2 (by positivity)
  have h0' : l0 ≤ P * (1 + 2 * k * P + A + B) * x ^ 88 * V := by
    calc l0 ≤ P * (x ^ 88 * V + 2 * k * P * (x ^ 88 * V) + B * x ^ 88 * V + A * x ^ 88 * V) := h5.trans (mul_le_mul_of_nonneg_left (by linarith [hR.trans m1]) P0)
      _ = _ := by ring
  calc lA ≤ P * (1 + 2 * k * P + A + B) * x ^ 88 * V + B * x ^ 88 * V := hA.trans (add_le_add h0' h1')
    _ = _ := by ring

theorem half_pow {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : (t ^ (1 / 2 : ℝ)) ^ n = t ^ ((n : ℝ) / 2) := by
  rw [← Real.rpow_natCast (t ^ (1 / 2 : ℝ)) n, ← Real.rpow_mul ht]; ring_nf

theorem half_pow_even {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : (t ^ (1 / 2 : ℝ)) ^ (2 * n) = t ^ n := by
  rw [pow_mul, rpow_sq ht (n := 1) (by norm_num), pow_one]

namespace Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'} (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs)

include hcs

/-- **l. 17909–17938, (ng:eq:sharp)** -/
theorem sharp (Ccut K₀ : ℝ) : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (Z : State s cs Ccut t Λ),
    Z.en ≤ K₀ → Z.a ≤ cP Ccut t C * t ^ 17 * (1 + Z.v) ∧ Z.dn s.idxA ≤ cP Ccut t C * t ^ (65 / 2 : ℝ) * (1 + Z.v) ∧
      Z.ln s.idxR ≤ cP Ccut t C * t ^ 48 * (1 + Z.v) ∧ Z.ln s.idxA ≤ cP Ccut t C * t ^ 44 * (1 + Z.v) := by
  obtain ⟨c, C₁, t₁, c0, t10, h1⟩ := pairing s hcs Ccut K₀
  obtain ⟨_, C₂, t₂, _, t20, h2⟩ := rough s hcs Ccut K₀
  obtain ⟨C₃, t₃, t30, h3⟩ := high s hcs Ccut K₀
  obtain ⟨C₄, t₄, t40, h4⟩ := lambda_R s hcs Ccut K₀
  obtain ⟨C₅, t₅, t50, h5⟩ := lambda_A0 s hcs Ccut K₀
  obtain ⟨C₆, t₆, t60, h6⟩ := lambda_A1 s hcs Ccut
  obtain ⟨t₇, t70, t71, h7⟩ := state_near (s := s) hcs.1 Ccut
  set k := 1 / c with hk
  have k0 : 0 < k := by positivity
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℝ, P = fun t => 1 + |cP Ccut t C₁| + |C₂| + |C₃| + |cP Ccut t C₄| + |cP Ccut t C₅| + |C₆| := ⟨_, rfl⟩
  have pa : ∀ C, Pl Ccut fun t => |cP Ccut t C| := fun C => (Pl.self C).mono fun t _ => (abs_abs _).le
  have pP : Pl Ccut P := by
    rw [hP]; exact Pl.add (Pl.add (Pl.add (Pl.add (Pl.add (Pl.add (Pl.const _) (pa _)) (Pl.const _)) (Pl.const _)) (pa _)) (pa _)) (Pl.const _)
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ, A = fun t => 2 * (P t + 2 * k * P t ^ 4) := ⟨_, rfl⟩
  have pA : Pl Ccut A := by rw [hA]; exact Pl.mul (Pl.const _) (Pl.add pP (Pl.mul (Pl.const _) (pP.pow 4)))
  obtain ⟨B, hB⟩ : ∃ B : ℝ → ℝ, B = fun t => P t * (2 * k * P t + A t) := ⟨_, rfl⟩
  have pB : Pl Ccut B := by rw [hB]; exact Pl.mul pP (Pl.add (Pl.mul (Pl.const _) pP) pA)
  obtain ⟨C, C1, hC⟩ : Pl Ccut fun t => 2 * k * P t + A t + (P t * (1 + 2 * k * P t + A t + B t) + B t) :=
    Pl.add (Pl.add (Pl.mul (Pl.const _) pP) pA) (Pl.add (Pl.mul pP (Pl.add (Pl.add (Pl.add (Pl.const _) (Pl.mul (Pl.const _) pP)) pA) pB)) pB)
  obtain ⟨t₈, t80, h8⟩ := (Pl.mul (Pl.const k) (pP.pow 2)).small_nat (n := 4) (by norm_num) (K := 1 / 4) (by norm_num)
  obtain ⟨t₉, t90, h9⟩ := (pP.pow 3).small_nat (n := 4) (by norm_num) (K := 1 / 2) (by norm_num)
  refine ⟨C, min (min (min t₁ t₂) (min t₃ t₄)) (min (min t₅ t₆) (min t₇ (min t₈ t₉))), lt_min (lt_min (lt_min t10 t20) (lt_min t30 t40)) (lt_min (lt_min t50 t60) (lt_min t70 (lt_min t80 t90))), fun t ht ht₁ Λ Z hen => ?_⟩
  simp only [mem_Ioo, lt_min_iff] at ht
  obtain ⟨t0, ⟨⟨g1, g2⟩, g3, g4⟩, ⟨g5, g6⟩, g7, g8, g9⟩ := ht
  obtain ⟨L1, -⟩ := h7 t ⟨t0, g7⟩ Λ Z
  have hL : 0 ≤ EndText.cutL Ccut t := by linarith
  have hc := (le_abs_self _).trans (hC t hL)
  have t1 : t ≤ 1 := (g7.trans_le t71).le
  have a0 := Z.a_nonneg
  have v0 := Z.v_nonneg
  have W0 := Z.dn_nonneg s.idxA
  have lR := Z.ln_nonneg s.idxR
  have l0 := Z.ln_nonneg s.idxA0
  have l1 := Z.ln_nonneg s.idxA1
  have q1 : 1 ≤ P t ∧ cP Ccut t C₁ ≤ P t ∧ C₂ ≤ P t ∧ C₃ ≤ P t ∧ cP Ccut t C₄ ≤ P t ∧ cP Ccut t C₅ ≤ P t ∧ C₆ ≤ P t := by
    rw [hP]
    have b1 := abs_nonneg (cP Ccut t C₁)
    have b2 := abs_nonneg C₂
    have b3 := abs_nonneg C₃
    have b4 := abs_nonneg (cP Ccut t C₄)
    have b5 := abs_nonneg (cP Ccut t C₅)
    have b6 := abs_nonneg C₆
    have d1 := le_abs_self (cP Ccut t C₁)
    have d2 := le_abs_self C₂
    have d3 := le_abs_self C₃
    have d4 := le_abs_self (cP Ccut t C₄)
    have d5 := le_abs_self (cP Ccut t C₅)
    have d6 := le_abs_self C₆
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
  obtain ⟨q1, b1, b2, b3, b4, b5, b6⟩ := q1
  have P0 : 0 ≤ P t := by linarith
  obtain ⟨-, -, f1⟩ := h1 t ⟨t0, g1⟩ ht₁ Λ Z
  have f2 := ((h2 t ⟨t0, g2⟩ ht₁ Λ Z).2.2 hen).1
  have f3 := (h3 t ⟨t0, g3⟩ ht₁ Λ Z hen).2
  have f4 := h4 t ⟨t0, g4⟩ ht₁ Λ Z hen
  have f5 := h5 t ⟨t0, g5⟩ ht₁ Λ Z hen
  have f6 := h6 t ⟨t0, g6⟩ ht₁ Λ Z
  have f1 := f1 hen
  have f8 := (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg t0.le 4)).trans (h8 t ⟨t0, g8⟩ hL)
  have f9 := (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg t0.le 4)).trans (h9 t ⟨t0, g9⟩ hL)
  set x := t ^ (1 / 2 : ℝ) with hx
  have x0 : 0 < x := Real.rpow_pos_of_pos t0 _
  have x1 : x ≤ 1 := Real.rpow_le_one t0.le t1 (by norm_num)
  have y1 : t ^ 48 = x ^ 96 := (half_pow_even t0.le 48).symm
  have y2 : t ^ 31 = x ^ 62 := (half_pow_even t0.le 31).symm
  have y3 : t ^ 17 = x ^ 34 := (half_pow_even t0.le 17).symm
  have y4 : t ^ 44 = x ^ 88 := (half_pow_even t0.le 44).symm
  have y5 : t ^ 4 = x ^ 8 := (half_pow_even t0.le 4).symm
  have y6 : t ^ (17 / 2 : ℝ) = x ^ 17 := by rw [hx, half_pow t0.le]; norm_num
  have y7 : t ^ (71 / 2 : ℝ) = x ^ 71 := by rw [hx, half_pow t0.le]; norm_num
  have y8 : t ^ (23 / 2 : ℝ) = x ^ 23 := by rw [hx, half_pow t0.le]; norm_num
  have y9 : t ^ (65 / 2 : ℝ) = x ^ 65 := by rw [hx, half_pow t0.le]; norm_num
  rw [y1, y2] at f1 f5
  rw [y6] at f2
  rw [y7] at f3
  rw [y1] at f4
  rw [y8] at f6
  rw [y5] at f8 f9
  rw [y1, y3, y4, y9]
  have V0 : 0 ≤ 1 + Z.v := by linarith
  have key := sharp_algebra (P := P t) (lA := Z.ln s.idxA) x0 x1 k0 q1 a0 lR V0 (by
      rw [hk, one_div, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ c0, mul_comm]
      exact f1.trans (mul_le_mul_of_nonneg_right b1 (by positivity)))
    (f2.trans (mul_le_mul_of_nonneg_right b2 (by positivity))) (f3.trans (mul_le_mul_of_nonneg_right b3 (by positivity))) (f4.trans (mul_le_mul_of_nonneg_right b4 (by positivity)))
    (f5.trans (mul_le_mul_of_nonneg_right b5 (by positivity))) (f6.trans (mul_le_mul_of_nonneg_right b6 (by positivity))) Z.ln_A_le f8 f9
  have eA : A t = 2 * (P t + 2 * k * P t ^ 4) := by rw [hA]
  have eB : B t = P t * (2 * k * P t + A t) := by rw [hB]
  rw [← eA] at key
  dsimp only at key
  rw [← eB] at key
  obtain ⟨r1, r2, r3, r4⟩ := key
  have A0 : 0 ≤ A t := by rw [eA]; positivity
  have B0 : 0 ≤ B t := by rw [eB]; positivity
  have S0 : 0 ≤ 2 * k * P t := by positivity
  have S1 : 0 ≤ P t * (1 + 2 * k * P t + A t + B t) + B t := by positivity
  have up : ∀ {q : ℝ} (n : ℕ), q ≤ cP Ccut t C → q * x ^ n * (1 + Z.v) ≤ cP Ccut t C * x ^ n * (1 + Z.v) := fun n h => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (pow_nonneg x0.le n)) V0
  exact ⟨r1.trans (up 34 (by linarith)), r2.trans (up 65 (by linarith)), r3.trans (up 96 (by linarith)), r4.trans (up 88 (by linarith))⟩

/-- **l. 17942–17956**: at a time with `v ≤ 1` the energy is close to `Q` -/
theorem slow_energy (Ccut K₀ : ℝ) : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (Z : State s cs Ccut t Λ),
    Z.en ≤ K₀ → Z.v ≤ 1 → Z.en ≤ Z.Q + cP Ccut t C * t := by
  obtain ⟨C₁, t₁, t10, h1⟩ := sharp s hcs Ccut K₀
  obtain ⟨_, C₂, t₂, _, t20, h2⟩ := rough s hcs Ccut K₀
  obtain ⟨_, C₃, t₃, _, C₃0, t30, t31, h3⟩ := schur_raw s hcs Ccut
  obtain ⟨t₄, t40, _, h4⟩ := state_near (s := s) hcs.1 Ccut
  obtain ⟨C, -, hC⟩ : Pl Ccut fun t => |C₂| * ((2 * cP Ccut t C₁) ^ 2 * (1 + 2 * C₃)) := by pl
  refine ⟨C, min (min t₁ t₂) (min t₃ t₄), lt_min (lt_min t10 t20) (lt_min t30 t40), fun t ht ht₁ Λ Z hen hv => ?_⟩
  simp only [mem_Ioo, lt_min_iff] at ht
  obtain ⟨t0, ⟨g1, g2⟩, g3, g4⟩ := ht
  obtain ⟨L1, -⟩ := h4 t ⟨t0, g4⟩ Λ Z
  have hL : 0 ≤ EndText.cutL Ccut t := by linarith
  have hc := (le_abs_self _).trans (hC t hL)
  have t1 : t ≤ 1 := (g3.trans_le t31).le
  obtain ⟨r1, r2, r3, -⟩ := h1 t ⟨t0, g1⟩ ht₁ Λ Z hen
  have r4 := (h2 t ⟨t0, g2⟩ ht₁ Λ Z).2.1
  obtain ⟨-, -, -, -, -, r5, -⟩ := h3 t ⟨t0, g3⟩ ht₁ Λ Z
  have a0 := Z.a_nonneg
  have v0 := Z.v_nonneg
  have W0 := Z.dn_nonneg s.idxA
  have lR := Z.ln_nonneg s.idxR
  set P := cP Ccut t C₁ with hP
  have P0 : 0 ≤ P := by
    have : 0 ≤ P * t ^ 17 * (1 + Z.v) := a0.trans r1
    have h5 : 0 < t ^ 17 * (1 + Z.v) := by positivity
    rw [mul_assoc] at this
    exact nonneg_of_mul_nonneg_left this h5
  have s1 : Z.a ^ 2 ≤ (2 * P) ^ 2 * t ^ 34 := by
    calc _ ≤ (P * t ^ 17 * 2) ^ 2 := pow_le_pow_left₀ a0 (r1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) 2
      _ = _ := by ring
  have s2 : Z.dn s.idxA ^ 2 ≤ (2 * P) ^ 2 * t ^ 65 := by
    calc _ ≤ (P * t ^ (65 / 2 : ℝ) * 2) ^ 2 := pow_le_pow_left₀ W0 (r2.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) 2
      _ = (2 * P) ^ 2 * (t ^ (65 / 2 : ℝ)) ^ 2 := by ring
      _ = _ := by rw [rpow_sq t0.le (n := 65) (by norm_num)]
  have s3 : (t ^ 47)⁻¹ * Z.ln s.idxR ^ 2 ≤ (2 * P) ^ 2 * t ^ 49 := by
    calc _ ≤ (t ^ 47)⁻¹ * (P * t ^ 48 * 2) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lR (r3.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) 2) (by positivity)
      _ = _ := by field_simp
  have q0 : 0 ≤ (2 * P) ^ 2 := sq_nonneg _
  have mono : ∀ {m n : ℕ}, n ≤ m → t ^ m ≤ t ^ n := fun h => pow_le_pow_of_le_one t0.le t1 h
  have s4 : t ^ 31 * Z.a ^ 2 + Z.dn (orders J e e' 1 48) ^ 2 ≤ (2 * P) ^ 2 * (1 + 2 * C₃) * t ^ 49 := by
    have u1 : t ^ 31 * Z.a ^ 2 ≤ (2 * P) ^ 2 * t ^ 49 := by
      calc _ ≤ t ^ 31 * ((2 * P) ^ 2 * t ^ 34) := mul_le_mul_of_nonneg_left s1 (by positivity)
        _ = (2 * P) ^ 2 * t ^ 65 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mono (by norm_num)) q0
    have u2 := s2.trans (mul_le_mul_of_nonneg_left (mono (show 49 ≤ 65 by norm_num)) q0)
    have u3 := r5.trans (mul_le_mul_of_nonneg_left (add_le_add u2 s3) C₃0)
    calc _ ≤ _ := add_le_add u1 u3
      _ = _ := by ring
  have s5 : t ^ 48 * (Z.en - Z.Q) ≤ t ^ 48 * (|C₂| * ((2 * P) ^ 2 * (1 + 2 * C₃)) * t) := by
    calc _ ≤ |C₂| * ((2 * P) ^ 2 * (1 + 2 * C₃) * t ^ 49) := r4.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans (mul_le_mul_of_nonneg_left s4 (abs_nonneg _)))
      _ = _ := by ring
  have s6 := le_of_mul_le_mul_left s5 (pow_pos t0 48)
  have s7 := mul_le_mul_of_nonneg_right hc t0.le
  linarith

end Data

end SGF.SlowText
