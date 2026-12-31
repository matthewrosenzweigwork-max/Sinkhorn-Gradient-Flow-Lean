module
public import SinkhornGradientFlow.Admissible.SelfTail

/-! # The self displacement near a dense interval

Manuscript, Appendix B, lines 13824–13871: (sc:dense), (sc:denseB) and (sc:denseS). For (sc:denseB) at large distances the proof uses
`e^{B²/2} g_b(z) ≤ g_b(z - B)` (Jensen's inequality for the tilted row, as in (sc:exacttail)) instead of splitting the numerator of
(sc:physical). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- the bounds of `g_b` and of the sums with Gaussian weight at the distance `|x - y|` from a position `x` of rank `s` -/
theorem factor_growth : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ S in big, ∀ q : PTwo ℝ, S.Spread q.meas 3 → ∀ x s, IsRank q.meas x s → ∀ y,
    factorSum q y ≤ C * √(S.mu s) * Real.exp (C * |x - y|) ∧
    ∫ z, (1 + |y - z|) ^ 2 * wh y z ∂rowFactor q ≤ C * √(S.mu s) * Real.exp (C * |x - y|) ∧
    ∀ t, IsRank q.meas y t → S.mu t ≤ C * Real.exp (C * |x - y|) * S.mu s := by
  obtain ⟨A, hA, h1⟩ := local_factor
  obtain ⟨M, hM, h2⟩ := exists_unit_masses
  set l := Real.log M
  have l0 : 0 ≤ l := Real.log_nonneg hM
  have M0 : 0 < M := by linarith
  refine ⟨A * M ^ 2 + l, by nlinarith [one_le_pow₀ hM (n := 2)], ?_⟩
  filter_upwards [h1, h2, big_valid] with S h1 h2 hS q hq x s hx y
  have ms := hS.mu_pos s
  set r := |x - y|
  have r0 : 0 ≤ r := abs_nonneg _
  have hy := isRank_Iic (q := q.meas) y
  have key (t : ℝ) (ht : IsRank q.meas y t) : S.mu t ≤ M ^ 2 * Real.exp (l * r) * S.mu s := by
    have k1 := (h2 q.meas hq x s hx).1 ⌈r⌉₊ y t ht (Nat.le_ceil r)
    refine k1.trans (mul_le_mul_of_nonneg_right ?_ ms.le)
    have k2 : M ^ ⌈r⌉₊ ≤ Real.exp (l * r) * M := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos M0]
      conv_rhs => rw [← Real.exp_log M0, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := (Nat.ceil_lt_add_one r0).le
      nlinarith
    calc _ ≤ M * (Real.exp (l * r) * M) := by gcongr
      _ = _ := by ring
  set t := q.meas.real (Iic y)
  obtain ⟨-, -, h3, h4⟩ := h1 q hq y t hy
  have mt := hS.mu_pos t
  have e1 : Real.exp (l * r) ≤ Real.exp ((A * M ^ 2 + l) * r) := Real.exp_le_exp.2 (by nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ A) (sq_nonneg M)) r0])
  have E0 := Real.exp_pos ((A * M ^ 2 + l) * r)
  have k3 : √(S.mu t) ≤ M ^ 2 * Real.exp (l * r) * √(S.mu s) := by
    rw [Real.sqrt_le_left (by positivity)]
    have k5 : 1 ≤ M ^ 2 * Real.exp (l * r) := by nlinarith [one_le_pow₀ hM (n := 2), Real.one_le_exp (mul_nonneg l0 r0)]
    calc _ ≤ M ^ 2 * Real.exp (l * r) * S.mu s := key t hy
      _ ≤ (M ^ 2 * Real.exp (l * r)) ^ 2 * S.mu s := by gcongr; nlinarith
      _ = _ := by rw [mul_pow (M ^ 2 * Real.exp (l * r)), Real.sq_sqrt ms.le]
  have k4 : A * √(S.mu t) ≤ (A * M ^ 2 + l) * √(S.mu s) * Real.exp ((A * M ^ 2 + l) * r) := by
    calc _ ≤ A * (M ^ 2 * Real.exp (l * r) * √(S.mu s)) := by gcongr
      _ = A * M ^ 2 * √(S.mu s) * Real.exp (l * r) := by ring
      _ ≤ _ := by gcongr; linarith
  refine ⟨h3.trans k4, ?_, fun t' ht' => (key t' ht').trans ?_⟩
  · refine le_trans ?_ k4
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_integral_eq_lintegral_ofReal (integrable_gauss q y)
      (ae_of_all _ fun z => by have := wh_pos y z; positivity)]
    exact h4
  · have : M ^ 2 ≤ A * M ^ 2 + l := by nlinarith [sq_nonneg M]
    gcongr

/-- (sc:dense): enough mass within distance `R` of `x` -/
@[expose] def DenseAt (S : RankData) (q : PTwo ℝ) (R κ x s : ℝ) : Prop := κ * S.mu s ≤ q.meas.real (Icc (x - R) (x + R))

/-- the self factor of a dense interval -/
theorem dense_lower (R : ℝ) {κ : ℝ} (hκ : 0 < κ) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ S in big, ∀ q : PTwo ℝ, S.Spread q.meas 3 → ∀ x s, IsRank q.meas x s →
    S.DenseAt q R κ x s → ∀ z, c * √(S.mu s) * Real.exp (-(|z - x| + R) ^ 2 / 2) ≤ factorSum q z := by
  obtain ⟨C, hC, h⟩ := factor_growth
  set D := C * Real.exp (C * |R|)
  have hD : 0 < D := by positivity
  refine ⟨κ / D, by positivity, ?_⟩
  filter_upwards [h, big_valid] with S h hS q hq x s hx hd z
  have ms := hS.mu_pos s
  have sq0 : 0 < √(S.mu s) := Real.sqrt_pos.2 ms
  set J := Icc (x - R) (x + R)
  have hJ : MeasurableSet J := measurableSet_Icc
  have hJd (y : ℝ) (hy : y ∈ J) : |x - y| ≤ |R| := by
    refine le_trans ?_ (le_abs_self R)
    rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
  have hbfin : rowFactor q J ≠ ⊤ := ((factor_le_of_near q hJ hJd).trans_lt ENNReal.ofReal_lt_top).ne
  -- the mass of `J` under the self factor
  have k1 : q.meas.real J ≤ D * √(S.mu s) * (rowFactor q J).toReal := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [meas_eq_setLIntegral, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hbfin, ← setLIntegral_const]
    refine setLIntegral_mono' hJ fun y hy => ENNReal.ofReal_le_ofReal (((h q hq x s hx y).1).trans ?_)
    calc _ ≤ C * √(S.mu s) * Real.exp (C * |R|) := by have := hJd y hy; gcongr
      _ = _ := by ring
  have k2 : κ / D * √(S.mu s) ≤ (rowFactor q J).toReal := by
    have := hd.trans k1
    rw [div_mul_eq_mul_div, div_le_iff₀ hD]
    have e : S.mu s = √(S.mu s) * √(S.mu s) := (Real.mul_self_sqrt ms.le).symm
    refine le_of_mul_le_mul_right ?_ sq0
    calc _ = κ * S.mu s := by rw [mul_assoc, ← e]
      _ ≤ _ := this
      _ = _ := by ring
  have k3 : (rowFactor q J).toReal * Real.exp (-(|z - x| + R) ^ 2 / 2) ≤ factorSum q z := by
    have := factor_le_of_near q hJ (x := z) (d := |z - x| + R) fun y hy => by
      have a : |z - y| ≤ |z - x| + |x - y| := abs_sub_le _ _ _
      have b : |x - y| ≤ R := by rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
      linarith
    have := ENNReal.toReal_le_of_le_ofReal (mul_nonneg (Real.exp_pos _).le (factorSum_nonneg q z)) this
    calc _ ≤ Real.exp ((|z - x| + R) ^ 2 / 2) * factorSum q z * Real.exp (-(|z - x| + R) ^ 2 / 2) := by gcongr
      _ = Real.exp ((|z - x| + R) ^ 2 / 2) * Real.exp (-(|z - x| + R) ^ 2 / 2) * factorSum q z := by ring
      _ = _ := by rw [← Real.exp_add]; simp [neg_div]
  calc _ ≤ (rowFactor q J).toReal * Real.exp (-(|z - x| + R) ^ 2 / 2) := by gcongr
    _ ≤ _ := k3

/-- **(sc:denseB)** and **(sc:denseS)** -/
theorem dense_bounds {R κ : ℝ} (hR : 1 ≤ R) (hκ : 0 < κ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ S in big, ∀ q : PTwo ℝ, S.Spread q.meas 3 → ∀ x s, IsRank q.meas x s →
    S.DenseAt q R κ x s →
    (∀ z, |selfDisp q z| ≤ |z - x| + C) ∧
    ∀ z, |z - x| ≤ 2 * R + 10 → |selfDisp q z| + deriv (condMean unitCoeff q q) z ≤ C ∧ 0 ≤ deriv (condMean unitCoeff q q) z := by
  obtain ⟨A, hA, h1⟩ := factor_growth
  obtain ⟨c, hc, h2⟩ := dense_lower R hκ
  set G := Real.log (A / c)
  set C₁ := R + 2 * A + √(|2 * G| + 1) with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  set C₂ := A * Real.exp (A * (2 * R + 10)) / (c * Real.exp (-(3 * R + 10) ^ 2 / 2))
  have hC₂0 : 0 < C₂ := by positivity
  refine ⟨C₁ + (2 * R + 10) + C₂, by positivity, ?_⟩
  filter_upwards [h1, h2, big_valid] with S h1 h2 hS q hq x s hx hd
  have ms := hS.mu_pos s
  have sq0 : 0 < √(S.mu s) := Real.sqrt_pos.2 ms
  have B1 (z : ℝ) : |selfDisp q z| ≤ |z - x| + C₁ := by
    set β := selfDisp q z
    set r := |z - x|
    have r0 : 0 ≤ r := abs_nonneg _
    have k1 := factorSum_shift q z β
    have k2 := (h1 q hq x s hx (z - β)).1
    have k3 := h2 q hq x s hx hd z
    have k4 : |x - (z - β)| ≤ r + |β| := by
      calc _ = |(x - z) + β| := by congr 1; ring
        _ ≤ |x - z| + |β| := abs_add_le _ _
        _ = _ := by rw [abs_sub_comm]
    have k5 : Real.exp (β ^ 2 / 2) * (c * √(S.mu s) * Real.exp (-(r + R) ^ 2 / 2)) ≤ A * √(S.mu s) * Real.exp (A * (r + |β|)) := by
      calc _ ≤ Real.exp (β ^ 2 / 2) * factorSum q z := by gcongr
        _ = Real.exp (β * β - β ^ 2 / 2) * factorSum q z := by congr 2; ring
        _ ≤ _ := k1.trans (k2.trans (by gcongr))
    have k6 : Real.exp (β ^ 2 / 2 - (r + R) ^ 2 / 2 - A * (r + |β|)) ≤ A / c := by
      rw [le_div_iff₀ hc, Real.exp_sub, Real.exp_sub, div_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      refine le_of_mul_le_mul_right ?_ sq0
      have e : Real.exp (-(r + R) ^ 2 / 2) = (Real.exp ((r + R) ^ 2 / 2))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
      rw [e, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at k5
      calc _ = Real.exp (β ^ 2 / 2) * (c * √(S.mu s)) := by ring
        _ ≤ _ := k5
        _ = _ := by ring
    have k7 := (Real.le_log_iff_exp_le (by positivity)).2 k6
    have k8 : (|β| - A) ^ 2 ≤ (r + R + A + √(|2 * G| + 1)) ^ 2 := by
      have e : √(|2 * G| + 1) ^ 2 = |2 * G| + 1 := Real.sq_sqrt (by positivity)
      have : 2 * G ≤ |2 * G| := le_abs_self _
      have h0 : 0 ≤ (r + R + A) * √(|2 * G| + 1) := by positivity
      have h3 : β ^ 2 = |β| ^ 2 := (sq_abs _).symm
      have h4 : 0 ≤ A * R := by positivity
      rw [h3] at k7
      nlinarith
    have k9 := abs_le_of_sq_le_sq k8 (by positivity)
    rw [hC₁]
    linarith [le_abs_self (|β| - A)]
  refine ⟨fun z => (B1 z).trans (by linarith), fun z hz => ?_⟩
  obtain ⟨i2, D, hD, hD0, hD1⟩ := deriv_self_le q z
  rw [hD.deriv]
  refine ⟨?_, hD0⟩
  have k2 := (h1 q hq x s hx z).2.1
  have k3 := h2 q hq x s hx hd z
  have g0 := factorSum_pos q z
  have k4 : ∫ y, (z - y) ^ 2 * wt z y ∂rowFactor q ≤ ∫ y, (1 + |z - y|) ^ 2 * wh z y ∂rowFactor q := integral_mono i2 (integrable_gauss q z) fun y => by
    have a : (z - y) ^ 2 ≤ (1 + |z - y|) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
    have b : wt z y ≤ wh z y := Real.exp_le_exp.2 (by nlinarith [sq_nonneg (z - y)])
    exact mul_le_mul a b (wt_pos _ _).le (by positivity)
  have k5 : D ≤ C₂ := by
    refine hD1.trans ?_
    rw [div_le_div_iff₀ g0 (by positivity)]
    have e1 : c * √(S.mu s) * Real.exp (-(3 * R + 10) ^ 2 / 2) ≤ factorSum q z := by
      refine le_trans ?_ k3
      have : (|z - x| + R) ^ 2 ≤ (3 * R + 10) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      gcongr
    have e2 : ∫ y, (z - y) ^ 2 * wt z y ∂rowFactor q ≤ A * √(S.mu s) * Real.exp (A * (2 * R + 10)) := by
      refine k4.trans (k2.trans ?_)
      rw [abs_sub_comm]; gcongr
    calc _ ≤ A * √(S.mu s) * Real.exp (A * (2 * R + 10)) * (c * Real.exp (-(3 * R + 10) ^ 2 / 2)) := by gcongr
      _ = A * Real.exp (A * (2 * R + 10)) * (c * √(S.mu s) * Real.exp (-(3 * R + 10) ^ 2 / 2)) := by ring
      _ ≤ _ := by gcongr
  linarith [B1 z]

end RankData
end SGF
