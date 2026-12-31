module
public import SinkhornGradientFlow.Violation.EmpOuter
import SinkhornGradientFlow.Admissible.FactorIntervals
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-! # Tails of all iterates, and bounds for the self factor

Manuscript, Appendix B, lines 12447–12465 and 12531–12543: the mass of `q_j` far out, the lower and the upper bounds of `g_b(y)`, and the bound of the self mean by
the excess of the self factor. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

theorem exists_threshold {p : ℝ → Prop} (h : ∀ᶠ τ in 𝓝[>] (0 : ℝ), p τ) : ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → p τ := by
  obtain ⟨t, t0, ht⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h
  exact ⟨t, t0, fun τ h0 h1 => ht ⟨h0, h1⟩⟩

theorem ev_small (K : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ τ in 𝓝[>] (0 : ℝ), K * τ < ε := by
  have : Tendsto (fun τ : ℝ => K * τ) (𝓝[>] 0) (𝓝 (K * 0)) := ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [mul_zero] at this
  exact this.eventually_lt_const hε

/-- `K e^{-a/τ²}` is smaller than every power of `τ` -/
theorem ev_exp (K : ℝ) {a : ℝ} (ha : 0 < a) (n : ℕ) : ∀ᶠ τ in 𝓝[>] (0 : ℝ), K * Real.exp (-(a * (1 / τ) ^ 2)) < τ ^ n := by
  have t1 : Tendsto (fun x : ℝ => |K| * (|x| ^ (n : ℝ) * Real.exp (-a * x ^ 2))) atTop (𝓝 (|K| * 0)) :=
    ((tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact ha n).mono_left atTop_le_cocompact).const_mul _
  rw [mul_zero] at t1
  filter_upwards [(t1.comp tendsto_inv_nhdsGT_zero).eventually_lt_const one_pos, self_mem_nhdsWithin] with τ h1 h0
  have h0 : (0 : ℝ) < τ := h0
  simp only [Function.comp_apply] at h1
  rw [abs_of_pos (inv_pos.2 h0), Real.rpow_natCast, inv_pow, neg_mul, ← one_div τ] at h1
  have h2 : 0 < Real.exp (-(a * (1 / τ) ^ 2)) := Real.exp_pos _
  calc K * Real.exp (-(a * (1 / τ) ^ 2)) ≤ |K| * Real.exp (-(a * (1 / τ) ^ 2)) := mul_le_mul_of_nonneg_right (le_abs_self _) h2.le
    _ = τ ^ n * (|K| * ((τ ^ n)⁻¹ * Real.exp (-(a * (1 / τ) ^ 2)))) := by field_simp
    _ < τ ^ n * 1 := mul_lt_mul_of_pos_left h1 (by positivity)
    _ = _ := mul_one _

/-- **the moment bound in l. 12447 and 12537**: the mass of `q_j` beyond `y ≥ 1/τ`, for every time and every step in `[0,1]` -/
theorem iter_tail {c : ℝ} (hc : 0 < c) (C : ℝ) : ∃ C₁ c₁ : ℝ, 0 < C₁ ∧ 0 < c₁ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ q₀ ν : PTwo ℝ, GaussianMomentLE (c * τ ^ 2) C q₀.meas →
    GaussianMomentLE (c * τ ^ 2) C ν.meas → ∀ h ∈ Icc (0 : ℝ) 1, ∀ (j : ℕ) (y : ℝ), 1 ≤ τ * y → (orbit ν q₀ h j).meas.real (Ici y) ≤ C₁ * Real.exp (-(c₁ * (τ * y) ^ 2)) := by
  obtain ⟨K, K0, hK⟩ := exists_exc_selfDisp
  have m0 : 0 ≤ max C 0 := le_max_right _ _
  refine ⟨6 * max C 0 / c + 8 * K, min c 1 / 16, by positivity, by positivity, fun τ τ0 τ1 q₀ ν hq hν h hh j y hy => ?_⟩
  have y0 : 0 < y := pos_of_mul_pos_right (by linarith : 0 < τ * y) τ0.le
  have E := exc_orbit hK (hasGaussianMoment_of_le (by positivity) hν) q₀ hh (y / 2) (y / 4) (r := y / 4) (by positivity) j
  rw [show (1 - h) ^ j * (y / 2) + (1 - (1 - h) ^ j) * (y / 4 + y / 4) = y / 2 by ring] at E
  have g1 := exc_gauss (a := c * τ ^ 2) (r := y / 2) (by positivity) (by positivity) hq
  have g2 := exc_gauss (a := c * τ ^ 2) (r := y / 4) (by positivity) (by positivity) hν
  have a0 : 0 ≤ 1 - h := sub_nonneg.2 hh.2
  have l0 : 0 ≤ (1 - h) ^ j := pow_nonneg a0 j
  have l1 : (1 - h) ^ j ≤ 1 := pow_le_one₀ a0 (by linarith [hh.1])
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp (-(min c 1 / 16 * (τ * y) ^ 2)) := ⟨_, rfl⟩
  have X0 : 0 < X := by rw [hX]; positivity
  have c1 : min c 1 ≤ c := min_le_left _ _
  have c2 : min c 1 ≤ 1 := min_le_right _ _
  have c0 : 0 < min c 1 := by positivity
  have s0 := sq_nonneg (τ * y)
  have x1 : Real.exp (-(c * τ ^ 2 * (y / 2) ^ 2)) ≤ X := by rw [hX]; exact Real.exp_le_exp.2 (by nlinarith)
  have x2 : Real.exp (-(c * τ ^ 2 * (y / 4) ^ 2)) ≤ X := by rw [hX]; exact Real.exp_le_exp.2 (by nlinarith)
  have x3 : Real.exp (-(y / 4) ^ 2) ≤ X := by
    rw [hX]
    refine Real.exp_le_exp.2 ?_
    have : (τ * y) ^ 2 ≤ y ^ 2 := by rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg y) (pow_le_one₀ τ0.le τ1)
    nlinarith
  rw [← hX]
  have T : exc (orbit ν q₀ h j).meas (y / 2) ≤ ENNReal.ofReal ((6 * max C 0 / c + 8 * K) * X * (y / 2)) := by
    refine E.trans ?_
    calc _ ≤ 1 * ENNReal.ofReal (max C 0 * X / (2 * (c * τ ^ 2) * (y / 2))) + 1 * (ENNReal.ofReal (max C 0 * X / (2 * (c * τ ^ 2) * (y / 4))) + ENNReal.ofReal (K * X / (y / 4))) := by
          gcongr
          · exact ENNReal.ofReal_le_one.2 l1
          · exact g1.trans (ENNReal.ofReal_le_ofReal (by gcongr))
          · exact ENNReal.ofReal_le_one.2 (by linarith)
          · exact g2.trans (ENNReal.ofReal_le_ofReal (by gcongr))
      _ = ENNReal.ofReal (3 * (max C 0 * X) / (c * τ ^ 2 * y) + K * X / (y / 4)) := by
          rw [one_mul, one_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; field_simp; ring
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have e1 : (6 * max C 0 / c + 8 * K) * X * (y / 2) = 3 * (max C 0 * X) / c * y + 4 * (K * X) * y := by field_simp; ring
          have y2 : 1 ≤ τ ^ 2 * y ^ 2 := by rw [← mul_pow]; exact one_le_pow₀ hy
          have y3 : 1 ≤ y ^ 2 := y2.trans (mul_le_of_le_one_left (sq_nonneg y) (pow_le_one₀ τ0.le τ1))
          rw [e1]
          refine add_le_add ?_ ?_
          · rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hc]
            calc 3 * (max C 0 * X) * c = 3 * (max C 0 * X) * c * 1 := (mul_one _).symm
              _ ≤ 3 * (max C 0 * X) * c * (τ ^ 2 * y ^ 2) := mul_le_mul_of_nonneg_left y2 (by positivity)
              _ = _ := by ring
          · rw [div_le_iff₀ (by positivity)]
            calc K * X = K * X * 1 := (mul_one _).symm
              _ ≤ K * X * y ^ 2 := mul_le_mul_of_nonneg_left y3 (by positivity)
              _ = _ := by ring
  have R := real_tail_le (d := y / 2) (by positivity) (by positivity) T
  rw [add_halves] at R
  exact R.trans (le_of_eq (by field_simp))

/-- `e^{-d²/2} q(A) ≤ g_b(y)` for a set within distance `d` of `y`, since `b ≥ q` -/
theorem factor_lower (q : PTwo ℝ) {A : Set ℝ} (hA : MeasurableSet A) {y d : ℝ} (hd : ∀ z ∈ A, |y - z| ≤ d) : q.meas.real A ≤ Real.exp (d ^ 2 / 2) * factorSum q y := by
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (Real.exp_pos _).le (factorSum_nonneg q y)) (le_trans ?_ (factor_le_of_near q hA hd))
  rw [meas_eq_setLIntegral, ← setLIntegral_one]
  exact lintegral_mono fun z => ENNReal.ofReal_le_one.2 (factorSum_le_one q z)

/-- **l. 12531–12536**: Jensen's inequality at the shift `B(y)` -/
theorem factorSum_le_selfDisp (q : PTwo ℝ) (y : ℝ) : factorSum q y ≤ Real.exp (-(selfDisp q y ^ 2 / 2)) := by
  have h1 := (factorSum_shift q y (selfDisp q y)).trans (factorSum_le_one q _)
  have h2 : Real.exp (-(selfDisp q y ^ 2 / 2)) * Real.exp (selfDisp q y * selfDisp q y - selfDisp q y ^ 2 / 2) = 1 := by rw [← Real.exp_add, Real.exp_eq_one_iff]; ring
  calc factorSum q y = Real.exp (-(selfDisp q y ^ 2 / 2)) * (Real.exp (selfDisp q y * selfDisp q y - selfDisp q y ^ 2 / 2) * factorSum q y) := by rw [← mul_assoc, h2, one_mul]
    _ ≤ _ := mul_le_of_le_one_right (Real.exp_pos _).le h1

/-- **l. 12452–12454**: the self mean `y - B(y)` from the excess of the self factor over a level `z > y` -/
theorem self_mean_upper (q : PTwo ℝ) {y z X : ℝ} (hz : y ≤ z) (hX : 0 ≤ X) (h : exc (rowFactor q) z ≤ ENNReal.ofReal X) :
    y - selfDisp q y - z ≤ Real.exp (-((z - y) ^ 2 / 2)) * X / factorSum q y := by
  have g0 := factorSum_pos q y
  obtain ⟨i1, e1⟩ := selfDisp_eq q y
  have i2 : Integrable (fun w => (w - z) * wt y w) (rowFactor q) := by
    have e : (fun w => (w - z) * wt y w) = fun w => (y - z) * wt y w - (y - w) * wt y w := funext fun w => by ring
    rw [e]; exact ((integrable_wt q y).const_mul _).sub i1
  have e2 : y - selfDisp q y - z = (∫ w, (w - z) * wt y w ∂rowFactor q) / factorSum q y := by
    have e : (fun w => (w - z) * wt y w) = fun w => (y - z) * wt y w - (y - w) * wt y w := funext fun w => by ring
    rw [e, integral_sub ((integrable_wt q y).const_mul _) i1, integral_const_mul, ← factorSum, sub_div, ← e1, mul_div_cancel_right₀ _ g0.ne']; ring
  rw [e2]
  refine div_le_div_of_nonneg_right ?_ g0.le
  have k : ENNReal.ofReal (∫ w, (w - z) * wt y w ∂rowFactor q) ≤ ENNReal.ofReal (Real.exp (-((z - y) ^ 2 / 2)) * X) := by
    refine (ofReal_integral_le i2).trans ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine le_trans ?_ (mul_le_mul_right h _)
    rw [exc, ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_mono fun w => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    rcases le_total w z with hw | hw
    · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) (wt_pos y w).le)]; exact zero_le
    · refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by linarith)
      nlinarith
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 k

end RankData
end SGF
