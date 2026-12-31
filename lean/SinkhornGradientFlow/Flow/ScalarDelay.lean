module
public import SinkhornGradientFlow.Flow.DelayLaw

/-! # The scalar delay

N110 (manuscript lines 4757–4829, `scalar-delay`): even analytic laws of variance one on the line, as close to the
standard Gaussian law in curvature as wanted, whose test integral at frequency `ν` is of order `ν⁻²` while the energy
is of order `ν⁻² e^{-κ ν²}`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF

theorem exists_standard_line : ∃ γ : PTwo ℝ, γ.meas = gaussianReal 0 1 := by
  have h : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  exact ⟨lawOf (h.toLp id), (lawOf_meas _).trans ((Measure.map_congr h.coeFn_toLp).trans Measure.map_id)⟩

theorem mul_exp_neg_le_one (x : ℝ) : x * Real.exp (-x) ≤ 1 := by
  have h1 := Real.add_one_le_exp x
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos x)]
  linarith

theorem integral_cos_sq_standardReal (n : ℝ) :
    1 / 2 ≤ ∫ y, Real.cos (n * y) * Real.cos (n * y) ∂gaussianReal 0 1 := by
  have e (y : ℝ) : Real.cos (n * y) * Real.cos (n * y) = 1 / 2 + 1 / 2 * Real.cos ((2 * n) * y) := by
    have := Real.cos_sq (n * y)
    rw [mul_assoc]; linarith
  simp only [e]
  rw [integral_add (integrable_const _) ((Integrable.of_bound (by fun_prop) 1
    (ae_of_all _ fun y => by simpa using Real.abs_cos_le_one _)).const_mul _), integral_const_mul, integral_cos_standardReal]
  have := Real.exp_pos (-((2 * n) ^ 2 / 2))
  simp
  linarith

/-- the test integral of the factor -/
theorem le_integral_cos_delay {a c n : ℝ} (ha : 0 ≤ a) :
    a * (1 / 2 - Real.exp (-(n ^ 2 / 2)) ^ 2) - 2 * |c| ≤
      ∫ x, Real.cos (n * x) * delayDensity a c n x ∂gaussianReal 0 1 - ∫ x, Real.cos (n * x) ∂gaussianReal 0 1 := by
  have hi (t : ℝ) : Integrable (fun y : ℝ => Real.cos (t * y)) (gaussianReal 0 1) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun y => by simpa using Real.abs_cos_le_one _)
  rw [integral_mul_delayDensity (hi n), integral_cos_standardReal]
  set e := Real.exp (-(n ^ 2 / 2))
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (by linarith [sq_nonneg n])
  have h1 := mul_le_mul_of_nonneg_left (integral_cos_sq_standardReal n) ha
  have h2 : |∫ x, Real.cos (n * x) * Real.cos x ∂gaussianReal 0 1| ≤ 1 := by
    have h3 := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1) (C := 1)
      (f := fun x => Real.cos (n * x) * Real.cos x) (ae_of_all _ fun y => by
        rw [norm_mul]
        exact mul_le_one₀ (Real.abs_cos_le_one _) (norm_nonneg _) (Real.abs_cos_le_one _))
    simpa using h3
  have h3 : |∫ x, Real.cos (n * x) * Real.cos x ∂gaussianReal 0 1 - Real.exp (-(1 / 2)) * e| ≤ 2 := by
    have h4 := Real.exp_pos (-(1 / 2 : ℝ))
    have h5 : Real.exp (-(1 / 2 : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    have h6 := abs_le.1 h2
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have h4 : -(2 * |c|) ≤ c * (∫ x, Real.cos (n * x) * Real.cos x ∂gaussianReal 0 1 - Real.exp (-(1 / 2)) * e) := by
    refine le_trans ?_ (neg_abs_le _)
    rw [abs_mul, mul_comm 2]
    exact neg_le_neg (mul_le_mul_of_nonneg_left h3 (abs_nonneg c))
  nlinarith

/-- **the scalar delay** -/
theorem scalar_delay (ε : Coeff) {m L ρ : ℝ} (hm : m < 1) (hL : 1 < L) (hρ : IsCorrelation ε 1 ρ) :
    ∃ a₀ > 0, ∃ C > 0, ∃ ν₀ ≥ 1, ∀ ν ≥ ν₀, ∃ U : ℝ → ℝ,
      (AnalyticOnNhd ℝ U univ ∧ (∀ x, U (-x) = U x) ∧ (∀ x, m ≤ iteratedDeriv 2 U x ∧ iteratedDeriv 2 U x ≤ L) ∧
        ∫ x, Real.exp (-U x) = 1 ∧ ∫ x, x ^ 2 * Real.exp (-U x) = 1) ∧
      ∀ p γ : PTwo ℝ, HasPotential p U → γ.meas = gaussianReal 0 1 →
        a₀ / (3 * ν ^ 2) ≤ ∫ x, Real.cos (ν * x) ∂p.meas - ∫ x, Real.cos (ν * x) ∂γ.meas ∧
        sinkhornDiv ε p γ ≤ C * a₀ * (ν ^ 2)⁻¹ * Real.exp (-((1 - ρ ^ 2) / 2 * ν ^ 2)) := by
  have hρ0 := hρ.pos
  obtain ⟨γ, hγ⟩ := exists_standard_line
  obtain ⟨C, hC, hS⟩ := exists_sinkhornDiv_delay_le hγ hρ
  set a₀ := min (1 / 20) (min ((1 - m) / 4) ((L - 1) / 4)) with ha₀
  have ha0 : 0 < a₀ := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have ha1 : a₀ ≤ 1 / 20 := min_le_left _ _
  have ha2 : a₀ ≤ (1 - m) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have ha3 : a₀ ≤ (L - 1) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  -- frequencies for which the correction is negligible
  have hev : ∀ᶠ n : ℝ in atTop, Real.exp (-(n ^ 2 / 2)) ^ 2 + 2 * (n ^ 2 * Real.exp (1 / 2) * Real.exp (-(n ^ 2 / 2))) < 1 / 6 := by
    have h1 : Tendsto (fun n : ℝ => n ^ 2 / 2) atTop atTop := (tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos
    have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp h1
    have h3 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h1
    have h4 := (h2.pow 2).add (h3.const_mul (4 * Real.exp (1 / 2)))
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h4
    refine (h4.congr fun n => ?_).eventually_lt_const (by norm_num)
    simp only [Function.comp, pow_zero, pow_one, one_mul]; ring
  obtain ⟨ν₀, hν₀⟩ := eventually_atTop.1 hev
  refine ⟨a₀, ha0, C * (2 + 4 * Real.exp (1 / 2) / ρ ^ 2), by positivity, max ν₀ 1, le_max_right _ _, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn0 : 0 < n := by linarith
  have hn2 : 1 ≤ n ^ 2 := one_le_pow₀ hn1
  have hsm := hν₀ n ((le_max_left _ _).trans hn)
  set a := a₀ / n ^ 2 with ha
  have haa : 0 < a := by positivity
  have han : a * n ^ 2 = a₀ := by rw [ha]; field_simp
  set c := -(a * (n ^ 2 * Real.exp (1 / 2) * Real.exp (-(n ^ 2 / 2)))) with hc
  have hc0 : |c| = a * (n ^ 2 * Real.exp (1 / 2) * Real.exp (-(n ^ 2 / 2))) := by
    rw [hc, abs_neg, abs_of_nonneg (by positivity)]
  have hcA : |c| ≤ a₀ := by
    have h1 : Real.exp (1 / 2) * Real.exp (-(n ^ 2 / 2)) ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.2 (by linarith)
    calc |c| = a₀ * (Real.exp (1 / 2) * Real.exp (-(n ^ 2 / 2))) := by rw [hc0, ← han]; ring
      _ ≤ a₀ * 1 := by gcongr
      _ = a₀ := mul_one _
  have haA : |a| ≤ a₀ := by
    rw [abs_of_pos haa]; exact div_le_self ha0.le hn2
  have hac : 2 * |a| + 2 * |c| ≤ 1 / 5 := by linarith
  have hcurv := abs_iteratedDeriv_two_delayPot_le (c := c) (n := n) ha1 haA hcA
    (by
      rw [abs_of_pos (by positivity)]
      calc a * n ≤ a * n ^ 2 := by gcongr; nlinarith
        _ = a₀ := han) (by rw [han, abs_of_pos ha0])
  refine ⟨delayPot a c n, ⟨analyticOnNhd_delayPot hac, delayPot_neg, fun x => ?_, integral_exp_neg_delayPot hac,
    integral_sq_mul_exp_neg_delayPot hac ?_⟩, fun p γ' hp hγ' => ?_⟩
  · have := abs_le.1 (hcurv x)
    constructor <;> linarith
  · have : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by rw [← Real.exp_add]; simp
    rw [hc]; linear_combination (-(a * n ^ 2 * Real.exp (-(n ^ 2 / 2)))) * this
  · obtain rfl : γ' = γ := PTwo.ext_meas (hγ'.trans hγ.symm)
    have hpm := meas_of_delayPot hac hp hγ
    refine ⟨?_, ?_⟩
    · have h1 := le_integral_cos_delay (c := c) (n := n) haa.le
      have h2 : ∫ x, Real.cos (n * x) ∂p.meas = ∫ x, Real.cos (n * x) * delayDensity a c n x ∂gaussianReal 0 1 := by
        rw [hpm, integral_withDensity_ofReal continuous_delayDensity.measurable
          fun x => by linarith [(delayDensity_mem hac (n := n) x).1], hγ]
        exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
      rw [h2, hγ]
      refine le_trans ?_ h1
      rw [hc0]
      have h3 : a₀ / (3 * n ^ 2) = a * (1 / 3) := by rw [ha]; field_simp
      rw [h3]
      have h4 := mul_le_mul_of_nonneg_left hsm.le haa.le
      linarith
    · set e := Real.exp (-((1 - ρ ^ 2) / 2 * n ^ 2)) with he
      have he0 : 0 < e := Real.exp_pos _
      have h1 : n ^ 2 * Real.exp (-(n ^ 2 / 2)) ≤ 2 / ρ ^ 2 * e := by
        have h2 := mul_exp_neg_le_one (ρ ^ 2 * n ^ 2 / 2)
        have h3 : Real.exp (-(n ^ 2 / 2)) = Real.exp (-(ρ ^ 2 * n ^ 2 / 2)) * e := by
          rw [he, ← Real.exp_add]; congr 1; ring
        calc _ = 2 / ρ ^ 2 * e * (ρ ^ 2 * n ^ 2 / 2 * Real.exp (-(ρ ^ 2 * n ^ 2 / 2))) := by rw [h3]; field_simp
          _ ≤ 2 / ρ ^ 2 * e * 1 := by gcongr
          _ = _ := mul_one _
      have h2 : 2 * |a| * e + 2 * |c| ≤ (2 + 4 * Real.exp (1 / 2) / ρ ^ 2) * (a * e) := by
        rw [hc0, abs_of_pos haa]
        have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * a * Real.exp (1 / 2))
        calc _ = 2 * a * e + 2 * a * Real.exp (1 / 2) * (n ^ 2 * Real.exp (-(n ^ 2 / 2))) := by ring
          _ ≤ 2 * a * e + 2 * a * Real.exp (1 / 2) * (2 / ρ ^ 2 * e) := by gcongr
          _ = _ := by ring
      refine (hS a c n _ p hac (by positivity) h2 hpm).trans_eq ?_
      rw [ha]; ring

end SGF
