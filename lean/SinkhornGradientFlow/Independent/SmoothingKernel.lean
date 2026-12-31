module
public import SinkhornGradientFlow.Defs.Basic

/-!
# The one-dimensional smoothing kernel of Lemma 8.2 (`sh:inverse`, manuscript lines 9890–9940)

The manuscript takes `j` a sum of translated `sinc⁴` functions. Here the Fourier transform of `j` is
the single polynomial `(1-|ξ|)³(1+3|ξ|)` on `[-1,1]`; then `j` is positive with `j ≍ (1+|x|)⁻⁴`, and
`k_b`, with transform multiplied by `e^{bξ²/2}`, satisfies the same two bounds as the manuscript's.
No normalization is applied in this file.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal NNReal
noncomputable section
namespace SGF.Smoothing

/-- the Fourier profile `(1-r)³(1+3r)` on `[0,1]` -/
def prof (r : ℝ) : ℝ := 1 - 6 * r ^ 2 + 8 * r ^ 3 - 3 * r ^ 4

/-- `k_b(x) = ∫₀¹ (1-r)³(1+3r) e^{b r²/2} cos(x r) dr` -/
def kern (b x : ℝ) : ℝ := ∫ r in (0 : ℝ)..1, prof r * exp (b * r ^ 2 / 2) * cos (x * r)

lemma prof_eq (r : ℝ) : prof r = (1 - r) ^ 3 * (1 + 3 * r) := by unfold prof; ring

lemma prof_nonneg {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : 0 ≤ prof r := by
  rw [prof_eq]
  have : 0 ≤ 1 - r := by linarith
  positivity

lemma prof_le_one {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : prof r ≤ 1 := by
  unfold prof
  have h2 : 0 ≤ r ^ 2 := by positivity
  nlinarith [mul_nonneg h2 (by nlinarith : (0 : ℝ) ≤ 6 - 8 * r + 3 * r ^ 2)]

lemma continuous_kern (b : ℝ) : Continuous (kern b) := by
  unfold kern prof
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x r : ℝ => (1 - 6 * r ^ 2 + 8 * r ^ 3 - 3 * r ^ 4) * exp (b * r ^ 2 / 2) * cos (x * r))
    (by unfold Function.uncurry; fun_prop) 0 1

lemma kern_neg (b x : ℝ) : kern b (-x) = kern b x := by
  unfold kern
  simp only [neg_mul, cos_neg]

lemma abs_kern_le_exp {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : |kern b x| ≤ exp (b / 2) := by
  have h : ∀ r ∈ Set.uIoc (0 : ℝ) 1, ‖prof r * exp (b * r ^ 2 / 2) * cos (x * r)‖ ≤ exp (b / 2) := by
    intro r hr
    rw [Set.uIoc_of_le zero_le_one] at hr
    have h0 : 0 ≤ r := hr.1.le
    have hr2 : r ^ 2 ≤ 1 := pow_le_one₀ h0 hr.2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (prof_nonneg h0 hr.2),
      abs_of_pos (exp_pos _)]
    calc prof r * exp (b * r ^ 2 / 2) * |cos (x * r)|
        ≤ 1 * exp (b / 2) * 1 := by
          gcongr
          · exact prof_le_one h0 hr.2
          · nlinarith
          · exact abs_cos_le_one _
      _ = exp (b / 2) := by ring
  have := intervalIntegral.norm_integral_le_of_norm_le_const h
  simpa [kern] using this

/-- the factors `P_k` with `(prof · e^{b r²/2})^{(k)} = P_k e^{b r²/2}` -/
def P0 (_b r : ℝ) : ℝ := 1 - 6 * r ^ 2 + 8 * r ^ 3 - 3 * r ^ 4
def P1 (b r : ℝ) : ℝ := (-12 * r + 24 * r ^ 2 - 12 * r ^ 3) + b * r * P0 b r
def P2 (b r : ℝ) : ℝ := (-12 + 48 * r - 36 * r ^ 2) + 2 * b * r * (-12 * r + 24 * r ^ 2 - 12 * r ^ 3)
  + (b + b ^ 2 * r ^ 2) * P0 b r
def P3 (b r : ℝ) : ℝ := (48 - 72 * r) + 3 * b * r * (-12 + 48 * r - 36 * r ^ 2)
  + 3 * (b + b ^ 2 * r ^ 2) * (-12 * r + 24 * r ^ 2 - 12 * r ^ 3) + (3 * b ^ 2 * r + b ^ 3 * r ^ 3) * P0 b r
def P4 (b r : ℝ) : ℝ := -72 + 4 * b * r * (48 - 72 * r)
  + 6 * (b + b ^ 2 * r ^ 2) * (-12 + 48 * r - 36 * r ^ 2)
  + 4 * (3 * b ^ 2 * r + b ^ 3 * r ^ 3) * (-12 * r + 24 * r ^ 2 - 12 * r ^ 3)
  + (3 * b ^ 2 + 6 * b ^ 3 * r ^ 2 + b ^ 4 * r ^ 4) * P0 b r

lemma hasDerivAt_expfac (b r : ℝ) :
    HasDerivAt (fun r => exp (b * r ^ 2 / 2)) (exp (b * r ^ 2 / 2) * (b * r)) r := by
  have h : HasDerivAt (fun r : ℝ => b * r ^ 2 / 2) (b * r) r := by
    have := ((hasDerivAt_pow 2 r).const_mul b).div_const 2
    refine this.congr_deriv ?_
    push_cast; ring
  exact h.exp

lemma hasDerivAt_parts (b x r : ℝ) :
    HasDerivAt (fun r => exp (b * r ^ 2 / 2) *
        (P0 b r * x ^ 3 * sin (x * r) + P1 b r * x ^ 2 * cos (x * r)
          - P2 b r * x * sin (x * r) - P3 b r * cos (x * r)))
      (x ^ 4 * (prof r * exp (b * r ^ 2 / 2) * cos (x * r))
        - exp (b * r ^ 2 / 2) * P4 b r * cos (x * r)) r := by
  have hs : HasDerivAt (fun r => sin (x * r)) (cos (x * r) * x) r := by
    simpa using ((hasDerivAt_id r).const_mul x).sin
  have hc : HasDerivAt (fun r => cos (x * r)) (-sin (x * r) * x) r := by
    simpa using ((hasDerivAt_id r).const_mul x).cos
  have p2 := hasDerivAt_pow 2 r
  have p3 := hasDerivAt_pow 3 r
  have p4 := hasDerivAt_pow 4 r
  have i := hasDerivAt_id r
  have h0 : HasDerivAt (P0 b) (-12 * r + 24 * r ^ 2 - 12 * r ^ 3) r := by
    have := (((p2.const_mul 6).const_sub 1).add (p3.const_mul 8)).sub (p4.const_mul 3)
    refine this.congr_deriv ?_
    push_cast; ring
  have hd1 : HasDerivAt (fun r : ℝ => -12 * r + 24 * r ^ 2 - 12 * r ^ 3) (-12 + 48 * r - 36 * r ^ 2) r := by
    have := ((i.const_mul (-12)).add (p2.const_mul 24)).sub (p3.const_mul 12)
    refine this.congr_deriv ?_
    push_cast; ring
  have hd2 : HasDerivAt (fun r : ℝ => -12 + 48 * r - 36 * r ^ 2) (48 - 72 * r) r := by
    have := ((i.const_mul 48).const_add (-12)).sub (p2.const_mul 36)
    refine this.congr_deriv ?_
    push_cast; ring
  have hd3 : HasDerivAt (fun r : ℝ => 48 - 72 * r) (-72) r := by
    have := (i.const_mul 72).const_sub 48
    refine this.congr_deriv ?_
    ring
  have hA : HasDerivAt (fun r : ℝ => b + b ^ 2 * r ^ 2) (b ^ 2 * (2 * r)) r := by
    have := (p2.const_mul (b ^ 2)).const_add b
    refine this.congr_deriv ?_
    push_cast; ring
  have hB : HasDerivAt (fun r : ℝ => 3 * b ^ 2 * r + b ^ 3 * r ^ 3) (3 * b ^ 2 + b ^ 3 * (3 * r ^ 2)) r := by
    have := (i.const_mul (3 * b ^ 2)).add (p3.const_mul (b ^ 3))
    refine this.congr_deriv ?_
    push_cast; ring
  have h1 : HasDerivAt (P1 b) (P2 b r - b * r * P1 b r) r := by
    have := hd1.add ((i.const_mul b).mul h0)
    refine this.congr_deriv ?_
    simp only [P1, P2, id_eq]; ring
  have h2 : HasDerivAt (P2 b) (P3 b r - b * r * P2 b r) r := by
    have := (hd2.add ((i.const_mul (2 * b)).mul hd1)).add (hA.mul h0)
    refine this.congr_deriv ?_
    simp only [P2, P3, id_eq]; ring
  have h3 : HasDerivAt (P3 b) (P4 b r - b * r * P3 b r) r := by
    have := ((hd3.add ((i.const_mul (3 * b)).mul hd2)).add ((hA.const_mul 3).mul hd1)).add (hB.mul h0)
    refine this.congr_deriv ?_
    simp only [P3, P4, id_eq]; ring
  have := (hasDerivAt_expfac b r).mul
    (((((h0.mul_const (x ^ 3)).mul hs).add ((h1.mul_const (x ^ 2)).mul hc)).sub
      ((h2.mul_const x).mul hs)).sub (h3.mul hc))
  refine this.congr_deriv ?_
  have e0 : prof r = P0 b r := rfl
  rw [e0]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, P1]
  ring

lemma continuous_P4 (b : ℝ) : Continuous (P4 b) := by unfold P4 P0; fun_prop

/-- four integrations by parts -/
lemma pow_four_mul_kern (b x : ℝ) :
    x ^ 4 * kern b x = 48 + 24 * exp (b / 2) * cos x
      + ∫ r in (0 : ℝ)..1, exp (b * r ^ 2 / 2) * P4 b r * cos (x * r) := by
  have i1 : IntervalIntegrable (fun r => x ^ 4 * (prof r * exp (b * r ^ 2 / 2) * cos (x * r)))
      volume 0 1 := by
    apply Continuous.intervalIntegrable; unfold prof; fun_prop
  have i2 : IntervalIntegrable (fun r => exp (b * r ^ 2 / 2) * P4 b r * cos (x * r)) volume 0 1 := by
    have := continuous_P4 b
    apply Continuous.intervalIntegrable; fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hasDerivAt_parts b x r) (i1.sub i2)
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul] at h
  have e : exp (b * 1 ^ 2 / 2) * (P0 b 1 * x ^ 3 * sin (x * 1) + P1 b 1 * x ^ 2 * cos (x * 1)
          - P2 b 1 * x * sin (x * 1) - P3 b 1 * cos (x * 1))
      - exp (b * 0 ^ 2 / 2) * (P0 b 0 * x ^ 3 * sin (x * 0) + P1 b 0 * x ^ 2 * cos (x * 0)
          - P2 b 0 * x * sin (x * 0) - P3 b 0 * cos (x * 0))
      = 48 + 24 * exp (b / 2) * cos x := by
    have a1 : P0 b 1 = 0 := by norm_num [P0]
    have a2 : P1 b 1 = 0 := by norm_num [P1, P0]
    have a3 : P2 b 1 = 0 := by norm_num [P2, P0]
    have a4 : P3 b 1 = -24 := by norm_num [P3, P0]
    have a5 : P1 b 0 = 0 := by norm_num [P1, P0]
    have a6 : P3 b 0 = 48 := by norm_num [P3, P0]
    rw [a1, a2, a3, a4, a5, a6]
    have e1 : b * 1 ^ 2 / 2 = b / 2 := by ring
    rw [e1]
    norm_num
    ring
  rw [e] at h
  unfold kern
  linarith

lemma abs_P4_le {b r : ℝ} (hb : 0 ≤ b) (h0 : 0 ≤ r) (h1 : r ≤ 1) : |P4 b r| ≤ 300 * (1 + b) ^ 4 := by
  have hr2 : r ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  have hr3 : r ^ 3 ≤ 1 := pow_le_one₀ h0 h1
  have hr4 : r ^ 4 ≤ 1 := pow_le_one₀ h0 h1
  have hr20 : 0 ≤ r ^ 2 := by positivity
  have hP0 : |P0 b r| ≤ 1 := by
    have h := prof_nonneg h0 h1
    have h' := prof_le_one h0 h1
    exact abs_le.2 ⟨by unfold P0; unfold prof at h; linarith, h'⟩
  have t1 : |4 * b * r * (48 - 72 * r)| ≤ 192 * b := by
    have : |48 - 72 * r| ≤ 48 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * b * r)]
    calc 4 * b * r * |48 - 72 * r| ≤ 4 * b * 1 * 48 := by gcongr
      _ = 192 * b := by ring
  have t2 : |6 * (b + b ^ 2 * r ^ 2) * (-12 + 48 * r - 36 * r ^ 2)| ≤ 72 * (b + b ^ 2) := by
    have : |-12 + 48 * r - 36 * r ^ 2| ≤ 12 :=
      abs_le.2 ⟨by nlinarith, by nlinarith [sq_nonneg (3 * r - 2)]⟩
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 6 * (b + b ^ 2 * r ^ 2))]
    calc 6 * (b + b ^ 2 * r ^ 2) * |-12 + 48 * r - 36 * r ^ 2| ≤ 6 * (b + b ^ 2 * 1) * 12 := by gcongr
      _ = 72 * (b + b ^ 2) := by ring
  have t3 : |4 * (3 * b ^ 2 * r + b ^ 3 * r ^ 3) * (-12 * r + 24 * r ^ 2 - 12 * r ^ 3)|
      ≤ 48 * (3 * b ^ 2 + b ^ 3) := by
    have : |-12 * r + 24 * r ^ 2 - 12 * r ^ 3| ≤ 12 := by
      have e : -12 * r + 24 * r ^ 2 - 12 * r ^ 3 = -(12 * (r * (1 - r) ^ 2)) := by ring
      have h2 : (1 - r) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have h3 : r * (1 - r) ^ 2 ≤ 1 := by nlinarith [mul_le_mul h1 h2 (by positivity : (0 : ℝ) ≤ (1 - r) ^ 2) zero_le_one]
      have h4 : 0 ≤ r * (1 - r) ^ 2 := by positivity
      rw [e, abs_neg, abs_of_nonneg (by positivity)]
      linarith
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * (3 * b ^ 2 * r + b ^ 3 * r ^ 3))]
    calc 4 * (3 * b ^ 2 * r + b ^ 3 * r ^ 3) * |-12 * r + 24 * r ^ 2 - 12 * r ^ 3|
        ≤ 4 * (3 * b ^ 2 * 1 + b ^ 3 * 1) * 12 := by gcongr
      _ = 48 * (3 * b ^ 2 + b ^ 3) := by ring
  have t4 : |(3 * b ^ 2 + 6 * b ^ 3 * r ^ 2 + b ^ 4 * r ^ 4) * P0 b r|
      ≤ 3 * b ^ 2 + 6 * b ^ 3 + b ^ 4 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * b ^ 2 + 6 * b ^ 3 * r ^ 2 + b ^ 4 * r ^ 4)]
    calc (3 * b ^ 2 + 6 * b ^ 3 * r ^ 2 + b ^ 4 * r ^ 4) * |P0 b r|
        ≤ (3 * b ^ 2 + 6 * b ^ 3 * 1 + b ^ 4 * 1) * 1 := by gcongr
      _ = _ := by ring
  have h := abs_add_le (-72 + 4 * b * r * (48 - 72 * r) + 6 * (b + b ^ 2 * r ^ 2) * (-12 + 48 * r - 36 * r ^ 2)
    + 4 * (3 * b ^ 2 * r + b ^ 3 * r ^ 3) * (-12 * r + 24 * r ^ 2 - 12 * r ^ 3))
    ((3 * b ^ 2 + 6 * b ^ 3 * r ^ 2 + b ^ 4 * r ^ 4) * P0 b r)
  have h' := abs_add_le (-72 + 4 * b * r * (48 - 72 * r) + 6 * (b + b ^ 2 * r ^ 2) * (-12 + 48 * r - 36 * r ^ 2))
    (4 * (3 * b ^ 2 * r + b ^ 3 * r ^ 3) * (-12 * r + 24 * r ^ 2 - 12 * r ^ 3))
  have h'' := abs_add_le (-72 + 4 * b * r * (48 - 72 * r)) (6 * (b + b ^ 2 * r ^ 2) * (-12 + 48 * r - 36 * r ^ 2))
  have h''' := abs_add_le (-72 : ℝ) (4 * b * r * (48 - 72 * r))
  have h72 : |(-72 : ℝ)| = 72 := by norm_num
  unfold P4
  have hb2 : 0 ≤ b ^ 2 := by positivity
  have hb3 : 0 ≤ b ^ 3 := by positivity
  have hb4 : 0 ≤ b ^ 4 := by positivity
  nlinarith

lemma one_add_pow_four_le_exp {b : ℝ} (hb : 0 ≤ b) : (1 + b) ^ 4 ≤ exp (4 * b) := by
  have h : 1 + b ≤ exp b := by rw [add_comm]; exact add_one_le_exp b
  calc (1 + b) ^ 4 ≤ exp b ^ 4 := pow_le_pow_left₀ (by linarith) h 4
    _ = exp (4 * b) := by rw [← exp_natCast_mul]; norm_num

/-- the decay of the manuscript's `k_b` -/
lemma abs_kern_le {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : |kern b x| ≤ 373 * exp (5 * b) / (1 + x ^ 4) := by
  have hx : 0 ≤ x ^ 4 := by positivity
  have h1 : |x ^ 4 * kern b x| ≤ 372 * exp (5 * b) := by
    have hI : ‖∫ r in (0 : ℝ)..1, exp (b * r ^ 2 / 2) * P4 b r * cos (x * r)‖
        ≤ exp (b / 2) * (300 * (1 + b) ^ 4) * |(1 : ℝ) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
      rw [Set.uIoc_of_le zero_le_one] at hr
      have h0 : 0 ≤ r := hr.1.le
      have hr2 : r ^ 2 ≤ 1 := pow_le_one₀ h0 hr.2
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _)]
      calc exp (b * r ^ 2 / 2) * |P4 b r| * |cos (x * r)|
          ≤ exp (b / 2) * (300 * (1 + b) ^ 4) * 1 := by
            gcongr
            · nlinarith
            · exact abs_P4_le hb h0 hr.2
            · exact abs_cos_le_one _
        _ = _ := by ring
    rw [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at hI
    have h2 : |24 * exp (b / 2) * cos x| ≤ 24 * exp (b / 2) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 24 * exp (b / 2))]
      exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
    have h3 : exp (b / 2) * (1 + b) ^ 4 ≤ exp (5 * b) := by
      refine (mul_le_mul_of_nonneg_left (one_add_pow_four_le_exp hb) (exp_pos _).le).trans ?_
      rw [← exp_add]; exact exp_le_exp.2 (by linarith)
    have h4 : exp (b / 2) ≤ exp (5 * b) := exp_le_exp.2 (by linarith)
    have h5 : 1 ≤ exp (5 * b) := one_le_exp (by linarith)
    rw [pow_four_mul_kern]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) hI).trans ?_
    have h48 : |(48 : ℝ)| = 48 := by norm_num
    nlinarith
  have h6 : |kern b x| ≤ exp (5 * b) := (abs_kern_le_exp hb x).trans (exp_le_exp.2 (by linarith))
  rw [le_div_iff₀ (by positivity)]
  rw [abs_mul, abs_of_nonneg hx] at h1
  nlinarith

end SGF.Smoothing
