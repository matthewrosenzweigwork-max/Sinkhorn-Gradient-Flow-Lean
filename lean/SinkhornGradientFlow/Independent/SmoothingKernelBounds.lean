module
public import SinkhornGradientFlow.Independent.SmoothingKernel

/-!
# Positivity of `j` and the Gaussian bounds (sh:kernel) for Lemma 8.2 (`sh:inverse`)
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal NNReal
noncomputable section
namespace SGF.Smoothing

lemma sin_sub_mul_cos_pos {t : ℝ} (h0 : 0 < t) (h1 : t < π) : 0 < sin t - t * cos t := by
  have hd : ∀ u : ℝ, HasDerivAt (fun t => sin t - t * cos t) (u * sin u) u := fun u => by
    refine ((Real.hasDerivAt_sin u).sub ((hasDerivAt_id u).mul (Real.hasDerivAt_cos u))).congr_deriv ?_
    simp
  have hm : StrictMonoOn (fun t => sin t - t * cos t) (Icc 0 π) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) fun u hu => ?_
    rw [interior_Icc] at hu
    rw [(hd u).deriv]
    exact mul_pos hu.1 (sin_pos_of_pos_of_lt_pi hu.1 hu.2)
  have := hm (left_mem_Icc.2 pi_pos.le) ⟨h0.le, h1.le⟩ h0
  simpa using this

lemma helper_pos {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 6) : 0 < x * (2 + cos x) - 3 * sin x := by
  have h2π : 6 < 2 * π := by have := pi_gt_d2; linarith
  have hd : ∀ u : ℝ, HasDerivAt (fun x => x * (2 + cos x) - 3 * sin x)
      (2 - 2 * cos u - u * sin u) u := fun u => by
    refine (((hasDerivAt_id u).mul ((Real.hasDerivAt_cos u).const_add 2)).sub
      ((Real.hasDerivAt_sin u).const_mul 3)).congr_deriv ?_
    simp only [id_eq]; ring
  have hm : StrictMonoOn (fun x => x * (2 + cos x) - 3 * sin x) (Icc 0 6) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) fun u hu => ?_
    rw [interior_Icc] at hu
    rw [(hd u).deriv]
    set t := u / 2 with ht
    have hu2 : u = 2 * t := by rw [ht]; ring
    have ht0 : 0 < t := by rw [ht]; linarith [hu.1]
    have htπ : t < π := by rw [ht]; linarith [hu.2]
    have e : 2 - 2 * cos u - u * sin u = 4 * sin t * (sin t - t * cos t) := by
      rw [hu2, sin_two_mul, cos_two_mul]
      have := sin_sq_add_cos_sq t
      linear_combination (-4 : ℝ) * this
    rw [e]
    exact mul_pos (mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi ht0 htπ)) (sin_sub_mul_cos_pos ht0 htπ)
  have := hm (left_mem_Icc.2 (by norm_num)) ⟨h0.le, h1⟩ h0
  simpa using this

lemma kern_zero_eq (x : ℝ) : kern 0 x = ∫ r in (0 : ℝ)..1, prof r * cos (x * r) := by
  unfold kern
  simp

lemma pow_five_mul_kern_zero (x : ℝ) : x ^ 5 * kern 0 x = 24 * (x * (2 + cos x) - 3 * sin x) := by
  have h := pow_four_mul_kern 0 x
  have e : (∫ r in (0 : ℝ)..1, exp (0 * r ^ 2 / 2) * P4 0 r * cos (x * r))
      = -72 * ∫ r in (0 : ℝ)..1, cos (x * r) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp [P4]
  have hs : x * ∫ r in (0 : ℝ)..1, cos (x * r) = sin x := by
    have := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1) (f := cos) x
    rw [this]
    simp
  have e0 : exp (0 / 2 : ℝ) = 1 := by simp
  rw [e, e0] at h
  have : x ^ 5 * kern 0 x = x * (x ^ 4 * kern 0 x) := by ring
  rw [this, h]
  linear_combination (-72 : ℝ) * hs

lemma kern_zero_at_zero : kern 0 0 = 2 / 5 := by
  rw [kern_zero_eq]
  have h : ∀ r : ℝ, HasDerivAt (fun r : ℝ => r - 2 * r ^ 3 + 2 * r ^ 4 - 3 / 5 * r ^ 5) (prof r) r := by
    intro r
    refine ((((hasDerivAt_id r).sub ((hasDerivAt_pow 3 r).const_mul 2)).add
      ((hasDerivAt_pow 4 r).const_mul 2)).sub ((hasDerivAt_pow 5 r).const_mul (3 / 5))).congr_deriv ?_
    unfold prof; push_cast; ring
  simp only [zero_mul, cos_zero, mul_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => h r)]
  · norm_num
  · apply Continuous.intervalIntegrable; unfold prof; fun_prop

lemma kern_zero_pos_of_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 6) : 0 < kern 0 x := by
  rcases h0.eq_or_lt with h | h
  · rw [← h, kern_zero_at_zero]; norm_num
  have h2 := pow_five_mul_kern_zero x
  have h3 := helper_pos h h1
  have h4 : 0 < x ^ 5 * kern 0 x := by rw [h2]; positivity
  exact pos_of_mul_pos_right h4 (by positivity)

/-- `j(x) ≳ (1+x⁴)⁻¹` -/
lemma exists_le_kern_zero : ∃ c > 0, ∀ x : ℝ, c / (1 + x ^ 4) ≤ kern 0 x := by
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by norm_num : (0 : ℝ) ≤ 6))
    (continuous_kern 0).continuousOn
  have hm : 0 < kern 0 x₀ := kern_zero_pos_of_le hx₀.1 hx₀.2
  refine ⟨min (kern 0 x₀) 12, lt_min hm (by norm_num), fun x => ?_⟩
  wlog hx : 0 ≤ x generalizing x
  · have := this (-x) (by linarith)
    rw [kern_neg] at this
    simpa [Even.neg_pow (by decide : Even 4)] using this
  have h14 : 1 ≤ 1 + x ^ 4 := le_add_of_nonneg_right (by positivity)
  rcases le_total x 6 with h6 | h6
  · exact (div_le_self (le_min hm.le (by norm_num)) h14).trans
      ((min_le_left _ _).trans (hmin ⟨hx, h6⟩))
  · have h2 := pow_five_mul_kern_zero x
    have h3 : x / 2 ≤ x * (2 + cos x) - 3 * sin x := by
      have := neg_one_le_cos x
      have := sin_le_one x
      nlinarith
    have h4 : 12 ≤ x ^ 4 * kern 0 x := by
      have h5 : x * 12 ≤ x * (x ^ 4 * kern 0 x) := by
        have e : x * (x ^ 4 * kern 0 x) = x ^ 5 * kern 0 x := by ring
        rw [e, h2]; linarith
      exact le_of_mul_le_mul_left h5 (by linarith)
    have hk : 0 ≤ kern 0 x := by
      have h40 : 0 < x ^ 4 := by positivity
      exact (pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) h4) h40.le).le
    refine (min_le_right _ _ |> fun h => div_le_div_of_nonneg_right h (by positivity)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith

lemma kern_zero_nonneg (x : ℝ) : 0 ≤ kern 0 x := by
  obtain ⟨c, hc, h⟩ := exists_le_kern_zero
  exact le_trans (by positivity) (h x)

lemma kern_zero_pos (x : ℝ) : 0 < kern 0 x := by
  obtain ⟨c, hc, h⟩ := exists_le_kern_zero
  exact lt_of_lt_of_le (by positivity) (h x)

lemma integral_cos_gaussian (v : ℝ≥0) (x r : ℝ) :
    ∫ z, cos ((x - z) * r) ∂(gaussianReal 0 v) = exp (-(v * r ^ 2 / 2)) * cos (x * r) := by
  have h1 : ∀ z : ℝ, cos ((x - z) * r)
      = (Complex.exp ((x * r : ℝ) * Complex.I) * Complex.exp (((-r : ℝ) : ℂ) * z * Complex.I)).re := by
    intro z
    rw [← Complex.exp_add]
    have e : (x * r : ℝ) * Complex.I + ((-r : ℝ) : ℂ) * z * Complex.I
        = (((x - z) * r : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [e, Complex.exp_ofReal_mul_I_re]
  have hint : Integrable (fun z : ℝ => Complex.exp ((x * r : ℝ) * Complex.I)
      * Complex.exp (((-r : ℝ) : ℂ) * z * Complex.I)) (gaussianReal 0 v) := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun z => ?_)
    have : ((-r : ℝ) : ℂ) * z * Complex.I = ((-r * z : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul]
  simp_rw [h1]
  have h2 := integral_re hint
  simp only [RCLike.re_to_complex] at h2
  rw [h2, integral_const_mul, ← charFun_apply_real, charFun_gaussianReal, ← Complex.exp_add]
  have e : (x * r : ℝ) * Complex.I + (((-r : ℝ) : ℂ) * ((0 : ℝ) : ℂ) * Complex.I - (v : ℂ) * ((-r : ℝ) : ℂ) ^ 2 / 2)
      = ((-(v * r ^ 2 / 2) : ℝ) : ℂ) + ((x * r : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e, Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- `H_b k_b = j` -/
lemma integral_kern_gaussian (b : ℝ≥0) (x : ℝ) :
    ∫ z, kern b (x - z) ∂(gaussianReal 0 b) = kern 0 x := by
  unfold kern
  simp only [intervalIntegral.integral_of_le zero_le_one]
  rw [integral_integral_swap]
  · refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
    rw [integral_const_mul, integral_cos_gaussian]
    have : exp ((b : ℝ) * r ^ 2 / 2) * exp (-((b : ℝ) * r ^ 2 / 2)) = 1 := by
      rw [← exp_add, add_neg_cancel, exp_zero]
    have e0 : exp (0 * r ^ 2 / 2) = 1 := by simp
    rw [e0]
    linear_combination (prof r * cos (x * r)) * this
  · refine Integrable.of_bound ?_ (exp (b / 2)) ?_
    · apply Continuous.aestronglyMeasurable
      unfold Function.uncurry prof; fun_prop
    · rw [Measure.ae_prod_iff_ae_ae]
      · refine ae_of_all _ fun z => (ae_restrict_mem measurableSet_Ioc).mono fun r hr => ?_
        have h0 : 0 ≤ r := hr.1.le
        have hr2 : r ^ 2 ≤ 1 := pow_le_one₀ h0 hr.2
        simp only [Function.uncurry]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (prof_nonneg h0 hr.2),
          abs_of_pos (exp_pos _)]
        calc prof r * exp (b * r ^ 2 / 2) * |cos ((x - z) * r)|
            ≤ 1 * exp (b / 2) * 1 := by
              have := b.2
              gcongr
              · exact prof_le_one h0 hr.2
              · exact mul_le_of_le_one_right b.2 hr2
              · exact abs_cos_le_one _
          _ = exp (b / 2) := by ring
      · refine measurableSet_le (Continuous.measurable ?_) measurable_const
        unfold Function.uncurry prof; fun_prop

lemma integrable_exp_gaussian (v : ℝ≥0) :
    Integrable (fun z => exp z) (gaussianReal 0 v) ∧ Integrable (fun z => exp (-z)) (gaussianReal 0 v) := by
  constructor
  · simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := v) 1
  · simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := v) (-1)

lemma integral_exp_gaussian (v : ℝ≥0) (t : ℝ) :
    ∫ z, exp (t * z) ∂(gaussianReal 0 v) = exp (v * t ^ 2 / 2) := by
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) t
  simp only [mgf, id_eq, zero_mul, zero_add] at h
  exact h

lemma pow_four_le (z : ℝ) : z ^ 4 ≤ 24 * (exp z + exp (-z)) := by
  have h := pow_div_factorial_le_exp (x := |z|) (abs_nonneg z) 4
  have e : |z| ^ 4 = z ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  rw [e] at h
  have h2 : exp |z| ≤ exp z + exp (-z) := by
    rcases abs_cases z with ⟨hz, _⟩ | ⟨hz, _⟩ <;> rw [hz]
    · linarith [exp_pos (-z)]
    · linarith [exp_pos z]
  have h3 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h3] at h
  linarith

/-- the bound on `H_b |k_b|` -/
lemma integral_abs_kern_gaussian_le (b : ℝ≥0) (y : ℝ) :
    ∫ z, |kern b (y - z)| ∂(gaussianReal 0 b)
      ≤ 373 * 8 * 49 * exp (6 * b) / (1 + y ^ 4) := by
  have hb : (0 : ℝ) ≤ b := b.2
  obtain ⟨i1, i2⟩ := integrable_exp_gaussian b
  have hbound : ∀ z : ℝ, |kern b (y - z)|
      ≤ 373 * exp (5 * b) * 8 / (1 + y ^ 4) * (1 + 24 * (exp z + exp (-z))) := by
    intro z
    have hyz : 0 ≤ (y - z) ^ 4 := by positivity
    have key : 1 + y ^ 4 ≤ 8 * (1 + (y - z) ^ 4) * (1 + z ^ 4) := by
      have h : y ^ 4 ≤ 8 * ((y - z) ^ 4 + z ^ 4) := by
        have h1 : y ^ 2 ≤ 2 * ((y - z) ^ 2 + z ^ 2) := by nlinarith [sq_nonneg (y - 2 * z)]
        have h2 : (y ^ 2) ^ 2 ≤ (2 * ((y - z) ^ 2 + z ^ 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        nlinarith [sq_nonneg ((y - z) ^ 2 - z ^ 2)]
      have hz : 0 ≤ z ^ 4 := by positivity
      nlinarith [mul_nonneg hyz hz]
    have h1 : 373 * exp (5 * b) / (1 + (y - z) ^ 4) ≤ 373 * exp (5 * b) * 8 / (1 + y ^ 4) * (1 + z ^ 4) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 373 * exp (5 * b))
      nlinarith
    refine (abs_kern_le hb _).trans (h1.trans ?_)
    exact mul_le_mul_of_nonneg_left (by linarith [pow_four_le z]) (by positivity)
  have i3 : Integrable (fun z => 373 * exp (5 * b) * 8 / (1 + y ^ 4) * (1 + 24 * (exp z + exp (-z))))
      (gaussianReal 0 b) := ((integrable_const 1).add ((i1.add i2).const_mul 24)).const_mul _
  refine (integral_mono_of_nonneg (ae_of_all _ fun z => abs_nonneg _) i3 (ae_of_all _ hbound)).trans ?_
  have e1 : ∫ z, exp z ∂(gaussianReal 0 b) = exp (b / 2) := by
    simpa using integral_exp_gaussian b 1
  have e2 : ∫ z, exp (-z) ∂(gaussianReal 0 b) = exp (b / 2) := by
    simpa using integral_exp_gaussian b (-1)
  have i4 : Integrable (fun z => 24 * (exp z + exp (-z))) (gaussianReal 0 b) := (i1.add i2).const_mul 24
  rw [integral_const_mul, integral_add (integrable_const 1) i4, integral_const_mul,
    integral_add i1 i2, e1, e2]
  simp only [integral_const, probReal_univ, one_smul]
  rw [div_mul_eq_mul_div]
  gcongr ?_ / _
  have h1 : 1 ≤ exp ((b : ℝ) / 2) := one_le_exp (by positivity)
  have h2 : 1 + 24 * (exp ((b : ℝ) / 2) + exp ((b : ℝ) / 2)) ≤ 49 * exp ((b : ℝ) / 2) := by linarith
  have h3 : exp (5 * (b : ℝ)) * exp ((b : ℝ) / 2) ≤ exp (6 * b) := by
    rw [← exp_add]; exact exp_le_exp.2 (by linarith)
  calc 373 * exp (5 * b) * 8 * (1 + 24 * (exp (b / 2) + exp (b / 2)))
      ≤ 373 * exp (5 * b) * 8 * (49 * exp (b / 2)) := by gcongr
    _ = 373 * 8 * 49 * (exp (5 * b) * exp (b / 2)) := by ring
    _ ≤ 373 * 8 * 49 * exp (6 * b) := by gcongr

/-- both bounds of (sh:kernel) in one variable, with one constant -/
lemma exists_kernel_bounds : ∃ C : ℝ, 1 ≤ C ∧ ∀ (b : ℝ≥0) (y : ℝ),
    |kern b y| ≤ C * exp (6 * b) * kern 0 y ∧
    ∫ z, |kern b (y - z)| ∂(gaussianReal 0 b) ≤ C * exp (6 * b) * kern 0 y := by
  obtain ⟨c, hc, hlow⟩ := exists_le_kern_zero
  refine ⟨max 1 (373 * 8 * 49 / c), le_max_left _ _, fun b y => ?_⟩
  have hb : (0 : ℝ) ≤ b := b.2
  have key : 373 * 8 * 49 * exp (6 * b) / (1 + y ^ 4) ≤ max 1 (373 * 8 * 49 / c) * exp (6 * b) * kern 0 y := by
    have h1 : 373 * 8 * 49 / c * exp (6 * b) * (c / (1 + y ^ 4)) = 373 * 8 * 49 * exp (6 * b) / (1 + y ^ 4) := by
      have := hc.ne'
      field_simp
    rw [← h1]
    gcongr
    · exact le_max_right _ _
    · exact hlow y
  refine ⟨le_trans ((abs_kern_le hb y).trans ?_) key, (integral_abs_kern_gaussian_le b y).trans key⟩
  gcongr
  · norm_num
  · linarith

end SGF.Smoothing
