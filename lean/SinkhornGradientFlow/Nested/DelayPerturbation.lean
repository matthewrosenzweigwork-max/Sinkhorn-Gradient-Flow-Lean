module
public import SinkhornGradientFlow.Flow.ScalarDelay

/-! # The density of the text in Section 4.4, l. 4757–4791: `Pu_b`, `Ψ(b)` and its zero `b_ν`; steps of N110 -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {ε : Coeff} {ρ a b n : ℝ}

/-- `Pu(x) = ∫ u dP(x,·)`, `P(x,·) = N(ρx, 1-ρ²)`, on the line -/
def lineAverage (ρ : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, u y ∂gaussianReal (ρ * x) (1 - ρ ^ 2).toNNReal

/-- `u_b(x) = 1 + a cos(νx) + b cos x`, l. 4759 -/
def delayFactor (a b n x : ℝ) : ℝ := 1 + a * Real.cos (n * x) + b * Real.cos x

/-- `F_b = u_b Pu_b / ⟨u_b, Pu_b⟩`, l. 4760 -/
def delayProduct (ρ a b n x : ℝ) : ℝ :=
  delayFactor a b n x * lineAverage ρ (delayFactor a b n) x /
    ∫ y, delayFactor a b n y * lineAverage ρ (delayFactor a b n) y ∂gaussianReal 0 1

/-- `Ψ(b) = ∫ (x²-1) u_b Pu_b dγ`, l. 4765 -/
def delayVariance (ρ a n b : ℝ) : ℝ :=
  ∫ x, (x ^ 2 - 1) * (delayFactor a b n x * lineAverage ρ (delayFactor a b n) x) ∂gaussianReal 0 1

section line

theorem abs_integral_le_of_forall {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℝ} {C : ℝ} (h : ∀ x, |g x| ≤ C) :
    |∫ x, g x ∂μ| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := g) (C := C) (ae_of_all _ h)
  rwa [probReal_univ, mul_one] at this

theorem integral_cos_gaussianReal (μ : ℝ) (v : ℝ≥0) (t : ℝ) :
    ∫ y, Real.cos (t * y) ∂gaussianReal μ v = Real.exp (-(v * t ^ 2 / 2)) * Real.cos (t * μ) := by
  have h := charFun_gaussianReal (μ := μ) (v := v) t
  have h2 := congrArg Complex.re h
  rw [charFun_apply_real] at h2
  have hi : Integrable (fun x : ℝ => Complex.exp (t * x * Complex.I)) (gaussianReal μ v) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [show (t : ℂ) * x * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have h3 := (integral_re hi).symm
  simp only [RCLike.re_eq_complex_re] at h3
  rw [h3] at h2
  have e1 : ∀ x : ℝ, (Complex.exp (t * x * Complex.I)).re = Real.cos (t * x) := fun x => by
    rw [show (t : ℂ) * x * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
  simp only [e1] at h2
  rw [h2, show (t : ℂ) * μ * Complex.I - v * t ^ 2 / 2 = ((-(v * t ^ 2 / 2) : ℝ) : ℂ) + ((t * μ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem integrable_cos_mul (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) : Integrable (fun y => Real.cos (t * y)) μ :=
  (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

/-- the formula for `Pu_b` on the line -/
theorem lineAverage_delayFactor (h1 : ρ ^ 2 ≤ 1) (a b n x : ℝ) : lineAverage ρ (delayFactor a b n) x =
    1 + a * Real.exp (-((1 - ρ ^ 2) / 2 * n ^ 2)) * Real.cos (ρ * n * x) +
      b * Real.exp (-((1 - ρ ^ 2) / 2)) * Real.cos (ρ * x) := by
  have i1 := integrable_cos_mul (gaussianReal (ρ * x) (1 - ρ ^ 2).toNNReal) n
  have i2 := integrable_cos_mul (gaussianReal (ρ * x) (1 - ρ ^ 2).toNNReal) 1
  have e1 := integral_cos_gaussianReal (ρ * x) (1 - ρ ^ 2).toNNReal n
  have e2 := integral_cos_gaussianReal (ρ * x) (1 - ρ ^ 2).toNNReal 1
  simp only [one_mul] at i2 e2
  rw [Real.coe_toNNReal _ (by linarith)] at e1 e2
  have i3 : Integrable (fun y => 1 + a * Real.cos (n * y)) (gaussianReal (ρ * x) (1 - ρ ^ 2).toNNReal) :=
    (integrable_const _).add (i1.const_mul a)
  unfold lineAverage delayFactor
  rw [integral_add i3 (i2.const_mul b), integral_add (integrable_const _) (i1.const_mul a),
    integral_const_mul, integral_const_mul, e1, e2]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  rw [show (1 - ρ ^ 2) * n ^ 2 / 2 = (1 - ρ ^ 2) / 2 * n ^ 2 by ring, show (1 - ρ ^ 2) * 1 ^ 2 / 2 = (1 - ρ ^ 2) / 2 by ring,
    show n * (ρ * x) = ρ * n * x by ring]
  ring

/-- l. 4768: `∫ (x²-1) cos(tx) dγ = -t² e^{-t²/2}` -/
theorem integral_sq_sub_one_mul_cos (t : ℝ) :
    ∫ x, (x ^ 2 - 1) * Real.cos (t * x) ∂gaussianReal 0 1 = -(t ^ 2 * Real.exp (-(t ^ 2 / 2))) := by
  have h1 : Integrable (fun x : ℝ => x ^ 2 * Real.cos (t * x)) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 2).integrable_sq).mono' (by fun_prop) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg x)]
      exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _))
  simp only [sub_mul, one_mul]
  rw [integral_sub h1 (integrable_cos_mul _ t), integral_sq_mul_cos_standardReal, integral_cos_standardReal]
  ring

/-- `P(x²-1) = ρ²(x²-1)`, l. 4767 -/
theorem lineAverage_sq_sub_one (h1 : ρ ^ 2 ≤ 1) (x : ℝ) : lineAverage ρ (fun y => y ^ 2 - 1) x = ρ ^ 2 * (x ^ 2 - 1) := by
  have h := variance_eq_sub (memLp_id_gaussianReal (μ := ρ * x) (v := (1 - ρ ^ 2).toNNReal) 2)
  rw [variance_id_gaussianReal, Real.coe_toNNReal _ (by linarith)] at h
  simp only [Pi.pow_apply, id, integral_id_gaussianReal] at h
  have i1 : Integrable (fun y : ℝ => y ^ 2) (gaussianReal (ρ * x) (1 - ρ ^ 2).toNNReal) := (memLp_id_gaussianReal 2).integrable_sq
  change ∫ y, (y ^ 2 - 1) ∂_ = _
  rw [integral_sub i1 (integrable_const _)]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  linarith
end line

section main
theorem integral_sq_sub_one_mul_le {g : ℝ → ℝ} (hg : Continuous g) {D : ℝ} (hb : ∀ x, |g x| ≤ D) :
    Integrable (fun x => (x ^ 2 - 1) * g x) (gaussianReal 0 1) ∧ |∫ x, (x ^ 2 - 1) * g x ∂gaussianReal 0 1| ≤ 2 * D := by
  have i0 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := (memLp_id_gaussianReal 2).integrable_sq
  have i1 : Integrable (fun x : ℝ => (x ^ 2 + 1) * D) (gaussianReal 0 1) := (i0.add (integrable_const 1)).mul_const D
  have hb' : ∀ x : ℝ, ‖(x ^ 2 - 1) * g x‖ ≤ (x ^ 2 + 1) * D := fun x => by
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul ?_ (hb x) (abs_nonneg _) (by positivity)
    exact abs_le.2 ⟨by nlinarith [sq_nonneg x], by linarith⟩
  refine ⟨i1.mono' (by fun_prop) (ae_of_all _ hb'), ?_⟩
  refine (norm_integral_le_of_norm_le i1 (ae_of_all _ hb')).trans_eq ?_
  have h := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
  rw [variance_id_gaussianReal] at h
  simp only [Pi.pow_apply, id, integral_id_gaussianReal, NNReal.coe_one] at h
  rw [integral_mul_const, integral_add i0 (integrable_const _)]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  rw [show ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 by linarith]
  norm_num

/-- the expansion of `Ψ` in `b`; the first bracket is l. 4775, the second l. 4780 -/
theorem delayVariance_eq (h1 : ρ ^ 2 ≤ 1) (a n b : ℝ) :
    delayVariance ρ a n b =
      (-(1 + ρ ^ 2) * a * n ^ 2 * Real.exp (-(n ^ 2 / 2)) + a ^ 2 * Real.exp (-((1 - ρ ^ 2) / 2 * n ^ 2)) *
        ∫ x, (x ^ 2 - 1) * (Real.cos (n * x) * Real.cos (ρ * n * x)) ∂gaussianReal 0 1) +
      b * (-(1 + ρ ^ 2) * Real.exp (-(1 / 2)) +
        a * Real.exp (-((1 - ρ ^ 2) / 2 * n ^ 2)) * (∫ x, (x ^ 2 - 1) * (Real.cos x * Real.cos (ρ * n * x)) ∂gaussianReal 0 1) +
        a * Real.exp (-((1 - ρ ^ 2) / 2)) * ∫ x, (x ^ 2 - 1) * (Real.cos (n * x) * Real.cos (ρ * x)) ∂gaussianReal 0 1) +
      b ^ 2 * (Real.exp (-((1 - ρ ^ 2) / 2)) * ∫ x, (x ^ 2 - 1) * (Real.cos x * Real.cos (ρ * x)) ∂gaussianReal 0 1) := by
  set e := Real.exp (-((1 - ρ ^ 2) / 2 * n ^ 2)) with he
  set e1 := Real.exp (-((1 - ρ ^ 2) / 2)) with he1
  have c1 : ∀ t : ℝ, Continuous fun x : ℝ => Real.cos (t * x) := fun t => by fun_prop
  have b1 : ∀ t x : ℝ, |Real.cos (t * x)| ≤ 1 := fun t x => Real.abs_cos_le_one _
  have I1 : ∀ t : ℝ, Integrable (fun x : ℝ => (x ^ 2 - 1) * Real.cos (t * x)) (gaussianReal 0 1) := fun t =>
    (integral_sq_sub_one_mul_le (c1 t) (b1 t)).1
  have I2 : ∀ t s : ℝ, Integrable (fun x : ℝ => (x ^ 2 - 1) * (Real.cos (t * x) * Real.cos (s * x))) (gaussianReal 0 1) := fun t s =>
    (integral_sq_sub_one_mul_le (D := 1) (g := fun x => Real.cos (t * x) * Real.cos (s * x)) (by fun_prop) fun x => by
      rw [abs_mul]; exact mul_le_one₀ (b1 t x) (abs_nonneg _) (b1 s x)).1
  have I0 : Integrable (fun x : ℝ => x ^ 2 - 1) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq.sub (integrable_const 1)
  have m0 : ∫ x : ℝ, (x ^ 2 - 1) ∂gaussianReal 0 1 = 0 := by simpa using integral_sq_sub_one_mul_cos 0
  have m1 := integral_sq_sub_one_mul_cos
  have hx : ∀ x : ℝ, (x ^ 2 - 1) * (delayFactor a b n x * lineAverage ρ (delayFactor a b n) x) =
      (x ^ 2 - 1) + a * ((x ^ 2 - 1) * Real.cos (n * x)) + a * e * ((x ^ 2 - 1) * Real.cos (ρ * n * x)) +
      a ^ 2 * e * ((x ^ 2 - 1) * (Real.cos (n * x) * Real.cos (ρ * n * x))) + b * ((x ^ 2 - 1) * Real.cos (1 * x)) +
      b * e1 * ((x ^ 2 - 1) * Real.cos (ρ * x)) + b * a * e * ((x ^ 2 - 1) * (Real.cos (1 * x) * Real.cos (ρ * n * x))) +
      b * a * e1 * ((x ^ 2 - 1) * (Real.cos (n * x) * Real.cos (ρ * x))) +
      b ^ 2 * e1 * ((x ^ 2 - 1) * (Real.cos (1 * x) * Real.cos (ρ * x))) := fun x => by
    rw [lineAverage_delayFactor h1, delayFactor, one_mul]; ring
  unfold delayVariance
  simp only [hx]
  have step : ∀ (f g : ℝ → ℝ) (c : ℝ), Integrable f (gaussianReal 0 1) → Integrable g (gaussianReal 0 1) →
      Integrable (fun x => f x + c * g x) (gaussianReal 0 1) ∧
        ∫ x, (f x + c * g x) ∂gaussianReal 0 1 = ∫ x, f x ∂gaussianReal 0 1 + c * ∫ x, g x ∂gaussianReal 0 1 := fun f g c hf hg =>
    ⟨hf.add (hg.const_mul c), by rw [integral_add hf (hg.const_mul c), integral_const_mul]⟩
  have J1 := step _ _ a I0 (I1 n)
  have J2 := step _ _ (a * e) J1.1 (I1 (ρ * n))
  have J3 := step _ _ (a ^ 2 * e) J2.1 (I2 n (ρ * n))
  have J4 := step _ _ b J3.1 (I1 1)
  have J5 := step _ _ (b * e1) J4.1 (I1 ρ)
  have J6 := step _ _ (b * a * e) J5.1 (I2 1 (ρ * n))
  have J7 := step _ _ (b * a * e1) J6.1 (I2 n ρ)
  have J8 := step _ _ (b ^ 2 * e1) J7.1 (I2 1 ρ)
  have R := J8.2
  rw [J7.2, J6.2, J5.2, J4.2, J3.2, J2.2, J1.2] at R
  simp only [m0, m1] at R
  refine Eq.trans ?_ (R.trans ?_)
  · rfl
  · have q1 : Real.exp (-(n ^ 2 / 2)) = e * Real.exp (-((ρ * n) ^ 2 / 2)) := by
      rw [he, ← Real.exp_add]; congr 1; ring
    have q2 : Real.exp (-(1 / 2 : ℝ)) = e1 * Real.exp (-(ρ ^ 2 / 2)) := by
      rw [he1, ← Real.exp_add]; congr 1; ring
    simp only [one_mul, one_pow]
    linear_combination (a * ρ ^ 2 * n ^ 2) * q1 + (b * ρ ^ 2) * q2

theorem exists_quadratic_zero {P0 P1 Q β : ℝ} (h0 : |P0| ≤ β / 4) (h1 : P1 ≤ -(2 / 5)) (hQ : |Q| ≤ 2) (hβ : 0 < β) (hβ1 : β ≤ 1 / 20) :
    ∃ b, |b| ≤ β ∧ P0 + b * P1 + b ^ 2 * Q = 0 := by
  have hq := abs_le.1 hQ
  have hp := abs_le.1 h0
  have t1 : β ^ 2 * Q ≤ β * (1 / 10) := by nlinarith [mul_le_mul_of_nonneg_left hq.2 (sq_nonneg β)]
  have t2 : -(β * (1 / 10)) ≤ β ^ 2 * Q := by nlinarith [mul_le_mul_of_nonneg_left hq.1 (sq_nonneg β)]
  have t3 : β * P1 ≤ β * -(2 / 5) := mul_le_mul_of_nonneg_left h1 hβ.le
  have hc : Continuous fun b : ℝ => P0 + b * P1 + b ^ 2 * Q := by fun_prop
  obtain ⟨b, hb, hb0⟩ := intermediate_value_Icc' (by linarith : -β ≤ β) hc.continuousOn (show (0 : ℝ) ∈ _ from
    ⟨by linarith, by simp only [neg_sq, neg_mul]; linarith⟩)
  exact ⟨b, abs_le.2 hb, hb0⟩

/-- the zero of `Ψ`, l. 4781-4791 -/
theorem exists_delayVariance_eq_zero (h0 : 0 < ρ) (h1 : ρ < 1) : ∃ C > 0, ∀ a n : ℝ, 0 < a → a ≤ 1 / 20 →
    C * Real.exp (-((1 - ρ ^ 2) / 2 * n ^ 2)) ≤ 1 →
    |delayVariance ρ a n 0| ≤ C * a * Real.exp (-((1 - ρ ^ 2) / 2 * n ^ 2)) ∧
    ∃ b, |b| ≤ C * a * Real.exp (-((1 - ρ ^ 2) / 2 * n ^ 2)) ∧ delayVariance ρ a n b = 0 := by
  have hρ : ρ ^ 2 ≤ 1 := by nlinarith
  set C₀ := 4 / ρ ^ 2 + 1 with hC₀
  have hC₀0 : 1 ≤ C₀ := by rw [hC₀]; linarith [show 0 < 4 / ρ ^ 2 by positivity]
  refine ⟨4 * C₀, by positivity, fun a n ha ha' hn => ?_⟩
  set e := Real.exp (-((1 - ρ ^ 2) / 2 * n ^ 2)) with he
  set e1 := Real.exp (-((1 - ρ ^ 2) / 2)) with he1
  have he0 : 0 < e := Real.exp_pos _
  have hel : e ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg (sub_nonneg.2 hρ) (sq_nonneg n)])
  have he10 : 0 < e1 := Real.exp_pos _
  have he1l : e1 ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have B : ∀ t s : ℝ, |∫ x, (x ^ 2 - 1) * (Real.cos (t * x) * Real.cos (s * x)) ∂gaussianReal 0 1| ≤ 2 := fun t s => by
    have := (integral_sq_sub_one_mul_le (D := 1) (g := fun x => Real.cos (t * x) * Real.cos (s * x)) (by fun_prop) fun x => by
      rw [abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)).2
    simpa using this
  have B1 := B n (ρ * n)
  have B2 := B 1 (ρ * n)
  have B3 := B n ρ
  have B4 := B 1 ρ
  simp only [one_mul] at B2 B4
  have hE := delayVariance_eq hρ a n
  set M1 := ∫ x, (x ^ 2 - 1) * (Real.cos (n * x) * Real.cos (ρ * n * x)) ∂gaussianReal 0 1
  set M2 := ∫ x, (x ^ 2 - 1) * (Real.cos x * Real.cos (ρ * n * x)) ∂gaussianReal 0 1
  set M3 := ∫ x, (x ^ 2 - 1) * (Real.cos (n * x) * Real.cos (ρ * x)) ∂gaussianReal 0 1
  set M4 := ∫ x, (x ^ 2 - 1) * (Real.cos x * Real.cos (ρ * x)) ∂gaussianReal 0 1
  set P0 := -(1 + ρ ^ 2) * a * n ^ 2 * Real.exp (-(n ^ 2 / 2)) + a ^ 2 * e * M1 with hP0
  set P1 := -(1 + ρ ^ 2) * Real.exp (-(1 / 2)) + a * e * M2 + a * e1 * M3 with hP1
  have hz : delayVariance ρ a n 0 = P0 := by rw [hE]; ring
  -- the size of `Ψ(0)`
  have hn2 : n ^ 2 * Real.exp (-(n ^ 2 / 2)) ≤ 2 / ρ ^ 2 * e := by
    have h2 := mul_exp_neg_le_one (ρ ^ 2 * n ^ 2 / 2)
    have h3 : Real.exp (-(n ^ 2 / 2)) = Real.exp (-(ρ ^ 2 * n ^ 2 / 2)) * e := by
      rw [he, ← Real.exp_add]; congr 1; ring
    calc _ = 2 / ρ ^ 2 * e * (ρ ^ 2 * n ^ 2 / 2 * Real.exp (-(ρ ^ 2 * n ^ 2 / 2))) := by rw [h3]; field_simp
      _ ≤ 2 / ρ ^ 2 * e * 1 := by gcongr
      _ = _ := mul_one _
  have hP0b : |P0| ≤ C₀ * a * e := by
    refine (abs_add_le _ _).trans ?_
    have t1 : |-(1 + ρ ^ 2) * a * n ^ 2 * Real.exp (-(n ^ 2 / 2))| ≤ 2 * a * (2 / ρ ^ 2 * e) := by
      rw [show -(1 + ρ ^ 2) * a * n ^ 2 * Real.exp (-(n ^ 2 / 2)) = -((1 + ρ ^ 2) * a * (n ^ 2 * Real.exp (-(n ^ 2 / 2)))) by ring,
        abs_neg, abs_of_nonneg (by positivity)]
      gcongr; linarith
    have t2 : |a ^ 2 * e * M1| ≤ a * e := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc _ ≤ a ^ 2 * e * 2 := by gcongr
        _ = a * e * (2 * a) := by ring
        _ ≤ a * e * 1 := by gcongr; linarith
        _ = _ := mul_one _
    calc _ ≤ _ := add_le_add t1 t2
      _ = _ := by rw [hC₀]; ring
  -- the slope
  have hhalf : 3 / 5 ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have h := Real.exp_one_lt_d9
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 5 / 3 := by
      refine le_of_sq_le_sq ?_ (by norm_num)
      rw [← Real.exp_natCast_mul]; norm_num; linarith
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    linarith
  have hP1b : P1 ≤ -(2 / 5) := by
    have t2 : a * e * M2 ≤ 1 / 10 := by
      calc _ ≤ a * e * 2 := by gcongr; exact (abs_le.1 B2).2
        _ ≤ 1 / 20 * 1 * 2 := by gcongr
        _ = _ := by norm_num
    have t3 : a * e1 * M3 ≤ 1 / 10 := by
      calc _ ≤ a * e1 * 2 := by gcongr; exact (abs_le.1 B3).2
        _ ≤ 1 / 20 * 1 * 2 := by gcongr
        _ = _ := by norm_num
    have t4 : -(1 + ρ ^ 2) * Real.exp (-(1 / 2)) ≤ -(3 / 5) := by nlinarith [sq_nonneg ρ]
    rw [hP1]; linarith
  set β := 4 * C₀ * a * e with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ 1 / 20 := by
    calc β = a * (4 * C₀ * e) := by rw [hβ]; ring
      _ ≤ 1 / 20 * 1 := by gcongr
      _ = _ := mul_one _
  have hM4 : |e1 * M4| ≤ 2 := by
    rw [abs_mul, abs_of_pos he10]
    calc e1 * |M4| ≤ 1 * 2 := by gcongr
      _ = _ := one_mul _
  have hβ2 : C₀ * a * e = β / 4 := by rw [hβ]; ring
  refine ⟨by rw [hz]; exact hP0b.trans (by rw [hβ2]; linarith), ?_⟩
  obtain ⟨b, hb, hb0⟩ := exists_quadratic_zero (hP0b.trans_eq hβ2) hP1b hM4 hβ0 hβ1
  exact ⟨b, hb, by rw [hE]; exact hb0⟩
end main

end SGF
