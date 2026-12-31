module

public import SinkhornGradientFlow.Independent.StartTextDefs
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # The Gaussian kernel and the Mehler operator on Hermite polynomials (lines 17157 to 17170) -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF Polynomial
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.StartText

/-- the density of the correlated pair with respect to the product, `ρ² < 1` -/
def gk (ρ u x : ℝ) : ℝ :=
  (√(1 - ρ ^ 2))⁻¹ * Real.exp ((2 * ρ * u * x - ρ ^ 2 * (u ^ 2 + x ^ 2)) / (2 * (1 - ρ ^ 2)))

lemma one_sub_sq_pos {ρ : ℝ} (h : ρ ^ 2 < 1) : 0 < 1 - ρ ^ 2 := by linarith

/-- the variance `1 - ρ²` -/
def vsq (ρ : ℝ) : ℝ≥0 := (1 - ρ ^ 2).toNNReal

lemma coe_vsq {ρ : ℝ} (h : ρ ^ 2 ≤ 1) : (vsq ρ : ℝ) = 1 - ρ ^ 2 := Real.coe_toNNReal _ (by linarith)

lemma vsq_ne {ρ : ℝ} (h : ρ ^ 2 < 1) : vsq ρ ≠ 0 := by
  unfold vsq
  rw [Ne, Real.toNNReal_eq_zero, not_le]
  linarith

lemma gk_pos {ρ : ℝ} (h : ρ ^ 2 < 1) (u x : ℝ) : 0 < gk ρ u x :=
  mul_pos (inv_pos.2 (Real.sqrt_pos.2 (one_sub_sq_pos h))) (Real.exp_pos _)

lemma gk_symm (ρ u x : ℝ) : gk ρ u x = gk ρ x u := by
  unfold gk
  congr 2
  ring

lemma measurable_gk (ρ : ℝ) : Measurable (Function.uncurry (gk ρ)) := by
  unfold gk Function.uncurry
  fun_prop

lemma continuous_gk (ρ u : ℝ) : Continuous (gk ρ u) := by
  unfold gk
  fun_prop

/-- the kernel times the standard density is the density of `N(ρu, 1-ρ²)` -/
lemma pdf_mul_gk {ρ : ℝ} (h : ρ ^ 2 < 1) (u x : ℝ) :
    gaussianPDFReal 0 1 x * gk ρ u x = gaussianPDFReal (ρ * u) (vsq ρ) x := by
  have p := one_sub_sq_pos h
  have s : √(1 - ρ ^ 2) ≠ 0 := (Real.sqrt_pos.2 p).ne'
  unfold gaussianPDFReal gk
  rw [coe_vsq h.le, NNReal.coe_one, mul_one, mul_one, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (1 - ρ ^ 2),
    mul_inv, mul_mul_mul_comm, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- **the kernel as a density**: `k(u,·) γ = N(ρu, 1-ρ²)` -/
lemma gauss_withDensity {ρ : ℝ} (h : ρ ^ 2 < 1) (u : ℝ) :
    (gaussianReal 0 1).withDensity (fun x => ENNReal.ofReal (gk ρ u x)) = gaussianReal (ρ * u) (vsq ρ) := by
  have m : Measurable fun x => ENNReal.ofReal (gk ρ u x) := (continuous_gk ρ u).measurable.ennreal_ofReal
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ (vsq_ne h),
    ← withDensity_mul _ (measurable_gaussianPDF 0 1) m]
  refine congrArg _ (funext fun x => ?_)
  unfold gaussianPDF
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), pdf_mul_gk h]

lemma integral_gk_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ρ : ℝ} (h : ρ ^ 2 < 1) (u : ℝ)
    (g : ℝ → F) : ∫ x, gk ρ u x • g x ∂gaussianReal 0 1 = ∫ x, g x ∂gaussianReal (ρ * u) (vsq ρ) := by
  have m : Measurable fun x => ENNReal.ofReal (gk ρ u x) := (continuous_gk ρ u).measurable.ennreal_ofReal
  rw [← gauss_withDensity h u, integral_withDensity_eq_integral_toReal_smul m (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun x => by simp only [ENNReal.toReal_ofReal (gk_pos h u x).le])

lemma integral_gk {ρ : ℝ} (h : ρ ^ 2 < 1) (u : ℝ) : ∫ x, gk ρ u x ∂gaussianReal 0 1 = 1 := by
  have e := integral_gk_smul h u (fun _ => (1 : ℝ))
  simpa using e

lemma integrable_gk {ρ : ℝ} (h : ρ ^ 2 < 1) (u : ℝ) : Integrable (gk ρ u) (gaussianReal 0 1) := by
  by_contra c
  have e := integral_gk h u
  rw [integral_undef c] at e
  exact zero_ne_one e

lemma lintegral_gk {ρ : ℝ} (h : ρ ^ 2 < 1) (u : ℝ) :
    ∫⁻ x, ENNReal.ofReal (gk ρ u x) ∂gaussianReal 0 1 = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gk h u) (.of_forall fun x => (gk_pos h u x).le),
    integral_gk h, ENNReal.ofReal_one]

/-- the Mehler operator as an integral against the shifted Gaussian -/
lemma mehler_eq_integral {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {ρ : ℝ} (h : ρ ^ 2 < 1) (g : ℝ → F)
    (u : ℝ) : mehler ρ g u = ∫ x, g x ∂gaussianReal (ρ * u) (vsq ρ) := by
  have s : √(1 - ρ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (one_sub_sq_pos h)).ne'
  have m : MeasurableEmbedding fun z : ℝ => ρ * u + √(1 - ρ ^ 2) * z :=
    (((Homeomorph.mulLeft₀ _ s).trans (Homeomorph.addLeft (ρ * u))).measurableEmbedding)
  have e : (gaussianReal 0 1).map (fun z : ℝ => ρ * u + √(1 - ρ ^ 2) * z) = gaussianReal (ρ * u) (vsq ρ) := by
    have c : (fun z : ℝ => ρ * u + √(1 - ρ ^ 2) * z) = (fun x => ρ * u + x) ∘ fun z => √(1 - ρ ^ 2) * z := rfl
    rw [c, ← Measure.map_map (measurable_const_add _) (measurable_const_mul _), gaussianReal_map_const_mul,
      gaussianReal_map_const_add, mul_zero, zero_add, mul_one]
    refine congrArg _ ?_
    apply NNReal.coe_injective
    rw [coe_vsq h.le]
    exact Real.sq_sqrt (one_sub_sq_pos h).le
  rw [← e, m.integral_map]
  rfl

/-! ### Hermite polynomials -/

lemma poly_bound (P : ℝ[X]) : ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ x : ℝ, |P.eval x| ≤ C * (1 + |x|) ^ n := by
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|, P.natDegree,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, fun x => ?_⟩
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have a : (1 : ℝ) ≤ 1 + |x| := le_add_of_nonneg_right (abs_nonneg _)
  exact (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) i).trans
    (pow_le_pow_right₀ a (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))

lemma integrable_one_add_abs_pow (n : ℕ) (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ => (1 + |x|) ^ n) (gaussianReal m v) := by
  have a : MemLp (fun x : ℝ => 1 + |x|) (n : ℝ≥0∞) (gaussianReal m v) :=
    (memLp_const 1).add (memLp_id_gaussianReal' _ (ENNReal.natCast_ne_top n)).norm
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp
  · refine (a.integrable_norm_pow h.ne').congr (.of_forall fun x => ?_)
    simp only [Real.norm_of_nonneg (add_nonneg zero_le_one (abs_nonneg x))]

lemma integrable_poly (P : ℝ[X]) (a b : ℝ) (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x => P.eval (a + b * x)) (gaussianReal m v) := by
  obtain ⟨C, n, C0, h⟩ := poly_bound P
  refine ((integrable_one_add_abs_pow n m v).const_mul (C * (1 + |a| + |b|) ^ n)).mono'
    (by fun_prop) (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, mul_assoc, ← mul_pow]
  refine (h _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg zero_le_one (abs_nonneg _)) ?_ n) C0)
  have t := abs_add_le a (b * x)
  rw [abs_mul] at t
  nlinarith only [t, abs_nonneg a, abs_nonneg b, abs_nonneg x, mul_nonneg (abs_nonneg a) (abs_nonneg x)]

/-- integration by parts for the standard Gaussian: `∫ x P(a+bx) = b ∫ P'(a+bx)` -/
lemma stein_poly (P : ℝ[X]) (a b : ℝ) :
    ∫ x, x * P.eval (a + b * x) ∂gaussianReal 0 1 = b * ∫ x, (derivative P).eval (a + b * x) ∂gaussianReal 0 1 := by
  have pdf : ∀ x : ℝ, HasDerivAt (gaussianPDFReal 0 1) (-(x * gaussianPDFReal 0 1 x)) x := by
    intro x
    unfold gaussianPDFReal
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have d := ((((hasDerivAt_pow 2 x).neg).div_const 2).exp).const_mul (√(2 * Real.pi))⁻¹
    refine d.congr_deriv ?_
    simp only [Pi.neg_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have d : ∀ x : ℝ, HasDerivAt (fun x => gaussianPDFReal 0 1 x * P.eval (a + b * x))
      (gaussianPDFReal 0 1 x * (b * (derivative P).eval (a + b * x))
        - gaussianPDFReal 0 1 x * (x * P.eval (a + b * x))) x := by
    intro x
    have q : HasDerivAt (fun x => P.eval (a + b * x)) ((derivative P).eval (a + b * x) * b) x := by
      have l : HasDerivAt (fun x => a + b * x) b x := by
        simpa using ((hasDerivAt_id x).const_mul b).const_add a
      exact (P.hasDerivAt _).comp x l
    refine ((pdf x).mul q).congr_deriv ?_
    ring
  have vol : ∀ f : ℝ → ℝ, Integrable f (gaussianReal 0 1) → Integrable (fun x => gaussianPDFReal 0 1 x * f x) := by
    intro f hf
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF 0 1) (.of_forall fun _ => gaussianPDF_lt_top)] at hf
    refine hf.congr (.of_forall fun x => ?_)
    simp only [toReal_gaussianPDF]
    ring
  have i1 : Integrable (fun x => b * (derivative P).eval (a + b * x)) (gaussianReal 0 1) :=
    (integrable_poly _ a b 0 1).const_mul b
  have i2 : Integrable (fun x => x * P.eval (a + b * x)) (gaussianReal 0 1) := by
    obtain ⟨C, n, C0, h⟩ := poly_bound P
    refine ((integrable_one_add_abs_pow (n + 1) 0 1).const_mul (C * (1 + |a| + |b|) ^ n)).mono'
      (by fun_prop) (.of_forall fun x => ?_)
    have e : C * (1 + |a| + |b|) ^ n * (1 + |x|) ^ (n + 1) = (1 + |x|) * (C * ((1 + |a| + |b|) * (1 + |x|)) ^ n) := by
      rw [mul_pow, pow_succ]
      ring
    rw [Real.norm_eq_abs, abs_mul, e]
    refine mul_le_mul (le_add_of_nonneg_left zero_le_one) ?_ (abs_nonneg _) (add_nonneg zero_le_one (abs_nonneg _))
    refine (h _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg zero_le_one (abs_nonneg _)) ?_ n) C0)
    have t := abs_add_le a (b * x)
    rw [abs_mul] at t
    nlinarith only [t, abs_nonneg a, abs_nonneg b, abs_nonneg x, mul_nonneg (abs_nonneg a) (abs_nonneg x)]
  have i3 : Integrable (fun x => P.eval (a + b * x)) (gaussianReal 0 1) := integrable_poly P a b 0 1
  have z := integral_eq_zero_of_hasDerivAt_of_integrable d ((vol _ i1).sub (vol _ i2)) (vol _ i3)
  rw [integral_sub (vol _ i1) (vol _ i2), sub_eq_zero] at z
  have back : ∀ f : ℝ → ℝ, ∫ x, gaussianPDFReal 0 1 x * f x = ∫ x, f x ∂gaussianReal 0 1 := fun f => by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    rfl
  rw [back, back, integral_const_mul] at z
  exact z.symm

/-- the derivative of `u ↦ ∫ P(ρu+σx) dγ(x)` -/
lemma hasDerivAt_mean_poly (P : ℝ[X]) (ρ σ u : ℝ) :
    HasDerivAt (fun u => ∫ x, P.eval (ρ * u + σ * x) ∂gaussianReal 0 1)
      (ρ * ∫ x, (derivative P).eval (ρ * u + σ * x) ∂gaussianReal 0 1) u := by
  obtain ⟨C, n, C0, h⟩ := poly_bound (derivative P)
  set K : ℝ := |ρ| * (C * (1 + |ρ| * (|u| + 1) + |σ|) ^ n) with hK
  have d := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1) (x₀ := u)
    (F := fun u x => P.eval (ρ * u + σ * x))
    (F' := fun u x => ρ * (derivative P).eval (ρ * u + σ * x))
    (bound := fun x => K * (1 + |x|) ^ n) (s := Metric.ball u 1) (Metric.ball_mem_nhds u one_pos)
    (.of_forall fun v => (integrable_poly P (ρ * v) σ 0 1).aestronglyMeasurable)
    (integrable_poly P (ρ * u) σ 0 1)
    (((integrable_poly (derivative P) (ρ * u) σ 0 1).const_mul ρ).aestronglyMeasurable)
    (.of_forall fun x v hv => ?_) ((integrable_one_add_abs_pow n 0 1).const_mul K)
    (.of_forall fun x v _ => ?_)
  · rw [← integral_const_mul]
    exact d.2
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, hK, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [mul_assoc, ← mul_pow]
    refine (h _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg zero_le_one (abs_nonneg _)) ?_ n) C0)
    have vb : |v| ≤ |u| + 1 := by
      have m : |v - u| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hv
      have t := abs_add_le (v - u) u
      rw [sub_add_cancel] at t
      linarith
    have t := abs_add_le (ρ * v) (σ * x)
    rw [abs_mul, abs_mul] at t
    have r := mul_le_mul_of_nonneg_left vb (abs_nonneg ρ)
    nlinarith only [t, r, abs_nonneg σ, abs_nonneg x,
      mul_nonneg (mul_nonneg (abs_nonneg ρ) (add_nonneg (abs_nonneg u) zero_le_one)) (abs_nonneg x)]
  · have l : HasDerivAt (fun v => ρ * v + σ * x) ρ v := by
      simpa using ((hasDerivAt_id v).const_mul ρ).add_const (σ * x)
    exact ((P.hasDerivAt _).comp v l).congr_deriv (mul_comm _ _)

/-- the Mehler operator on the Hermite polynomials -/
lemma mean_hermite {ρ σ : ℝ} (h : ρ ^ 2 + σ ^ 2 = 1) (j : ℕ) (u : ℝ) :
    ∫ x, (aeval (ρ * u + σ * x) (hermite j) : ℝ) ∂gaussianReal 0 1 = ρ ^ j * aeval u (hermite j) := by
  set H : ℕ → ℝ[X] := fun j => (hermite j).map (algebraMap ℤ ℝ) with hH
  have ev : ∀ (j : ℕ) (x : ℝ), (aeval x (hermite j) : ℝ) = (H j).eval x := fun j x => by
    rw [hH, eval_map, aeval_def]
  have rec' : ∀ j, H (j + 1) = X * H j - derivative (H j) := fun j => by
    change (hermite (j + 1)).map (algebraMap ℤ ℝ) = _
    rw [hermite_succ, Polynomial.map_sub, Polynomial.map_mul, map_X, ← derivative_map]
  simp only [ev]
  induction j generalizing u with
  | zero => simp [hH]
  | succ j ih =>
    have f : (fun u => ∫ x, (H j).eval (ρ * u + σ * x) ∂gaussianReal 0 1) = fun u => ρ ^ j * (H j).eval u :=
      funext ih
    have d1 := hasDerivAt_mean_poly (H j) ρ σ u
    rw [f] at d1
    have d2 : ρ * ∫ x, (derivative (H j)).eval (ρ * u + σ * x) ∂gaussianReal 0 1
        = ρ ^ j * (derivative (H j)).eval u := d1.unique (((H j).hasDerivAt u).const_mul (ρ ^ j))
    have i1 : Integrable (fun x => (H j).eval (ρ * u + σ * x)) (gaussianReal 0 1) := integrable_poly _ _ _ _ _
    have i2 : Integrable (fun x => x * (H j).eval (ρ * u + σ * x)) (gaussianReal 0 1) := by
      have q := integrable_poly (X * H j) (ρ * u) σ 0 1
      have r : Integrable (fun x => (ρ * u + σ * x) * (H j).eval (ρ * u + σ * x)) (gaussianReal 0 1) := by
        simpa only [eval_mul, eval_X] using q
      rcases eq_or_ne σ 0 with s0 | s0
      · subst s0
        simp only [zero_mul, add_zero]
        have a : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
          (memLp_id_gaussianReal' 1 ENNReal.one_ne_top).integrable le_rfl
        exact a.mul_const _
      · refine ((r.sub (i1.const_mul (ρ * u))).const_mul σ⁻¹).congr (.of_forall fun x => ?_)
        change σ⁻¹ * ((ρ * u + σ * x) * (H j).eval (ρ * u + σ * x) - ρ * u * (H j).eval (ρ * u + σ * x))
          = x * (H j).eval (ρ * u + σ * x)
        field_simp
        ring
    have i3 : Integrable (fun x => (derivative (H j)).eval (ρ * u + σ * x)) (gaussianReal 0 1) :=
      integrable_poly _ _ _ _ _
    have i4 : Integrable (fun x => ρ * u * (H j).eval (ρ * u + σ * x)) (gaussianReal 0 1) := i1.const_mul _
    have i5 : Integrable (fun x => σ * (x * (H j).eval (ρ * u + σ * x))) (gaussianReal 0 1) := i2.const_mul _
    have e : (fun x => (H (j + 1)).eval (ρ * u + σ * x)) = fun x => ρ * u * (H j).eval (ρ * u + σ * x)
        + σ * (x * (H j).eval (ρ * u + σ * x)) - (derivative (H j)).eval (ρ * u + σ * x) := by
      funext x
      rw [rec', eval_sub, eval_mul, eval_X]
      ring
    have i6 : Integrable (fun x => ρ * u * (H j).eval (ρ * u + σ * x) + σ * (x * (H j).eval (ρ * u + σ * x)))
        (gaussianReal 0 1) := i4.add i5
    rw [e, integral_sub i6 i3, integral_add i4 i5, integral_const_mul, integral_const_mul, stein_poly, ih, rec',
      eval_sub, eval_mul, eval_X]
    set I := ∫ x, (derivative (H j)).eval (ρ * u + σ * x) ∂gaussianReal 0 1 with hI
    linear_combination I * h - ρ * d2

/-- **l. 17157–17164**: `M_ρ` on the generating function and on the Hermite polynomials -/
theorem mehler_hermite {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    (∀ z u, mehler ρ (fun x => Real.exp (z * x - z ^ 2 / 2)) u = Real.exp (ρ * z * u - ρ ^ 2 * z ^ 2 / 2)) ∧
    ∀ (j : ℕ) (u : ℝ), mehler ρ (fun x => (Polynomial.aeval x (Polynomial.hermite j) : ℝ)) u =
      ρ ^ j * Polynomial.aeval u (Polynomial.hermite j) := by
  have r1 : ρ ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ (abs_nonneg ρ) (abs_le.2 ⟨hρ.1, hρ.2⟩) 2
    rwa [sq_abs, one_pow] at this
  have s : ρ ^ 2 + √(1 - ρ ^ 2) ^ 2 = 1 := by
    rw [Real.sq_sqrt (by linarith)]
    ring
  refine ⟨fun z u => ?_, fun j u => ?_⟩
  · have m := mgf_gaussianReal (p := gaussianReal 0 1) (X := id) (μ := 0) (v := 1) HasLaw.id
      (z * √(1 - ρ ^ 2))
    unfold mgf at m
    simp only [id_eq, zero_mul, zero_add, NNReal.coe_one, one_mul] at m
    unfold mehler
    have e : ∀ x, Real.exp (z * (ρ * u + √(1 - ρ ^ 2) * x) - z ^ 2 / 2)
        = Real.exp (z * ρ * u - z ^ 2 / 2) * Real.exp (z * √(1 - ρ ^ 2) * x) := fun x => by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [e]
    rw [integral_const_mul, m, ← Real.exp_add]
    congr 1
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    ring
  · exact mean_hermite s j u

/-- **l. 17165–17170**: the kernel of `M_ρ` relative to `γ`, and its square norm on a row -/
theorem mehler_kernel {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    let k : ℝ → ℝ → ℝ := fun u x => (√(1 - ρ ^ 2))⁻¹ *
      Real.exp ((2 * ρ * u * x - ρ ^ 2 * (u ^ 2 + x ^ 2)) / (2 * (1 - ρ ^ 2)))
    (∀ (g : ℝ → F) (u : ℝ), mehler ρ g u = ∫ x, k u x • g x ∂gaussianReal 0 1) ∧
      ∀ u, ∫ x, k u x ^ 2 ∂gaussianReal 0 1 = (√(1 - ρ ^ 4))⁻¹ * Real.exp (ρ ^ 2 * u ^ 2 / (1 + ρ ^ 2)) := by
  intro k
  have r1 : ρ ^ 2 < 1 := pow_lt_one₀ hρ.1 hρ.2 two_ne_zero
  have p := one_sub_sq_pos r1
  refine ⟨fun g u => ?_, fun u => ?_⟩
  · rw [mehler_eq_integral r1]
    exact (integral_gk_smul r1 u g).symm
  · set v : ℝ≥0 := ((1 - ρ ^ 2) / (1 + ρ ^ 2)).toNNReal with hv
    have q : 0 < 1 + ρ ^ 2 := by positivity
    have cv : (v : ℝ) = (1 - ρ ^ 2) / (1 + ρ ^ 2) := Real.coe_toNNReal _ (div_nonneg p.le q.le)
    have v0 : v ≠ 0 := fun h => by
      rw [h, NNReal.coe_zero] at cv
      exact (div_pos p q).ne cv
    have e : ∀ x, gaussianPDFReal 0 1 x * k u x ^ 2
        = ((√(1 - ρ ^ 4))⁻¹ * Real.exp (ρ ^ 2 * u ^ 2 / (1 + ρ ^ 2)))
          * gaussianPDFReal (2 * ρ * u / (1 + ρ ^ 2)) v x := by
      intro x
      have f4 : 1 - ρ ^ 4 = (1 - ρ ^ 2) * (1 + ρ ^ 2) := by ring
      have s1 : √(1 - ρ ^ 2) ≠ 0 := (Real.sqrt_pos.2 p).ne'
      have s2 : √(1 + ρ ^ 2) ≠ 0 := (Real.sqrt_pos.2 q).ne'
      have s3 : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
      have sv : √(2 * Real.pi * v) = √(2 * Real.pi) * √(1 - ρ ^ 2) / √(1 + ρ ^ 2) := by
        rw [cv, Real.sqrt_mul (by positivity), Real.sqrt_div p.le, mul_div_assoc]
      have m2 : √(1 - ρ ^ 2) * √(1 - ρ ^ 2) = 1 - ρ ^ 2 := Real.mul_self_sqrt p.le
      have left : gaussianPDFReal 0 1 x * k u x ^ 2 = ((√(2 * Real.pi))⁻¹ * (1 - ρ ^ 2)⁻¹) * Real.exp
          (-(x - 0) ^ 2 / (2 * 1) + ((2 * ρ * u * x - ρ ^ 2 * (u ^ 2 + x ^ 2)) / (2 * (1 - ρ ^ 2))
            + (2 * ρ * u * x - ρ ^ 2 * (u ^ 2 + x ^ 2)) / (2 * (1 - ρ ^ 2)))) := by
        unfold gaussianPDFReal
        change (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))
          * ((√(1 - ρ ^ 2))⁻¹ * Real.exp ((2 * ρ * u * x - ρ ^ 2 * (u ^ 2 + x ^ 2)) / (2 * (1 - ρ ^ 2)))) ^ 2 = _
        rw [NNReal.coe_one, mul_one, Real.exp_add, Real.exp_add]
        have i : (√(1 - ρ ^ 2))⁻¹ ^ 2 = (1 - ρ ^ 2)⁻¹ := by rw [inv_pow, Real.sq_sqrt p.le]
        rw [mul_pow, i]
        ring
      have right : ((√(1 - ρ ^ 4))⁻¹ * Real.exp (ρ ^ 2 * u ^ 2 / (1 + ρ ^ 2)))
          * gaussianPDFReal (2 * ρ * u / (1 + ρ ^ 2)) v x
          = ((√(2 * Real.pi))⁻¹ * (1 - ρ ^ 2)⁻¹) * Real.exp
            (ρ ^ 2 * u ^ 2 / (1 + ρ ^ 2) + -(x - 2 * ρ * u / (1 + ρ ^ 2)) ^ 2 / (2 * v)) := by
        unfold gaussianPDFReal
        have c : (√(1 - ρ ^ 4))⁻¹ * (√(2 * Real.pi * v))⁻¹ = (√(2 * Real.pi))⁻¹ * (1 - ρ ^ 2)⁻¹ := by
          rw [sv, f4, Real.sqrt_mul p.le, ← m2]
          field_simp
          rw [Real.sq_sqrt (sq_nonneg _)]
        rw [Real.exp_add, ← c]
        ring
      rw [left, right]
      congr 2
      rw [cv]
      field_simp
      ring
    have a : ∫ x, k u x ^ 2 ∂gaussianReal 0 1 = ∫ x, gaussianPDFReal 0 1 x * k u x ^ 2 := by
      rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
      rfl
    rw [a, integral_congr_ae (.of_forall e), integral_const_mul, integral_gaussianPDFReal_eq_one _ v0, mul_one]

end SGF.StartText
