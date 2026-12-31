module
public import SinkhornGradientFlow.Independent.BridgeDefs
public import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
public import TauCeti.Probability.Distributions.Gaussian.Moments

/-! # The exponential moment of the squares of the Hermite polynomials

N246, second part of `hermite_density` (manuscript l. 11517–11527) -/

public section
open MeasureTheory ProbabilityTheory TauCeti Real Polynomial Set
open scoped ENNReal NNReal Nat
noncomputable section
namespace SGF.BridgeText

theorem integrable_pow_gauss (m : ℕ) : Integrable (fun g : ℝ => g ^ m) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) m (ENNReal.natCast_ne_top m)).integrable_norm_pow'
  refine (integrable_norm_iff (by fun_prop)).1 ?_
  simpa [norm_pow] using h

theorem integral_pow_even_gauss (a : ℕ) : ∫ g : ℝ, g ^ (2 * a) ∂gaussianReal 0 1 = ((2 * a - 1 : ℕ)‼ : ℝ) := by
  have h := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 a
  simpa using h

theorem integral_pow_odd_gauss (a : ℕ) : ∫ g : ℝ, g ^ (2 * a + 1) ∂gaussianReal 0 1 = 0 := by
  have h := TauCeti.Probability.integral_sub_pow_two_mul_add_one_gaussianReal 0 1 a
  simpa using h

/-- `He_n(w) = E (w + iG)^n` -/
theorem hermite_gauss (n : ℕ) (w : ℝ) :
    ((aeval w (hermite n) : ℝ) : ℂ) = ∫ g : ℝ, ((w : ℂ) + Complex.I * g) ^ n ∂gaussianReal 0 1 := by
  have e (g : ℝ) : ((w : ℂ) + Complex.I * g) ^ n =
      ∑ m ∈ Finset.range (n + 1), (Complex.I ^ m * (w : ℂ) ^ (n - m) * n.choose m) * ((g ^ m : ℝ) : ℂ) := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    push_cast
    ring
  have i (m : ℕ) : Integrable (fun g : ℝ => (Complex.I ^ m * (w : ℂ) ^ (n - m) * n.choose m) * ((g ^ m : ℝ) : ℂ))
      (gaussianReal 0 1) := (integrable_pow_gauss m).ofReal.const_mul _
  simp only [e]
  rw [integral_finsetSum _ fun m _ => i m, aeval_eq_sum_range' (n := n + 1) (by rw [natDegree_hermite]; lia),
    ← Finset.sum_range_reflect, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have mn : m ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  rw [show n + 1 - 1 - m = n - m by lia, integral_const_mul, integral_complex_ofReal, coeff_hermite]
  rcases Nat.even_or_odd' m with ⟨a, rfl | rfl⟩
  · have ev : Even (n + (n - 2 * a)) := ⟨n - a, by lia⟩
    rw [ite_eq_left ev, integral_pow_even_gauss, show n - (n - 2 * a) = 2 * a by lia,
      show 2 * a / 2 = a by lia, Nat.choose_symm mn, pow_mul, Complex.I_sq, zsmul_eq_mul]
    push_cast
    ring
  · have od : ¬ Even (n + (n - (2 * a + 1))) := by
      rw [Nat.not_even_iff_odd]
      exact ⟨n - a - 1, by lia⟩
    rw [ite_eq_right od, integral_pow_odd_gauss]
    simp

theorem integrable_sq_add_pow (w : ℝ) (n : ℕ) : Integrable (fun g : ℝ => (w ^ 2 + g ^ 2) ^ n) (gaussianReal 0 1) := by
  have e (g : ℝ) : (w ^ 2 + g ^ 2) ^ n = ∑ m ∈ Finset.range (n + 1), (w ^ 2) ^ m * n.choose m * g ^ (2 * (n - m)) := by
    rw [add_pow]
    exact Finset.sum_congr rfl fun m _ => by rw [pow_mul g]; ring
  simp only [e]
  exact integrable_finsetSum _ fun m _ => (integrable_pow_gauss _).const_mul _

theorem sq_hermite_le (n : ℕ) (w : ℝ) :
    (aeval w (hermite n) : ℝ) ^ 2 ≤ ∫ g : ℝ, (w ^ 2 + g ^ 2) ^ n ∂gaussianReal 0 1 := by
  set f : ℝ → ℝ := fun g => ‖((w : ℂ) + Complex.I * g) ^ n‖ with hf
  have sq (g : ℝ) : f g ^ 2 = (w ^ 2 + g ^ 2) ^ n := by
    simp only [hf, norm_pow]
    rw [← pow_mul, mul_comm n, pow_mul, Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have m : AEStronglyMeasurable f (gaussianReal 0 1) := by
    have c : Continuous f := by rw [hf]; fun_prop
    exact c.aestronglyMeasurable
  have l2 : MemLp f 2 (gaussianReal 0 1) := by
    rw [memLp_two_iff_integrable_sq m]
    simp only [sq]
    exact integrable_sq_add_pow w n
  have v := variance_nonneg f (gaussianReal 0 1)
  rw [variance_eq_sub l2] at v
  simp only [Pi.pow_apply, sq] at v
  have le : |(aeval w (hermite n) : ℝ)| ≤ ∫ g, f g ∂gaussianReal 0 1 := by
    have h := norm_integral_le_integral_norm (μ := gaussianReal 0 1) fun g : ℝ => ((w : ℂ) + Complex.I * g) ^ n
    rwa [← hermite_gauss, Complex.norm_real, norm_eq_abs] at h
  have := pow_le_pow_left₀ (abs_nonneg _) le 2
  rw [sq_abs] at this
  linarith

/-- the second radial moment of two independent standard Gaussians -/
theorem lintegral_sq_add_sq_pow (n : ℕ) :
    ∫⁻ u, ∫⁻ g, ENNReal.ofReal ((u ^ 2 + g ^ 2) ^ n) ∂gaussianReal 0 1 ∂gaussianReal 0 1 =
      ENNReal.ofReal (2 ^ n * n !) := by
  have m : Measurable fun p : ℝ × ℝ => ENNReal.ofReal ((p.1 ^ 2 + p.2 ^ 2) ^ n) := by fun_prop
  rw [← lintegral_prod _ m.aemeasurable, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)]
  have md : Measurable fun z : ℝ × ℝ => gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2 :=
    ((measurable_gaussianPDF _ _).comp measurable_fst).mul ((measurable_gaussianPDF _ _).comp measurable_snd)
  rw [lintegral_withDensity_eq_lintegral_mul _ md m]
  set F : ℂ → ℝ := fun z => ‖z‖ ^ (2 * n : ℝ) * exp (-(1 / 2) * ‖z‖ ^ (2 : ℝ)) with hF
  have key (p : ℝ × ℝ) : gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2 * ENNReal.ofReal ((p.1 ^ 2 + p.2 ^ 2) ^ n) =
      ENNReal.ofReal (2 * π)⁻¹ * ENNReal.ofReal (F (Complex.measurableEquivRealProd.symm p)) := by
    have nn : ‖Complex.measurableEquivRealProd.symm p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.measurableEquivRealProd, sq]
    have e1 : ‖Complex.measurableEquivRealProd.symm p‖ ^ (2 * n : ℝ) = (p.1 ^ 2 + p.2 ^ 2) ^ n := by
      rw [show (2 * n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; ring, rpow_natCast, pow_mul, nn]
    have e2 : ‖Complex.measurableEquivRealProd.symm p‖ ^ (2 : ℝ) = p.1 ^ 2 + p.2 ^ 2 := by
      rw [rpow_two, nn]
    simp only [hF, e1, e2, gaussianPDF]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ← ENNReal.ofReal_mul (mul_nonneg
      (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have s : √(2 * π) ^ 2 = 2 * π := sq_sqrt (by positivity)
    have ee : exp (-(1 / 2) * (p.1 ^ 2 + p.2 ^ 2)) = exp (-p.1 ^ 2 / 2) * exp (-p.2 ^ 2 / 2) := by
      rw [← exp_add]
      congr 1
      ring
    have s2 : (√(2 * π))⁻¹ * (√(2 * π))⁻¹ = (2 * π)⁻¹ := by
      rw [← mul_inv, ← sq, s]
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [ee, ← s2]
    ring
  simp only [Pi.mul_apply, key]
  have mF : Measurable F := by
    rw [hF]
    fun_prop
  have mFe : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (F (Complex.measurableEquivRealProd.symm p)) :=
    (mF.comp Complex.measurableEquivRealProd.symm.measurable).ennreal_ofReal
  rw [← Measure.volume_eq_prod, lintegral_const_mul _ mFe,
    Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp mF.ennreal_ofReal]
  have val : ∫ z, F z = 2 * π / 2 * (1 / 2 : ℝ) ^ (-((2 * n : ℝ) + 2) / 2) * Real.Gamma (((2 * n : ℝ) + 2) / 2) :=
    Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2 * n) (b := 1 / 2) one_le_two
      (lt_of_lt_of_le (by norm_num) (by positivity : (0 : ℝ) ≤ 2 * n)) (by norm_num)
  have G : Real.Gamma (((2 * n : ℝ) + 2) / 2) = n ! := by
    rw [show ((2 * n : ℝ) + 2) / 2 = n + 1 by ring, Real.Gamma_nat_eq_factorial]
  have P : (1 / 2 : ℝ) ^ (-((2 * n : ℝ) + 2) / 2) = 2 ^ (n + 1) := by
    rw [show -((2 * n : ℝ) + 2) / 2 = -((n + 1 : ℕ) : ℝ) by push_cast; ring, one_div, inv_rpow zero_le_two,
      rpow_neg zero_le_two, inv_inv, rpow_natCast]
  rw [G, P] at val
  have pos : 0 < ∫ z, F z := by
    rw [val]
    positivity
  have iF : Integrable F := by
    by_contra h
    rw [integral_undef h] at pos
    exact lt_irrefl _ pos
  rw [← ofReal_integral_eq_lintegral_ofReal iF (.of_forall fun z => by positivity), val,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [pow_succ]
  field_simp

/-- **l. 11517-11527**: the exponential moment of the square of a Hermite polynomial -/
theorem lintegral_exp_sq_hermite (j : ℕ) :
    ∫⁻ w, ENNReal.ofReal (exp (w ^ 2 / 4) * (aeval w (hermite j) : ℝ) ^ 2) ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (√2 * 4 ^ j * j !) := by
  set J : ℝ → ℝ≥0∞ := fun w => ∫⁻ g, ENNReal.ofReal ((w ^ 2 + g ^ 2) ^ j) ∂gaussianReal 0 1 with hJ
  have mJ : Measurable J := by
    have m : Measurable fun p : ℝ × ℝ => ENNReal.ofReal ((p.1 ^ 2 + p.2 ^ 2) ^ j) := by fun_prop
    exact m.lintegral_prod_right'
  have le (w : ℝ) : ENNReal.ofReal (exp (w ^ 2 / 4) * (aeval w (hermite j) : ℝ) ^ 2) ≤
      ENNReal.ofReal (exp (w ^ 2 / 4)) * J w := by
    rw [ENNReal.ofReal_mul (exp_pos _).le]
    refine mul_le_mul_right ?_ _
    simp only [hJ]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_sq_add_pow w j) (.of_forall fun g => by positivity)]
    exact ENNReal.ofReal_le_ofReal (sq_hermite_le j w)
  refine (lintegral_mono le).trans ?_
  have me : Measurable fun w : ℝ => ENNReal.ofReal (exp (w ^ 2 / 4)) * J w :=
    (by fun_prop : Measurable fun w : ℝ => ENNReal.ofReal (exp (w ^ 2 / 4))).mul mJ
  -- change to Lebesgue measure and rescale
  set K : ℝ → ℝ≥0∞ := fun u => gaussianPDF 0 1 u * J (√2 * u) with hK
  have mK : Measurable K := (measurable_gaussianPDF _ _).mul (mJ.comp (measurable_const_mul _))
  have s2 : (0 : ℝ) < √2 := sqrt_pos.2 two_pos
  have pt (w : ℝ) : gaussianPDF 0 1 w * (ENNReal.ofReal (exp (w ^ 2 / 4)) * J w) = K ((√2)⁻¹ * w) := by
    have e : √2 * ((√2)⁻¹ * w) = w := by rw [← mul_assoc, mul_inv_cancel₀ s2.ne', one_mul]
    simp only [hK, e, gaussianPDF]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    congr 2
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← exp_add]
    congr 2
    rw [mul_pow, inv_pow, sq_sqrt zero_le_two]
    ring
  have change : ∫⁻ w, ENNReal.ofReal (exp (w ^ 2 / 4)) * J w ∂gaussianReal 0 1 =
      ENNReal.ofReal √2 * ∫⁻ u, K u := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) me]
    simp only [Pi.mul_apply, pt]
    rw [← lintegral_map mK (measurable_const_mul _), Real.map_volume_mul_left (inv_ne_zero s2.ne'),
      lintegral_smul_measure, inv_inv, abs_of_pos s2, smul_eq_mul]
  have back : ∫⁻ u, K u = ∫⁻ u, J (√2 * u) ∂gaussianReal 0 1 := by
    have m : Measurable fun u => J (√2 * u) := mJ.comp (measurable_const_mul _)
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) m]
    rfl
  have two : ∫⁻ u, J (√2 * u) ∂gaussianReal 0 1 ≤ ENNReal.ofReal (2 ^ j) * ∫⁻ u, J u ∂gaussianReal 0 1 := by
    rw [← lintegral_const_mul _ mJ]
    refine lintegral_mono fun u => ?_
    have m : Measurable fun g : ℝ => ENNReal.ofReal ((u ^ 2 + g ^ 2) ^ j) := by fun_prop
    simp only [hJ]
    rw [← lintegral_const_mul _ m]
    refine lintegral_mono fun g => ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ _)
    rw [mul_pow, sq_sqrt zero_le_two]
    nlinarith [sq_nonneg g]
  rw [change, back]
  refine (mul_le_mul_right two _).trans_eq ?_
  rw [hJ, lintegral_sq_add_sq_pow, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  ring

theorem integrable_exp_sq_hermite (j : ℕ) :
    Integrable (fun w => exp (w ^ 2 / 4) * (aeval w (hermite j) : ℝ) ^ 2) (gaussianReal 0 1) ∧
      ∫ w, exp (w ^ 2 / 4) * (aeval w (hermite j) : ℝ) ^ 2 ∂gaussianReal 0 1 ≤ √2 * 4 ^ j * j ! := by
  have c : Continuous fun w : ℝ => exp (w ^ 2 / 4) * (aeval w (hermite j) : ℝ) ^ 2 := by
    exact (by fun_prop : Continuous fun w : ℝ => exp (w ^ 2 / 4)).mul ((hermite j).continuous_aeval.pow 2)
  have nn : 0 ≤ᵐ[gaussianReal 0 1] fun w => exp (w ^ 2 / 4) * (aeval w (hermite j) : ℝ) ^ 2 :=
    .of_forall fun w => by positivity
  have h := lintegral_exp_sq_hermite j
  have i : Integrable (fun w => exp (w ^ 2 / 4) * (aeval w (hermite j) : ℝ) ^ 2) (gaussianReal 0 1) :=
    ⟨c.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal nn).2 (h.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨i, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal i nn] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

end SGF.BridgeText
