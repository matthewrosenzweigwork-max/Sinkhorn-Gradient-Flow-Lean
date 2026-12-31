module
public import SinkhornGradientFlow.Strict.MomentCompact
public import SinkhornGradientFlow.Functional.StronglyLogConcave
public import SinkhornGradientFlow.Flow.MeanMotion
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Transforms

/-! # Uniform bounds on the class of targets

The density bound `p ≤ (∫ e^{-L|z|²/2})⁻¹ = (L/(2π))^{d/2}` (l. 6003) and a Gaussian moment bounded uniformly near a law, which is
the local hypothesis of Theorem 5.2 for this class (l. 5673–5690, 5982). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {m L : ℝ} {p : PTwo V}

theorem isStronglyLogConcave_of_mem (hp : p ∈ targetClass ⊤ m L) : IsStronglyLogConcave m p :=
  let ⟨U, h1, h2, _, h3⟩ := hp
  ⟨U, h1.of_le (by exact WithTop.coe_le_coe.2 le_top), h2, h3⟩

theorem integrable_exp_neg_mul_sq_norm {b : ℝ} (hb : 0 < b) : Integrable fun x : V => Real.exp (-b * ‖x‖ ^ 2) := by
  have h1 := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V) (b := (b : ℂ)) (by simpa using hb) 0 0).norm
  refine h1.congr (ae_of_all _ fun x => ?_)
  simp only [Complex.norm_exp, zero_mul, add_zero]
  congr 1
  rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem HessianLE.midpoint {U : V → ℝ} (hU : ContDiff ℝ 2 U) (h : HessianLE L U) (x z : V) :
    (U (x + z) + U (x - z)) / 2 ≤ U x + L / 2 * ‖z‖ ^ 2 := by
  have h1 : HessianGE (-L) fun y => -U y := fun y v => by
    have e : iteratedFDeriv ℝ 2 (fun y => -U y) y = -iteratedFDeriv ℝ 2 U y := iteratedFDeriv_neg_apply (f := U)
    rw [e, neg_mul]
    exact neg_le_neg (h y v)
  have h0 : StrongConvexOn univ (-L) fun y => -U y := HessianGE.strongConvexOn hU.neg h1
  obtain ⟨-, h0⟩ := h0
  have h2 := h0 (mem_univ (x + z)) (mem_univ (x - z)) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num)
  have e1 : (1 / 2 : ℝ) • (x + z) + (1 / 2 : ℝ) • (x - z) = x := by module
  have e2 : x + z - (x - z) = (2 : ℝ) • z := by module
  rw [e1, e2, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h2
  simp only [smul_eq_mul] at h2
  nlinarith

/-- the density of a target in the class is bounded by the inverse Gaussian mass -/
theorem exp_neg_mul_integral_le {U : V → ℝ} (hU : ContDiff ℝ 2 U) (h : HessianLE L U) (hL : 0 < L)
    (hI : Integrable fun x => Real.exp (-U x)) (x : V) :
    Real.exp (-U x) * ∫ z : V, Real.exp (-(L / 2) * ‖z‖ ^ 2) ≤ ∫ y, Real.exp (-U y) := by
  have h1 : Integrable fun z => Real.exp (-U (x + z)) := hI.comp_add_left x
  have h2 : Integrable fun z => Real.exp (-U (x - z)) := hI.comp_sub_left x
  have e1 : ∫ z, Real.exp (-U (x + z)) = ∫ y, Real.exp (-U y) := integral_add_left_eq_self (fun y => Real.exp (-U y)) x
  have e2 : ∫ z, Real.exp (-U (x - z)) = ∫ y, Real.exp (-U y) := integral_sub_left_eq_self (fun y => Real.exp (-U y)) volume x
  have h3 : ∫ z, (Real.exp (-U (x + z)) + Real.exp (-U (x - z))) / 2 = ∫ y, Real.exp (-U y) := by
    rw [integral_div, integral_add h1 h2, e1, e2]; ring
  rw [← h3, ← integral_const_mul]
  refine integral_mono ((integrable_exp_neg_mul_sq_norm (half_pos hL)).const_mul _) ((h1.add h2).div_const 2) fun z => ?_
  have h4 := h.midpoint hU x z
  have h5 : Real.exp (-U x) * Real.exp (-(L / 2) * ‖z‖ ^ 2) ≤ Real.exp ((-U (x + z)) / 2) * Real.exp ((-U (x - z)) / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have e3 : Real.exp (-U (x + z)) = Real.exp ((-U (x + z)) / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  have e4 : Real.exp (-U (x - z)) = Real.exp ((-U (x - z)) / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  change _ ≤ (Real.exp (-U (x + z)) + Real.exp (-U (x - z))) / 2
  rw [e3, e4]
  nlinarith [sq_nonneg (Real.exp ((-U (x + z)) / 2) - Real.exp ((-U (x - z)) / 2))]

/-- a uniform bound of the masses by the volume -/
theorem meas_le_volume_of_mem (hm : 0 < m) (hL : 0 < L) (hp : p ∈ targetClass ⊤ m L) (S : Set V) :
    p.meas S ≤ ENNReal.ofReal (∫ z : V, Real.exp (-(L / 2) * ‖z‖ ^ 2))⁻¹ * volume S := by
  obtain ⟨U, h1, h2, h3, h4⟩ := hp
  have hU : ContDiff ℝ 2 U := h1.of_le (by exact WithTop.coe_le_coe.2 le_top)
  have hI := (target_moments hm hU h2).1
  have hZ : 0 < ∫ z : V, Real.exp (-(L / 2) * ‖z‖ ^ 2) := integral_exp_pos (integrable_exp_neg_mul_sq_norm (half_pos hL))
  have hZ' : 0 < ∫ y, Real.exp (-U y) := integral_exp_pos hI
  rw [h4, Measure.tilted]
  have hle : (volume.withDensity fun x => ENNReal.ofReal (Real.exp (-U x) / ∫ y, Real.exp (-U y))) ≤
      volume.withDensity fun _ : V => ENNReal.ofReal (∫ z : V, Real.exp (-(L / 2) * ‖z‖ ^ 2))⁻¹ := by
    refine withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_iff₀ hZ', inv_mul_eq_div, le_div_iff₀ hZ]
    exact exp_neg_mul_integral_le hU h3 hL hI x
  refine (hle S).trans (le_of_eq ?_)
  rw [withDensity_const, smul_apply, smul_eq_mul]

/-- the Gaussian moment about the mean of a strongly log-concave law -/
theorem lintegral_exp_sq_sub_mean_le (hm : 0 < m) (hp : IsStronglyLogConcave m p) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (m / 4 * ‖y - ∫ x, x ∂p.meas‖ ^ 2)) ∂p.meas ≤
      ∫⁻ v, ENNReal.ofReal (Real.exp (1 / 4 * ‖v‖ ^ 2)) ∂(stdGaussian V) := by
  obtain ⟨U, -, hU, hpU⟩ := hp.exists_strongConvexOn
  set M := ∫ x, x ∂p.meas with hM
  set c := √(m / 2) with hc
  have hc2 : c ^ 2 = m / 2 := Real.sq_sqrt (by positivity)
  have hid : Integrable (fun x : V => x) p.meas := p.memLp_id.integrable (by norm_num)
  have h1 : ∀ y, ENNReal.ofReal (Real.exp (m / 4 * ‖y - M‖ ^ 2)) =
      ∫⁻ v, ENNReal.ofReal (Real.exp (c * ⟪y - M, v⟫)) ∂(stdGaussian V) := fun y => by
    have h2 := Probability.integral_exp_mul_inner_stdGaussian (y - M) c
    have h3 : Integrable (fun v => Real.exp (c * ⟪y - M, v⟫)) (stdGaussian V) :=
      Integrable.of_integral_ne_zero (h2 ▸ (Real.exp_pos _).ne')
    rw [← ofReal_integral_eq_lintegral_ofReal h3 (ae_of_all _ fun _ => (Real.exp_pos _).le), h2, hc2]
    congr 2; ring
  have h4 : ∀ v, ∫⁻ y, ENNReal.ofReal (Real.exp (c * ⟪y - M, v⟫)) ∂p.meas ≤ ENNReal.ofReal (Real.exp (1 / 4 * ‖v‖ ^ 2)) := fun v => by
    have h5 := integral_exp_inner_sub_tilted_neg_le hU hm (c • v)
    rw [← hpU] at h5
    have e1 : ∀ y, ⟪c • v, y⟫ - ∫ y, ⟪c • v, y⟫ ∂p.meas = c * ⟪y - M, v⟫ := fun y => by
      rw [integral_inner hid, ← hM, ← inner_sub_right, real_inner_smul_left, real_inner_comm]
    simp only [e1] at h5
    obtain ⟨b, hb, hG⟩ := hp.hasGaussianMoment hm
    have h6 : Integrable (fun y => Real.exp (c * ⟪y - M, v⟫)) p.meas := by
      refine ((integrable_exp_inner_of_gaussian hb hG (c • v)).mul_const (Real.exp (-⟪c • v, M⟫))).congr (ae_of_all _ fun y => ?_)
      change Real.exp ⟪c • v, y⟫ * _ = _
      rw [← Real.exp_add, ← sub_eq_add_neg, ← inner_sub_right, real_inner_smul_left, real_inner_comm]
    rw [← ofReal_integral_eq_lintegral_ofReal h6 (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal (h5.trans_eq ?_)
    congr 1
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hc2]
    field_simp; norm_num; ring
  simp_rw [h1]
  rw [lintegral_lintegral_swap (by fun_prop)]
  exact lintegral_mono h4

theorem lintegral_exp_sq_stdGaussian_lt_top : ∫⁻ v, ENNReal.ofReal (Real.exp (1 / 4 * ‖v‖ ^ 2)) ∂(stdGaussian V) < ⊤ := by
  rw [Probability.stdGaussian_eq_withDensity_norm V, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  have h := ((integrable_exp_neg_mul_sq_norm (V := V) (b := 1 / 4) (by norm_num)).const_mul
    ((2 * Real.pi) ^ (-(Module.finrank ℝ V : ℝ) / 2))).lintegral_lt_top
  refine lt_of_le_of_lt (lintegral_mono fun x => le_of_eq ?_) h
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
  congr 3; ring

/-- a Gaussian moment bounded uniformly in the class near a given law -/
theorem exists_uniform_gaussianMoment (hm : 0 < m) (ps : PTwo V) (L : ℝ) :
    ∃ W, IsOpen W ∧ ps ∈ W ∧ ∃ b > 0, ∃ K : ℝ≥0, ∀ p ∈ W ∩ targetClass ⊤ m L,
      ∫⁻ y, ENNReal.ofReal (Real.exp (b * ‖y‖ ^ 2)) ∂p.meas ≤ K := by
  have hfin := (lintegral_exp_sq_stdGaussian_lt_top (V := V)).ne
  set R := ‖∫ x, x ∂ps.meas‖ + 1 with hR
  refine ⟨Metric.ball ps 1, Metric.isOpen_ball, Metric.mem_ball_self one_pos, m / 8, by positivity,
    (ENNReal.ofReal (Real.exp (m / 4 * R ^ 2)) * ∫⁻ v, ENNReal.ofReal (Real.exp (1 / 4 * ‖v‖ ^ 2)) ∂(stdGaussian V)).toNNReal, ?_⟩
  rintro p ⟨hp1, hp2⟩
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)]
  refine le_trans ?_ (mul_le_mul_right (lintegral_exp_sq_sub_mean_le hm (isStronglyLogConcave_of_mem hp2)) _)
  rw [← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono fun y => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h1 : ‖∫ x, x ∂p.meas‖ ≤ R := by
    have h2 := (norm_integral_sub_le_dist p ps).trans (Metric.mem_ball.1 hp1).le
    linarith [norm_le_norm_add_norm_sub' (∫ x, x ∂p.meas) (∫ x, x ∂ps.meas)]
  have h3 : ‖y‖ ≤ ‖y - ∫ x, x ∂p.meas‖ + R := (norm_le_norm_sub_add y _).trans (by linarith)
  have h4 : ‖y‖ ^ 2 ≤ 2 * R ^ 2 + 2 * ‖y - ∫ x, x ∂p.meas‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans (by nlinarith [sq_nonneg (‖y - ∫ x, x ∂p.meas‖ - R)])
  nlinarith

end SGF
