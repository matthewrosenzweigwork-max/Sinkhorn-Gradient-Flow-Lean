module
public import SinkhornGradientFlow.Linear.SelfKernel
public import SinkhornGradientFlow.Strict.TargetBounds
public import TauCeti.Analysis.Convex.Strong

/-! # The self kernel on the diagonal

The density of the row at `x` is `e^{-W}` with `m ≤ D²W ≤ M`. Its value at `x` is therefore at most `C e^{-|∇W(x)|²/(2M)}`, and
`∇W(x)` grows linearly. This gives the square integrability of the kernels in l. 5150–5175. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {m L : ℝ}

/-- `U` is a potential of `p` normalised by `p = e^{-U}` -/
def IsPotential (m L : ℝ) (p : PTwo V) (U : V → ℝ) : Prop :=
  ContDiff ℝ ∞ U ∧ HessianGE m U ∧ HessianLE L U ∧ p.meas = volume.withDensity fun x => ENNReal.ofReal (Real.exp (-U x))

theorem iteratedFDeriv_add_const {U : V → ℝ} (hU : ContDiff ℝ 2 U) (c : ℝ) (x : V) :
    iteratedFDeriv ℝ 2 (fun y => U y + c) x = iteratedFDeriv ℝ 2 U x := by
  ext v
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, show fderiv ℝ (fun y => U y + c) = fderiv ℝ U from funext fun y => fderiv_add_const c]

theorem exists_isPotential (hm : 0 < m) (hp : p ∈ targetClass ⊤ m L) : ∃ U, IsPotential m L p U := by
  obtain ⟨U, h1, h2, h3, h4⟩ := hp
  have h1' : ContDiff ℝ ∞ U := by exact_mod_cast h1
  have h12 : ContDiff ℝ 2 U := h1'.of_le (by exact WithTop.coe_le_coe.2 le_top)
  obtain ⟨hi, -, -, -⟩ := target_moments hm h12 h2
  have hZ : 0 < ∫ y, Real.exp (-U y) := integral_exp_pos hi
  refine ⟨fun x => U x + Real.log (∫ y, Real.exp (-U y)), h1'.add contDiff_const, fun x v => ?_, fun x v => ?_, ?_⟩
  · rw [iteratedFDeriv_add_const h12]; exact h2 x v
  · rw [iteratedFDeriv_add_const h12]; exact h3 x v
  · rw [h4, Measure.tilted]
    congr with x
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hZ, div_eq_mul_inv]

namespace IsPotential
variable {U : V → ℝ}

theorem contDiff (h : IsPotential m L p U) : ContDiff ℝ ∞ U := h.1
theorem contDiff_two (h : IsPotential m L p U) : ContDiff ℝ 2 U := h.1.of_le (by exact WithTop.coe_le_coe.2 le_top)
theorem meas_eq (h : IsPotential m L p U) : p.meas = volume.withDensity fun x => ENNReal.ofReal (Real.exp (-U x)) := h.2.2.2
theorem differentiable (h : IsPotential m L p U) : Differentiable ℝ U := h.contDiff_two.differentiable two_ne_zero
theorem continuous (h : IsPotential m L p U) : Continuous U := h.1.continuous

theorem isStronglyLogConcave (h : IsPotential m L p U) : IsStronglyLogConcave m p := by
  refine ⟨U, h.contDiff_two, h.2.1, ?_⟩
  have h1 : ∫⁻ x, ENNReal.ofReal (Real.exp (-U x)) = 1 := by
    have := measure_univ (μ := p.meas)
    rwa [h.meas_eq, withDensity_apply _ .univ, setLIntegral_univ] at this
  have h2 : ∫ x, Real.exp (-U x) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (Real.exp_pos _).le) (by have := h.continuous; fun_prop), h1]
    rfl
  rw [HasPotential, Measure.tilted, h.meas_eq, h2]
  simp

theorem strongConvexOn (h : IsPotential m L p U) : StrongConvexOn univ m U := HessianGE.strongConvexOn h.contDiff_two h.2.1

theorem add_le (h : IsPotential m L p U) (x y : V) : U x + fderiv ℝ U x (y - x) + m / 2 * ‖y - x‖ ^ 2 ≤ U y :=
  h.strongConvexOn.add_add_le_of_hasFDerivWithinAt (mem_univ x) (mem_univ y) (h.differentiable x).hasFDerivAt.hasFDerivWithinAt

theorem le_add (h : IsPotential m L p U) (x y : V) : U y ≤ U x + fderiv ℝ U x (y - x) + L / 2 * ‖y - x‖ ^ 2 := by
  have h1 : HessianGE (-L) fun y => -U y := fun y v => by
    have e : iteratedFDeriv ℝ 2 (fun y => -U y) y = -iteratedFDeriv ℝ 2 U y := iteratedFDeriv_neg_apply (f := U)
    rw [e, neg_mul]
    exact neg_le_neg (h.2.2.1 y v)
  have h0 : StrongConvexOn univ (-L) fun y => -U y := HessianGE.strongConvexOn h.contDiff_two.neg h1
  have h2 := h0.add_add_le_of_hasFDerivWithinAt (mem_univ x) (mem_univ y) (h.differentiable x).hasFDerivAt.neg.hasFDerivWithinAt
  simp only [neg_apply] at h2
  linarith

theorem mul_norm_le (h : IsPotential m L p U) (hm : 0 < m) (x : V) : m * ‖x‖ ≤ ‖fderiv ℝ U x‖ + ‖fderiv ℝ U 0‖ := by
  have h1 := h.strongConvexOn.le_sub_apply_of_hasFDerivWithinAt (mem_univ x) (mem_univ 0)
    (h.differentiable x).hasFDerivAt.hasFDerivWithinAt (h.differentiable 0).hasFDerivAt.hasFDerivWithinAt
  rw [sub_zero] at h1
  rcases (norm_nonneg x).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; positivity
  have h2 := (le_abs_self _).trans ((fderiv ℝ U x - fderiv ℝ U 0).le_opNorm x)
  have h3 := norm_sub_le (fderiv ℝ U x) (fderiv ℝ U 0)
  refine le_of_mul_le_mul_right ?_ h0
  nlinarith

theorem integrable_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : IsPotential m L p U) {F : V → E} :
    Integrable F p.meas ↔ Integrable fun x => Real.exp (-U x) • F x := by
  have := h.continuous
  rw [h.meas_eq, integrable_withDensity_iff_integrable_smul' (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp [(Real.exp_pos _).le]

theorem integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : IsPotential m L p U) (F : V → E) :
    ∫ x, F x ∂p.meas = ∫ x, Real.exp (-U x) • F x := by
  have := h.continuous
  rw [h.meas_eq, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp [(Real.exp_pos _).le]

end IsPotential

/-- the potential of the self plan is below its quadratic expansion -/
theorem selfPot_le_add (hm : 0 < m) (hp : IsStronglyLogConcave m p) (x y : V) :
    selfPot ε p y ≤ selfPot ε p x + ⟪condMean ε p p x, y - x⟫ + 1 / (2 * m * ε.1) * ‖y - x‖ ^ 2 := by
  have hε := ε.2
  have h := isDualPair_selfPot ε p
  have h1 := h.integral_exp_inner_sub_rowLaw_cross_le hp hm x ((ε.1)⁻¹ • (y - x))
  have hP := isProbabilityMeasure_rowLaw_selfPot ε p x
  have i1 : Integrable (fun y : V => y) (rowLaw ε p (selfPot ε p) x) := (h.memLp_id_rowLaw (.inr rfl) x).integrable (by norm_num)
  rw [integral_inner i1, ← h.condMean_eq] at h1
  have e1 : ∫ z, Real.exp (⟪(ε.1)⁻¹ • (y - x), z⟫ - ⟪(ε.1)⁻¹ • (y - x), condMean ε p p x⟫) ∂(rowLaw ε p (selfPot ε p) x) =
      Real.exp ((selfPot ε p y - selfPot ε p x - ⟪y - x, condMean ε p p x⟫) / ε.1) := by
    rw [integral_rowLaw_selfPot]
    have e2 : ∀ z, kern ε p x z • Real.exp (⟪(ε.1)⁻¹ • (y - x), z⟫ - ⟪(ε.1)⁻¹ • (y - x), condMean ε p p x⟫) =
        Real.exp ((-selfPot ε p x - ⟪y - x, condMean ε p p x⟫) / ε.1) * Real.exp ((⟪y, z⟫ - selfPot ε p z) / ε.1) := fun z => by
      rw [kern, smul_eq_mul, ← Real.exp_add, ← Real.exp_add, real_inner_smul_left, real_inner_smul_left, inner_sub_left]
      congr 1; field_simp; ring
    simp only [e2]
    rw [integral_const_mul, integral_exp_selfPot, ← Real.exp_add]
    congr 1; ring
  rw [e1, Real.exp_le_exp, div_le_iff₀ hε, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg hε.le] at h1
  have e3 : (ε.1⁻¹ ^ 2 * ‖y - x‖ ^ 2) / (2 * m) * ε.1 = 1 / (2 * m * ε.1) * ‖y - x‖ ^ 2 := by field_simp
  rw [e3, real_inner_comm] at h1
  linarith

theorem norm_le_mul_exp {b : ℝ} (hb : 0 < b) (z : V) : ‖z‖ ≤ (1 + 1 / (4 * b)) * Real.exp (b * ‖z‖ ^ 2) := by
  have h1 : ‖z‖ ≤ b * ‖z‖ ^ 2 + 1 / (4 * b) := by
    have : b * ‖z‖ ^ 2 + 1 / (4 * b) - ‖z‖ = b * (‖z‖ - 1 / (2 * b)) ^ 2 := by field_simp; ring
    nlinarith [mul_nonneg hb.le (sq_nonneg (‖z‖ - 1 / (2 * b)))]
  have h2 := Real.add_one_le_exp (b * ‖z‖ ^ 2)
  have h3 : 0 ≤ b * ‖z‖ ^ 2 := by positivity
  have h4 : 0 < 1 / (4 * b) := by positivity
  nlinarith [mul_nonneg h4.le (sub_nonneg.2 h2), mul_nonneg h4.le h3]

theorem integrable_norm_mul_exp_neg {b : ℝ} (hb : 0 < b) : Integrable fun z : V => ‖z‖ * Real.exp (-b * ‖z‖ ^ 2) := by
  refine ((integrable_exp_neg_mul_sq_norm (V := V) (half_pos hb)).const_mul (1 + 1 / (4 * (b / 2)))).mono' (by fun_prop)
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right (norm_le_mul_exp (half_pos hb) z) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **the diagonal of the density of the self plan has Gaussian decay** -/
theorem exists_kern_diag_le (hm : 0 < m) (hmL : m < L) {U : V → ℝ} (hU : IsPotential m L p U) :
    ∃ C > 0, ∃ c > 0, ∀ x, kern ε p x x * Real.exp (-U x) ≤ C * Real.exp (-c * ‖x‖ ^ 2) := by
  have hε := ε.2
  have hL : 0 < L := hm.trans hmL
  have hslc := hU.isStronglyLogConcave
  have hUc := hU.continuous
  set M : ℝ := L + 1 / (m * ε.1 ^ 2) with hM
  have hM0 : 0 < M := by positivity
  set J : ℝ := ∫ z : V, Real.exp (-(M / 2) * ‖z‖ ^ 2) with hJ
  have hJ0 : 0 < J := integral_exp_pos (integrable_exp_neg_mul_sq_norm (half_pos hM0))
  set K : ℝ := ∫ z : V, ‖z‖ * Real.exp (-(m / 4) * ‖z‖ ^ 2) with hK
  have hK0 : 0 ≤ K := integral_nonneg fun z => by positivity
  obtain ⟨G, hG⟩ : ∃ G : V → V, G = fun x => gradient U x + (ε.1)⁻¹ • (condMean ε p p x - x) := ⟨_, rfl⟩
  have hGi : ∀ x v, ⟪G x, v⟫ = fderiv ℝ U x v + (ε.1)⁻¹ * (⟪condMean ε p p x, v⟫ - ⟪x, v⟫) := fun x v => by
    rw [hG, inner_add_left, real_inner_smul_left, inner_sub_left, gradient, InnerProductSpace.toDual_symm_apply]
  -- the density of a row and its bounds
  set r : V → V → ℝ := fun x y => kern ε p x y * Real.exp (-U y) with hr
  have hr0 : ∀ x y, 0 < r x y := fun x y => mul_pos (kern_pos ε p x y) (Real.exp_pos _)
  have hr1 : ∀ x, Integrable (r x) := fun x => by
    refine (hU.integrable_iff.1 (integrable_kern ε p x)).congr (ae_of_all _ fun y => ?_)
    simp only [smul_eq_mul, hr, mul_comm]
  have hr2 : ∀ x, ∫ y, r x y = 1 := fun x => by
    rw [← integral_kern ε p x, hU.integral_eq]
    simp only [smul_eq_mul, hr, mul_comm]
  have hup : ∀ x z, r x (x + z) ≤ r x x * Real.exp (-⟪G x, z⟫ - m / 2 * ‖z‖ ^ 2) := fun x z => by
    simp only [hr, kern]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, hGi]
    have h1 := hU.add_le x (x + z)
    have h2 := inner_condMean_le_selfPot ε p x (x + z)
    rw [add_sub_cancel_left] at h1 h2
    rw [real_inner_comm] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_pos.2 hε).le
    rw [inner_add_right]
    have e : (⟪x, x⟫ + ⟪x, z⟫ - selfPot ε p x - selfPot ε p (x + z)) / ε.1 = (⟪x, x⟫ - selfPot ε p x - selfPot ε p x) / ε.1 +
        ε.1⁻¹ * ⟪x, z⟫ - ε.1⁻¹ * (selfPot ε p (x + z) - selfPot ε p x) := by ring
    rw [e]
    linarith
  have hlow : ∀ x z, r x x * Real.exp (-⟪G x, z⟫ - M / 2 * ‖z‖ ^ 2) ≤ r x (x + z) := fun x z => by
    simp only [hr, kern]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, hGi]
    have h1 := hU.le_add x (x + z)
    have h2 := selfPot_le_add (ε := ε) hm hslc x (x + z)
    rw [add_sub_cancel_left] at h1 h2
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_pos.2 hε).le
    rw [inner_add_right]
    have e : (⟪x, x⟫ + ⟪x, z⟫ - selfPot ε p x - selfPot ε p (x + z)) / ε.1 = (⟪x, x⟫ - selfPot ε p x - selfPot ε p x) / ε.1 +
        ε.1⁻¹ * ⟪x, z⟫ - ε.1⁻¹ * (selfPot ε p (x + z) - selfPot ε p x) := by ring
    have e2 : M / 2 * ‖z‖ ^ 2 = L / 2 * ‖z‖ ^ 2 + ε.1⁻¹ * (1 / (2 * m * ε.1) * ‖z‖ ^ 2) := by rw [hM]; field_simp
    rw [e, e2]
    linarith
  -- the bound by the slope
  have h1 : ∀ x, r x x ≤ J⁻¹ * Real.exp (-(‖G x‖ ^ 2 / (2 * M))) := fun x => by
    have e1 : ∀ z, Real.exp (-⟪G x, z⟫ - M / 2 * ‖z‖ ^ 2) =
        Real.exp (‖G x‖ ^ 2 / (2 * M)) * Real.exp (-(M / 2) * ‖z + M⁻¹ • G x‖ ^ 2) := fun z => by
      rw [← Real.exp_add, norm_add_sq_real, real_inner_smul_right, norm_smul, norm_inv, Real.norm_of_nonneg hM0.le,
        real_inner_comm (G x) z]
      congr 1; field_simp; ring
    have h2 : ∫ z, r x x * Real.exp (-⟪G x, z⟫ - M / 2 * ‖z‖ ^ 2) ≤ ∫ z, r x (x + z) := by
      refine integral_mono ?_ ((hr1 x).comp_add_left x) (hlow x)
      simp only [e1]
      exact (((integrable_exp_neg_mul_sq_norm (half_pos hM0)).comp_add_right (M⁻¹ • G x)).const_mul _).const_mul _
    simp only [e1] at h2
    rw [integral_add_left_eq_self (r x) x, hr2, integral_const_mul, integral_const_mul,
      integral_add_right_eq_self (fun z => Real.exp (-(M / 2) * ‖z‖ ^ 2)) (M⁻¹ • G x), ← hJ] at h2
    rw [Real.exp_neg, ← mul_inv, le_inv_comm₀ (hr0 x x) (by positivity)]
    rw [← one_div, le_div_iff₀ (hr0 x x)]
    linarith
  -- the mean of the row is close to `x`
  have h2 : ∀ x, ‖condMean ε p p x - x‖ ≤ 4 / m * ‖G x‖ + J⁻¹ * K := fun x => by
    have h3 : ∀ z, ‖z‖ * r x (x + z) ≤ 4 / m * ‖G x‖ * r x (x + z) + J⁻¹ * (‖z‖ * Real.exp (-(m / 4) * ‖z‖ ^ 2)) := fun z => by
      have h4 := (hr0 x (x + z)).le
      rcases le_total ‖z‖ (4 / m * ‖G x‖) with h | h
      · have := mul_le_mul_of_nonneg_right h h4
        have h5 : 0 ≤ J⁻¹ * (‖z‖ * Real.exp (-(m / 4) * ‖z‖ ^ 2)) := by positivity
        linarith
      · have h5 : r x (x + z) ≤ J⁻¹ * Real.exp (-(m / 4) * ‖z‖ ^ 2) := by
          refine (hup x z).trans (mul_le_mul ((h1 x).trans ?_) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity))
          · exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by have : 0 ≤ ‖G x‖ ^ 2 / (2 * M) := by positivity
                                                                                    linarith))
          · have h6 := (abs_le.1 (abs_real_inner_le_norm (G x) z)).1
            have h7 : ‖G x‖ ≤ m / 4 * ‖z‖ := by
              rw [div_mul_eq_mul_div, div_le_iff₀ hm] at h; linarith
            have h8 := mul_le_mul_of_nonneg_right h7 (norm_nonneg z)
            nlinarith
        have h6 := mul_le_mul_of_nonneg_left h5 (norm_nonneg z)
        have h7 : 0 ≤ 4 / m * ‖G x‖ * r x (x + z) := by positivity
        linarith
    have i1 : Integrable fun z => r x (x + z) := (hr1 x).comp_add_left x
    have i2 := (integrable_norm_mul_exp_neg (V := V) (b := m / 4) (by positivity)).const_mul J⁻¹
    have hrc : Continuous fun z => r x (x + z) := by simp only [hr]; fun_prop
    have i3 : Integrable fun z => ‖z‖ * r x (x + z) :=
      ((i1.const_mul (4 / m * ‖G x‖)).add i2).mono' (by fun_prop) (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hr0 _ _).le)]; exact h3 z)
    have h4 := integral_mono i3 ((i1.const_mul (4 / m * ‖G x‖)).add i2) h3
    rw [integral_add' (i1.const_mul _) i2, integral_const_mul, integral_const_mul, integral_add_left_eq_self (r x) x, hr2, mul_one, ← hK] at h4
    refine le_trans ?_ h4
    have e1 : condMean ε p p x - x = ∫ z, r x (x + z) • z := by
      have h5 : ∫ y, r x y • (y - x) = condMean ε p p x - x := by
        have i4 : Integrable fun y => r x y • y := by
          refine (hU.integrable_iff.1 (integrable_kern_smul_id ε p x)).congr (ae_of_all _ fun y => ?_)
          simp only [hr, smul_smul, mul_comm]
        simp only [smul_sub]
        rw [integral_sub i4 ((hr1 x).smul_const x), integral_smul_const, hr2, one_smul, ← integral_kern_smul_id ε p x, hU.integral_eq]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only [hr, smul_smul, mul_comm]
      rw [← h5, ← integral_add_left_eq_self (fun y => r x y • (y - x)) x]
      simp only [add_sub_cancel_left]
    rw [e1]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun z => ?_))
    simp only [norm_smul, Real.norm_of_nonneg (hr0 x (x + z)).le, mul_comm]
  -- linear growth of the slope
  set a : ℝ := 1 + 4 / (m * ε.1) with ha
  set b : ℝ := ‖fderiv ℝ U 0‖ + J⁻¹ * K / ε.1 with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have h3 : ∀ x, m * ‖x‖ ≤ a * ‖G x‖ + b := fun x => by
    have h4 := hU.mul_norm_le hm x
    have h5 : ‖fderiv ℝ U x‖ ≤ ‖G x‖ + (ε.1)⁻¹ * ‖condMean ε p p x - x‖ := by
      have e : ‖fderiv ℝ U x‖ = ‖gradient U x‖ := by rw [gradient, LinearIsometryEquiv.norm_map]
      have e2 : gradient U x = G x - (ε.1)⁻¹ • (condMean ε p p x - x) := by rw [hG, add_sub_cancel_right]
      rw [e, e2]
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hε.le]
    have h6 := mul_le_mul_of_nonneg_left (h2 x) (inv_pos.2 hε).le
    have e : a * ‖G x‖ + b = ‖G x‖ + (ε.1)⁻¹ * (4 / m * ‖G x‖ + J⁻¹ * K) + ‖fderiv ℝ U 0‖ := by rw [ha, hb]; field_simp; ring
    rw [e]; linarith
  refine ⟨J⁻¹ * Real.exp (b ^ 2 / (a ^ 2 * (2 * M))), by positivity, m ^ 2 / (2 * a ^ 2 * (2 * M)), by positivity, fun x => ?_⟩
  refine (h1 x).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h4 : m ^ 2 * ‖x‖ ^ 2 ≤ 2 * (a ^ 2 * ‖G x‖ ^ 2) + 2 * b ^ 2 := by
    have h5 := pow_le_pow_left₀ (by positivity) (h3 x) 2
    nlinarith [sq_nonneg (a * ‖G x‖ - b)]
  have e : b ^ 2 / (a ^ 2 * (2 * M)) + -(m ^ 2 / (2 * a ^ 2 * (2 * M))) * ‖x‖ ^ 2 - -(‖G x‖ ^ 2 / (2 * M)) =
      (2 * (a ^ 2 * ‖G x‖ ^ 2) + 2 * b ^ 2 - m ^ 2 * ‖x‖ ^ 2) / (2 * a ^ 2 * (2 * M)) := by field_simp; ring
  have h6 : 0 ≤ (2 * (a ^ 2 * ‖G x‖ ^ 2) + 2 * b ^ 2 - m ^ 2 * ‖x‖ ^ 2) / (2 * a ^ 2 * (2 * M)) := div_nonneg (by linarith) (by positivity)
  linarith

/-- the diagonal of the density of the self plan has a Gaussian moment -/
theorem exists_integrable_kern_diag (hm : 0 < m) (hmL : m < L) (hp : p ∈ targetClass ⊤ m L) :
    ∃ b > 0, Integrable (fun x => kern ε p x x * Real.exp (b * ‖x‖ ^ 2)) p.meas := by
  obtain ⟨U, hU⟩ := exists_isPotential hm hp
  obtain ⟨C, hC, c, hc, h⟩ := exists_kern_diag_le (ε := ε) hm hmL hU
  have hUc := hU.continuous
  refine ⟨c / 2, half_pos hc, hU.integrable_iff.2 ?_⟩
  have hkc : Continuous fun x => kern ε p x x := (continuous_kern ε p).comp (by fun_prop : Continuous fun x : V => (x, x))
  refine ((integrable_exp_neg_mul_sq_norm (V := V) (half_pos hc)).const_mul C).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  have hk := kern_pos ε p x x
  rw [smul_eq_mul, Real.norm_of_nonneg (by positivity)]
  calc Real.exp (-U x) * (kern ε p x x * Real.exp (c / 2 * ‖x‖ ^ 2))
      = kern ε p x x * Real.exp (-U x) * Real.exp (c / 2 * ‖x‖ ^ 2) := by ring
    _ ≤ C * Real.exp (-c * ‖x‖ ^ 2) * Real.exp (c / 2 * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_right (h x) (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

end SGF.Lin
