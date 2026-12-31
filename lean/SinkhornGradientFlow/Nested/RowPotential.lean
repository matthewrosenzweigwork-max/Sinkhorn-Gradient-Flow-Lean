module
public import SinkhornGradientFlow.Linear.Diagonal
public import SinkhornGradientFlow.Flow.RowCov
public import SinkhornGradientFlow.Flow.CrossRow
public import SinkhornGradientFlow.Flow.Oscillation
public import SinkhornGradientFlow.Nested.TargetMinimiser

/-! # l. 5173–5200: the conditional potentials `W_x`, their minimisers, and the conjugated kernel -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {m L : ℝ} {U : V → ℝ}

/-- `W_x`, the negative log density of the conditional law `P(x,·)` -/
def rowW (ε : Coeff) (p : PTwo V) (U : V → ℝ) (x y : V) : ℝ := U y - (⟪x, y⟫ - selfPot ε p x - selfPot ε p y) / ε.1

theorem exp_neg_rowW (x y : V) : Real.exp (-rowW ε p U x y) = kern ε p x y * Real.exp (-U y) := by
  rw [kern, ← Real.exp_add, rowW]; congr 1; ring

theorem hasFDerivAt_rowW (hU : IsPotential m L p U) (x y : V) :
    HasFDerivAt (rowW ε p U x) (fderiv ℝ U y + (ε.1)⁻¹ • (innerSL ℝ (condMean ε p p y) - innerSL ℝ x)) y := by
  have h1 := (hU.differentiable y).hasFDerivAt.sub ((((innerSL ℝ x).hasFDerivAt.sub_const (selfPot ε p x)).sub (hasFDerivAt_selfPot ε p y)).mul_const (ε.1)⁻¹)
  refine h1.congr_fderiv ?_
  ext v; simp; ring

theorem gradient_rowW (hU : IsPotential m L p U) (x y : V) :
    gradient (rowW ε p U x) y = gradient U y + (ε.1)⁻¹ • (condMean ε p p y - x) := by
  refine ext_inner_right ℝ fun v => ?_
  rw [gradient, InnerProductSpace.toDual_symm_apply, (hasFDerivAt_rowW hU x y).fderiv, inner_add_left, gradient, InnerProductSpace.toDual_symm_apply,
    real_inner_smul_left, inner_sub_left]
  simp

/-- **l. 5175–5178**, the bounds of the Hessian: `W_x` is smooth, `P(x,·) = e^{-W_x} dy`, and `mI ⪯ D²W_x ⪯ (L + (mε²)⁻¹) I` -/
theorem rowW_spec (hm : 0 < m) (hU : IsPotential m L p U) (x : V) :
    ContDiff ℝ ∞ (rowW ε p U x) ∧
      rowLaw ε p (selfPot ε p) x = volume.withDensity (fun y => ENNReal.ofReal (Real.exp (-rowW ε p U x y))) ∧
      ∫ y, Real.exp (-rowW ε p U x y) = 1 ∧ HessianGE m (rowW ε p U x) ∧ HessianLE (L + (m * ε.1 ^ 2)⁻¹) (rowW ε p U x) := by
  have hε := ε.2
  have hp := hU.isStronglyLogConcave
  have hG := hp.hasGaussianMoment hm
  have hUc := hU.continuous
  have hc : ContDiff ℝ ∞ (rowW ε p U x) :=
    hU.1.sub (((((innerSL ℝ x).contDiff).sub contDiff_const).sub (contDiff_selfPot ε p)).div_const _)
  have hD : ∀ y v, iteratedFDeriv ℝ 2 (rowW ε p U x) y ![v, v] = iteratedFDeriv ℝ 2 U y ![v, v] +
      (ε.1 ^ 2)⁻¹ * variance (fun z => ⟪v, z⟫) (rowLaw ε p (selfPot ε p) y) := fun y v => by
    have h1 := (isDualPair_selfPot ε p).inner_fderiv_condMean (.inr rfl) y v
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, show fderiv ℝ (rowW ε p U x) = _ from funext fun y => (hasFDerivAt_rowW hU x y).fderiv]
    have d1 : HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) y) y :=
      ((hU.contDiff_two.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) y).hasFDerivAt
    have d2 : HasFDerivAt (condMean ε p p) (fderiv ℝ (condMean ε p p) y) y := ((contDiff_selfMean ε p).differentiable (by simp) y).hasFDerivAt
    have d3 := d1.add ((((innerSL ℝ).hasFDerivAt.comp y d2).sub_const (innerSL ℝ x)).const_smul (ε.1)⁻¹)
    have d4 : fderiv ℝ (fun y => fderiv ℝ U y + (ε.1)⁻¹ • (innerSL ℝ (condMean ε p p y) - innerSL ℝ x)) y = _ := d3.fderiv
    rw [d4, ← h1]
    have h2 : (ε.1 ^ 2)⁻¹ * (ε.1 * ⟪v, fderiv ℝ (condMean ε p p) y v⟫) = (ε.1)⁻¹ * ⟪fderiv ℝ (condMean ε p p) y v, v⟫ := by
      rw [real_inner_comm]; field_simp
    rw [h2]; rfl
  refine ⟨hc, ?_, ?_, fun y v => ?_, fun y v => ?_⟩
  · rw [rowLaw_selfPot, hU.meas_eq, ← withDensity_mul _ (by fun_prop) (by fun_prop)]
    congr with y
    rw [Pi.mul_apply, exp_neg_rowW, ENNReal.ofReal_mul (kern_pos ε p x y).le, mul_comm]
  · rw [← integral_kern ε p x, hU.integral_eq]
    simp only [exp_neg_rowW, smul_eq_mul, mul_comm]
  · rw [hD]
    have := variance_nonneg (fun z => ⟪v, z⟫) (rowLaw ε p (selfPot ε p) y)
    have h2 := hU.2.1 y v
    have : 0 ≤ (ε.1 ^ 2)⁻¹ * variance (fun z => ⟪v, z⟫) (rowLaw ε p (selfPot ε p) y) := by positivity
    linarith
  · rw [hD]
    have h1 := (isDualPair_selfPot ε p).variance_inner_rowLaw_cross_le hp hm y v
    have h2 := hU.2.2.1 y v
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (ε.1 ^ 2)⁻¹)
    have e : (ε.1 ^ 2)⁻¹ * (‖v‖ ^ 2 / m) = (m * ε.1 ^ 2)⁻¹ * ‖v‖ ^ 2 := by field_simp
    rw [add_mul]; linarith

/-- the conditional law as an element of `𝒫₂` -/
theorem exists_row (hm : 0 < m) (hU : IsPotential m L p U) (x : V) :
    ∃ r : PTwo V, r.meas = rowLaw ε p (selfPot ε p) x ∧ HasPotential r (rowW ε p U x) := by
  have hp := hU.isStronglyLogConcave
  have h1 := (isDualPair_selfPot ε p).isProbabilityMeasure_rowLaw_cross hp hm x
  have h2 := (isDualPair_selfPot ε p).memLp_id_rowLaw_cross hp hm x
  obtain ⟨-, h3, h4, -, -⟩ := rowW_spec (ε := ε) hm hU x
  have h6 : HasFiniteMoment 2 (rowLaw ε p (selfPot ε p) x) := hasFiniteMoment_iff_memLp_id.2 h2
  obtain ⟨r, hr⟩ : ∃ r : PTwo V, r.meas = rowLaw ε p (selfPot ε p) x := ⟨WassersteinSpace.mk ⟨_, h1⟩ h6, PTwo.meas_mk _ _⟩
  refine ⟨r, hr, ?_⟩
  unfold HasPotential
  rw [hr, h3, Measure.tilted, h4]
  simp

/-- **l. 5174–5177**: `W_x` has exactly one minimiser `y_x`, and `x = B(y_x) + ε ∇U(y_x)` -/
theorem rowW_minimiser (hm : 0 < m) (hU : IsPotential m L p U) (x : V) :
    (∃! y₀, IsMinOn (rowW ε p U x) univ y₀) ∧ ∀ y₀, IsMinOn (rowW ε p U x) univ y₀ → x = condMean ε p p y₀ + ε.1 • gradient U y₀ := by
  obtain ⟨h1, -, -, h4, -⟩ := rowW_spec (ε := ε) hm hU x
  have hε := ε.2
  refine ⟨existsUnique_isMinOn_target hm (h1.of_le (by exact WithTop.coe_le_coe.2 le_top)) h4, fun y₀ hy => ?_⟩
  have h5 : gradient (rowW ε p U x) y₀ = 0 := by rw [gradient, (hy.isLocalMin univ_mem).fderiv_eq_zero, map_zero]
  rw [gradient_rowW hU] at h5
  have h6 := congrArg (fun v => ε.1 • v) h5
  simp only [smul_add, smul_smul, mul_inv_cancel₀ hε.ne', one_smul, smul_zero] at h6
  rw [← sub_eq_zero, ← neg_eq_zero, ← h6]; abel

/-- **l. 5181–5183**: `m E[|Y - y_x|² | X = x] ≤ E[(Y - y_x)·∇W_x(Y) | X = x] = d` -/
theorem rowW_second_moment (hm : 0 < m) (hL : 0 < L) (hU : IsPotential m L p U) {x y₀ : V} (hy : IsMinOn (rowW ε p U x) univ y₀) :
    Integrable (fun y => ⟪y - y₀, gradient (rowW ε p U x) y⟫) (rowLaw ε p (selfPot ε p) x) ∧
      m * ∫ y, ‖y - y₀‖ ^ 2 ∂(rowLaw ε p (selfPot ε p) x) ≤ ∫ y, ⟪y - y₀, gradient (rowW ε p U x) y⟫ ∂(rowLaw ε p (selfPot ε p) x) ∧
      ∫ y, ⟪y - y₀, gradient (rowW ε p U x) y⟫ ∂(rowLaw ε p (selfPot ε p) x) = Module.finrank ℝ V := by
  have hε := ε.2
  obtain ⟨h1, -, -, h4, h5⟩ := rowW_spec (ε := ε) hm hU x
  obtain ⟨r, hr, hr'⟩ := exists_row (ε := ε) hm hU x
  rw [← hr]
  exact target_second_moment hm (by positivity) (h1.of_le (by exact WithTop.coe_le_coe.2 le_top)) h4 h5 hr' hy

/-- **l. 5189**: `Lip B ≤ (mε)⁻¹` -/
theorem norm_condMean_sub_le (hm : 0 < m) (hp : IsStronglyLogConcave m p) (x y : V) :
    ‖condMean ε p p x - condMean ε p p y‖ ≤ (m * ε.1)⁻¹ * ‖x - y‖ := by
  have hε := ε.2
  have ha : 0 < m * ε.1 := mul_pos hm hε
  have key : ∀ x y : V, m * ε.1 / 2 * ‖condMean ε p p x - condMean ε p p y‖ ^ 2 ≤ selfPot ε p y - selfPot ε p x - ⟪y - x, condMean ε p p x⟫ := fun x y => by
    set D := condMean ε p p x - condMean ε p p y with hD
    have h1 := inner_condMean_le_selfPot ε p x (y + (m * ε.1) • D)
    have h2 := selfPot_le_add (ε := ε) hm hp y (y + (m * ε.1) • D)
    rw [add_sub_cancel_left, norm_smul, mul_pow, Real.norm_of_nonneg ha.le, real_inner_comm] at h2
    rw [show y + (m * ε.1) • D - x = (y - x) + (m * ε.1) • D by abel, inner_add_left] at h1
    have h3 : ⟪(m * ε.1) • D, condMean ε p p x⟫ - ⟪(m * ε.1) • D, condMean ε p p y⟫ = m * ε.1 * ‖D‖ ^ 2 := by
      rw [← inner_sub_right, ← hD, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have h4 : 1 / (2 * m * ε.1) * ((m * ε.1) ^ 2 * ‖D‖ ^ 2) = m * ε.1 / 2 * ‖D‖ ^ 2 := by field_simp
    linarith
  have h1 := key x y
  have h2 := key y x
  rw [norm_sub_rev] at h2
  set D := condMean ε p p x - condMean ε p p y with hD
  have h3 : ⟪x - y, D⟫ = -⟪y - x, condMean ε p p x⟫ - ⟪x - y, condMean ε p p y⟫ := by
    rw [hD, inner_sub_right, ← neg_sub y x, inner_neg_left]
  have h4 := real_inner_le_norm (x - y) D
  have h5 : m * ε.1 * ‖D‖ ^ 2 ≤ ‖x - y‖ * ‖D‖ := by linarith
  rcases (norm_nonneg D).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · rw [inv_mul_eq_div, le_div_iff₀ ha]
    exact le_of_mul_le_mul_right (by linarith) h0

/-- **l. 5184–5190**, with the minimum of `U` at the origin -/
theorem rowW_minimiser_growth (hm : 0 < m) (hL : 0 < L) (hU : IsPotential m L p U) (h0 : IsMinOn U univ 0) {x y₀ : V}
    (hy : IsMinOn (rowW ε p U x) univ y₀) :
    ε.1 * m * ‖y₀‖ ≤ ‖x - condMean ε p p y₀‖ ∧
      ‖x - condMean ε p p y₀‖ ≤ ‖x - y₀‖ + ‖y₀ - condMean ε p p x‖ + ‖condMean ε p p x - condMean ε p p y₀‖ ∧
      ‖x - y₀‖ + ‖y₀ - condMean ε p p x‖ + ‖condMean ε p p x - condMean ε p p y₀‖ ≤
        (1 + (m * ε.1)⁻¹) * ‖x - y₀‖ + √(Module.finrank ℝ V / m) ∧
      ε.1 * m / (ε.1 * m + 1 + (m * ε.1)⁻¹) * ‖x‖ - √(Module.finrank ℝ V / m) / (ε.1 * m + 1 + (m * ε.1)⁻¹) ≤ ‖x - y₀‖ := by
  have hε := ε.2
  have hp := hU.isStronglyLogConcave
  have a1 : ε.1 * m * ‖y₀‖ ≤ ‖x - condMean ε p p y₀‖ := by
    have e : x - condMean ε p p y₀ = ε.1 • gradient U y₀ := by
      conv_lhs => rw [(rowW_minimiser hm hU x).2 y₀ hy]
      abel
    have h1 := (target_first_order hm hL hU.contDiff_two hU.2.1 hU.2.2.1 h0 y₀).2.2.1
    rw [sub_zero] at h1
    have h2 := (fderiv ℝ U y₀).le_opNorm y₀
    have h3 : ‖fderiv ℝ U y₀‖ = ‖gradient U y₀‖ := by rw [gradient, LinearIsometryEquiv.norm_map]
    rw [e, norm_smul, Real.norm_of_nonneg hε.le, mul_assoc, ← h3]
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    rcases (norm_nonneg y₀).eq_or_lt with h4 | h4
    · rw [← h4, mul_zero]; exact norm_nonneg _
    · refine le_of_mul_le_mul_right ?_ h4
      rw [Real.norm_eq_abs] at h2
      linarith [le_abs_self (fderiv ℝ U y₀ y₀)]
  have a2 : ‖x - condMean ε p p y₀‖ ≤ ‖x - y₀‖ + ‖y₀ - condMean ε p p x‖ + ‖condMean ε p p x - condMean ε p p y₀‖ := by
    rw [show x - condMean ε p p y₀ = (x - y₀) + (y₀ - condMean ε p p x) + (condMean ε p p x - condMean ε p p y₀) by abel]
    exact norm_add₃_le
  have a3 : ‖y₀ - condMean ε p p x‖ ≤ √(Module.finrank ℝ V / m) := by
    obtain ⟨-, h1, h2⟩ := rowW_second_moment (ε := ε) hm hL hU hy
    have hP := (isDualPair_selfPot ε p).isProbabilityMeasure_rowLaw_cross hp hm x
    have hid : MemLp (fun y : V => y) 2 (rowLaw ε p (selfPot ε p) x) := (isDualPair_selfPot ε p).memLp_id_rowLaw_cross hp hm x
    have hs : MemLp (fun y : V => y - y₀) 2 (rowLaw ε p (selfPot ε p) x) := hid.sub (memLp_const y₀)
    have e : condMean ε p p x - y₀ = ∫ y, (y - y₀) ∂(rowLaw ε p (selfPot ε p) x) := by
      rw [integral_sub (hid.integrable (by norm_num)) (integrable_const _), (isDualPair_selfPot ε p).condMean_eq x]; simp
    refine Real.le_sqrt_of_sq_le ?_
    rw [norm_sub_rev, e, le_div_iff₀ hm]
    have h5 : ‖∫ y, (y - y₀) ∂(rowLaw ε p (selfPot ε p) x)‖ ^ 2 ≤ ∫ y, ‖y - y₀‖ ^ 2 ∂(rowLaw ε p (selfPot ε p) x) := by
      have a := norm_integral_le_integral_norm (μ := rowLaw ε p (selfPot ε p) x) fun y => y - y₀
      have c := variance_nonneg (fun y => ‖y - y₀‖) (rowLaw ε p (selfPot ε p) x)
      rw [variance_eq_sub hs.norm] at c
      simp only [Pi.pow_apply] at c
      exact (pow_le_pow_left₀ (norm_nonneg _) a 2).trans (by linarith)
    have := mul_le_mul_of_nonneg_left h5 hm.le
    linarith
  have a4 := norm_condMean_sub_le (ε := ε) hm hp x y₀
  have a5 : ‖x - y₀‖ + ‖y₀ - condMean ε p p x‖ + ‖condMean ε p p x - condMean ε p p y₀‖ ≤
      (1 + (m * ε.1)⁻¹) * ‖x - y₀‖ + √(Module.finrank ℝ V / m) := by linarith
  refine ⟨a1, a2, a5, ?_⟩
  have h1 : ‖x‖ ≤ ‖x - y₀‖ + ‖y₀‖ := by simpa using norm_add_le (x - y₀) y₀
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hε hm).le
  rw [div_mul_eq_mul_div, ← sub_div, div_le_iff₀ (by positivity)]
  linarith

/-- **l. 5193–5196**: the density of `P(x,·)` at `x`. Here `s` is the density of the factor `σ = σ_p` and `∫ e^{-|x-y|²/(2ε)} s(y) dy = A₀(x)`, `p = A₀ σ` -/
theorem diagonal_le (hm : 0 < m) (hL : 0 < L) (hU : IsPotential m L p U) {x y₀ : V} (hy : IsMinOn (rowW ε p U x) univ y₀) {s A₀ : V → ℝ}
    (hs : s = fun y => Real.exp ((‖y‖ ^ 2 / 2 - selfPot ε p y) / ε.1) * Real.exp (-U y)) (hA : A₀ = fun x => ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * ε.1)) * s y) :
    Real.exp (-U x) = A₀ x * s x ∧ s x / A₀ x = Real.exp (-rowW ε p U x x) / ∫ y, Real.exp (-rowW ε p U x y) ∧
      Real.exp (-rowW ε p U x x) / ∫ y, Real.exp (-rowW ε p U x y) ≤
        ((L + (m * ε.1 ^ 2)⁻¹) / (2 * Real.pi)) ^ ((Module.finrank ℝ V : ℝ) / 2) * Real.exp (-(m * ‖x - y₀‖ ^ 2) / 2) := by
  have hε := ε.2
  obtain ⟨h1, -, h3, h4, h5⟩ := rowW_spec (ε := ε) hm hU x
  have e1 : A₀ x = Real.exp (-(‖x‖ ^ 2 / 2 - selfPot ε p x) / ε.1) := by
    have e2 : ∀ y, Real.exp (-‖x - y‖ ^ 2 / (2 * ε.1)) * s y = Real.exp (-(‖x‖ ^ 2 / 2 - selfPot ε p x) / ε.1) * Real.exp (-rowW ε p U x y) := fun y => by
      rw [hs, exp_neg_rowW, kern]
      simp only [← Real.exp_add]
      rw [norm_sub_sq_real]; congr 1; field_simp; ring
    rw [hA]
    simp only [e2]
    rw [integral_const_mul, h3, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, hs]; simp only [← Real.exp_add]; congr 1; ring
  · rw [h3, div_one, e1, hs, exp_neg_rowW, kern, div_eq_iff (Real.exp_pos _).ne']
    simp only [← Real.exp_add]
    rw [real_inner_self_eq_norm_sq]; congr 1; field_simp; ring
  · exact (target_density_le hm (by positivity) (h1.of_le (by exact WithTop.coe_le_coe.2 le_top)) h4 h5 hy).2 x
/-- **l. 5196**, the last inequality -/
theorem exists_diagonal_decay (hm : 0 < m) (hmL : m < L) (hU : IsPotential m L p U) :
    ∃ C > 0, ∃ c > 0, ∀ x, Real.exp (-rowW ε p U x x) ≤ C * Real.exp (-c * ‖x‖ ^ 2) := by
  simp only [exp_neg_rowW]; exact exists_kern_diag_le hm hmL hU

theorem exists_poly_le (N : ℕ) {c : ℝ} (hc : 0 < c) : ∃ K : ℝ, 0 < K ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (1 + a + b) ^ N ≤ K * Real.exp (c * (a ^ 2 + b ^ 2)) := by
  refine ⟨N.factorial / (c / 3) ^ N * Real.exp c, by positivity, fun a b ha hb => ?_⟩
  have h1 : (1 + a + b) ^ N ≤ ((1 + a + b) ^ 2) ^ N := pow_le_pow_left₀ (by positivity) (by nlinarith) N
  have h2 := Real.pow_div_factorial_le_exp (c / 3 * (1 + a + b) ^ 2) (by positivity) N
  have h3 : Real.exp (c / 3 * (1 + a + b) ^ 2) ≤ Real.exp c * Real.exp (c * (a ^ 2 + b ^ 2)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [sq_nonneg (1 - a), sq_nonneg (1 - b), sq_nonneg (a - b)]
  rw [div_le_iff₀ (by positivity), mul_pow] at h2
  refine h1.trans ?_
  rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm (((1 + a + b) ^ 2) ^ N)]
  exact h2.trans ((mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq (by ring))

/-- **l. 5198–5200**: the kernel of `P` after conjugation by `√p` -/
theorem conjugated_kernel (hm : 0 < m) (hmL : m < L) (hU : IsPotential m L p U) {s A₀ : V → ℝ}
    (hs : s = fun y => Real.exp ((‖y‖ ^ 2 / 2 - selfPot ε p y) / ε.1) * Real.exp (-U y)) (hA : A₀ = fun x => ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * ε.1)) * s y) :
    (∀ x y, √(Real.exp (-U x)) * kern ε p x y * √(Real.exp (-U y)) = Real.exp (-‖x - y‖ ^ 2 / (2 * ε.1)) * √(s x * s y / (A₀ x * A₀ y))) ∧
      ∀ N : ℕ, MemLp (fun z : V × V => (1 + ‖z.1‖ + ‖z.2‖) ^ N * (√(Real.exp (-U z.1)) * kern ε p z.1 z.2 * √(Real.exp (-U z.2)))) 2 (volume.prod volume) := by
  have hε := ε.2
  have hUc := hU.continuous
  have hL := hm.trans hmL
  have hD : ∀ x, s x / A₀ x = Real.exp (-rowW ε p U x x) := fun x => by
    obtain ⟨y₀, hy, -⟩ := (rowW_minimiser (ε := ε) hm hU x).1
    rw [(diagonal_le hm hL hU hy hs hA).2.1, (rowW_spec hm hU x).2.2.1, div_one]
  have e1 : ∀ x y, √(Real.exp (-U x)) * kern ε p x y * √(Real.exp (-U y)) = Real.exp (-‖x - y‖ ^ 2 / (2 * ε.1)) *
      √(Real.exp (-rowW ε p U x x) * Real.exp (-rowW ε p U y y)) := fun x y => by
    have q : ∀ t : ℝ, √(Real.exp t) = Real.exp (t / 2) := fun t => (Real.exp_half t).symm
    rw [← Real.exp_add, q, q, q, kern, rowW, rowW]
    simp only [← Real.exp_add]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_sub_sq_real]; congr 1; field_simp; ring
  refine ⟨fun x y => by rw [e1, ← hD, ← hD, div_mul_div_comm], fun N => ?_⟩
  obtain ⟨C, hC, c, hc, h⟩ := exists_diagonal_decay (ε := ε) hm hmL hU
  obtain ⟨K, hK, hP⟩ := exists_poly_le N (by positivity : 0 < c / 4)
  have hg : MemLp (fun z : V × V => Real.exp (-(c / 4) * ‖z.1‖ ^ 2) * Real.exp (-(c / 4) * ‖z.2‖ ^ 2)) 2 (volume.prod volume) := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
    have h1 := integrable_exp_neg_mul_sq_norm (V := V) (half_pos hc)
    refine (h1.mul_prod h1).congr (ae_of_all _ fun z => ?_)
    simp only [mul_pow, ← Real.exp_natCast_mul]
    congr 2 <;> · push_cast; ring
  refine (hg.const_mul (K * C)).of_le (by fun_prop) (ae_of_all _ fun z => ?_)
  rw [e1, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have h1 : Real.exp (-‖z.1 - z.2‖ ^ 2 / (2 * ε.1)) ≤ 1 := Real.exp_le_one_iff.2 (by rw [neg_div]; exact neg_nonpos.2 (by positivity))
  have h2 : √(Real.exp (-rowW ε p U z.1 z.1) * Real.exp (-rowW ε p U z.2 z.2)) ≤ C * (Real.exp (-(c / 2) * ‖z.1‖ ^ 2) * Real.exp (-(c / 2) * ‖z.2‖ ^ 2)) := by
    rw [Real.sqrt_le_left (by positivity)]
    refine (mul_le_mul (h z.1) (h z.2) (Real.exp_pos _).le (by positivity)).trans_eq ?_
    simp only [mul_pow, ← Real.exp_natCast_mul]
    rw [show ∀ a b : ℝ, C * a * (C * b) = C ^ 2 * (a * b) by intros; ring]
    congr 3 <;> · push_cast; ring
  have h3 := hP ‖z.1‖ ‖z.2‖ (norm_nonneg _) (norm_nonneg _)
  calc _ ≤ K * Real.exp (c / 4 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) * (1 * (C * (Real.exp (-(c / 2) * ‖z.1‖ ^ 2) * Real.exp (-(c / 2) * ‖z.2‖ ^ 2)))) := by gcongr
    _ = K * C * (Real.exp (c / 4 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) * (Real.exp (-(c / 2) * ‖z.1‖ ^ 2) * Real.exp (-(c / 2) * ‖z.2‖ ^ 2))) := by ring
    _ = _ := by simp only [← Real.exp_add]; congr 2; ring
end SGF.Lin
