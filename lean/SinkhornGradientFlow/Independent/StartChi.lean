module

public import SinkhornGradientFlow.Independent.StartTextDefs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-! # The truncation `v̂` of the profile (lines 17306 to 17334) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.StartText

variable {ι : Type} [Fintype ι]

/-- the radial profile of the truncation -/
def chiH (s : ℝ) : ℝ := Real.smoothTransition (4 * (1 - s) / 3)

lemma contDiff_chiH : ContDiff ℝ 2 chiH := by
  have h : ContDiff ℝ 2 fun s : ℝ => 4 * (1 - s) / 3 := by fun_prop
  exact (Real.smoothTransition.contDiff (n := 2)).comp h

lemma continuous_chiH : Continuous chiH := contDiff_chiH.continuous

lemma continuous_deriv_chiH : Continuous (deriv chiH) := contDiff_chiH.continuous_deriv one_le_two

lemma chiH_nonneg (s : ℝ) : 0 ≤ chiH s := Real.smoothTransition.nonneg _

lemma chiH_le_one (s : ℝ) : chiH s ≤ 1 := Real.smoothTransition.le_one _

lemma chiH_one {s : ℝ} (h : s ≤ 1 / 4) : chiH s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma chiH_zero {s : ℝ} (h : 1 ≤ s) : chiH s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma deriv_chiH_low {s : ℝ} (h : s ≤ 1 / 4) : deriv chiH s = 0 := by
  have d := (contDiff_chiH.differentiable two_ne_zero s).hasDerivAt
  have l : HasDerivWithinAt chiH 0 (Iic s) s :=
    (hasDerivWithinAt_const s (Iic s) (1 : ℝ)).congr (fun x hx => chiH_one (le_trans hx h)) (chiH_one h)
  exact (uniqueDiffWithinAt_Iic s).eq_deriv _ d.hasDerivWithinAt l

lemma deriv_chiH_high {s : ℝ} (h : 1 ≤ s) : deriv chiH s = 0 := by
  have d := (contDiff_chiH.differentiable two_ne_zero s).hasDerivAt
  have l : HasDerivWithinAt chiH 0 (Ici s) s :=
    (hasDerivWithinAt_const s (Ici s) (0 : ℝ)).congr (fun x hx => chiH_zero (le_trans h hx)) (chiH_zero h)
  exact (uniqueDiffWithinAt_Ici s).eq_deriv _ d.hasDerivWithinAt l

lemma exists_deriv_chiH_bound : ∃ H : ℝ, 0 ≤ H ∧ ∀ s, 0 ≤ s → |deriv chiH s| ≤ H := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    continuous_deriv_chiH.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun s s0 => ?_⟩
  rcases le_or_gt s 1 with h | h
  · rw [← Real.norm_eq_abs]
    exact (hC s ⟨s0, h⟩).trans (le_max_left _ _)
  · rw [deriv_chiH_high h.le, abs_zero]
    exact le_max_right _ _

/-- the truncation map -/
def chi (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := chiH (‖z‖ ^ 2) • z

/-- its derivative -/
def chiD (z y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  chiH (‖z‖ ^ 2) • y + (2 * deriv chiH (‖z‖ ^ 2) * ⟪z, y⟫) • z

lemma continuous_chi : Continuous (chi (ι := ι)) := by
  unfold chi
  exact (continuous_chiH.comp (continuous_norm.pow 2)).smul continuous_id

lemma norm_chi_le (z : EuclideanSpace ℝ ι) : ‖chi z‖ ≤ 1 := by
  unfold chi
  rw [norm_smul, Real.norm_of_nonneg (chiH_nonneg _)]
  rcases le_or_gt ‖z‖ 1 with h | h
  · exact mul_le_one₀ (chiH_le_one _) (norm_nonneg _) h
  · rw [chiH_zero (one_le_pow₀ h.le), zero_mul]
    exact zero_le_one

lemma chi_small {z : EuclideanSpace ℝ ι} (h : ‖z‖ ≤ 1 / 2) : chi z = z ∧ ∀ y, chiD z y = y := by
  have q : ‖z‖ ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ (norm_nonneg z) h 2
    norm_num at this ⊢
    exact this
  refine ⟨?_, fun y => ?_⟩
  · unfold chi
    rw [chiH_one q, one_smul]
  · unfold chiD
    rw [chiH_one q, deriv_chiH_low q, one_smul, mul_zero, zero_mul, zero_smul, add_zero]

lemma norm_chi_sub_le {H : ℝ} (H0 : 0 ≤ H) (hH : ∀ s, 0 ≤ s → |deriv chiH s| ≤ H) (z : EuclideanSpace ℝ ι) :
    ‖chi z - chiD z z‖ ≤ 2 * H := by
  have e : chi z - chiD z z = -((2 * deriv chiH (‖z‖ ^ 2) * ‖z‖ ^ 2) • z) := by
    unfold chi chiD
    rw [real_inner_self_eq_norm_sq]
    abel
  rw [e, norm_neg, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg ‖z‖)]
  rcases le_or_gt ‖z‖ 1 with h | h
  · have a := hH (‖z‖ ^ 2) (sq_nonneg _)
    have b : ‖z‖ ^ 2 * ‖z‖ ≤ 1 :=
      mul_le_one₀ (pow_le_one₀ (norm_nonneg _) h) (norm_nonneg _) h
    rw [mul_assoc]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left a two_pos.le) b (by positivity) (mul_nonneg two_pos.le H0)).trans
      (mul_one _).le
  · rw [deriv_chiH_high (one_le_pow₀ h.le), abs_zero, mul_zero, zero_mul, zero_mul]
    exact mul_nonneg two_pos.le H0

lemma norm_chiD_le {H : ℝ} (H0 : 0 ≤ H) (hH : ∀ s, 0 ≤ s → |deriv chiH s| ≤ H) (z y : EuclideanSpace ℝ ι) :
    ‖chiD z y‖ ≤ (1 + 2 * H) * ‖y‖ := by
  unfold chiD
  rw [add_mul, one_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg (chiH_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (chiH_le_one _)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
  rcases le_or_gt ‖z‖ 1 with h | h
  · have a := hH (‖z‖ ^ 2) (sq_nonneg _)
    have b := abs_real_inner_le_norm z y
    have c : |⟪z, y⟫| * ‖z‖ ≤ ‖y‖ := by
      refine (mul_le_mul_of_nonneg_right b (norm_nonneg _)).trans ?_
      have q : ‖z‖ * ‖z‖ ≤ 1 := mul_le_one₀ h (norm_nonneg _) h
      have := mul_le_of_le_one_left (norm_nonneg y) q
      linarith
    rw [mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left a two_pos.le) c (by positivity) (mul_nonneg two_pos.le H0)
  · rw [deriv_chiH_high (one_le_pow₀ h.le), abs_zero, mul_zero, zero_mul, zero_mul]
    exact mul_nonneg (mul_nonneg two_pos.le H0) (norm_nonneg _)

lemma hasDerivAt_chi {z : ℝ → EuclideanSpace ℝ ι} {z' : EuclideanSpace ℝ ι} {τ : ℝ} (h : HasDerivAt z z' τ) :
    HasDerivAt (fun s => chi (z s)) (chiD (z τ) z') τ := by
  have n := h.norm_sq
  have c : HasDerivAt (fun s => chiH (‖z s‖ ^ 2)) (deriv chiH (‖z τ‖ ^ 2) * (2 * ⟪z τ, z'⟫)) τ :=
    (contDiff_chiH.differentiable two_ne_zero _).hasDerivAt.comp τ n
  refine (c.smul h).congr_deriv ?_
  unfold chiD
  congr 2
  ring

/-! ### the logarithm of `ℓ` -/

lemma ell_eq {B α T τ : ℝ} :
    ell B α T τ = α * Real.exp (-0.99 * T) * Real.exp (0.99 * τ + min 0 ((2 * B ^ 2 - 0.99) * τ)) := by
  unfold ell
  have m : min 1 (Real.exp ((2 * B ^ 2 - 0.99) * τ)) = Real.exp (min 0 ((2 * B ^ 2 - 0.99) * τ)) := by
    rw [Real.exp_monotone.map_min, Real.exp_zero]
  rw [m, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

lemma ell_pos {B α T τ : ℝ} (α0 : 0 < α) : 0 < ell B α T τ := by
  rw [ell_eq]
  positivity

/-- the logarithmic derivative of `ℓ` -/
def ellRate (B τ : ℝ) : ℝ := if τ < 0 then 2 * B ^ 2 else 0.99

lemma measurable_ellRate (B : ℝ) : Measurable (ellRate B) :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

lemma continuous_ell (B α T : ℝ) : Continuous fun τ => ell B α T τ := by
  unfold ell
  fun_prop

lemma hasDerivAt_ell_rpow {B α T τ β : ℝ} (hB1 : 1 < B ^ 2) (α0 : 0 < α) (τ0 : τ ≠ 0) :
    HasDerivAt (fun s => ell B α T s ^ β) (β * ellRate B τ * ell B α T τ ^ β) τ := by
  have B99 : 0 ≤ 2 * B ^ 2 - 0.99 := by
    norm_num
    linarith
  set k : ℝ := ellRate B τ with hk
  set c : ℝ := α * Real.exp (-0.99 * T) with hc
  have near : (fun s => ell B α T s) =ᶠ[𝓝 τ] fun s => c * Real.exp (k * s) := by
    rcases lt_or_gt_of_ne τ0 with h | h
    · have kk : k = 2 * B ^ 2 := ite_eq_left h
      filter_upwards [Iio_mem_nhds h] with s (hs : s < 0)
      rw [ell_eq, min_eq_right (mul_nonpos_of_nonneg_of_nonpos B99 hs.le), kk, hc]
      congr 2
      ring
    · have kk : k = 0.99 := ite_eq_right (not_lt.2 h.le)
      filter_upwards [Ioi_mem_nhds h] with s (hs : 0 < s)
      rw [ell_eq, min_eq_left (mul_nonneg B99 hs.le), add_zero, kk, hc]
  have d : HasDerivAt (fun s => c * Real.exp (k * s)) (k * (c * Real.exp (k * τ))) τ := by
    refine ((((hasDerivAt_id τ).const_mul k).exp).const_mul c).congr_deriv ?_
    simp only [id]
    ring
  have v : ell B α T τ = c * Real.exp (k * τ) := near.self_of_nhds
  have e := (d.congr_of_eventuallyEq near).rpow_const (p := β) (.inl (ell_pos α0).ne')
  refine e.congr_deriv ?_
  have q : ell B α T τ ≠ 0 := (ell_pos α0).ne'
  rw [← v, Real.rpow_sub_one q]
  field_simp

end SGF.StartText
