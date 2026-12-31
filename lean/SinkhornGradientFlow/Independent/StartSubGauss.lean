module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Convex.Integral

/-! # Proof of Lemma C.10: a square exponential moment gives sub-Gaussian centred moments
(lines 17097 to 17109) -/

public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

noncomputable section

namespace SGF.StartText

lemma exp_le_add_exp_sq (x : ℝ) : exp x ≤ x + exp (x ^ 2) := by
  have q := add_one_le_exp (x ^ 2)
  rcases le_or_gt |x| 1 with h | h
  · have a := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le h)
    linarith
  rcases le_or_gt 0 x with p | p
  · rw [abs_of_nonneg p] at h
    have : x ≤ x ^ 2 := by nlinarith only [h]
    linarith [exp_le_exp.2 this]
  · rw [abs_of_neg p] at h
    have a : exp x ≤ 1 := by
      rw [← exp_zero]
      exact exp_le_exp.2 p.le
    have : 1 ≤ x + x ^ 2 + 1 := by nlinarith only [h]
    linarith

/-- `E e^{α X²} ≤ K` gives `E e^{a (X - E X)} ≤ e^{C a²}` -/
lemma mgf_of_exp_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (mX : Measurable X) {α K : ℝ} (α0 : 0 < α) (K1 : 1 ≤ K) (i : Integrable (fun w => exp (α * X w ^ 2)) μ)
    (h : ∫ w, exp (α * X w ^ 2) ∂μ ≤ K) (a : ℝ) :
    Integrable (fun w => exp (a * (X w - ∫ z, X z ∂μ))) μ ∧
      ∫ w, exp (a * (X w - ∫ z, X z ∂μ)) ∂μ ≤ exp ((1 + 4 * log K + 2 * K) / α * a ^ 2) := by
  have i2 : Integrable (fun w => X w ^ 2) μ := by
    refine (i.div_const α).mono' (mX.pow_const 2).aestronglyMeasurable (.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), le_div_iff₀ α0, mul_comm]
    have := add_one_le_exp (α * X w ^ 2)
    linarith
  have iX : Integrable X μ :=
    ((memLp_two_iff_integrable_sq mX.aestronglyMeasurable).2 i2).integrable one_le_two
  set m := ∫ z, X z ∂μ with hm
  have m2 : α * m ^ 2 ≤ K := by
    have j : m ^ 2 ≤ ∫ w, X w ^ 2 ∂μ := by
      have v := variance_nonneg X μ
      rw [variance_eq_sub ((memLp_two_iff_integrable_sq mX.aestronglyMeasurable).2 i2)] at v
      simp only [Pi.pow_apply] at v
      linarith
    have k : ∫ w, α * X w ^ 2 ∂μ ≤ ∫ w, exp (α * X w ^ 2) ∂μ :=
      integral_mono (i2.const_mul _) i fun w => by
        have := add_one_le_exp (α * X w ^ 2)
        linarith
    rw [integral_const_mul] at k
    exact (mul_le_mul_of_nonneg_left j α0.le).trans (k.trans h)
  set Y : Ω → ℝ := fun w => X w - m with hY
  have mY : Measurable Y := mX.sub_const m
  have intY : ∫ w, Y w ∂μ = 0 := by
    rw [hY, integral_sub iX (integrable_const _), integral_const, probReal_univ, one_smul, ← hm, sub_self]
  set K' : ℝ := exp (K / 2) * K with hK'
  have K'1 : 1 ≤ K' := one_le_mul_of_one_le_of_one_le (one_le_exp (by linarith)) K1
  have ptY : ∀ w, exp (α / 4 * Y w ^ 2) ≤ exp (K / 2) * exp (α * X w ^ 2) := fun w => by
    rw [← exp_add]
    refine exp_le_exp.2 ?_
    have s : Y w ^ 2 ≤ 2 * X w ^ 2 + 2 * m ^ 2 := by
      rw [hY]
      nlinarith only [sq_nonneg (X w + m)]
    have t := mul_le_mul_of_nonneg_left s (show 0 ≤ α / 4 by positivity)
    have p : 0 ≤ α * X w ^ 2 := mul_nonneg α0.le (sq_nonneg _)
    linarith
  have mE : ∀ b : ℝ, AEStronglyMeasurable (fun w => exp (b * Y w ^ 2)) μ := fun b =>
    (((mY.pow_const 2).const_mul b).exp).aestronglyMeasurable
  have iY : Integrable (fun w => exp (α / 4 * Y w ^ 2)) μ :=
    (i.const_mul (exp (K / 2))).mono' (mE _) (.of_forall fun w => by
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact ptY w)
  have EY : ∫ w, exp (α / 4 * Y w ^ 2) ∂μ ≤ K' := by
    refine (integral_mono iY (i.const_mul _) ptY).trans ?_
    rw [integral_const_mul, hK']
    exact mul_le_mul_of_nonneg_left h (exp_pos _).le
  have lK : log K' = K / 2 + log K := by
    rw [hK', log_mul (exp_pos _).ne' (by linarith : K ≠ 0), log_exp]
  have lK0 : 0 ≤ log K' := log_nonneg K'1
  have lKK : 0 ≤ log K := log_nonneg K1
  have big : 4 * log K' ≤ 1 + 4 * log K + 2 * K - 1 := by rw [lK]; linarith
  have iE : Integrable (fun w => exp (a * Y w)) μ := by
    refine (iY.const_mul (exp (a ^ 2 / α))).mono' ((mY.const_mul a).exp).aestronglyMeasurable
      (.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le, ← exp_add]
    refine exp_le_exp.2 ?_
    have s := sq_nonneg (α * Y w / 2 - a)
    have e : a ^ 2 / α + α / 4 * Y w ^ 2 - a * Y w = (α * Y w / 2 - a) ^ 2 / α := by
      field_simp
      ring
    have := div_nonneg s α0.le
    linarith
  refine ⟨iE, ?_⟩
  rcases le_or_gt (a ^ 2) (α / 4) with small | large
  · set p : ℝ := 4 * a ^ 2 / α with hp
    have p0 : 0 ≤ p := by positivity
    have p1 : p ≤ 1 := by
      rw [hp, div_le_one α0]
      linarith
    have ep : ∀ w, exp (a ^ 2 * Y w ^ 2) = exp (α / 4 * Y w ^ 2) ^ p := fun w => by
      rw [← exp_mul]
      congr 1
      rw [hp]
      field_simp
    have ie2 : Integrable (fun w => exp (a ^ 2 * Y w ^ 2)) μ :=
      iY.mono' (mE _) (.of_forall fun w => by
        rw [Real.norm_of_nonneg (exp_pos _).le]
        exact exp_le_exp.2 (mul_le_mul_of_nonneg_right small (sq_nonneg _)))
    have J : ∫ w, exp (a ^ 2 * Y w ^ 2) ∂μ ≤ K' ^ p := by
      have j := (Real.concaveOn_rpow p0 p1).le_map_integral (μ := μ) (f := fun w => exp (α / 4 * Y w ^ 2))
        (continuousOn_id.rpow_const fun _ _ => .inr p0) isClosed_Ici (.of_forall fun w => (exp_pos _).le) iY
        (ie2.congr (.of_forall ep))
      rw [integral_congr_ae (.of_forall ep)]
      refine j.trans (rpow_le_rpow (integral_nonneg fun _ => (exp_pos _).le) EY p0)
    have le : ∫ w, exp (a * Y w) ∂μ ≤ ∫ w, exp (a ^ 2 * Y w ^ 2) ∂μ := by
      have iY1 : Integrable Y μ := iX.sub (integrable_const _)
      have j1 : Integrable (fun w => a * Y w + exp (a ^ 2 * Y w ^ 2)) μ := (iY1.const_mul a).add ie2
      refine (integral_mono iE j1 fun w => ?_).trans_eq ?_
      · rw [← mul_pow]
        exact exp_le_add_exp_sq _
      · rw [integral_add (iY1.const_mul a) ie2, integral_const_mul, intY, mul_zero, zero_add]
    refine le.trans (J.trans ?_)
    rw [rpow_def_of_pos (by linarith)]
    refine exp_le_exp.2 ?_
    have e1 : log K' * p = 4 * log K' / α * a ^ 2 := by
      rw [hp]
      field_simp
    rw [e1]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) α0.le) (sq_nonneg _)
  · have le : ∫ w, exp (a * Y w) ∂μ ≤ exp (a ^ 2 / α) * K' := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left EY (exp_pos _).le)
      rw [← integral_const_mul]
      refine integral_mono iE (iY.const_mul _) fun w => ?_
      rw [← exp_add]
      refine exp_le_exp.2 ?_
      have s := sq_nonneg (α * Y w / 2 - a)
      have e : a ^ 2 / α + α / 4 * Y w ^ 2 - a * Y w = (α * Y w / 2 - a) ^ 2 / α := by
        field_simp
        ring
      have := div_nonneg s α0.le
      linarith
    refine le.trans ?_
    have e : exp (a ^ 2 / α) * K' = exp (a ^ 2 / α + log K') := by
      rw [exp_add, exp_log (by linarith)]
    rw [e]
    refine exp_le_exp.2 ?_
    have l : log K' ≤ 4 * log K' / α * a ^ 2 := by
      have q : 1 ≤ 4 * a ^ 2 / α := by
        rw [one_le_div α0]
        linarith
      have := le_mul_of_one_le_right lK0 q
      refine this.trans_eq ?_
      field_simp
    have r : (1 + 4 * log K') / α * a ^ 2 ≤ (1 + 4 * log K + 2 * K) / α * a ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) α0.le) (sq_nonneg _)
    refine le_trans ?_ r
    have e2 : (1 + 4 * log K') / α * a ^ 2 = a ^ 2 / α + 4 * log K' / α * a ^ 2 := by ring
    rw [e2]
    linarith

end SGF.StartText
