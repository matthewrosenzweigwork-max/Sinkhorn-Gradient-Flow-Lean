module

public import SinkhornGradientFlow.Independent.StartTextDefs
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Proof of Lemma C.10: the correlation function (line 16969) -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace

noncomputable section

namespace SGF.StartText

/-! ### the correlation function -/

lemma corr_den (x : ℝ) : 0 < 1 + √(1 + 4 * x ^ 2) := add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)

lemma two_abs_le_sqrt (x : ℝ) : 2 * |x| ≤ √(1 + 4 * x ^ 2) := by
  refine (Real.sqrt_sq (mul_nonneg zero_le_two (abs_nonneg x))).symm.le.trans (Real.sqrt_le_sqrt ?_)
  rw [mul_pow, sq_abs]
  linarith

lemma corrF_mem (x : ℝ) : corrF x ∈ Ioo (-1 : ℝ) 1 := by
  have h : |corrF x| < 1 := by
    unfold corrF
    rw [abs_div, abs_of_pos (corr_den x), div_lt_one (corr_den x), abs_mul, abs_two]
    exact (two_abs_le_sqrt x).trans_lt (lt_one_add _)
  exact abs_lt.1 h

lemma corrF_quad (x : ℝ) : x * corrF x ^ 2 + corrF x - x = 0 := by
  have s : √(1 + 4 * x ^ 2) ^ 2 = 1 + 4 * x ^ 2 := Real.sq_sqrt (by positivity)
  have d := (corr_den x).ne'
  unfold corrF
  field_simp
  linear_combination (norm := ring_nf) (-x) * s

lemma corrF_eq (x : ℝ) : corrF x / (1 - corrF x ^ 2) = x := by
  have m := corrF_mem x
  have p : 0 < 1 - corrF x ^ 2 := by nlinarith only [m.1, m.2]
  rw [div_eq_iff p.ne']
  linear_combination corrF_quad x

lemma ratio_mono {a b : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (hb : b ∈ Ioo (-1 : ℝ) 1) (h : a ≤ b) :
    a / (1 - a ^ 2) ≤ b / (1 - b ^ 2) := by
  have pa : 0 < 1 - a ^ 2 := by nlinarith only [ha.1, ha.2]
  have pb : 0 < 1 - b ^ 2 := by nlinarith only [hb.1, hb.2]
  have ab : 0 < 1 + a * b := by
    nlinarith only [mul_pos (sub_pos.2 ha.2) (sub_pos.2 hb.2), mul_pos (neg_lt_iff_pos_add'.1 ha.1)
      (neg_lt_iff_pos_add'.1 hb.1)]
  rw [div_le_div_iff₀ pa pb]
  nlinarith only [mul_nonneg (sub_nonneg.2 h) ab.le]

lemma corrF_strictMono : StrictMono corrF := by
  intro x y h
  by_contra c
  have := ratio_mono (corrF_mem y) (corrF_mem x) (not_lt.1 c)
  rw [corrF_eq, corrF_eq] at this
  exact absurd h (not_lt.2 this)

lemma corrF_zero : corrF 0 = 0 := by simp [corrF]

lemma corrF_pos {x : ℝ} (h : 0 < x) : 0 < corrF x := corrF_zero ▸ corrF_strictMono h

lemma corrF_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ corrF x := corrF_zero ▸ corrF_strictMono.monotone h

lemma corrF_le {x : ℝ} (h : 0 ≤ x) : corrF x ≤ x := by
  have q := corrF_quad x
  nlinarith only [q, mul_nonneg h (sq_nonneg (corrF x))]

lemma corrF_ge {x : ℝ} (h : 0 ≤ x) : x / (1 + x) ≤ corrF x := by
  have s : √(1 + 4 * x ^ 2) ≤ 1 + 2 * x := by
    refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by linarith))
    nlinarith only [h]
  unfold corrF
  rw [div_le_div_iff₀ (by linarith) (corr_den x)]
  nlinarith only [mul_le_mul_of_nonneg_left s h]

lemma sub_corrF_le {x : ℝ} (h : 0 ≤ x) : x - corrF x ≤ x ^ 3 := by
  have q := corrF_quad x
  have a := pow_le_pow_left₀ (corrF_nonneg h) (corrF_le h) 2
  nlinarith only [q, mul_le_mul_of_nonneg_left a h]

lemma contDiff_corrF : ContDiff ℝ ∞ corrF := by
  unfold corrF
  refine (contDiff_const.mul contDiff_id).div (contDiff_const.add ?_) fun x => (corr_den x).ne'
  exact (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).sqrt fun x => by positivity

/-! ### the scalar equation -/

/-- the field `t⁻¹(B c - w d)`, `c = f(twB)`, `d = f(tw²)` -/
def scF (B t w : ℝ) : ℝ := t⁻¹ * (B * corrF (t * w * B) - w * corrF (t * w ^ 2))

lemma contDiff_scF (B t : ℝ) : ContDiff ℝ 1 (scF B t) := by
  have c : ContDiff ℝ 1 corrF := contDiff_corrF.of_le (by exact_mod_cast le_top)
  unfold scF
  refine contDiff_const.mul ((contDiff_const.mul (c.comp ?_)).sub (contDiff_id.mul (c.comp ?_)))
  · exact (contDiff_const.mul contDiff_id).mul contDiff_const
  · exact contDiff_const.mul (contDiff_id.pow 2)

lemma scF_zero (B t : ℝ) : scF B t 0 = 0 := by simp [scF, corrF_zero]

lemma scF_top (B t : ℝ) : scF B t B = 0 := by
  unfold scF
  rw [show t * B * B = t * B ^ 2 by ring]
  ring

lemma corr_lt {B t w : ℝ} (_hB : 0 < B) (ht : 0 < t) (hw : w ∈ Ioo 0 B) :
    0 < corrF (t * w ^ 2) ∧ corrF (t * w ^ 2) < corrF (t * w * B) := by
  refine ⟨corrF_pos (mul_pos ht (pow_pos hw.1 2)), corrF_strictMono ?_⟩
  have := mul_lt_mul_of_pos_left hw.2 (mul_pos ht hw.1)
  nlinarith only [this]

lemma scF_pos {B t w : ℝ} (hB : 0 < B) (ht : 0 < t) (hw : w ∈ Ioo 0 B) : 0 < scF B t w := by
  obtain ⟨a, b⟩ := corr_lt hB ht hw
  refine mul_pos (inv_pos.2 ht) (sub_pos.2 ?_)
  exact (mul_lt_mul_of_pos_left b hw.1).trans (mul_lt_mul_of_pos_right hw.2 (a.trans b))

end SGF.StartText
