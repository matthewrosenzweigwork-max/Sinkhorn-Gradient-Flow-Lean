module

public import SinkhornGradientFlow.Independent.StartRowMeans
public import SinkhornGradientFlow.Independent.StartPlanA
public import SinkhornGradientFlow.Independent.StartPerturbB
public import SinkhornGradientFlow.Flow.LabelPlan
public import SinkhornGradientFlow.Plans.DualPair

/-! # Proof of Lemma C.10: two probability densities (lines 17131 to 17149) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.CodeArr InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.StartText

/-- `(√a - √b)² ≤ (a - b)(log a - log b)/4` in the form used below -/
lemma four_sq_le_mul_log {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    4 * (p - q) ^ 2 ≤ (p ^ 2 - q ^ 2) * (Real.log (p ^ 2) - Real.log (q ^ 2)) := by
  wlog h : q ≤ p generalizing p q with H
  · have := H hq hp (le_of_not_ge h)
    linarith only [this, show 4 * (p - q) ^ 2 = 4 * (q - p) ^ 2 by ring,
      show (p ^ 2 - q ^ 2) * (Real.log (p ^ 2) - Real.log (q ^ 2))
        = (q ^ 2 - p ^ 2) * (Real.log (q ^ 2) - Real.log (p ^ 2)) by ring]
  have x0 : 0 ≤ p / q - 1 := by
    rw [sub_nonneg, one_le_div hq]
    exact h
  have l := Real.le_log_one_add_of_nonneg x0
  rw [add_sub_cancel, Real.log_div hp.ne' hq.ne'] at l
  have e : 2 * (p / q - 1) / (p / q - 1 + 2) = 2 * (p - q) / (p + q) := by
    field_simp
    ring
  rw [e, div_le_iff₀ (add_pos hp hq)] at l
  rw [Real.log_pow, Real.log_pow]
  have := mul_le_mul_of_nonneg_left l (show 0 ≤ 2 * (p - q) by linarith)
  push_cast
  linear_combination this

lemma abs_sub_le_mul_log {a b l : ℝ} (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) :
    |a - b| ≤ l / 8 * ((a - b) * (Real.log a - Real.log b)) + (a + b) / l := by
  have e1 : √a ^ 2 = a := Real.sq_sqrt ha.le
  have e2 : √b ^ 2 = b := Real.sq_sqrt hb.le
  have k := four_sq_le_mul_log (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hb)
  rw [e1, e2] at k
  have c : |a - b| = |√a - √b| * (√a + √b) := by
    have q : a - b = (√a - √b) * (√a + √b) := by linear_combination -e1 + e2
    rw [q, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
  have s : (√a + √b) ^ 2 ≤ 2 * (a + b) := by
    linarith only [sq_nonneg (√a - √b), e1, e2,
      show (√a + √b) ^ 2 = 2 * √a ^ 2 + 2 * √b ^ 2 - (√a - √b) ^ 2 by ring]
  have y : |a - b| ≤ l / 2 * (√a - √b) ^ 2 + (√a + √b) ^ 2 / (2 * l) := by
    rw [c, ← sq_abs (√a - √b)]
    have z := sq_nonneg (l * |√a - √b| - (√a + √b))
    have d : 0 ≤ (l * |√a - √b| - (√a + √b)) ^ 2 / (2 * l) := div_nonneg z (by linarith)
    have w : (l * |√a - √b| - (√a + √b)) ^ 2 / (2 * l)
        = l / 2 * |√a - √b| ^ 2 + (√a + √b) ^ 2 / (2 * l) - |√a - √b| * (√a + √b) := by
      field_simp
      ring
    linarith
  refine y.trans (add_le_add ?_ ?_)
  · have := mul_le_mul_of_nonneg_left k (show 0 ≤ l / 8 by linarith)
    linarith
  · rw [div_le_div_iff₀ (by linarith) hl]
    have := mul_le_mul_of_nonneg_right s hl.le
    linarith

/-- the `L¹` distance of two probability densities against their symmetrised entropy -/
lemma integral_abs_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b : α → ℝ} (ha : ∀ x, 0 < a x)
    (hb : ∀ x, 0 < b x) (ia : Integrable a μ) (ib : Integrable b μ) (ma : ∫ x, a x ∂μ = 1) (mb : ∫ x, b x ∂μ = 1)
    (iD : Integrable (fun x => (a x - b x) * (Real.log (a x) - Real.log (b x))) μ) {l : ℝ} (hl : 0 < l) :
    ∫ x, |a x - b x| ∂μ ≤ l / 8 * ∫ x, (a x - b x) * (Real.log (a x) - Real.log (b x)) ∂μ + 2 / l := by
  have i1 : Integrable (fun x => l / 8 * ((a x - b x) * (Real.log (a x) - Real.log (b x)))) μ := iD.const_mul _
  have i2 : Integrable (fun x => (a x + b x) / l) μ := (ia.add ib).div_const l
  have i3 : Integrable (fun x => |a x - b x|) μ := (ia.sub ib).abs
  have i4 : Integrable (fun x => l / 8 * ((a x - b x) * (Real.log (a x) - Real.log (b x))) + (a x + b x) / l) μ :=
    i1.add i2
  refine (integral_mono i3 i4 fun x => abs_sub_le_mul_log (ha x) (hb x) hl).trans_eq ?_
  rw [integral_add i1 i2, integral_const_mul, integral_div, integral_add ia ib, ma, mb, one_add_one_eq_two]

/-- hence `(∫|a - b|)² ≤ D` -/
lemma sq_integral_abs_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b : α → ℝ} (ha : ∀ x, 0 < a x)
    (hb : ∀ x, 0 < b x) (ia : Integrable a μ) (ib : Integrable b μ) (ma : ∫ x, a x ∂μ = 1) (mb : ∫ x, b x ∂μ = 1)
    (iD : Integrable (fun x => (a x - b x) * (Real.log (a x) - Real.log (b x))) μ) :
    (∫ x, |a x - b x| ∂μ) ^ 2 ≤ ∫ x, (a x - b x) * (Real.log (a x) - Real.log (b x)) ∂μ := by
  set T := ∫ x, |a x - b x| ∂μ with hT
  set D := ∫ x, (a x - b x) * (Real.log (a x) - Real.log (b x)) ∂μ with hD
  have T0 : 0 ≤ T := integral_nonneg fun _ => abs_nonneg _
  have D0 : 0 ≤ D := integral_nonneg fun x => by
    have k := four_sq_le_mul_log (Real.sqrt_pos.2 (ha x)) (Real.sqrt_pos.2 (hb x))
    rw [Real.sq_sqrt (ha x).le, Real.sq_sqrt (hb x).le] at k
    exact le_trans (by positivity) k
  rcases T0.eq_or_lt with h | h
  · rw [← h]
    simpa using D0
  have l := integral_abs_sub_le ha hb ia ib ma mb iD (l := 4 / T) (by positivity)
  rw [← hT, ← hD] at l
  have e : 4 / T / 8 * D + 2 / (4 / T) = D / (2 * T) + T / 2 := by
    field_simp
    ring
  rw [e] at l
  have q : T / 2 ≤ D / (2 * T) := by linarith
  rw [le_div_iff₀ (by positivity)] at q
  nlinarith only [q]

end SGF.StartText
