module

public import Mathlib.MeasureTheory.Function.L2Space
import SinkhornGradientFlow.Slow.Pairing

/-! # Proposition C.11: differences of powers in the mean (l. 18146–18153) -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace SGF.SlowText.Data

theorem abs_pow_sub_pow_le (x y : ℝ) (n : ℕ) : |x ^ (n + 1) - y ^ (n + 1)| ≤ (n + 1) * |x - y| * (|x| ^ n + |y| ^ n) := by
  have key : ∀ i ∈ Finset.range (n + 1), |x ^ i * y ^ (n - i)| ≤ |x| ^ n + |y| ^ n := fun i hi => by
    have hin : i ≤ n := Finset.mem_range_succ_iff.1 hi
    rw [abs_mul, abs_pow, abs_pow]
    rcases le_total |x| |y| with h | h
    · calc |x| ^ i * |y| ^ (n - i) ≤ |y| ^ i * |y| ^ (n - i) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h _) (by positivity)
        _ = |y| ^ n := by rw [← pow_add, Nat.add_sub_cancel' hin]
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
    · calc |x| ^ i * |y| ^ (n - i) ≤ |x| ^ i * |x| ^ (n - i) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h _) (by positivity)
        _ = |x| ^ n := by rw [← pow_add, Nat.add_sub_cancel' hin]
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
  have e : x ^ (n + 1) - y ^ (n + 1) = (∑ i ∈ Finset.range (n + 1), x ^ i * y ^ (n - i)) * (x - y) := by
    rw [← (Commute.all x y).geom_sum₂_mul (n + 1)]
    refine congrArg (· * (x - y)) (Finset.sum_congr rfl fun i _ => ?_)
    rw [show n + 1 - 1 - i = n - i by omega]
  rw [e, abs_mul]
  have h1 : |∑ i ∈ Finset.range (n + 1), x ^ i * y ^ (n - i)| ≤ (n + 1) * (|x| ^ n + |y| ^ n) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ key).trans_eq ?_)
    rw [Finset.card_range, nsmul_eq_mul]; push_cast; ring
  calc _ ≤ (n + 1) * (|x| ^ n + |y| ^ n) * |x - y| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = _ := by ring

/-- **l. 18146–18153**: differences of powers in the mean -/
theorem power_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A H Y : Ω → ℝ} {K : ℝ} {j : ℕ}
    (hj : 1 ≤ j) (hA : Measurable A) (hK : ∀ w, |A w| ≤ K) (hH : MemLp H (2 * j : ℕ) P) (hY : MemLp Y (2 * j : ℕ) P) :
    |∫ w, A w * (H w ^ j - Y w ^ j) ∂P| ≤ j * K * √(∫ w, (H w - Y w) ^ 2 ∂P) *
      (√(∫ w, |H w| ^ (2 * j - 2) ∂P) + √(∫ w, |Y w| ^ (2 * j - 2) ∂P)) := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  obtain ⟨w₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have K0 : 0 ≤ K := (abs_nonneg _).trans (hK w₀)
  have h2 : ((2 : ℕ) : ℝ≥0∞) ≤ ((2 * (n + 1) : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : 2 ≤ 2 * (n + 1))
  have hd : MemLp (fun w => H w - Y w) 2 P := (hH.sub hY).mono_exponent (by exact_mod_cast h2)
  have pw : ∀ {f : Ω → ℝ}, MemLp f (2 * (n + 1) : ℕ) P → AEStronglyMeasurable (fun w => |f w| ^ n) P ∧ Integrable (fun w => (|f w| ^ n) ^ 2) P ∧ ∫ w, (|f w| ^ n) ^ 2 ∂P = √(∫ w, |f w| ^ (2 * (n + 1) - 2) ∂P) ^ 2 := fun {f} hf => by
    have e : ∀ w, (|f w| ^ n) ^ 2 = |f w| ^ (2 * (n + 1) - 2) := fun w => by rw [← pow_mul]; congr 1; omega
    have hm : AEStronglyMeasurable (fun w => |f w| ^ n) P := (continuous_abs.comp_aestronglyMeasurable hf.aestronglyMeasurable).pow n
    refine ⟨hm, ?_, ?_⟩
    · simp only [e]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have : MemLp f ((2 * (n + 1) - 2 : ℕ) : ℝ≥0∞) P := hf.mono_exponent (by exact_mod_cast Nat.sub_le _ _)
        exact this.integrable_norm_pow (by omega)
    · simp only [e]
      exact (Real.sq_sqrt (integral_nonneg fun _ => by positivity)).symm
  obtain ⟨mH, iH, eH⟩ := pw hH
  obtain ⟨mY, iY, eY⟩ := pw hY
  have md : AEStronglyMeasurable (fun w => |H w - Y w|) P := continuous_abs.comp_aestronglyMeasurable hd.aestronglyMeasurable
  have id2 : Integrable (fun w => |H w - Y w| ^ 2) P := by simpa only [sq_abs] using hd.integrable_sq
  have ed : ∫ w, |H w - Y w| ^ 2 ∂P = √(∫ w, (H w - Y w) ^ 2 ∂P) ^ 2 := by
    simp only [sq_abs]; exact (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm
  have c1 := integral_mul_le md mH id2 iH (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ed eH
  have c2 := integral_mul_le md mY id2 iY (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ed eY
  have ib := ((c1.1.add c2.1).const_mul (((n + 1 : ℕ) : ℝ) * K))
  calc |∫ w, A w * (H w ^ (n + 1) - Y w ^ (n + 1)) ∂P| ≤ ∫ w, ((n + 1 : ℕ) : ℝ) * K * (|H w - Y w| * |H w| ^ n + |H w - Y w| * |Y w| ^ n) ∂P := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le ib (ae_of_all _ fun w => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        calc |A w| * |H w ^ (n + 1) - Y w ^ (n + 1)| ≤ K * ((n + 1) * |H w - Y w| * (|H w| ^ n + |Y w| ^ n)) := mul_le_mul (hK w) (abs_pow_sub_pow_le _ _ n) (abs_nonneg _) K0
          _ = _ := by push_cast; ring
    _ = ((n + 1 : ℕ) : ℝ) * K * (∫ w, |H w - Y w| * |H w| ^ n ∂P + ∫ w, |H w - Y w| * |Y w| ^ n ∂P) := by rw [integral_const_mul, integral_add c1.1 c2.1]
    _ ≤ ((n + 1 : ℕ) : ℝ) * K * (√(∫ w, (H w - Y w) ^ 2 ∂P) * √(∫ w, |H w| ^ (2 * (n + 1) - 2) ∂P) + √(∫ w, (H w - Y w) ^ 2 ∂P) * √(∫ w, |Y w| ^ (2 * (n + 1) - 2) ∂P)) :=
        mul_le_mul_of_nonneg_left (add_le_add c1.2 c2.2) (mul_nonneg (Nat.cast_nonneg _) K0)
    _ = _ := by ring

end SGF.SlowText.Data
