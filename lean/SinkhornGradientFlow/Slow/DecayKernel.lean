module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space

/-! # The exponential kernel against a function with bounded square integral on short intervals (l. 17993–18000)

Dyadic decomposition is not needed: with `a = c t⁻¹⁷ ≥ c` one has on each unit interval
`∫ e^{-a(r-u)} (1+v) ≤ (∫ e^{-2a(r-u)})^{1/2} (∫ (1+v)²)^{1/2}`; the sum over the unit intervals back from `r` is geometric. -/

public section
open MeasureTheory Set
noncomputable section
namespace SGF.SlowText.Data

/-- `∫_x^y e^{-2a(r-u)} du ≤ e^{-2a(r-y)} / (2a)` -/
theorem integral_exp_kernel_le {a : ℝ} (ha : 0 < a) (r x y : ℝ) :
    ∫ u in x..y, Real.exp (-a * (r - u)) ^ 2 ≤ Real.exp (-a * (r - y)) ^ 2 / (2 * a) := by
  have h1 : ∀ u ∈ uIcc x y, HasDerivAt (fun u => Real.exp (-a * (r - u)) ^ 2 / (2 * a)) (Real.exp (-a * (r - u)) ^ 2) u := fun u _ => by
    have h2 : HasDerivAt (fun u => -a * (r - u)) a u := by simpa using ((hasDerivAt_id u).const_sub r).const_mul (-a)
    have h3 := ((h2.exp).pow 2).div_const (2 * a)
    refine h3.congr_deriv ?_
    field_simp; ring_nf
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have : 0 ≤ Real.exp (-a * (r - x)) ^ 2 / (2 * a) := by positivity
  linarith

/-- one interval of length at most one -/
theorem kernel_interval_le {a K : ℝ} (ha : 0 < a) {v : ℝ → ℝ} (hv : ∀ u, 0 ≤ v u) (hm : Measurable v) {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ x + 1)
    (hi : IntervalIntegrable (fun u => v u ^ 2) volume x y) (hK : ∫ u in x..y, v u ^ 2 ≤ K) (r : ℝ) :
    IntervalIntegrable (fun u => Real.exp (-a * (r - u)) * (1 + v u)) volume x y ∧
    ∫ u in x..y, Real.exp (-a * (r - u)) * (1 + v u) ≤ Real.exp (-a * (r - y)) * √((1 + K) / a) := by
  set μ := volume.restrict (Ioc x y) with hμ
  have he : MemLp (fun u => Real.exp (-a * (r - u))) 2 μ := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
    exact ((Continuous.intervalIntegrable (by fun_prop) x y : IntervalIntegrable (fun u => Real.exp (-a * (r - u)) ^ 2) volume x y).1)
  have h1 : MemLp (fun _ : ℝ => (1 : ℝ)) 2 μ := memLp_const 1
  have h2 : MemLp v 2 μ := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hi.1
  have hv1 : MemLp (fun u => 1 + v u) 2 μ := h1.add h2
  have hint : Integrable (fun u => Real.exp (-a * (r - u)) * (1 + v u)) μ := he.integrable_mul hv1
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).2 hint, ?_⟩
  have hs : ∫ u, (1 + v u) ^ 2 ∂μ ≤ 2 * (1 + K) := by
    calc ∫ u, (1 + v u) ^ 2 ∂μ ≤ ∫ u, (2 + 2 * v u ^ 2) ∂μ := integral_mono hv1.integrable_sq ((integrable_const 2).add (hi.1.const_mul 2)) fun u => by
          change (1 + v u) ^ 2 ≤ 2 + 2 * v u ^ 2; nlinarith [sq_nonneg (1 - v u)]
      _ = 2 * (y - x) + 2 * ∫ u in x..y, v u ^ 2 := by
          rw [integral_add (integrable_const 2) (hi.1.const_mul 2), integral_const_mul, intervalIntegral.integral_of_le hxy]
          simp [hxy, mul_comm]
      _ ≤ _ := by linarith
  have hex : ∫ u, Real.exp (-a * (r - u)) ^ 2 ∂μ ≤ Real.exp (-a * (r - y)) ^ 2 / (2 * a) := by
    have := integral_exp_kernel_le ha r x y
    rwa [intervalIntegral.integral_of_le hxy] at this
  have hK0 : 0 ≤ 1 + K := by
    have : 0 ≤ ∫ u in x..y, v u ^ 2 := intervalIntegral.integral_nonneg hxy fun u _ => sq_nonneg _
    linarith
  rw [intervalIntegral.integral_of_le hxy]
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two (ae_of_all _ fun u => (Real.exp_pos (-a * (r - u))).le)
    (ae_of_all _ fun u => (add_nonneg zero_le_one (hv u) : 0 ≤ 1 + v u)) (by simpa using he) (by simpa using hv1)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
  refine hcs.trans ?_
  rw [← Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc _ ≤ Real.exp (-a * (r - y)) ^ 2 / (2 * a) * (2 * (1 + K)) := mul_le_mul hex hs (integral_nonneg fun _ => sq_nonneg _) (by positivity)
    _ = _ := by field_simp

/-- **l. 17993–18000**: the exponential kernel against a function with bounded square integral on short intervals -/
theorem decay_kernel {c : ℝ} (hc : 0 < c) (K : ℝ) : ∃ C : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ (T : ℝ) (v : ℝ → ℝ), (∀ u, 0 ≤ v u) →
    IntervalIntegrable (fun u => v u ^ 2) volume 0 T → Measurable v →
    (∀ a b, 0 ≤ a → a ≤ b → b ≤ T → b ≤ a + 1 → ∫ u in a..b, v u ^ 2 ≤ K) → ∀ r ∈ Icc 0 T,
      ∫ u in (0 : ℝ)..r, Real.exp (-c * (t ^ 17)⁻¹ * (r - u)) * (1 + v u) ≤ C * t ^ (17 / 2 : ℝ) := by
  have hq : Real.exp (-c) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hq0 := Real.exp_pos (-c)
  refine ⟨(1 - Real.exp (-c))⁻¹ * √((1 + K) / c), fun t ht T v hv hvi hm hK r hr => ?_⟩
  have t0 := ht.1
  have t17 : 0 < t ^ 17 := by positivity
  set a := c * (t ^ 17)⁻¹ with ha
  have a0 : 0 < a := by positivity
  have hca : c ≤ a := le_mul_of_one_le_right hc.le (one_le_inv₀ t17 |>.2 (pow_le_one₀ t0.le ht.2))
  have hK0 : 0 ≤ K := by
    have := hK 0 0 le_rfl le_rfl (hr.1.trans hr.2) (by norm_num); rwa [intervalIntegral.integral_same] at this
  set B := √((1 + K) / a) with hB
  have sub : ∀ x y, 0 ≤ x → x ≤ y → y ≤ T → IntervalIntegrable (fun u => v u ^ 2) volume x y := fun x y hx hxy hy =>
    hvi.mono_set (by rw [uIcc_of_le hxy, uIcc_of_le (hx.trans (hxy.trans hy))]; exact Icc_subset_Icc hx hy)
  -- induction on the number of unit intervals back from `r`
  have key : ∀ n : ℕ, ∀ y, 0 ≤ y → y ≤ T → y ≤ n → IntervalIntegrable (fun u => Real.exp (-a * (r - u)) * (1 + v u)) volume 0 y ∧
      ∫ u in (0 : ℝ)..y, Real.exp (-a * (r - u)) * (1 + v u) ≤ (1 - Real.exp (-c))⁻¹ * (Real.exp (-a * (r - y)) * B) := by
    intro n
    have pos : ∀ y, 0 ≤ Real.exp (-a * (r - y)) * B := fun y => by positivity
    have one : 1 ≤ (1 - Real.exp (-c))⁻¹ := (one_le_inv₀ (by linarith)).2 (by linarith)
    induction n with
    | zero =>
      intro y hy _ hy0
      have : y = 0 := le_antisymm (by simpa using hy0) hy
      subst this
      exact ⟨IntervalIntegrable.refl, by rw [intervalIntegral.integral_same]; exact mul_nonneg (zero_le_one.trans one) (pos _)⟩
    | succ n ih =>
      intro y hy hyT hyn
      rcases le_total y 1 with h1 | h1
      · obtain ⟨i, h⟩ := kernel_interval_le a0 hv hm hy (by linarith) (sub 0 y le_rfl hy hyT) (hK 0 y le_rfl hy hyT (by linarith)) r
        exact ⟨i, h.trans (le_mul_of_one_le_left (pos y) one)⟩
      · push_cast at hyn
        obtain ⟨i1, h2⟩ := ih (y - 1) (by linarith) (by linarith) (by linarith)
        obtain ⟨i2, h3⟩ := kernel_interval_le a0 hv hm (x := y - 1) (y := y) (by linarith) (by linarith) (sub (y - 1) y (by linarith) (by linarith) hyT)
          (hK (y - 1) y (by linarith) (by linarith) hyT (by linarith)) r
        refine ⟨i1.trans i2, ?_⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
        have h4 : Real.exp (-a * (r - (y - 1))) ≤ Real.exp (-c) * Real.exp (-a * (r - y)) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
        have h5 : (1 - Real.exp (-c))⁻¹ * (Real.exp (-a * (r - (y - 1))) * B) ≤ (1 - Real.exp (-c))⁻¹ * (Real.exp (-c) * (Real.exp (-a * (r - y)) * B)) := by
          refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans one)
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _)
        refine (add_le_add (h2.trans h5) h3).trans_eq ?_
        have hne : 1 - Real.exp (-c) ≠ 0 := by linarith
        field_simp
        ring
  obtain ⟨n, hn⟩ := exists_nat_ge r
  have fin := (key n r hr.1 hr.2 hn).2
  rw [sub_self, mul_zero, Real.exp_zero, one_mul] at fin
  have e1 : ∀ u, -c * (t ^ 17)⁻¹ * (r - u) = -a * (r - u) := fun u => by rw [ha]; ring
  simp only [e1]
  refine fin.trans_eq ?_
  have e2 : B = √((1 + K) / c) * t ^ (17 / 2 : ℝ) := by
    have e3 : (1 + K) / a = (1 + K) / c * t ^ 17 := by rw [ha]; field_simp
    rw [hB, e3, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (t ^ 17), ← Real.rpow_natCast, ← Real.rpow_mul t0.le]
    norm_num
  rw [e2, mul_assoc]

end SGF.SlowText.Data
