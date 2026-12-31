module

public import SinkhornGradientFlow.Slow.CurveCalculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Decay of a curve from an inequality for its drift (used for l. 17976–17992) -/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace SGF.SlowText

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem drift_algebra {A n δ s p h : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) (hh : 0 ≤ h) (hs : 0 < s) (e : s ^ 2 = n ^ 2 + δ ^ 2) (hn : 0 ≤ n) (hp : p ≤ -A * n ^ 2 + h * n) :
    A * s + p / s ≤ h + A * δ := by
  have h1 : δ ≤ s := by nlinarith
  have h2 : n ≤ s := by nlinarith [sq_nonneg δ]
  have h3 : p ≤ (h + A * δ - A * s) * s := by
    have : n ^ 2 = s ^ 2 - δ ^ 2 := by linarith
    rw [this] at hp
    nlinarith [mul_le_mul_of_nonneg_left h2 hh, mul_le_mul_of_nonneg_left h1 (mul_nonneg hA hδ.le)]
  have := (div_le_iff₀ hs).2 h3
  linarith

/-- if `x · x' ≤ -A |x|² + h |x|` almost everywhere, then `|x|` decays with the rate `A` up to the integral of `h`;
the zeros of `x` need no care, because the norm is replaced by `√(|x|² + δ²)` -/
theorem decay_of_drift {x g : ℝ → E} {h : ℝ → ℝ} {A T : ℝ} (hT : 0 ≤ T) (hA : 0 ≤ A) (hg : IntervalIntegrable g volume 0 T) (hx : ∀ u ∈ Icc 0 T, x u = x 0 + ∫ v in (0 : ℝ)..u, g v)
    (ih : IntervalIntegrable h volume 0 T) (h0 : ∀ u, 0 ≤ h u) (dr : ∀ᵐ u, u ∈ Icc 0 T → ⟪x u, g u⟫ ≤ -A * ‖x u‖ ^ 2 + h u * ‖x u‖) :
    ∀ r ∈ Icc 0 T, ‖x r‖ ≤ Real.exp (-A * r) * ‖x 0‖ + ∫ u in (0 : ℝ)..r, Real.exp (-A * (r - u)) * h u := by
  intro r hr
  have sub : uIcc 0 r ⊆ uIcc 0 T := by rw [uIcc_of_le hT, uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2
  have gr : IntervalIntegrable g volume 0 r := hg.mono_set sub
  have hr' : IntervalIntegrable h volume 0 r := ih.mono_set sub
  have xr : ∀ u ∈ Icc 0 r, x u = x 0 + ∫ v in (0 : ℝ)..u, g v := fun u hu => hx u ⟨hu.1, hu.2.trans hr.2⟩
  have cexp : ∀ a : ℝ, Continuous fun u : ℝ => Real.exp (a * u) := fun a => by fun_prop
  have main : ∀ δ > 0, Real.exp (A * r) * ‖x r‖ ≤ ‖x 0‖ + δ + ∫ u in (0 : ℝ)..r, Real.exp (A * u) * (h u + A * δ) := fun δ hδ => by
    obtain ⟨f, hf⟩ : ∃ f : E → ℝ, f = fun y => √(‖y‖ ^ 2 + δ ^ 2) := ⟨_, rfl⟩
    have pos : ∀ y : E, 0 < ‖y‖ ^ 2 + δ ^ 2 := fun y => by positivity
    have cf : ContDiff ℝ 1 f := by rw [hf]; exact ((contDiff_norm_sq ℝ).add contDiff_const).sqrt fun y => (pos y).ne'
    have fs : ∀ y, f y ^ 2 = ‖y‖ ^ 2 + δ ^ 2 := fun y => by rw [hf]; exact Real.sq_sqrt (pos y).le
    have fp : ∀ y, 0 < f y := fun y => by rw [hf]; exact Real.sqrt_pos.2 (pos y)
    have fl : ∀ y, ‖y‖ ≤ f y := fun y => by rw [hf]; exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg δ])
    have f0 : f (x 0) ≤ ‖x 0‖ + δ := by rw [hf]; exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg (x 0)]⟩
    have a1 : AbsolutelyContinuousOnInterval (fun u => Real.exp (A * u)) 0 r := ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
    have a2 := ac_comp hr.1 gr xr cf
    have d : ∀ᵐ u, u ∈ uIcc 0 r → HasDerivAt (fun u => Real.exp (A * u) * f (x u)) (Real.exp (A * u) * (A * f (x u) + ⟪x u, g u⟫ / f (x u))) u := by
      filter_upwards [hasDerivAt_of_eq_integral hr.1 gr xr] with u hu hi
      have d1 : HasDerivAt (fun u => Real.exp (A * u)) (Real.exp (A * u) * A) u := by simpa using ((hasDerivAt_id u).const_mul A).exp
      have d2 : HasDerivAt (fun u => f (x u)) (⟪x u, g u⟫ / f (x u)) u := by
        have := ((hu hi).norm_sq.add_const (δ ^ 2)).sqrt (pos _).ne'
        rw [hf]
        exact this.congr_deriv (mul_div_mul_left _ _ two_ne_zero)
      exact (d1.fun_mul d2).congr_deriv (by ring)
    obtain ⟨i1, i2⟩ := ftc_of_ac (F := fun u => Real.exp (A * u) * f (x u)) (a1.mul a2) d
    have i3 : IntervalIntegrable (fun u => Real.exp (A * u) * (h u + A * δ)) volume 0 r := (hr'.add intervalIntegrable_const).continuousOn_mul (cexp A).continuousOn
    have mono : ∫ u in (0 : ℝ)..r, Real.exp (A * u) * (A * f (x u) + ⟪x u, g u⟫ / f (x u)) ≤ ∫ u in (0 : ℝ)..r, Real.exp (A * u) * (h u + A * δ) := by
      refine intervalIntegral.integral_mono_ae_restrict hr.1 i1 i3 ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae dr] with u hu hd
      exact mul_le_mul_of_nonneg_left (drift_algebra hA hδ (h0 u) (fp _) (fs _) (norm_nonneg _) (hd ⟨hu.1, hu.2.trans hr.2⟩)) (Real.exp_pos _).le
    rw [i2, mul_zero, Real.exp_zero, one_mul] at mono
    have := mul_le_mul_of_nonneg_left (fl (x r)) (Real.exp_pos (A * r)).le
    linarith
  have main' : Real.exp (A * r) * ‖x r‖ ≤ ‖x 0‖ + ∫ u in (0 : ℝ)..r, Real.exp (A * u) * h u := by
    have i4 : IntervalIntegrable (fun u => Real.exp (A * u) * h u) volume 0 r := hr'.continuousOn_mul (cexp A).continuousOn
    have i5 : IntervalIntegrable (fun u => Real.exp (A * u)) volume 0 r := (cexp A).intervalIntegrable _ _
    set M := ∫ u in (0 : ℝ)..r, Real.exp (A * u) with hM
    have M0 : 0 ≤ M := intervalIntegral.integral_nonneg hr.1 fun _ _ => (Real.exp_pos _).le
    refine le_of_forall_pos_le_add fun η hη => ?_
    have h1 := main (η / (1 + A * M)) (by positivity)
    have e1 : ∫ u in (0 : ℝ)..r, Real.exp (A * u) * (h u + A * (η / (1 + A * M))) = (∫ u in (0 : ℝ)..r, Real.exp (A * u) * h u) + M * (A * (η / (1 + A * M))) := by
      rw [hM, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_add i4 (i5.mul_const _)]
      exact intervalIntegral.integral_congr fun u _ => mul_add _ _ _
    rw [e1] at h1
    have e2 : η / (1 + A * M) + M * (A * (η / (1 + A * M))) = η := by field_simp
    linarith
  have h2 := mul_le_mul_of_nonneg_left main' (Real.exp_pos (-A * r)).le
  rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul, mul_add, ← intervalIntegral.integral_const_mul] at h2
  rw [neg_mul]
  refine h2.trans (le_of_eq (congrArg₂ (fun a b : ℝ => a + b) rfl (intervalIntegral.integral_congr fun u _ => ?_)))
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

end SGF.SlowText
