module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Continuity of the derivative in a parameter

Support for Proposition 5.5 (manuscript, Section 5.4, "Critical points", from line 6600). If the functions `R_y` depend
continuously on `y` at every point and their second derivatives are uniformly bounded, then `D R_y (x)` depends
continuously on `y` and `x`. -/

public section
open Filter Topology Set
namespace SGF
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- the second derivative controls the variation of the first derivative and the Taylor remainder -/
theorem taylor_of_hessian_le {f : V → ℝ} (hf : ContDiff ℝ 2 f) {x : V} {ρ C : ℝ}
    (hC : ∀ z ∈ Metric.ball x ρ, ‖iteratedFDeriv ℝ 2 f z‖ ≤ C) {z : V} (hz : z ∈ Metric.ball x ρ) :
    ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ C * ‖z - x‖ ∧ ‖f z - f x - fderiv ℝ f x (z - x)‖ ≤ C * ‖z - x‖ * ‖z - x‖ := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h2 : ∀ z, ‖fderiv ℝ (fderiv ℝ f) z‖ = ‖iteratedFDeriv ℝ 2 f z‖ := fun z => by
    rw [← norm_iteratedFDeriv_fderiv (n := 1), ← norm_iteratedFDeriv_fderiv (n := 0), norm_iteratedFDeriv_zero]
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt (mem_ball_iff_norm.1 hz)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x (Metric.mem_ball_self hρ))
  have hx := Metric.mem_ball_self (x := x) hρ
  have key : ∀ z ∈ Metric.ball x ρ, ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ C * ‖z - x‖ := fun z hz =>
    (convex_ball x ρ).norm_image_sub_le_of_norm_fderiv_le (fun y _ => (hd.differentiable (by norm_num)).differentiableAt)
      (fun y hy => (h2 y).trans_le (hC y hy)) hx hz
  refine ⟨key z hz, ?_⟩
  have hz' : ‖z - x‖ < ρ := mem_ball_iff_norm.1 hz
  have hsub : ∀ y ∈ segment ℝ x z, y ∈ Metric.ball x ρ ∧ ‖y - x‖ ≤ ‖z - x‖ := fun y hy => by
    have h3 := (convex_closedBall x ‖z - x‖).segment_subset (Metric.mem_closedBall_self (norm_nonneg _))
      (mem_closedBall_iff_norm.2 le_rfl) hy
    have h4 := mem_closedBall_iff_norm.1 h3
    exact ⟨mem_ball_iff_norm.2 (h4.trans_lt hz'), h4⟩
  exact (convex_segment x z).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f' := fderiv ℝ f) (φ := fderiv ℝ f x)
    (fun y _ => ((hf.differentiable (by norm_num)).differentiableAt).hasFDerivAt.hasFDerivWithinAt)
    (fun y hy => (key y (hsub y hy).1).trans (by have := (hsub y hy).2; gcongr)) (left_mem_segment ℝ x z)
    (right_mem_segment ℝ x z)

/-- the derivative depends continuously on the parameter and the point -/
theorem continuous_fderiv_param [FiniteDimensional ℝ V] {Y : Type*} [TopologicalSpace Y] {R : Y → V → ℝ} {B : Set V}
    (hB : IsOpen B) {C : ℝ} (hR : ∀ y, ContDiff ℝ 2 (R y)) (hC : ∀ y, ∀ z ∈ B, ‖iteratedFDeriv ℝ 2 (R y) z‖ ≤ C)
    (hc : ∀ z ∈ B, Continuous fun y => R y z) {x : Y → V} (hx : Continuous x) (hxB : ∀ y, x y ∈ B) :
    Continuous fun y => fderiv ℝ (R y) (x y) := by
  refine continuous_clm_apply.2 fun v => continuous_iff_continuousAt.2 fun y₀ => ?_
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hB (x y₀) (hxB y₀)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC y₀ _ (hxB y₀))
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro e he
  -- the step of the difference quotient
  set M := 4 * (C * (‖v‖ + 1) ^ 2 + 1) with hM
  have hM0 : 0 < M := by positivity
  obtain ⟨h, hh0, hh1, hh2⟩ : ∃ h > 0, h * (‖v‖ + 1) < ρ ∧ M * h < e := by
    refine ⟨min (ρ / (2 * (‖v‖ + 1))) (e / (2 * M)), by positivity, ?_, ?_⟩
    · calc _ ≤ ρ / (2 * (‖v‖ + 1)) * (‖v‖ + 1) := by gcongr; exact min_le_left _ _
        _ = ρ / 2 := by field_simp
        _ < ρ := by linarith
    · calc _ ≤ M * (e / (2 * M)) := by gcongr; exact min_le_right _ _
        _ = e / 2 := by field_simp
        _ < e := by linarith
  set z := x y₀ + h • v with hz
  have hzx : z - x y₀ = h • v := by rw [hz, add_sub_cancel_left]
  have hzn : ‖z - x y₀‖ ≤ h * (‖v‖ + 1) := by
    rw [hzx, norm_smul, Real.norm_of_nonneg hh0.le]; gcongr; linarith
  have hzb : z ∈ Metric.ball (x y₀) ρ := mem_ball_iff_norm.2 (hzn.trans_lt hh1)
  have hx0b := Metric.mem_ball_self (x := x y₀) hρ
  have e1 : ∀ᶠ y in 𝓝 y₀, |R y z - R y₀ z| < h * h :=
    (Metric.tendsto_nhds.1 (hc z (hball hzb)).continuousAt) (h * h) (by positivity)
  have e2 : ∀ᶠ y in 𝓝 y₀, |R y (x y₀) - R y₀ (x y₀)| < h * h :=
    (Metric.tendsto_nhds.1 (hc _ (hxB y₀)).continuousAt) (h * h) (by positivity)
  have e3 : ∀ᶠ y in 𝓝 y₀, dist (x y) (x y₀) < min ρ (h) :=
    (Metric.tendsto_nhds.1 hx.continuousAt) _ (lt_min hρ hh0)
  filter_upwards [e1, e2, e3] with y h1 h2 h3
  have hyb : x y ∈ Metric.ball (x y₀) ρ := h3.trans_le (min_le_left _ _)
  have hyn : ‖x y - x y₀‖ ≤ h := by rw [← dist_eq_norm]; exact (h3.trans_le (min_le_right _ _)).le
  have t1 := (taylor_of_hessian_le (hR y) (fun z hz => hC y z (hball hz)) hyb).1
  have t2 := (taylor_of_hessian_le (hR y) (fun z hz => hC y z (hball hz)) hzb).2
  have t3 := (taylor_of_hessian_le (hR y₀) (fun z hz => hC y₀ z (hball hz)) hzb).2
  rw [hzx, map_smul, smul_eq_mul, Real.norm_eq_abs, ← hzx] at t2 t3
  have t1' : |fderiv ℝ (R y) (x y) v - fderiv ℝ (R y) (x y₀) v| ≤ C * h * (‖v‖ + 1) := by
    have h4 := (fderiv ℝ (R y) (x y) - fderiv ℝ (R y) (x y₀)).le_opNorm v
    rw [sub_apply, Real.norm_eq_abs] at h4
    refine h4.trans ?_
    calc _ ≤ (C * h) * ‖v‖ := by gcongr; exact t1.trans (by gcongr)
      _ ≤ _ := by gcongr; linarith
  have hq : C * ‖z - x y₀‖ * ‖z - x y₀‖ ≤ h * (h * (C * (‖v‖ + 1) ^ 2)) := by
    calc _ ≤ C * (h * (‖v‖ + 1)) * (h * (‖v‖ + 1)) := by gcongr
      _ = _ := by ring
  have t4 : |fderiv ℝ (R y) (x y₀) v - fderiv ℝ (R y₀) (x y₀) v| ≤ h * (2 * (C * (‖v‖ + 1) ^ 2) + 2) := by
    have h5 : h * |fderiv ℝ (R y) (x y₀) v - fderiv ℝ (R y₀) (x y₀) v| ≤ h * (h * (2 * (C * (‖v‖ + 1) ^ 2) + 2)) := by
      rw [← abs_of_pos hh0, ← abs_mul, abs_of_pos hh0]
      have a1 := abs_le.1 (t2.trans hq)
      have a2 := abs_le.1 (t3.trans hq)
      have a3 := abs_lt.1 h1
      have a4 := abs_lt.1 h2
      refine abs_le.2 ⟨by nlinarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2], by
        nlinarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]⟩
    exact le_of_mul_le_mul_left h5 hh0
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ?_ hh2
  have h6 := abs_sub_le (fderiv ℝ (R y) (x y) v) (fderiv ℝ (R y) (x y₀) v) (fderiv ℝ (R y₀) (x y₀) v)
  refine h6.trans ((add_le_add t1' t4).trans ?_)
  have h7 : C * h * (‖v‖ + 1) ≤ h * (C * (‖v‖ + 1) ^ 2) := by
    have : ‖v‖ + 1 ≤ (‖v‖ + 1) ^ 2 := by nlinarith [norm_nonneg v]
    calc _ ≤ C * h * (‖v‖ + 1) ^ 2 := by gcongr
      _ = _ := by ring
  rw [hM]
  have : 0 ≤ h * (C * (‖v‖ + 1) ^ 2) := by positivity
  nlinarith
end SGF
