module
public import SinkhornGradientFlow.Interval.StepLimit
import Mathlib.Tactic

/-! # The error of one short heat step

For (sc:kernel), manuscript lines 11031-11094. With `f_τ = w_τ' - b_τ w_τ` the difference between `f_{t+s}` and the heat
step of `e^{s 𝒱_t} f_t` is `s` times a covariance minus its first-order value; this replaces Itô's formula. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace SGF

/-- increment of `b_t` over `√s` -/
def stepB (W : ℝ → ℝ) (s t z ξ : ℝ) : ℝ := (weightB W t (z + √s * ξ) - weightB W t z) / √s
/-- increment of `φ_t` over `√s` -/
def stepP (W ψ : ℝ → ℝ) (s t z ξ : ℝ) : ℝ := (heatMean W t (z + √s * ξ) ψ - heatMean W t z ψ) / √s
/-- `s⁻¹ (e^{s 𝒱_t} - 1) φ_t'` -/
def stepV (W ψ η : ℝ → ℝ) (s t z ξ : ℝ) : ℝ :=
  (Real.exp (s * weightV W t (z + √s * ξ)) - 1) / s * testD W ψ η t (z + √s * ξ)
/-- average against the weight `u_t` -/
def stepAvg (W : ℝ → ℝ) (s t z : ℝ) (P : ℝ → ℝ) : ℝ :=
  ∫ ξ, P ξ * gaussAvg (heatWeight W) t (z + √s * ξ) ∂gaussianReal 0 1
/-- the error over `s` -/
def stepErr (W ψ η : ℝ → ℝ) (s t z : ℝ) : ℝ :=
  stepAvg W s t z (fun ξ => stepB W s t z ξ * stepP W ψ s t z ξ) -
    stepAvg W s t z (stepB W s t z) * stepAvg W s t z (stepP W ψ s t z) / stepAvg W s t z (fun _ => 1) -
    stepAvg W s t z (stepV W ψ η s t z)

namespace IsHeatWeight
variable {W : ℝ → ℝ} {m C : ℝ} (h : IsHeatWeight W m C) {ψ η : ℝ → ℝ} {M : ℝ} (hψ : IsTestFn ψ η M)
include h

/-- domination of the averages by the value at the centre -/
theorem exists_dom : ∃ A c δ : ℝ, 0 ≤ A ∧ 0 ≤ c ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ s ∈ Ioc 0 δ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ,
    (∀ (a : ℝ) (P : ℝ → ℝ), 0 ≤ a → (∀ ξ, |P ξ| ≤ a * (1 + |ξ|) ^ 6) → ∀ ξ, |P ξ * gaussAvg (heatWeight W) t (z + √s * ξ)| ≤
      a * (A * Real.exp (c * s * (1 + |z|) ^ 2) * gaussAvg (heatWeight W) t z) * stepG ξ) ∧
    ∀ ξ, gaussAvg (heatWeight W) t z * Real.exp (-(c * s * (1 + |z|) ^ 2)) * Real.exp (-(1 / 8 * ξ ^ 2)) ≤
        gaussAvg (heatWeight W) t (z + √s * ξ) := by
  obtain ⟨c, δ, hc, hδ, hδ1, H⟩ := h.exists_u_step
  obtain ⟨A, hA, hA'⟩ := exists_pow_le_exp_sq 6 (δ := 1 / 8) (by norm_num)
  refine ⟨A, c, δ, hA.le, hc, hδ, hδ1, fun s hs t ht z => ⟨fun a P ha hP ξ => ?_, fun ξ => (H s hs t ht z ξ).2⟩⟩
  have hu := h.u_pos ht.2 z
  have hu' := h.u_pos ht.2 (z + √s * ξ)
  have e : stepG ξ = Real.exp (1 / 8 * ξ ^ 2) * Real.exp (1 / 8 * ξ ^ 2) := by
    rw [stepG, ← Real.exp_add]; congr 1; ring
  rw [abs_mul, abs_of_pos hu', e]
  calc _ ≤ a * (A * Real.exp (1 / 8 * ξ ^ 2)) *
        (gaussAvg (heatWeight W) t z * Real.exp (c * s * (1 + |z|) ^ 2) * Real.exp (1 / 8 * ξ ^ 2)) :=
        mul_le_mul ((hP ξ).trans (mul_le_mul_of_nonneg_left (hA' ξ) ha)) (H s hs t ht z ξ).1 hu'.le (by positivity)
    _ = _ := by ring

theorem continuous_u {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Continuous (gaussAvg (heatWeight W) t) :=
  h.heatGrowth_weight.continuous_avg h.kappa_pos h.kappa_lt ht

theorem continuous_weightB' {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Continuous (weightB W t) :=
  continuous_iff_continuousAt.2 fun x => (h.hasDerivAt_weightB' ht.2 x).continuousAt

theorem continuous_weightV' {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Continuous (weightV W t) :=
  continuousOn_univ.1 (h.continuousOn_weightV.comp (f := fun x : ℝ => (t, x)) (by fun_prop) fun x _ => ⟨ht, mem_univ _⟩)

include hψ
theorem continuous_heatMean_test {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Continuous fun x => heatMean W t x ψ :=
  continuous_iff_continuousAt.2 fun x => (h.hasDerivAt_heatMean hψ ht.2 x).continuousAt

theorem continuous_testD {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Continuous (testD W ψ η t) :=
  continuousOn_univ.1 ((h.continuousOn_testD hψ).comp (f := fun x : ℝ => (t, x)) (by fun_prop) fun x _ => ⟨ht, mem_univ _⟩)

/-- pointwise bounds of the increments -/
theorem exists_step_le : ∃ a : ℝ, 1 ≤ a ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ξ : ℝ,
    |stepB W s t z ξ| ≤ a * (1 + |z|) ^ 3 * (1 + |ξ|) ^ 3 ∧ |stepP W ψ s t z ξ| ≤ a * (1 + |z|) ^ 3 * (1 + |ξ|) ^ 3 ∧
      |stepV W ψ η s t z ξ| ≤ a * (1 + |z|) ^ 3 * (1 + |ξ|) ^ 3 := by
  obtain ⟨K₁, h1, H1⟩ := h.exists_abs_weightV_le
  obtain ⟨K₂, h2, H2⟩ := h.exists_testD_le hψ
  have hm : 0 ≤ 1 / m := by have := h.convex.pos; positivity
  have hE : 0 < Real.exp (1 / m) := Real.exp_pos _
  refine ⟨1 + K₁ + K₂ + K₁ * Real.exp (1 / m) * K₂, by nlinarith [mul_nonneg (mul_nonneg h1 hE.le) h2], fun s hs t ht z ξ => ?_⟩
  set a := 1 + K₁ + K₂ + K₁ * Real.exp (1 / m) * K₂ with ha
  have h3 : 0 ≤ K₁ * Real.exp (1 / m) * K₂ := by positivity
  have hr : 0 < √s := Real.sqrt_pos.2 hs.1
  have hy : |√s * ξ| ≤ |ξ| := abs_sqrt_mul_le hs.2 ξ
  have hθ := one_add_abs_add_le z ξ hy
  have hz1 : (1 : ℝ) ≤ 1 + |z| := by linarith [abs_nonneg z]
  have hx1 : (1 : ℝ) ≤ 1 + |ξ| := by linarith [abs_nonneg ξ]
  have hyz : 1 + |z + √s * ξ| ≤ (1 + |z|) * (1 + |ξ|) := by linarith [abs_add_le z (√s * ξ)]
  have quot {F F' : ℝ → ℝ} (hd : ∀ x, HasDerivAt F (F' x) x) {K : ℝ} {n : ℕ} (hn : n ≤ 2) (hK0 : 0 ≤ K) (hKa : K ≤ a)
      (hK : ∀ x, |F' x| ≤ K * (1 + |x|) ^ n) : |(F (z + √s * ξ) - F z) / √s| ≤ a * (1 + |z|) ^ 3 * (1 + |ξ|) ^ 3 := by
    have e := abs_sub_le_of_growth hd hK0 hK z (z + √s * ξ)
    rw [add_sub_cancel_left] at e
    rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
    refine e.trans ?_
    calc K * (1 + |z| + |√s * ξ|) ^ n * |√s * ξ| ≤ a * ((1 + |z|) * (1 + |ξ|)) ^ n * (√s * (1 + |ξ|)) := by
          have : |√s * ξ| ≤ √s * (1 + |ξ|) := by
            rw [abs_mul, abs_of_pos hr]; gcongr; linarith
          gcongr
      _ = a * (1 + |z|) ^ n * (1 + |ξ|) ^ (n + 1) * √s := by rw [mul_pow, pow_succ]; ring
      _ ≤ _ := by gcongr <;> omega
  refine ⟨quot (fun x => h.hasDerivAt_weightB' ht.2 x) le_rfl h1 (by rw [ha]; linarith) (H1 t ht),
    quot (n := 1) (fun x => h.hasDerivAt_heatMean hψ ht.2 x) (by norm_num) h2 (by rw [ha]; linarith)
      (by simpa only [pow_one] using H2 t ht), ?_⟩
  set v := weightV W t (z + √s * ξ) with hv
  have b1 : |v| ≤ K₁ * (1 + |z + √s * ξ|) ^ 2 := H1 t ht _
  have b2 : v ≤ 1 / m := h.weightV_le ht _
  have b3 : |(Real.exp (s * v) - 1) / s| ≤ Real.exp (1 / m) * |v| := by
    rw [abs_div, abs_of_pos hs.1, div_le_iff₀ hs.1]
    have c1 := (convex_uIcc (0 : ℝ) (s * v)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.exp) (f' := Real.exp)
      (C := Real.exp (1 / m)) (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) (fun x hx => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.2 (hx.2.trans (max_le hm ?_))
        rcases le_total v 0 with h0 | h0
        · exact (mul_nonpos_of_nonneg_of_nonpos hs.1.le h0).trans hm
        · exact (mul_le_of_le_one_left h0 hs.2).trans b2) left_mem_uIcc right_mem_uIcc
    simp only [Real.exp_zero, Real.norm_eq_abs, sub_zero, abs_mul, abs_of_pos hs.1] at c1
    linarith
  have b4 := H2 t ht (z + √s * ξ)
  rw [stepV, abs_mul]
  calc _ ≤ Real.exp (1 / m) * (K₁ * (1 + |z + √s * ξ|) ^ 2) * (K₂ * (1 + |z + √s * ξ|)) := by gcongr; exact b3.trans (by gcongr)
    _ = K₁ * Real.exp (1 / m) * K₂ * (1 + |z + √s * ξ|) ^ 3 := by ring
    _ ≤ a * ((1 + |z|) * (1 + |ξ|)) ^ 3 := by gcongr; rw [ha]; linarith
    _ = _ := by ring

end IsHeatWeight
end SGF
