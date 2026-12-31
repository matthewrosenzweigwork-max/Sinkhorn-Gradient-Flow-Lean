module
public import SinkhornGradientFlow.Interval.StepSmall
import Mathlib.Tactic

/-! # One step of the comparison with the mesh

For (sc:kernel), manuscript lines 11031-11094. If `F` is close to `f_t`, then the heat step of `e^{δ 𝒱_t} F` is close to
`f_{t+a}`; the weight of the length `δ` may differ from the length `a` of the step. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace SGF

theorem integrable_quadAvg {κ t s : ℝ} (hκ : 0 ≤ κ) (ht : 0 ≤ t) (hs : 0 ≤ s) (h1 : κ * (t + s) < 1) (x : ℝ) :
    Integrable (fun ξ => quadAvg κ t (x + √s * ξ)) (gaussianReal 0 1) := by
  by_contra hcon
  have h2 := gaussAvg_quadAvg hκ ht hs h1 x
  rw [gaussAvg, integral_undef hcon] at h2
  exact (quadAvg_pos h1 x).ne h2

namespace IsHeatWeight
variable {W : ℝ → ℝ} {m C : ℝ} (h : IsHeatWeight W m C) {ψ η : ℝ → ℝ} {M : ℝ} (hψ : IsTestFn ψ η M)
include h hψ

/-- crude bound for `f_t` and `𝒱_t f_t` -/
theorem exists_testF_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ z,
    |testF W ψ η t z| ≤ K * quadAvg (1 - m / 4) t z ∧ |weightV W t z| * |testF W ψ η t z| ≤ K * quadAvg (1 - m / 4) t z := by
  obtain ⟨K₁, h1, H1⟩ := h.exists_abs_weightV_le
  obtain ⟨K₂, h2, H2⟩ := h.exists_testD_le hψ
  obtain ⟨K, hK0, hK⟩ := h.exists_u_le
  have hm := h.convex.pos
  have hm1 := h.le_one
  obtain ⟨M₁, hM1, hM1'⟩ := exists_pow_le_exp_sq 3 (δ := m / 8) (by positivity)
  set B := (√(1 - (1 - m / 2)))⁻¹ with hB
  have hB0 : 0 ≤ B := by positivity
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, (1 + |z|) ^ 3 * gaussAvg (heatWeight W) t z ≤ M₁ * (K * B) * quadAvg (1 - m / 4) t z := by
    intro t ht z
    have h3 := quadAvg_gain (κ := 1 - m / 2) (κ' := 1 - m / 4) (by linarith) (by linarith) ht (by linarith) z
    have hu := (h.u_pos ht.2 z).le
    calc _ ≤ M₁ * Real.exp (m / 8 * z ^ 2) * (K * (B * Real.exp (-((1 - m / 4 - (1 - m / 2)) * z ^ 2 / 2)) * quadAvg (1 - m / 4) t z)) :=
          mul_le_mul (hM1' z) ((hK t ht z).trans (mul_le_mul_of_nonneg_left h3 hK0)) hu (by positivity)
      _ = M₁ * (K * B) * (Real.exp (m / 8 * z ^ 2) * Real.exp (-((1 - m / 4 - (1 - m / 2)) * z ^ 2 / 2))) * quadAvg (1 - m / 4) t z := by ring
      _ = _ := by rw [← Real.exp_add, show m / 8 * z ^ 2 + -((1 - m / 4 - (1 - m / 2)) * z ^ 2 / 2) = 0 by ring, Real.exp_zero, mul_one]
  refine ⟨(K₂ + K₁ * K₂) * (M₁ * (K * B)), by positivity, fun t ht z => ?_⟩
  have hu := (h.u_pos ht.2 z).le
  have hz1 : (1 : ℝ) ≤ 1 + |z| := by linarith [abs_nonneg z]
  have e : |testF W ψ η t z| = gaussAvg (heatWeight W) t z * |testD W ψ η t z| := by rw [testF, abs_mul, abs_of_nonneg hu]
  have hb := H2 t ht z
  have hV := H1 t ht z
  have hk := key t ht z
  have hD : |testD W ψ η t z| ≤ (K₂ + K₁ * K₂) * (1 + |z|) ^ 3 := by
    refine hb.trans ?_
    have : 1 + |z| ≤ (1 + |z|) ^ 3 := le_self_pow₀ hz1 (by norm_num)
    have h5 : 0 ≤ K₁ * K₂ := by positivity
    gcongr; linarith
  have hD' : |weightV W t z| * |testD W ψ η t z| ≤ (K₂ + K₁ * K₂) * (1 + |z|) ^ 3 := by
    calc _ ≤ K₁ * (1 + |z|) ^ 2 * (K₂ * (1 + |z|)) := by gcongr
      _ = K₁ * K₂ * (1 + |z|) ^ 3 := by ring
      _ ≤ _ := by gcongr; linarith
  have h6 : 0 ≤ K₂ + K₁ * K₂ := by positivity
  constructor
  · calc _ ≤ gaussAvg (heatWeight W) t z * ((K₂ + K₁ * K₂) * (1 + |z|) ^ 3) := by rw [e]; gcongr
      _ = (K₂ + K₁ * K₂) * ((1 + |z|) ^ 3 * gaussAvg (heatWeight W) t z) := by ring
      _ ≤ (K₂ + K₁ * K₂) * (M₁ * (K * B) * quadAvg (1 - m / 4) t z) := by gcongr
      _ = _ := by ring
  · calc _ = gaussAvg (heatWeight W) t z * (|weightV W t z| * |testD W ψ η t z|) := by rw [e]; ring
      _ ≤ gaussAvg (heatWeight W) t z * ((K₂ + K₁ * K₂) * (1 + |z|) ^ 3) := by gcongr
      _ = (K₂ + K₁ * K₂) * ((1 + |z|) ^ 3 * gaussAvg (heatWeight W) t z) := by ring
      _ ≤ (K₂ + K₁ * K₂) * (M₁ * (K * B) * quadAvg (1 - m / 4) t z) := by gcongr
      _ = _ := by ring

theorem continuous_testF {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Continuous (testF W ψ η t) :=
  (h.continuous_u ht).mul (h.continuous_testD hψ ht)

/-- **one step** -/
theorem exists_step_compose : ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ a ∈ Ioc 0 δ₀, ∀ δ ∈ Icc (0 : ℝ) 1,
    ∀ t : ℝ, 0 ≤ t → t + a ≤ 1 → ∀ (F : ℝ → ℝ) (E : ℝ), Continuous F → 0 ≤ E →
      (∀ z, |testF W ψ η t z - F z| ≤ E * quadAvg (1 - m / 4) t z) →
        ∀ z, |testF W ψ η (t + a) z - gaussAvg (fun y => Real.exp (δ * weightV W t y) * F y) a z| ≤
          (a * ε + |a - δ| * K + Real.exp (δ * (1 / m)) * E) * quadAvg (1 - m / 4) (t + a) z := by
  obtain ⟨K, hK0, hK⟩ := h.exists_testF_le hψ
  obtain ⟨δ₁, hδ₁, hδ₁', H1⟩ := h.exists_step_identity hψ
  have hm := h.convex.pos
  have hm1 := h.le_one
  have hm' : 0 ≤ 1 / m := by positivity
  refine ⟨Real.exp (1 / m) * K, by positivity, fun ε hε => ?_⟩
  obtain ⟨δ₂, hδ₂, hδ₂', H2⟩ := h.exists_stepErr_small hψ hε
  refine ⟨min δ₁ δ₂, by positivity, (min_le_left _ _).trans hδ₁', fun a ha δ hδ t ht hta F E hF hE hFE z => ?_⟩
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht, by linarith [ha.1]⟩
  have ha1 : a ≤ 1 := by linarith
  have cV := h.continuous_weightV' ht'
  have cf := h.continuous_testF hψ ht'
  have k0 : 0 ≤ 1 - m / 4 := by linarith
  have hκ : (1 - m / 4) * (t + a) < 1 := (mul_le_of_le_one_right k0 hta).trans_lt (by linarith)
  have hκt : (1 - m / 4) * t < 1 := (mul_le_of_le_one_right k0 ht'.2).trans_lt (by linarith)
  have hq := integrable_quadAvg k0 ht ha.1.le hκ z
  have hexp {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (y : ℝ) : c * weightV W t y ≤ c * (1 / m) :=
    mul_le_mul_of_nonneg_left (h.weightV_le ht' y) hc.1
  have ha01 : a ∈ Icc (0 : ℝ) 1 := ⟨ha.1.le, ha1⟩
  have hdiff (y : ℝ) : |Real.exp (a * weightV W t y) - Real.exp (δ * weightV W t y)| ≤ |a - δ| * Real.exp (1 / m) * |weightV W t y| := by
    have c1 := (convex_uIcc (δ * weightV W t y) (a * weightV W t y)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.exp) (f' := Real.exp)
      (C := Real.exp (1 / m)) (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) (fun x hx => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.2 (hx.2.trans (max_le ?_ ?_))
        · exact (hexp hδ y).trans (mul_le_of_le_one_left hm' hδ.2)
        · exact (hexp ha01 y).trans (mul_le_of_le_one_left hm' ha1)) left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← sub_mul, abs_mul] at c1
    linarith
  have hG (y : ℝ) : |Real.exp (a * weightV W t y) * testF W ψ η t y - Real.exp (δ * weightV W t y) * F y| ≤
      (|a - δ| * (Real.exp (1 / m) * K) + Real.exp (δ * (1 / m)) * E) * quadAvg (1 - m / 4) t y := by
    have e : Real.exp (a * weightV W t y) * testF W ψ η t y - Real.exp (δ * weightV W t y) * F y =
        (Real.exp (a * weightV W t y) - Real.exp (δ * weightV W t y)) * testF W ψ η t y +
          Real.exp (δ * weightV W t y) * (testF W ψ η t y - F y) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), add_mul]
    refine add_le_add ?_ ?_
    · calc _ ≤ |a - δ| * Real.exp (1 / m) * |weightV W t y| * |testF W ψ η t y| := by gcongr; exact hdiff y
        _ = |a - δ| * Real.exp (1 / m) * (|weightV W t y| * |testF W ψ η t y|) := by ring
        _ ≤ |a - δ| * Real.exp (1 / m) * (K * quadAvg (1 - m / 4) t y) :=
          mul_le_mul_of_nonneg_left (hK t ht' y).2 (by positivity)
        _ = _ := by ring
    · calc _ ≤ Real.exp (δ * (1 / m)) * (E * quadAvg (1 - m / 4) t y) :=
            mul_le_mul (Real.exp_le_exp.2 (hexp hδ y)) (hFE y) (abs_nonneg _) (Real.exp_pos _).le
        _ = _ := by ring
  have i1 : Integrable (fun ξ => Real.exp (a * weightV W t (z + √a * ξ)) * testF W ψ η t (z + √a * ξ)) (gaussianReal 0 1) := by
    refine (hq.const_mul (Real.exp (1 / m) * K)).mono' (by fun_prop) (.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
    have := (hexp ha01 (z + √a * ξ)).trans (mul_le_of_le_one_left hm' ha1)
    gcongr
    exact (hK t ht' _).1
  have i2 : Integrable (fun ξ => Real.exp (a * weightV W t (z + √a * ξ)) * testF W ψ η t (z + √a * ξ) -
      Real.exp (δ * weightV W t (z + √a * ξ)) * F (z + √a * ξ)) (gaussianReal 0 1) :=
    (hq.const_mul _).mono' (by fun_prop) (.of_forall fun ξ => hG _)
  have i3 : Integrable (fun ξ => Real.exp (δ * weightV W t (z + √a * ξ)) * F (z + √a * ξ)) (gaussianReal 0 1) :=
    (i1.sub i2).congr (.of_forall fun ξ => by simp only [Pi.sub_apply]; ring)
  have s1 := H1 a ⟨ha.1, ha.2.trans (min_le_left _ _)⟩ t ht hta z
  have s2 : |a * stepErr W ψ η a t z| ≤ a * ε * quadAvg (1 - m / 4) (t + a) z := by
    rw [abs_mul, abs_of_pos ha.1, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((H2 a ⟨ha.1, ha.2.trans (min_le_right _ _)⟩ t ht' z).trans ?_) ha.1.le
    exact mul_le_mul_of_nonneg_left (quadAvg_mono k0 (by linarith [ha.1]) hκ) hε.le
  have s3 : |gaussAvg (fun y => Real.exp (a * weightV W t y) * testF W ψ η t y) a z -
      gaussAvg (fun y => Real.exp (δ * weightV W t y) * F y) a z| ≤
        (|a - δ| * (Real.exp (1 / m) * K) + Real.exp (δ * (1 / m)) * E) * quadAvg (1 - m / 4) (t + a) z := by
    rw [gaussAvg, gaussAvg, ← integral_sub i1 i3, ← gaussAvg_quadAvg k0 ht ha.1.le hκ, gaussAvg, ← integral_const_mul, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (hq.const_mul _) (.of_forall fun ξ => hG _)
  calc _ = |a * stepErr W ψ η a t z + (gaussAvg (fun y => Real.exp (a * weightV W t y) * testF W ψ η t y) a z -
        gaussAvg (fun y => Real.exp (δ * weightV W t y) * F y) a z)| := by rw [← s1]; congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add s2 s3)
    _ = _ := by ring

end IsHeatWeight
end SGF
