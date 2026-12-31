module
public import SinkhornGradientFlow.Stationary.HeatBounds
public import SinkhornGradientFlow.Interval.QuadraticAverage
import Mathlib.Tactic

/-! # The heat evolution of `ψ B` divided by that of `B`

For (sc:kernel), manuscript lines 11031-11049: with `w_0 = ψ B`, `w_τ = u_τ φ_τ`, the function
`f_τ = w_τ' - b_τ w_τ` is `u_τ φ_τ'`; bounds that are uniform in `τ`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace SGF

/-- a bounded test function with a bounded continuous derivative -/
structure IsTestFn (ψ η : ℝ → ℝ) (M : ℝ) : Prop where
  hasDerivAt : ∀ y, HasDerivAt ψ (η y) y
  continuous : Continuous η
  le : ∀ y, |ψ y| ≤ M
  le' : ∀ y, |η y| ≤ M

namespace IsTestFn
variable {ψ η : ℝ → ℝ} {M : ℝ} (hψ : IsTestFn ψ η M)
include hψ
theorem nonneg : 0 ≤ M := (abs_nonneg _).trans (hψ.le 0)
theorem poly : PolyGrowth ψ :=
  ⟨continuous_iff_continuousAt.2 fun y => (hψ.hasDerivAt y).continuousAt, M, 0, fun y => by simpa using hψ.le y⟩
theorem poly' : PolyGrowth η := ⟨hψ.continuous, M, 0, fun y => by simpa using hψ.le' y⟩
end IsTestFn

/-- `φ_τ'`, with `φ_τ` the average of `ψ` -/
def testD (W ψ η : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  heatMean W τ x (fun y => η y + ψ y * (y - deriv W y)) - heatMean W τ x ψ * weightB W τ x

/-- `f_τ = u_τ φ_τ'` -/
def testF (W ψ η : ℝ → ℝ) (τ x : ℝ) : ℝ := gaussAvg (heatWeight W) τ x * testD W ψ η τ x

namespace IsHeatWeight
variable {W : ℝ → ℝ} {m C : ℝ} (h : IsHeatWeight W m C) {ψ η : ℝ → ℝ} {M : ℝ} (hψ : IsTestFn ψ η M) {τ : ℝ}
include h

theorem mul_heatMean (hτ : τ ≤ 1) (φ : ℝ → ℝ) (x : ℝ) :
    gaussAvg (heatWeight W) τ x * heatMean W τ x φ = gaussAvg (fun y => φ y * heatWeight W y) τ x :=
  mul_div_cancel₀ _ (h.u_pos hτ x).ne'

theorem continuousOn_heatMean {φ : ℝ → ℝ} (hφ : PolyGrowth φ) :
    ContinuousOn (fun p : ℝ × ℝ => heatMean W p.1 p.2 φ) (Icc 0 1 ×ˢ univ) :=
  ((h.heatGrowth hφ).continuousOn_avg h.kappa_pos h.kappa_lt).div
    (h.heatGrowth_weight.continuousOn_avg h.kappa_pos h.kappa_lt) fun p hp => (h.u_pos hp.1.2 p.2).ne'

theorem continuousOn_weightB : ContinuousOn (Function.uncurry (weightB W)) (Icc 0 1 ×ˢ univ) :=
  (h.continuousOn_heatMean h.polyGrowth_b0).congr fun p hp => h.weightB_eq hp.1.2 p.2

theorem hasDerivAt_weightB' (hτ : τ ≤ 1) (x : ℝ) : HasDerivAt (weightB W τ) (weightV W τ x) x := by
  rw [h.weightV_eq hτ]; exact h.hasDerivAt_weightB hτ x

theorem hasDerivAt_logU (hτ : τ ≤ 1) (x : ℝ) :
    HasDerivAt (fun x => Real.log (gaussAvg (heatWeight W) τ x)) (weightB W τ x) x :=
  (((h.hasDerivAt_u hτ x).log (h.u_pos hτ x).ne').differentiableAt).hasDerivAt

include hψ

theorem poly_test : PolyGrowth fun y => η y + ψ y * (y - deriv W y) := hψ.poly'.add (hψ.poly.mul h.polyGrowth_b0)

theorem hasDerivAt_w (hτ : τ ≤ 1) (x : ℝ) : HasDerivAt (gaussAvg (fun y => ψ y * heatWeight W y) τ)
    (gaussAvg (fun y => (η y + ψ y * (y - deriv W y)) * heatWeight W y) τ x) x := by
  refine (h.heatGrowth hψ.poly).hasDerivAt_avg (h.heatGrowth (h.poly_test hψ)) (fun y => ?_) h.kappa_pos h.kappa_lt hτ x
  have h1 := ((((hasDerivAt_id y).fun_pow 2).div_const 2).fun_sub (h.convex.hasDerivAt y)).exp
  refine ((hψ.hasDerivAt y).fun_mul h1).congr_deriv ?_
  simp only [id, heatWeight]; push_cast; ring

theorem hasDerivAt_heatMean (hτ : τ ≤ 1) (x : ℝ) : HasDerivAt (fun x => heatMean W τ x ψ) (testD W ψ η τ x) x := by
  have hu := (h.u_pos hτ x).ne'
  refine ((h.hasDerivAt_w hψ hτ x).fun_div (h.hasDerivAt_u hτ x) hu).congr_deriv ?_
  rw [testD, h.weightB_eq hτ, heatMean, heatMean, heatMean]
  field_simp

theorem continuousOn_testD : ContinuousOn (Function.uncurry (testD W ψ η)) (Icc 0 1 ×ˢ univ) :=
  (h.continuousOn_heatMean (h.poly_test hψ)).sub ((h.continuousOn_heatMean hψ.poly).mul h.continuousOn_weightB)

theorem testF_eq (hτ : τ ≤ 1) (x : ℝ) : testF W ψ η τ x = gaussAvg (fun y => (η y + ψ y * (y - deriv W y)) * heatWeight W y) τ x -
    weightB W τ x * gaussAvg (fun y => ψ y * heatWeight W y) τ x := by
  rw [testF, testD, mul_sub, h.mul_heatMean hτ, mul_comm (heatMean W τ x ψ), mul_left_comm, h.mul_heatMean hτ]

omit hψ in
theorem testF_zero (x : ℝ) : testF W ψ η 0 x = heatWeight W x * η x := by
  have hw : heatWeight W x ≠ 0 := (Real.exp_pos _).ne'
  rw [testF, testD, h.weightB_eq zero_le_one, heatMean, heatMean, heatMean]
  simp only [gaussAvg_zero]
  field_simp; ring

/-- `φ_τ'` grows at most linearly -/
theorem exists_testD_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, |testD W ψ η τ x| ≤ K * (1 + |x|) := by
  obtain ⟨K, hK0, hK⟩ := exists_weightB_le h.convex.pos h.C_nonneg
  have hm := h.convex.pos
  have hM := hψ.nonneg
  have hC := h.C_nonneg
  set A := (2 * m + 2 * C ^ 2 + 3) / m ^ 2
  have hA : 0 ≤ A := by positivity
  set D := 2 * (M * (C + 2)) ^ 2 * (2 + 2 * A) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨√D + M * K, by positivity, fun τ hτ x => ?_⟩
  have hid : PolyGrowth fun y : ℝ => y := by simpa using PolyGrowth.id_sub 0
  have hp := h.poly_test hψ
  have h1 := h.sq_heatMean_le hτ.2 x hp
  have h2 := h.heatMean_mono hτ.2 x (hp.pow 2)
    ((PolyGrowth.const (2 * (M * (C + 2)) ^ 2)).add ((hid.pow 2).const_mul (2 * (M * (C + 2)) ^ 2))) fun y => by
      have h3 : |η y + ψ y * (y - deriv W y)| ≤ M * (C + 2) * (1 + |y|) := by
        have a1 : |y - deriv W y| ≤ (C + 1) * (1 + |y|) := by
          have := h.convex.growth y
          have := abs_sub y (deriv W y)
          nlinarith
        calc _ ≤ |η y| + |ψ y| * |y - deriv W y| := by rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ M + M * ((C + 1) * (1 + |y|)) := by
            have := hψ.le' y
            have := hψ.le y
            gcongr
          _ ≤ _ := by nlinarith [mul_nonneg hM (abs_nonneg y)]
      rw [← sq_abs]
      calc _ ≤ (M * (C + 2) * (1 + |y|)) ^ 2 := by gcongr
        _ ≤ _ := by
          rw [mul_pow, ← sq_abs y]
          nlinarith [mul_nonneg (sq_nonneg (M * (C + 2))) (sq_nonneg (|y| - 1))]
  rw [h.heatMean_add hτ.2 x (PolyGrowth.const _) ((hid.pow 2).const_mul _), h.heatMean_const hτ.2,
    heatMean_const_mul] at h2
  have h4 := h.mean_sq_le hτ x
  have h5 : |heatMean W τ x (fun y => η y + ψ y * (y - deriv W y))| ≤ √D * (1 + |x|) := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hD0]
    refine (h1.trans h2).trans ?_
    set P := 2 * (M * (C + 2)) ^ 2 with hP
    have hP0 : 0 ≤ P := by positivity
    have h6 : 1 + x ^ 2 ≤ (1 + |x|) ^ 2 := by rw [← sq_abs x]; nlinarith [abs_nonneg x]
    have h7 : P * heatMean W τ x (fun y => y ^ 2) ≤ P * (A * (1 + x ^ 2)) := by gcongr
    have h8 : D * (1 + x ^ 2) ≤ D * (1 + |x|) ^ 2 := by gcongr
    have h9 : P + P * (A * (1 + x ^ 2)) ≤ D * (1 + x ^ 2) := by
      have p1 : 0 ≤ P * x ^ 2 := by positivity
      have p2 : 0 ≤ P * (A * (1 + x ^ 2)) := by positivity
      have p3 : 0 ≤ P * (1 + x ^ 2) := by positivity
      rw [hD]; nlinarith
    linarith
  have h6 : |heatMean W τ x ψ| ≤ M := by
    have b1 := h.heatMean_mono hτ.2 x hψ.poly (PolyGrowth.const M) fun y => (abs_le.1 (hψ.le y)).2
    have b2 := h.heatMean_mono hτ.2 x (PolyGrowth.const (-M)) hψ.poly fun y => (abs_le.1 (hψ.le y)).1
    rw [h.heatMean_const hτ.2] at b1 b2
    exact abs_le.2 ⟨b2, b1⟩
  calc |testD W ψ η τ x| ≤ |heatMean W τ x (fun y => η y + ψ y * (y - deriv W y))| +
        |heatMean W τ x ψ| * |weightB W τ x| := by rw [← abs_mul, testD]; exact abs_sub _ _
    _ ≤ √D * (1 + |x|) + M * (K * (1 + |x|)) := by
        have := hK W h τ hτ x
        gcongr
    _ = _ := by ring

omit hψ

/-- `u_τ ≤ K (1 - κτ)^{-1/2} exp(κ x² / (2 (1 - κτ)))` -/
theorem exists_u_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, gaussAvg (heatWeight W) τ x ≤ K * quadAvg (1 - m / 2) τ x := by
  obtain ⟨hc, K, hK⟩ := h.heatGrowth_weight
  have h0 := h.kappa_pos
  have h1 := h.kappa_lt
  have hK0 : 0 ≤ K := by have := (abs_nonneg _).trans (hK 0); simpa using this
  have hg : HeatGrowth (1 - m / 2) fun y => K * Real.exp ((1 - m / 2) * y ^ 2 / 2) := ⟨by fun_prop, K, fun y => by
    rw [abs_of_nonneg (by positivity)]⟩
  refine ⟨K, hK0, fun τ hτ x => ?_⟩
  have h2 : (1 - m / 2) * τ < 1 := by nlinarith [hτ.1, hτ.2]
  rw [← gaussAvg_exp_sq hτ.1 h2, ← gaussAvg_const_mul]
  exact integral_mono (h.heatGrowth_weight.integrable_avg h0 h1 hτ.2 x) (hg.integrable_avg h0 h1 hτ.2 x)
    fun z => (le_abs_self _).trans (hK _)

/-- two-sided quadratic bound for `𝒱_τ` -/
theorem exists_abs_weightV_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, |weightV W τ x| ≤ K * (1 + |x|) ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := exists_le_weightV h.convex.pos h.C_nonneg
  have hm : 0 ≤ 1 / m := by have := h.convex.pos; positivity
  refine ⟨K + 1 / m, by positivity, fun τ hτ x => ?_⟩
  have h6 : 1 + x ^ 2 ≤ (1 + |x|) ^ 2 := by rw [← sq_abs x]; nlinarith [abs_nonneg x]
  have h7 : 1 ≤ (1 + |x|) ^ 2 := by nlinarith [sq_nonneg x]
  have h1 := hK W h τ hτ x
  have h2 := h.weightV_le hτ x
  have h3 : K * (1 + x ^ 2) ≤ K * (1 + |x|) ^ 2 := by gcongr
  have h4 : 1 / m * 1 ≤ 1 / m * (1 + |x|) ^ 2 := by gcongr
  rw [abs_le, add_mul]
  constructor <;> nlinarith [mul_nonneg hK0 (sq_nonneg (1 + |x|)), mul_nonneg hm (sq_nonneg (1 + |x|))]

end IsHeatWeight

/-- increment of a function whose derivative has at most linear or quadratic growth -/
theorem abs_sub_le_of_growth {F F' : ℝ → ℝ} (hd : ∀ x, HasDerivAt F (F' x) x) {K : ℝ} {n : ℕ} (hK0 : 0 ≤ K)
    (hK : ∀ x, |F' x| ≤ K * (1 + |x|) ^ n) (z y : ℝ) : |F y - F z| ≤ K * (1 + |z| + |y - z|) ^ n * |y - z| := by
  have := (convex_uIcc z y).norm_image_sub_le_of_norm_hasDerivWithin_le (f := F) (f' := F')
    (C := K * (1 + |z| + |y - z|) ^ n) (fun x _ => (hd x).hasDerivWithinAt) (fun x hx => ?_) left_mem_uIcc right_mem_uIcc
  · simpa only [Real.norm_eq_abs] using this
  · rw [Real.norm_eq_abs]
    refine (hK x).trans ?_
    have h1 : |x - z| ≤ |y - z| := abs_sub_left_of_mem_uIcc hx
    have h2 : |x| ≤ |z| + |x - z| := by have := abs_add_le z (x - z); rwa [add_sub_cancel] at this
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) n) hK0

end SGF
