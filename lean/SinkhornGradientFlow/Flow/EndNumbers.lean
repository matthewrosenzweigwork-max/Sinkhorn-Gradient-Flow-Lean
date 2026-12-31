module
public import SinkhornGradientFlow.Independent.EndSetup
import SinkhornGradientFlow.Flow.EndClip
import SinkhornGradientFlow.Flow.PathResidual

/-! # The exponents of l. 18431–18442

`x = log(1/t)`, `λ = 1/0.91`, `A = 5000 x` and `T = A + D = 5016 x`; `w = e^{0.05 x}` bounds every power of `x`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
noncomputable section
namespace SGF.EndText

theorem tendsto_log_one_div : Tendsto (fun t : ℝ => Real.log (1 / t)) (𝓝[>] 0) atTop :=
  Real.tendsto_log_atTop.comp ((tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).congr fun t => (one_div t).symm)

/-- every power of `log(1/t)` is below every negative power of `t` -/
theorem eventually_polylog_le (K : ℝ) {Λ δ : ℝ} (hΛ : 0 ≤ Λ) (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), |K| * (1 + cutL Λ t) ^ |K| ≤ Real.exp (δ * Real.log (1 / t)) := by
  have h1 : Tendsto (fun t : ℝ => √(Real.log (1 / t))) (𝓝[>] 0) atTop := Real.tendsto_sqrt_atTop.comp tendsto_log_one_div
  filter_upwards [h1.eventually (eventually_ge_atTop 1), h1.eventually (eventually_ge_atTop (|K| * (1 + Λ) / δ)), tendsto_log_one_div.eventually (eventually_ge_atTop 0)]
    with t h2 h3 h4
  have hs : √(Real.log (1 / t)) ^ 2 = Real.log (1 / t) := Real.sq_sqrt h4
  rw [cutL]
  set s := √(Real.log (1 / t))
  have hK := abs_nonneg K
  have hy : 0 < 1 + Λ * s := by positivity
  have e1 : (1 + Λ * s) ^ |K| ≤ Real.exp (|K| * (Λ * s)) := by
    rw [Real.rpow_def_of_pos hy, mul_comm]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hK)
    linarith [Real.log_le_sub_one_of_pos hy]
  have e2 : |K| ≤ Real.exp |K| := by linarith [Real.add_one_le_exp |K|]
  calc |K| * (1 + Λ * s) ^ |K| ≤ Real.exp |K| * Real.exp (|K| * (Λ * s)) := mul_le_mul e2 e1 (by positivity) (Real.exp_pos _).le
    _ = Real.exp (|K| * (1 + Λ * s)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ _ := by
      refine Real.exp_le_exp.2 ?_
      rw [← hs]
      rw [div_le_iff₀ hδ] at h3
      calc |K| * (1 + Λ * s) ≤ |K| * (1 + Λ) * s := by nlinarith
        _ ≤ s * δ * s := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = _ := by ring

theorem numbers_sup {x β Q T : ℝ} (hx : 0 ≤ x) (hw : 4 ≤ Real.exp (0.05 * x)) (hT : T = 5016 * x) (hTw : T ≤ Real.exp (0.05 * x))
    (hβ0 : 0 ≤ β) (hβ : β ≤ Real.exp (0.05 * x) * Real.exp (-47 * x)) (hQ0 : 0 ≤ Q) (hQ : Q ≤ Real.exp (0.05 * x)) :
    Real.exp ((0.91 : ℝ)⁻¹ * T) * ((Real.exp (-20000 * x) + β * Real.exp (-((0.91 : ℝ)⁻¹ * (5000 * x)))) * (1 + Real.exp x * Q * T) * T) ≤ Real.exp (-28 * x) := by
  have hl : (0.91 : ℝ)⁻¹ ≤ 1.0990 := by norm_num
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  set w := Real.exp (0.05 * x)
  have hw0 : 0 < w := Real.exp_pos _
  have h1 : Real.exp ((0.91 : ℝ)⁻¹ * T) * (Real.exp (-20000 * x) + β * Real.exp (-((0.91 : ℝ)⁻¹ * (5000 * x)))) ≤ 2 * w * Real.exp (-29.4 * x) := by
    have a1 : Real.exp ((0.91 : ℝ)⁻¹ * T) * Real.exp (-20000 * x) ≤ Real.exp (-29.4 * x) := by
      rw [← Real.exp_add, hT]; exact Real.exp_le_exp.2 (by nlinarith)
    have a2 : Real.exp ((0.91 : ℝ)⁻¹ * T) * (β * Real.exp (-((0.91 : ℝ)⁻¹ * (5000 * x)))) ≤ w * Real.exp (-29.4 * x) := by
      calc _ ≤ Real.exp ((0.91 : ℝ)⁻¹ * T) * (w * Real.exp (-47 * x) * Real.exp (-((0.91 : ℝ)⁻¹ * (5000 * x)))) := by gcongr
        _ = w * Real.exp ((0.91 : ℝ)⁻¹ * T + -47 * x + -((0.91 : ℝ)⁻¹ * (5000 * x))) := by rw [Real.exp_add, Real.exp_add]; ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hw0.le
          rw [hT]; nlinarith
    have a3 := Real.exp_pos (-29.4 * x)
    rw [mul_add]
    nlinarith
  have h2 : 1 + Real.exp x * Q * T ≤ 2 * (Real.exp x * w * w) := by
    have b1 : Real.exp x * Q * T ≤ Real.exp x * w * w := by gcongr
    have b2 : 1 ≤ Real.exp x := Real.one_le_exp hx
    have b3 : 1 ≤ Real.exp x * w * w := by
      calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
        _ ≤ _ := by gcongr <;> linarith
    linarith
  calc _ = (Real.exp ((0.91 : ℝ)⁻¹ * T) * (Real.exp (-20000 * x) + β * Real.exp (-((0.91 : ℝ)⁻¹ * (5000 * x))))) * (1 + Real.exp x * Q * T) * T := by ring
    _ ≤ (2 * w * Real.exp (-29.4 * x)) * (2 * (Real.exp x * w * w)) * w := by gcongr
    _ = 4 * w ^ 4 * (Real.exp (-29.4 * x) * Real.exp x) := by ring
    _ ≤ w * w ^ 4 * (Real.exp (-29.4 * x) * Real.exp x) := by gcongr
    _ = Real.exp (-28.15 * x) := by
      rw [← pow_succ', ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

theorem numbers_first {x β C T : ℝ} (hx : 0 ≤ x) (hw : 4 ≤ Real.exp (0.05 * x)) (hT : T = 5016 * x) (hTw : T ≤ Real.exp (0.05 * x))
    (hβ0 : 0 ≤ β) (hβ : β ≤ Real.exp (0.05 * x) * Real.exp (-47 * x)) (hC0 : 0 ≤ C) (hC : C ≤ Real.exp (0.05 * x)) :
    Real.exp ((0.91 : ℝ)⁻¹ * T) * (((Real.exp (-20000 * x) + β * Real.exp (-((0.91 : ℝ)⁻¹ * (5000 * x)))) + Real.exp x * (C * Real.exp (x / 4) *
      √((Real.exp (-20000 * x) + β * Real.exp (-(2 * (0.91 : ℝ)⁻¹ * (5000 * x)))) * T))) * T) ≤ 1 := by
  have hl : (0.91 : ℝ)⁻¹ ≤ 1.0990 := by norm_num
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  set w := Real.exp (0.05 * x)
  have hw0 : 0 < w := Real.exp_pos _
  have h1 : Real.exp ((0.91 : ℝ)⁻¹ * T) * (Real.exp (-20000 * x) + β * Real.exp (-((0.91 : ℝ)⁻¹ * (5000 * x)))) ≤ 2 * w * Real.exp (-29.4 * x) := by
    have a1 : Real.exp ((0.91 : ℝ)⁻¹ * T) * Real.exp (-20000 * x) ≤ Real.exp (-29.4 * x) := by
      rw [← Real.exp_add, hT]; exact Real.exp_le_exp.2 (by nlinarith)
    have a2 : Real.exp ((0.91 : ℝ)⁻¹ * T) * (β * Real.exp (-((0.91 : ℝ)⁻¹ * (5000 * x)))) ≤ w * Real.exp (-29.4 * x) := by
      calc _ ≤ Real.exp ((0.91 : ℝ)⁻¹ * T) * (w * Real.exp (-47 * x) * Real.exp (-((0.91 : ℝ)⁻¹ * (5000 * x)))) := by gcongr
        _ = w * Real.exp ((0.91 : ℝ)⁻¹ * T + -47 * x + -((0.91 : ℝ)⁻¹ * (5000 * x))) := by rw [Real.exp_add, Real.exp_add]; ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hw0.le
          rw [hT]; nlinarith
    have a3 := Real.exp_pos (-29.4 * x)
    rw [mul_add]
    nlinarith
  have h2 : Real.exp ((0.91 : ℝ)⁻¹ * T) * √((Real.exp (-20000 * x) + β * Real.exp (-(2 * (0.91 : ℝ)⁻¹ * (5000 * x)))) * T) ≤ Real.exp (-5.8 * x) := by
    have b0 : Real.exp ((0.91 : ℝ)⁻¹ * T) = √(Real.exp (2 * (0.91 : ℝ)⁻¹ * T)) := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
    rw [b0, ← Real.sqrt_mul (Real.exp_pos _).le]
    refine Real.sqrt_le_left (Real.exp_pos _).le |>.2 ?_
    have b1 : Real.exp (2 * (0.91 : ℝ)⁻¹ * T) * Real.exp (-20000 * x) ≤ w * Real.exp (-11.8 * x) := by
      rw [← Real.exp_add]
      refine (Real.exp_le_exp.2 ?_).trans (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith))
      rw [hT]; nlinarith
    have b2 : Real.exp (2 * (0.91 : ℝ)⁻¹ * T) * (β * Real.exp (-(2 * (0.91 : ℝ)⁻¹ * (5000 * x)))) ≤ w * Real.exp (-11.8 * x) := by
      calc _ ≤ Real.exp (2 * (0.91 : ℝ)⁻¹ * T) * (w * Real.exp (-47 * x) * Real.exp (-(2 * (0.91 : ℝ)⁻¹ * (5000 * x)))) := by gcongr
        _ = w * Real.exp (2 * (0.91 : ℝ)⁻¹ * T + -47 * x + -(2 * (0.91 : ℝ)⁻¹ * (5000 * x))) := by rw [Real.exp_add, Real.exp_add]; ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hw0.le
          rw [hT]; nlinarith
    calc _ = (Real.exp (2 * (0.91 : ℝ)⁻¹ * T) * Real.exp (-20000 * x) + Real.exp (2 * (0.91 : ℝ)⁻¹ * T) * (β * Real.exp (-(2 * (0.91 : ℝ)⁻¹ * (5000 * x))))) * T := by ring
      _ ≤ (w * Real.exp (-11.8 * x) + w * Real.exp (-11.8 * x)) * w := by gcongr
      _ = 2 * w ^ 2 * Real.exp (-11.8 * x) := by ring
      _ ≤ w * w ^ 2 * Real.exp (-11.8 * x) := by gcongr; linarith
      _ = Real.exp (-11.65 * x) := by rw [← pow_succ', ← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ _ := by rw [← Real.exp_natCast_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
  have h3 : Real.exp (-4 * x) ≤ 1 / 4 := by
    rw [neg_mul, Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (hw.trans (Real.exp_le_exp.2 (by linarith)))
  calc _ = (Real.exp ((0.91 : ℝ)⁻¹ * T) * (Real.exp (-20000 * x) + β * Real.exp (-((0.91 : ℝ)⁻¹ * (5000 * x))))) * T +
        Real.exp x * C * Real.exp (x / 4) * (Real.exp ((0.91 : ℝ)⁻¹ * T) * √((Real.exp (-20000 * x) + β * Real.exp (-(2 * (0.91 : ℝ)⁻¹ * (5000 * x)))) * T)) * T := by ring
    _ ≤ (2 * w * Real.exp (-29.4 * x)) * w + Real.exp x * w * Real.exp (x / 4) * Real.exp (-5.8 * x) * w := by gcongr
    _ = 2 * w ^ 2 * Real.exp (-29.4 * x) + w ^ 2 * (Real.exp x * Real.exp (x / 4) * Real.exp (-5.8 * x)) := by ring
    _ ≤ 2 * Real.exp (-4 * x) + Real.exp (-4 * x) := by
      have c1 : w ^ 2 * Real.exp (-29.4 * x) ≤ Real.exp (-4 * x) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]; exact Real.exp_le_exp.2 (by push_cast; linarith)
      have c2 : w ^ 2 * (Real.exp x * Real.exp (x / 4) * Real.exp (-5.8 * x)) ≤ Real.exp (-4 * x) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by push_cast; linarith)
      linarith
    _ ≤ 1 := by linarith

end SGF.EndText
