module
public import SinkhornGradientFlow.Flow.SharpRegularization
public import SinkhornGradientFlow.Flow.SharpLower
public import SinkhornGradientFlow.Flow.Oscillation
public import SinkhornGradientFlow.Nested.BoundedOrbit

/-! # Statements of the introduction and Section 2

l. 671–680 of the manuscript: the order of the largest asymptotic distance over all initial densities and all targets of the class, for fixed `m` and `L`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF

/-- for small coefficients the rate of Theorem 2.13 is comparable with `√(ε / log (1/ε))` -/
theorem sharpRate_order {m : ℝ} (hm : 0 < m) {e : ℝ} (h0 : 0 < e) (h1 : e < Real.exp (-(2 + 2 * |Real.log m|))) :
    √(1 / 2) * √(e / Real.log (1 / e)) ≤ sharpRate m e ∧ sharpRate m e ≤ √2 * √(e / Real.log (1 / e)) := by
  have hl : 2 + 2 * |Real.log m| < Real.log (1 / e) := by
    rw [one_div, Real.log_inv, lt_neg]; exact (Real.log_lt_iff_lt_exp h0).2 h1
  have e1 : Real.log (1 / (m * e)) = Real.log (1 / e) - Real.log m := by
    rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_mul hm.ne' h0.ne']; ring
  have a1 := le_abs_self (Real.log m)
  have a2 := neg_abs_le (Real.log m)
  have a3 := abs_nonneg (Real.log m)
  have hl0 : 0 < Real.log (1 / e) := by linarith
  rw [sharpRate, e1, ← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by norm_num)]
  constructor <;> refine Real.sqrt_le_sqrt ?_
  · rw [one_div_mul_eq_div, div_div]
    exact div_le_div_of_nonneg_left h0.le (by linarith) (by linarith)
  · rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) hl0]
    nlinarith

/-- **l. 671–680**: for fixed `m, L` the largest value of `limsup W₂(q_t, p)` over all initial densities and all targets of the class is of order `√(ε / log(1/ε))`;
the upper bound in every dimension, the lower bound for `d ≥ 3`. The distance is stated to be bounded for large times, since a real `limsup` is `0` in Lean when the
function is unbounded above; in the lower bound the `limsup` is positive, so the function is bounded there -/
theorem sup_limsup_order (d : ℕ) [NeZero d] {m L : ℝ} (hm : 0 < m) (hmL : m < L) : ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ δ < 1 ∧ ∀ ε : Coeff, ε.1 < δ →
    (∀ p ∈ targetClass (V := E d) ⊤ m L, ∀ q, IsFlow (fun _ => ε) p q → (q 0).meas ≪ volume →
      IsBoundedUnder (· ≤ ·) atTop (fun t => dist (q t) p) ∧ limsup (fun t => dist (q t) p) atTop ≤ C * √(ε.1 / Real.log (1 / ε.1))) ∧
    (3 ≤ d → ∃ p ∈ targetClass (V := E d) ⊤ m L, ∃ q, IsFlow (fun _ => ε) p q ∧ (q 0).meas ≪ volume ∧
      c * √(ε.1 / Real.log (1 / ε.1)) ≤ limsup (fun t => dist (q t) p) atTop) := by
  obtain ⟨c, C, δ, hc, hC, hδ, h⟩ := sharp_regularization d (L / m)
  refine ⟨c * √(1 / 2), C * √2, min (δ / m) (Real.exp (-(2 + 2 * |Real.log m|))), by positivity, by positivity, by positivity,
    (min_le_right _ _).trans_lt (Real.exp_lt_one_iff.2 (by linarith [abs_nonneg (Real.log m)])), fun ε hε => ?_⟩
  obtain ⟨r1, r2⟩ := sharpRate_order hm ε.2 (hε.trans_le (min_le_right _ _))
  obtain ⟨h1, h2⟩ := h m L ε hm hmL rfl (by rw [mul_comm]; exact (lt_div_iff₀ hm).1 (hε.trans_le (min_le_left _ _)))
  refine ⟨fun p hp q hq hac => ?_, fun hd => ?_⟩
  · have hp2 := targetClass_two_of_top hp
    refine ⟨isBoundedUnder_dist_flow hm ε hp2 hq, (h1 p hp2 q hq hac).trans ?_⟩
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left r2 hC.le
  · obtain ⟨p, hp, -, B, 𝒰, φ, ⟨-, q₀, hq₀, hqa⟩, -, hpU, -, hφ, h3⟩ := h2 hd
    have hp2 := targetClass_two_of_top hp
    obtain ⟨U, hU, g1, _, hpU'⟩ := id hp2
    obtain ⟨q, hq, h0⟩ := exists_isFlow (ε := fun _ => ε) continuous_const hm ⟨U, hU, g1, hpU'⟩ q₀
    refine ⟨p, hp, q, hq, by rw [h0]; exact hqa.choose_spec.2.2 ▸ withDensity_absolutelyContinuous _ _, ?_⟩
    refine le_limsup_of_frequently_le (Eventually.frequently ?_) (isBoundedUnder_dist_flow hm ε hp2 hq)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h4 := (h3 p ⟨hpU, hp⟩ q hq (h0 ▸ hq₀) t ht).1
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left r1 hc.le).trans (h4.trans ((le_abs_self _).trans (abs_integral_sub_le_dist hφ (q t) p)))

end SGF
