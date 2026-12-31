module
public import SinkhornGradientFlow.Stationary.ConvexDensity
public import SinkhornGradientFlow.Stationary.GaussianAverage

/-! # The heat evolution of a weight `B = e^{y²/2 - W}`

Lemma A.1 (`sc:pot`) of the manuscript (lines 10929–10975): the formulas for `b_τ` and `𝒱_τ` obtained by
differentiation on `B`, the lower bounds, and joint continuity up to `τ = 0`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace SGF

/-- the hypotheses on `W = -log β` -/
structure IsHeatWeight (W : ℝ → ℝ) (m C : ℝ) : Prop where
  convex : IsConvexLine W m C
  le_one : m ≤ 1
  upper : ∀ y, deriv (deriv W) y ≤ C * (1 + y ^ 2)

/-- `B` -/
def heatWeight (W : ℝ → ℝ) (y : ℝ) : ℝ := Real.exp (y ^ 2 / 2 - W y)
/-- `b_τ` -/
def weightB (W : ℝ → ℝ) (τ : ℝ) : ℝ → ℝ := deriv fun x => Real.log (gaussAvg (heatWeight W) τ x)
/-- `𝒱_τ` -/
def weightV (W : ℝ → ℝ) (τ : ℝ) : ℝ → ℝ := deriv (weightB W τ)
/-- the average of `ψ(Y)`, where `Y` has density proportional to `g_τ(x - y) B(y)` -/
def heatMean (W : ℝ → ℝ) (τ x : ℝ) (ψ : ℝ → ℝ) : ℝ :=
  gaussAvg (fun y => ψ y * heatWeight W y) τ x / gaussAvg (heatWeight W) τ x

namespace IsHeatWeight
variable {W : ℝ → ℝ} {m C : ℝ} (h : IsHeatWeight W m C)
include h

theorem kappa_pos : 0 < 1 - m / 2 := by linarith [h.le_one]
theorem kappa_lt : 1 - m / 2 < 1 := by linarith [h.convex.pos]
theorem C_nonneg : 0 ≤ C := by
  have := h.convex.growth 0
  simp only [abs_zero, add_zero, mul_one] at this
  exact (abs_nonneg _).trans this

theorem continuous_weight : Continuous (heatWeight W) := by
  have := h.convex.contDiff.continuous
  unfold heatWeight; fun_prop

theorem heatGrowth {ψ : ℝ → ℝ} (hψ : PolyGrowth ψ) : HeatGrowth (1 - m / 2) fun y => ψ y * heatWeight W y := by
  obtain ⟨hc, K, n, hK⟩ := hψ
  obtain ⟨c, hcr⟩ := h.convex.exists_critical
  have hm := h.convex.pos
  have hK0 : 0 ≤ K := by
    have := (abs_nonneg _).trans (hK 0)
    simpa using this
  refine ⟨hc.mul h.continuous_weight, K * n.factorial * Real.exp (1 - W c + (1 + m * |c|) ^ 2 / m), fun y => ?_⟩
  have h1 : (1 + |y|) ^ n ≤ n.factorial * Real.exp (1 + |y|) := by
    have := Real.pow_div_factorial_le_exp (1 + |y|) (by positivity) n
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have h2 := h.convex.quadratic_le hcr y
  have h3 : (1 + m * |c|) * |y| ≤ (1 + m * |c|) ^ 2 / m + m / 4 * y ^ 2 := by
    rw [← sq_abs y]
    have : (1 + m * |c|) ^ 2 / m + m / 4 * |y| ^ 2 - (1 + m * |c|) * |y| = (m * |y| / 2 - (1 + m * |c|)) ^ 2 / m := by
      field_simp; ring
    have : 0 ≤ (m * |y| / 2 - (1 + m * |c|)) ^ 2 / m := by positivity
    linarith
  have h4 : c * y ≤ |c| * |y| := by rw [← abs_mul]; exact le_abs_self _
  have h5 : m * (c * y) ≤ m * (|c| * |y|) := by gcongr
  rw [abs_mul, heatWeight, abs_of_pos (Real.exp_pos _)]
  calc |ψ y| * Real.exp (y ^ 2 / 2 - W y)
      ≤ K * (n.factorial * Real.exp (1 + |y|)) * Real.exp (y ^ 2 / 2 - W y) := by
        gcongr
        exact (hK y).trans (by gcongr)
    _ = K * n.factorial * Real.exp (1 + |y| + (y ^ 2 / 2 - W y)) := by rw [Real.exp_add (1 + |y|)]; ring
    _ ≤ K * n.factorial * Real.exp ((1 - W c + (1 + m * |c|) ^ 2 / m) + (1 - m / 2) * y ^ 2 / 2) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have h6 : m / 2 * (y - c) ^ 2 = m / 2 * y ^ 2 - m * (c * y) + m / 2 * c ^ 2 := by ring
        have h7 : 0 ≤ m / 2 * c ^ 2 := by positivity
        rw [h6] at h2
        linarith
    _ = _ := by rw [Real.exp_add (1 - W c + (1 + m * |c|) ^ 2 / m)]; ring

theorem heatGrowth_weight : HeatGrowth (1 - m / 2) (heatWeight W) := by
  simpa using h.heatGrowth (PolyGrowth.const 1)

variable {τ : ℝ}

theorem u_pos (hτ : τ ≤ 1) (x : ℝ) : 0 < gaussAvg (heatWeight W) τ x :=
  h.heatGrowth_weight.avg_pos h.kappa_pos h.kappa_lt (fun y => Real.exp_pos _) hτ x

/-! ### the mean is a positive linear functional -/

theorem heatMean_const (hτ : τ ≤ 1) (x c : ℝ) : heatMean W τ x (fun _ => c) = c := by
  rw [heatMean, gaussAvg, integral_const_mul]
  exact mul_div_cancel_right₀ _ (h.u_pos hτ x).ne'

theorem heatMean_add (hτ : τ ≤ 1) (x : ℝ) {φ ψ : ℝ → ℝ} (h1 : PolyGrowth φ) (h2 : PolyGrowth ψ) :
    heatMean W τ x (fun y => φ y + ψ y) = heatMean W τ x φ + heatMean W τ x ψ := by
  rw [heatMean, heatMean, heatMean, ← add_div]
  congr 1
  rw [gaussAvg, gaussAvg, gaussAvg, ← integral_add
    ((h.heatGrowth h1).integrable_avg h.kappa_pos h.kappa_lt hτ x)
    ((h.heatGrowth h2).integrable_avg h.kappa_pos h.kappa_lt hτ x)]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only; ring)

omit h in
theorem heatMean_const_mul (x c : ℝ) (φ : ℝ → ℝ) : heatMean W τ x (fun y => c * φ y) = c * heatMean W τ x φ := by
  rw [heatMean, heatMean, ← mul_div_assoc]
  congr 1
  rw [gaussAvg, gaussAvg, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only; ring)

theorem heatMean_mono (hτ : τ ≤ 1) (x : ℝ) {φ ψ : ℝ → ℝ} (h1 : PolyGrowth φ) (h2 : PolyGrowth ψ)
    (hle : ∀ y, φ y ≤ ψ y) : heatMean W τ x φ ≤ heatMean W τ x ψ := by
  rw [heatMean, heatMean]
  refine div_le_div_of_nonneg_right ?_ (h.u_pos hτ x).le
  exact integral_mono ((h.heatGrowth h1).integrable_avg h.kappa_pos h.kappa_lt hτ x)
    ((h.heatGrowth h2).integrable_avg h.kappa_pos h.kappa_lt hτ x)
    fun z => mul_le_mul_of_nonneg_right (hle _) (Real.exp_pos _).le

theorem sq_heatMean_le (hτ : τ ≤ 1) (x : ℝ) {φ : ℝ → ℝ} (h1 : PolyGrowth φ) :
    heatMean W τ x φ ^ 2 ≤ heatMean W τ x fun y => φ y ^ 2 := by
  set a := heatMean W τ x φ
  have h2 := h.heatMean_mono hτ x (PolyGrowth.const 0) ((h1.add (PolyGrowth.const (-a))).pow 2) fun y => sq_nonneg _
  have h3 : (fun y => (φ y + -a) ^ 2) = fun y => φ y ^ 2 + (-(2 * a) * φ y + a ^ 2) := by funext y; ring
  rw [h.heatMean_const hτ, h3, h.heatMean_add hτ x (h1.pow 2) ((h1.const_mul _).add (PolyGrowth.const _)),
    h.heatMean_add hτ x (h1.const_mul _) (PolyGrowth.const _), h.heatMean_const hτ, heatMean_const_mul] at h2
  change 0 ≤ _ + (-(2 * a) * a + a ^ 2) at h2
  linarith

/-! ### differentiation on `B` -/

theorem polyGrowth_b0 : PolyGrowth fun y => y - deriv W y := by
  have := (PolyGrowth.id_sub 0).add (h.convex.polyGrowth_deriv.const_mul (-1))
  simpa [sub_eq_add_neg] using this

theorem polyGrowth_c0 : PolyGrowth fun y => 1 - deriv (deriv W) y := by
  have hc : Continuous (deriv (deriv W)) := h.convex.contDiff_deriv.continuous_deriv le_rfl
  have : PolyGrowth (deriv (deriv W)) := ⟨hc, C, 2, fun y => by
    rw [abs_of_nonneg (h.convex.pos.le.trans (h.convex.le y))]
    refine (h.upper y).trans (mul_le_mul_of_nonneg_left ?_ h.C_nonneg)
    nlinarith [abs_nonneg y, sq_abs y]⟩
  have := (PolyGrowth.const 1).add (this.const_mul (-1))
  simpa [sub_eq_add_neg] using this

theorem hasDerivAt_u (hτ : τ ≤ 1) (x : ℝ) : HasDerivAt (gaussAvg (heatWeight W) τ)
    (gaussAvg (fun y => (y - deriv W y) * heatWeight W y) τ x) x := by
  refine h.heatGrowth_weight.hasDerivAt_avg (h.heatGrowth h.polyGrowth_b0) (fun y => ?_) h.kappa_pos h.kappa_lt hτ x
  have := ((((hasDerivAt_id y).fun_pow 2).div_const 2).fun_sub (h.convex.hasDerivAt y)).exp
  refine this.congr_deriv ?_
  simp only [id, heatWeight]; push_cast; ring

theorem hasDerivAt_u' (hτ : τ ≤ 1) (x : ℝ) : HasDerivAt (gaussAvg (fun y => (y - deriv W y) * heatWeight W y) τ)
    (gaussAvg (fun y => ((1 - deriv (deriv W) y) + (y - deriv W y) ^ 2) * heatWeight W y) τ x) x := by
  refine (h.heatGrowth h.polyGrowth_b0).hasDerivAt_avg (h.heatGrowth (h.polyGrowth_c0.add (h.polyGrowth_b0.pow 2)))
    (fun y => ?_) h.kappa_pos h.kappa_lt hτ x
  have h1 := ((((hasDerivAt_id y).fun_pow 2).div_const 2).fun_sub (h.convex.hasDerivAt y)).exp
  have h2 := ((hasDerivAt_id y).fun_sub (h.convex.differentiable_deriv y).hasDerivAt).fun_mul h1
  refine h2.congr_deriv ?_
  simp only [id, heatWeight]; push_cast; ring

/-- `b_τ(x) = E b_0(Y)` -/
theorem weightB_eq (hτ : τ ≤ 1) (x : ℝ) : weightB W τ x = heatMean W τ x fun y => y - deriv W y :=
  ((h.hasDerivAt_u hτ x).log (h.u_pos hτ x).ne').deriv

/-- `𝒱_τ(x) = E b_0'(Y) + Var b_0(Y)` -/
theorem hasDerivAt_weightB (hτ : τ ≤ 1) (x : ℝ) : HasDerivAt (weightB W τ)
    (heatMean W τ x (fun y => (1 - deriv (deriv W) y) + (y - deriv W y) ^ 2) -
      heatMean W τ x (fun y => y - deriv W y) ^ 2) x := by
  have h1 := (h.hasDerivAt_u' hτ x).fun_div (h.hasDerivAt_u hτ x) (h.u_pos hτ x).ne'
  have h2 : weightB W τ = fun x => gaussAvg (fun y => (y - deriv W y) * heatWeight W y) τ x /
      gaussAvg (heatWeight W) τ x := funext fun x => h.weightB_eq hτ x
  rw [h2]
  refine h1.congr_deriv ?_
  have := (h.u_pos hτ x).ne'
  simp only [heatMean]
  field_simp

theorem weightV_eq (hτ : τ ≤ 1) (x : ℝ) : weightV W τ x =
    heatMean W τ x (fun y => (1 - deriv (deriv W) y) + (y - deriv W y) ^ 2) -
      heatMean W τ x (fun y => y - deriv W y) ^ 2 := (h.hasDerivAt_weightB hτ x).deriv

theorem contDiff_u (hτ : τ ∈ Icc (0 : ℝ) 1) : ContDiff ℝ 2 (gaussAvg (heatWeight W) τ) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x => (h.hasDerivAt_u hτ.2 x).differentiableAt, by simp, ?_⟩
  rw [show deriv (gaussAvg (heatWeight W) τ) = _ from funext fun x => (h.hasDerivAt_u hτ.2 x).deriv,
    contDiff_one_iff_deriv]
  refine ⟨fun x => (h.hasDerivAt_u' hτ.2 x).differentiableAt, ?_⟩
  rw [show deriv _ = _ from funext fun x => (h.hasDerivAt_u' hτ.2 x).deriv]
  exact (h.heatGrowth (h.polyGrowth_c0.add (h.polyGrowth_b0.pow 2))).continuous_avg h.kappa_pos h.kappa_lt hτ

/-- continuity up to time zero -/
theorem continuousOn_weightV : ContinuousOn (Function.uncurry (weightV W)) (Icc 0 1 ×ˢ univ) := by
  have hE {ψ : ℝ → ℝ} (hψ : PolyGrowth ψ) :
      ContinuousOn (fun p : ℝ × ℝ => heatMean W p.1 p.2 ψ) (Icc 0 1 ×ˢ univ) :=
    ((h.heatGrowth hψ).continuousOn_avg h.kappa_pos h.kappa_lt).div
      (h.heatGrowth_weight.continuousOn_avg h.kappa_pos h.kappa_lt) fun p hp => (h.u_pos hp.1.2 p.2).ne'
  refine ((hE (h.polyGrowth_c0.add (h.polyGrowth_b0.pow 2))).sub ((hE h.polyGrowth_b0).pow 2)).congr fun p hp => ?_
  exact h.weightV_eq hp.1.2 p.2

end IsHeatWeight
end SGF
