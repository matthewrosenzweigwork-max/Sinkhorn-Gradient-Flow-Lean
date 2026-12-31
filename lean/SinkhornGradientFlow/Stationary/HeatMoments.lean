module
public import SinkhornGradientFlow.Stationary.HeatWeight
public import Mathlib.Probability.Moments.MGFAnalytic

/-! # The conditional density `g_τ(x - y) B(y)` as an exponential family

Lemma A.1 (`sc:pot`) of the manuscript (display in lines 10946–10960): for `τ > 0`,
`b_τ(x) = (E Y - x) / τ`, `𝒱_τ(x) = (Var Y / τ - 1) / τ` and `𝒱_τ'(x) = E (Y - E Y)³ / τ³`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace SGF

/-- second moment about zero -/
theorem IsConvexLine.second_moment {J : ℝ → ℝ} {lam M : ℝ} (h : IsConvexLine J lam M) :
    lam ^ 2 * ∫ y, y ^ 2 * Real.exp (-J y) ≤ (2 * lam + deriv J 0 ^ 2) * ∫ y, Real.exp (-J y) := by
  have hl := h.pos
  have hm := h.monotone_sub 0
  have hid : PolyGrowth fun y : ℝ => y := by simpa using PolyGrowth.id_sub 0
  have e := h.integral_by_parts (φ := fun y => y) (φ' := fun _ => 1) (fun y => hasDerivAt_id y) hid (PolyGrowth.const 1)
  simp only [one_mul] at e
  have h1 : (2 * lam + deriv J 0 ^ 2) * ∫ y, Real.exp (-J y) =
      ∫ y, (2 * lam * (y * deriv J y) + deriv J 0 ^ 2) * Real.exp (-J y) := by
    have i1 : Integrable fun y => 2 * lam * (y * deriv J y * Real.exp (-J y)) :=
      (h.integrable (hid.mul h.polyGrowth_deriv)).const_mul _
    have : (fun y => (2 * lam * (y * deriv J y) + deriv J 0 ^ 2) * Real.exp (-J y)) = fun y =>
        2 * lam * (y * deriv J y * Real.exp (-J y)) + deriv J 0 ^ 2 * Real.exp (-J y) := by funext y; ring
    rw [this, integral_add i1 (h.integrable_exp.const_mul _), integral_const_mul, integral_const_mul, ← e]
    ring
  rw [h1, ← integral_const_mul]
  refine integral_mono ((h.integrable (hid.pow 2)).const_mul _)
    (h.integrable (((hid.mul h.polyGrowth_deriv).const_mul _).add (PolyGrowth.const _))) fun y => ?_
  simp only
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  -- `y J'(y) ≥ λ y² + J'(0) y`
  have h2 : lam * y ^ 2 + deriv J 0 * y ≤ y * deriv J y := by
    rcases le_total 0 y with hy | hy
    · have := hm hy
      simp only [sub_zero, mul_zero] at this
      nlinarith
    · have := hm hy
      simp only [sub_zero, mul_zero] at this
      nlinarith
  nlinarith [sq_nonneg (lam * y + deriv J 0)]

/-- `J(y) = (x - y)² / (2τ) - log B(y)` -/
def heatJ (W : ℝ → ℝ) (τ x y : ℝ) : ℝ := (x - y) ^ 2 / (2 * τ) - (y ^ 2 / 2 - W y)

namespace IsHeatWeight
variable {W : ℝ → ℝ} {m C : ℝ} (h : IsHeatWeight W m C) {τ : ℝ}
include h

theorem hasDerivAt_heatJ (hτ : 0 < τ) (x y : ℝ) : HasDerivAt (heatJ W τ x) ((y - x) / τ - (y - deriv W y)) y := by
  have h1 := (((hasDerivAt_id y).const_sub x).fun_pow 2).div_const (2 * τ)
  have h2 := ((((hasDerivAt_id y).fun_pow 2).div_const 2).fun_sub (h.convex.hasDerivAt y))
  refine (h1.fun_sub h2).congr_deriv ?_
  simp only [id]; push_cast; field_simp; ring

theorem deriv_heatJ (hτ : 0 < τ) (x : ℝ) : deriv (heatJ W τ x) = fun y => (y - x) / τ - (y - deriv W y) :=
  funext fun y => (h.hasDerivAt_heatJ hτ x y).deriv

theorem isConvexLine_heatJ (hτ : τ ∈ Ioc (0 : ℝ) 1) (x : ℝ) :
    IsConvexLine (heatJ W τ x) ((1 - τ * (1 - m)) / τ) ((1 + |x|) / τ + (C + 1)) where
  contDiff := by have := h.convex.contDiff; unfold heatJ; fun_prop
  pos := div_pos (by nlinarith [h.convex.pos, h.le_one, hτ.1, hτ.2]) hτ.1
  le y := by
    have h1 : HasDerivAt (fun y => (y - x) / τ - (y - deriv W y)) (1 / τ - (1 - deriv (deriv W) y)) y :=
      (((hasDerivAt_id y).sub_const x).div_const τ).fun_sub
        ((hasDerivAt_id y).fun_sub (h.convex.differentiable_deriv y).hasDerivAt)
    rw [h.deriv_heatJ hτ.1, h1.deriv]
    have h2 : (1 - τ * (1 - m)) / τ = 1 / τ - (1 - m) := by have := hτ.1.ne'; field_simp
    rw [h2]
    linarith [h.convex.le y]
  growth y := by
    rw [h.deriv_heatJ hτ.1]
    simp only
    have h1 : |(y - x) / τ| ≤ (1 + |x|) / τ * (1 + |y|) := by
      rw [abs_div, abs_of_pos hτ.1, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hτ.1.le
      nlinarith [abs_sub y x, mul_nonneg (abs_nonneg x) (abs_nonneg y)]
    have h2 := h.convex.growth y
    have h3 := abs_sub ((y - x) / τ) (y - deriv W y)
    have h4 := abs_sub y (deriv W y)
    linarith

theorem lam_bounds (hτ : τ ∈ Ioc (0 : ℝ) 1) : m ≤ 1 - τ * (1 - m) ∧ 1 - τ * (1 - m) ≤ 1 := by
  constructor <;> nlinarith [h.le_one, hτ.1, hτ.2]

theorem gaussAvg_eq (hτ : 0 < τ) {ψ : ℝ → ℝ} (hψ : PolyGrowth ψ) (x : ℝ) :
    gaussAvg (fun y => ψ y * heatWeight W y) τ x = (√(2 * Real.pi * τ))⁻¹ * ∫ y, ψ y * Real.exp (-heatJ W τ x y) := by
  rw [gaussAvg_eq_integral (fun y => ψ y * heatWeight W y) (hψ.1.mul h.continuous_weight) hτ, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [heatKernel, heatWeight, heatJ]
  rw [show -((x - y) ^ 2 / (2 * τ) - (y ^ 2 / 2 - W y)) = -(x - y) ^ 2 / (2 * τ) + (y ^ 2 / 2 - W y) by ring, Real.exp_add]
  ring

theorem heatMean_eq (hτ : 0 < τ) {ψ : ℝ → ℝ} (hψ : PolyGrowth ψ) (x : ℝ) :
    heatMean W τ x ψ = (∫ y, ψ y * Real.exp (-heatJ W τ x y)) / ∫ y, Real.exp (-heatJ W τ x y) := by
  have h1 := h.gaussAvg_eq hτ (PolyGrowth.const 1) x
  simp only [one_mul] at h1
  rw [heatMean, h.gaussAvg_eq hτ hψ, h1]
  exact mul_div_mul_left _ _ (by positivity)

/-! ### the exponential family -/

omit h in
/-- the base measure -/
def baseMeasure (W : ℝ → ℝ) (τ : ℝ) : Measure ℝ := volume.withDensity fun y => ENNReal.ofReal (Real.exp (-heatJ W τ 0 y))

omit h in
/-- `∫ yⁿ e^{ty} dμ_τ` -/
def expMoment (W : ℝ → ℝ) (τ : ℝ) (n : ℕ) (t : ℝ) : ℝ := ∫ y, y ^ n * Real.exp (t * y) ∂baseMeasure W τ

theorem expMoment_eq (hτ : 0 < τ) (n : ℕ) (x : ℝ) :
    expMoment W τ n (x / τ) = Real.exp (x ^ 2 / (2 * τ)) * ∫ y, y ^ n * Real.exp (-heatJ W τ x y) := by
  have hc := h.convex.contDiff.continuous
  have hm : Measurable fun y => Real.exp (-heatJ W τ 0 y) := by unfold heatJ; fun_prop
  rw [expMoment, baseMeasure, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_left_comm, mul_left_comm (Real.exp (x ^ 2 / (2 * τ))),
    ← Real.exp_add, ← Real.exp_add]
  congr 2
  simp only [heatJ]
  field_simp
  ring

theorem hasDerivAt_expMoment (hτ : τ ∈ Ioc (0 : ℝ) 1) (n : ℕ) (t : ℝ) :
    HasDerivAt (expMoment W τ n) (expMoment W τ (n + 1) t) t := by
  have hc := h.convex.contDiff.continuous
  have hm : Measurable fun y => Real.exp (-heatJ W τ 0 y) := by unfold heatJ; fun_prop
  have h1 : integrableExpSet (fun y : ℝ => y) (baseMeasure W τ) = univ := by
    refine eq_univ_of_forall fun t => ?_
    rw [integrableExpSet, mem_ofPred_eq, baseMeasure, integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have := ((h.isConvexLine_heatJ hτ (t * τ)).integrable_exp).const_mul (Real.exp ((t * τ) ^ 2 / (2 * τ)))
    refine this.congr (ae_of_all _ fun y => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
    congr 1
    have := hτ.1.ne'
    simp only [heatJ]
    field_simp
    ring
  exact hasDerivAt_integral_pow_mul_exp_real (X := fun y : ℝ => y) (μ := baseMeasure W τ) (t := t)
    (by rw [h1, interior_univ]; trivial) n

theorem expMoment_zero_pos (hτ : τ ∈ Ioc (0 : ℝ) 1) (x : ℝ) : 0 < expMoment W τ 0 (x / τ) := by
  rw [h.expMoment_eq hτ.1]
  simp only [pow_zero, one_mul]
  exact mul_pos (Real.exp_pos _) (h.isConvexLine_heatJ hτ x).mass_pos

/-- the moments of `Y` -/
theorem heatMean_pow (hτ : 0 < τ) (n : ℕ) (x : ℝ) :
    heatMean W τ x (fun y => y ^ n) = expMoment W τ n (x / τ) / expMoment W τ 0 (x / τ) := by
  have hid : PolyGrowth fun y : ℝ => y := by simpa using PolyGrowth.id_sub 0
  rw [h.heatMean_eq hτ (hid.pow n), h.expMoment_eq hτ, h.expMoment_eq hτ, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  simp only [pow_zero, one_mul]

omit h in
/-- `Var Y` in terms of the moments -/
def heatVar (W : ℝ → ℝ) (τ x : ℝ) : ℝ := heatMean W τ x (fun y => y ^ 2) - heatMean W τ x (fun y => y ^ 1) ^ 2

omit h in
/-- `E (Y - E Y)³` in terms of the moments -/
def heatThird (W : ℝ → ℝ) (τ x : ℝ) : ℝ := heatMean W τ x (fun y => y ^ 3) -
  3 * heatMean W τ x (fun y => y ^ 1) * heatMean W τ x (fun y => y ^ 2) + 2 * heatMean W τ x (fun y => y ^ 1) ^ 3

theorem hasDerivAt_heatMean_pow (hτ : τ ∈ Ioc (0 : ℝ) 1) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x => heatMean W τ x fun y => y ^ n) ((heatMean W τ x (fun y => y ^ (n + 1)) -
      heatMean W τ x (fun y => y ^ n) * heatMean W τ x (fun y => y ^ 1)) / τ) x := by
  have h1 : (fun x => heatMean W τ x fun y => y ^ n) =
      fun x => expMoment W τ n (x / τ) / expMoment W τ 0 (x / τ) := funext fun x => h.heatMean_pow hτ.1 n x
  have h0 := (h.expMoment_zero_pos hτ x).ne'
  have hd : HasDerivAt (fun x => x / τ) (1 / τ) x := (hasDerivAt_id x).div_const τ
  have h3 (n : ℕ) : HasDerivAt (fun x => expMoment W τ n (x / τ)) (expMoment W τ (n + 1) (x / τ) * (1 / τ)) x :=
    HasDerivAt.comp (h₂ := expMoment W τ n) (h := fun x => x / τ) x (h.hasDerivAt_expMoment hτ n (x / τ)) hd
  have h2 := (h3 n).fun_div (h3 0) h0
  rw [h1, h.heatMean_pow hτ.1, h.heatMean_pow hτ.1, h.heatMean_pow hτ.1]
  refine h2.congr_deriv ?_
  have := hτ.1.ne'
  simp only [zero_add]
  field_simp

/-- `b_τ(x) = (E Y - x) / τ` -/
theorem weightB_eq_mean (hτ : τ ∈ Ioc (0 : ℝ) 1) (x : ℝ) :
    weightB W τ x = (heatMean W τ x (fun y => y ^ 1) - x) / τ := by
  have hJ := h.isConvexLine_heatJ hτ x
  have hZ := hJ.mass_pos.ne'
  have e := hJ.integral_by_parts (φ := fun _ => 1) (φ' := fun _ => 0) (fun y => hasDerivAt_const y 1)
    (PolyGrowth.const 1) (PolyGrowth.const 0)
  simp only [zero_mul, integral_zero, one_mul] at e
  have hb := h.polyGrowth_b0
  have hid : PolyGrowth fun y : ℝ => y ^ 1 := (by simpa using PolyGrowth.id_sub 0 : PolyGrowth fun y : ℝ => y).pow 1
  have h1 := h.heatMean_eq hτ.1 hJ.polyGrowth_deriv x
  rw [← e, zero_div] at h1
  have h2 : deriv (heatJ W τ x) = fun y => (1 / τ * y ^ 1 + -(x / τ)) + -1 * (y - deriv W y) := by
    rw [h.deriv_heatJ hτ.1]; funext y; ring
  rw [h2, h.heatMean_add hτ.2 x ((hid.const_mul _).add (PolyGrowth.const _)) (hb.const_mul _),
    h.heatMean_add hτ.2 x (hid.const_mul _) (PolyGrowth.const _), h.heatMean_const hτ.2, heatMean_const_mul,
    heatMean_const_mul] at h1
  rw [h.weightB_eq hτ.2, sub_div, div_eq_mul_one_div, mul_comm _ (1 / τ)]
  linarith

/-- `𝒱_τ(x) = (Var Y / τ - 1) / τ` -/
theorem weightV_eq_var (hτ : τ ∈ Ioc (0 : ℝ) 1) (x : ℝ) : weightV W τ x = (heatVar W τ x / τ - 1) / τ := by
  rw [weightV, show weightB W τ = _ from funext fun x => h.weightB_eq_mean hτ x]
  have := ((h.hasDerivAt_heatMean_pow hτ 1 x).fun_sub (hasDerivAt_id x)).div_const τ
  refine (HasDerivAt.deriv this).trans ?_
  rw [heatVar]
  ring_nf

/-- `𝒱_τ'(x) = E (Y - E Y)³ / τ³` -/
theorem hasDerivAt_weightV (hτ : τ ∈ Ioc (0 : ℝ) 1) (x : ℝ) :
    HasDerivAt (weightV W τ) (heatThird W τ x / τ ^ 3) x := by
  rw [show weightV W τ = _ from funext fun x => h.weightV_eq_var hτ x]
  have := ((((h.hasDerivAt_heatMean_pow hτ 2 x).fun_sub ((h.hasDerivAt_heatMean_pow hτ 1 x).fun_pow 2)).div_const
    τ).sub_const 1).div_const τ
  refine this.congr_deriv ?_
  rw [heatThird]
  have := hτ.1.ne'
  push_cast
  field_simp
  ring

theorem contDiff_weightV (hτ : τ ∈ Ioc (0 : ℝ) 1) : ContDiff ℝ 1 (weightV W τ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (h.hasDerivAt_weightV hτ x).differentiableAt, ?_⟩
  rw [show deriv _ = _ from funext fun x => (h.hasDerivAt_weightV hτ x).deriv]
  have hc (n : ℕ) : Continuous fun x => heatMean W τ x fun y => y ^ n :=
    continuous_iff_continuousAt.2 fun x => (h.hasDerivAt_heatMean_pow hτ n x).continuousAt
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  unfold heatThird
  fun_prop

end IsHeatWeight
end SGF
