module
public import SinkhornGradientFlow.Stationary.HeatMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The bounds of Lemma A.1 for a weight `B = e^{y²/2 - W}`

Lemma A.1 (`sc:pot`) of the manuscript (lines 10961–11020): linear growth of `b_τ`, the bounds on `𝒱_τ`, and
`∫_{-L}^{L} |𝒱_τ'| ≤ C L τ^{-3/4}`. -/

public section
open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace SGF
namespace IsHeatWeight
variable {W : ℝ → ℝ} {m C : ℝ} (h : IsHeatWeight W m C) {τ : ℝ}
include h

theorem mean_sq_le (hτ : τ ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    heatMean W τ x (fun y => y ^ 2) ≤ (2 * m + 2 * C ^ 2 + 3) / m ^ 2 * (1 + x ^ 2) := by
  have hm := h.convex.pos
  have hm1 := h.le_one
  rcases hτ.1.eq_or_lt with h0 | h0
  · subst h0
    rw [heatMean, gaussAvg_zero, gaussAvg_zero, mul_div_cancel_right₀ _ (show heatWeight W x ≠ 0 from (Real.exp_pos _).ne'),
      div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    have : m ^ 2 ≤ 1 := pow_le_one₀ hm.le hm1
    have h1 : x ^ 2 * m ^ 2 ≤ x ^ 2 := mul_le_of_le_one_right (sq_nonneg x) this
    nlinarith [mul_nonneg (add_nonneg (mul_nonneg zero_le_two hm.le) (mul_nonneg zero_le_two (sq_nonneg C)))
      (add_nonneg zero_le_one (sq_nonneg x)), sq_nonneg x]
  have hτ' : τ ∈ Ioc (0 : ℝ) 1 := ⟨h0, hτ.2⟩
  have hJ := h.isConvexLine_heatJ hτ' x
  have hZ := hJ.mass_pos
  have h1 := hJ.second_moment
  have hid : PolyGrowth fun y : ℝ => y := by simpa using PolyGrowth.id_sub 0
  rw [h.heatMean_eq h0 (hid.pow 2), div_le_iff₀ hZ]
  set I := ∫ y, y ^ 2 * Real.exp (-heatJ W τ x y)
  set Z := ∫ y, Real.exp (-heatJ W τ x y)
  have hI : 0 ≤ I := integral_nonneg fun y => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  obtain ⟨l1, l2⟩ := h.lam_bounds hτ'
  set l := 1 - τ * (1 - m)
  rw [h.deriv_heatJ h0] at h1
  simp only [zero_sub] at h1
  have h2 : l ^ 2 * I ≤ (2 * (l * τ) + (-x + τ * deriv W 0) ^ 2) * Z := by
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg τ)
    have e1 : τ ^ 2 * ((l / τ) ^ 2 * I) = l ^ 2 * I := by field_simp
    have e2 : τ ^ 2 * ((2 * (l / τ) + (-x / τ - -deriv W 0) ^ 2) * Z) =
        (2 * (l * τ) + (-x + τ * deriv W 0) ^ 2) * Z := by field_simp; ring
    rwa [e1, e2] at this
  have h3 : m ^ 2 * I ≤ l ^ 2 * I := by gcongr
  have h4 : 2 * (l * τ) + (-x + τ * deriv W 0) ^ 2 ≤ (2 * m + 2 * C ^ 2 + 3) * (1 + x ^ 2) := by
    have h5 : (τ * deriv W 0) ^ 2 ≤ C ^ 2 := by
      have h6 := h.convex.growth 0
      simp only [abs_zero, add_zero, mul_one] at h6
      have h7 : |τ * deriv W 0| ≤ C := by
        rw [abs_mul, abs_of_pos h0]
        exact (mul_le_of_le_one_left (abs_nonneg _) hτ.2).trans h6
      rw [← sq_abs]
      gcongr
    have h6 : l * τ ≤ 1 := mul_le_one₀ l2 h0.le hτ.2
    have h8 : l * τ ≤ m + 1 / 2 := by
      have : (1 - τ * (1 - m)) * τ ≤ m + 1 / 2 := by nlinarith [sq_nonneg (τ * 2 - 1), h0.le, hτ.2, mul_nonneg h0.le (sub_nonneg.2 hτ.2)]
      exact this
    nlinarith [sq_nonneg (x + τ * deriv W 0), mul_nonneg (sq_nonneg C) (sq_nonneg x), mul_nonneg hm.le (sq_nonneg x)]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h4 hZ.le]

omit h in
/-- linear growth of `b_τ` -/
theorem exists_weightB_le (hm : 0 < m) (hC : 0 ≤ C) : ∃ K : ℝ, 0 ≤ K ∧ ∀ W : ℝ → ℝ, IsHeatWeight W m C → ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, |weightB W τ x| ≤ K * (1 + |x|) := by
  set A := (2 * m + 2 * C ^ 2 + 3) / m ^ 2
  have hA : 0 ≤ A := by positivity
  set D := 2 * (C + 1) ^ 2 * (2 + 2 * A) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨√D, Real.sqrt_nonneg _, fun W h τ hτ x => ?_⟩
  have hid : PolyGrowth fun y : ℝ => y := by simpa using PolyGrowth.id_sub 0
  have h1 := h.sq_heatMean_le hτ.2 x h.polyGrowth_b0
  have h2 := h.heatMean_mono hτ.2 x (h.polyGrowth_b0.pow 2)
    ((PolyGrowth.const (2 * (C + 1) ^ 2)).add ((hid.pow 2).const_mul (2 * (C + 1) ^ 2))) fun y => by
      have h3 : |y - deriv W y| ≤ (C + 1) * (1 + |y|) := by
        have := h.convex.growth y
        have := abs_sub y (deriv W y)
        nlinarith
      rw [← sq_abs]
      calc |y - deriv W y| ^ 2 ≤ ((C + 1) * (1 + |y|)) ^ 2 := by gcongr
        _ ≤ _ := by
          rw [mul_pow, ← sq_abs y]
          nlinarith [mul_nonneg (sq_nonneg (C + 1)) (sq_nonneg (|y| - 1))]
  rw [h.heatMean_add hτ.2 x (PolyGrowth.const _) ((hid.pow 2).const_mul _), h.heatMean_const hτ.2,
    heatMean_const_mul] at h2
  have h4 := h.mean_sq_le hτ x
  rw [h.weightB_eq hτ.2]
  have h5 : heatMean W τ x (fun y => y - deriv W y) ^ 2 ≤ (√D * (1 + |x|)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hD0]
    refine (h1.trans h2).trans ?_
    have h6 : 1 + x ^ 2 ≤ (1 + |x|) ^ 2 := by rw [← sq_abs x]; nlinarith [abs_nonneg x]
    have h7 : 2 * (C + 1) ^ 2 * heatMean W τ x (fun y => y ^ 2) ≤ 2 * (C + 1) ^ 2 * (A * (1 + x ^ 2)) := by gcongr
    have h8 : D * (1 + x ^ 2) ≤ D * (1 + |x|) ^ 2 := by gcongr
    have h9 : 2 * (C + 1) ^ 2 + 2 * (C + 1) ^ 2 * (A * (1 + x ^ 2)) ≤ D * (1 + x ^ 2) := by
      have p1 : 0 ≤ 2 * (C + 1) ^ 2 * x ^ 2 := by positivity
      have p2 : 0 ≤ 2 * (C + 1) ^ 2 * (A * (1 + x ^ 2)) := by positivity
      have p3 : 0 ≤ 2 * (C + 1) ^ 2 * (1 + x ^ 2) := by positivity
      rw [hD]; nlinarith
    linarith
  exact abs_le_of_sq_le_sq h5 (by positivity)

omit h in
/-- the quadratic lower bound on `𝒱_τ` -/
theorem exists_le_weightV (hm : 0 < m) (hC : 0 ≤ C) : ∃ K : ℝ, 0 ≤ K ∧ ∀ W : ℝ → ℝ, IsHeatWeight W m C → ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, -(K * (1 + x ^ 2)) ≤ weightV W τ x := by
  set A := (2 * m + 2 * C ^ 2 + 3) / m ^ 2
  have hA : 0 ≤ A := by positivity
  refine ⟨C * (1 + A), by positivity, fun W h τ hτ x => ?_⟩
  have hid : PolyGrowth fun y : ℝ => y := by simpa using PolyGrowth.id_sub 0
  have h1 := h.sq_heatMean_le hτ.2 x h.polyGrowth_b0
  have h2 := h.heatMean_mono hτ.2 x ((PolyGrowth.const (-C)).add ((hid.pow 2).const_mul (-C))) h.polyGrowth_c0
    fun y => by have := h.upper y; linarith
  rw [h.heatMean_add hτ.2 x (PolyGrowth.const _) ((hid.pow 2).const_mul _), h.heatMean_const hτ.2,
    heatMean_const_mul] at h2
  rw [h.weightV_eq hτ.2, h.heatMean_add hτ.2 x h.polyGrowth_c0 (h.polyGrowth_b0.pow 2)]
  have h3 := mul_le_mul_of_nonneg_left (h.mean_sq_le hτ x) hC
  nlinarith [mul_nonneg hC (sq_nonneg x)]

/-- central moments of `Y` -/
theorem heatVar_eq (hτ : τ ∈ Ioc (0 : ℝ) 1) (x : ℝ) : 0 ≤ heatVar W τ x ∧
    heatVar W τ x = heatMean W τ x fun y => (y - heatMean W τ x (fun y => y ^ 1)) ^ 2 := by
  have hid : PolyGrowth fun y : ℝ => y ^ 1 :=
    (by simpa using PolyGrowth.id_sub 0 : PolyGrowth fun y : ℝ => y).pow 1
  have hsq : PolyGrowth fun y : ℝ => y ^ 2 := (by simpa using PolyGrowth.id_sub 0 : PolyGrowth fun y : ℝ => y).pow 2
  refine ⟨?_, ?_⟩
  · have := h.sq_heatMean_le hτ.2 x hid
    simp only [pow_one] at this
    simp only [heatVar, pow_one]
    linarith
  · set a := heatMean W τ x (fun y => y ^ 1) with ha
    have : (fun y => (y - a) ^ 2) = fun y => y ^ 2 + (-(2 * a) * y ^ 1 + a ^ 2) := by funext y; ring
    rw [this, h.heatMean_add hτ.2 x hsq ((hid.const_mul _).add (PolyGrowth.const _)),
      h.heatMean_add hτ.2 x (hid.const_mul _) (PolyGrowth.const _), h.heatMean_const hτ.2, heatMean_const_mul, ← ha,
      heatVar, ← ha]
    ring

theorem heatThird_eq (hτ : τ ∈ Ioc (0 : ℝ) 1) (x : ℝ) :
    heatThird W τ x = heatMean W τ x fun y => (y - heatMean W τ x (fun y => y ^ 1)) ^ 3 := by
  have hi : PolyGrowth fun y : ℝ => y := by simpa using PolyGrowth.id_sub 0
  set a := heatMean W τ x (fun y => y ^ 1) with ha
  have : (fun y => (y - a) ^ 3) = fun y => y ^ 3 + (-(3 * a) * y ^ 2 + (3 * a ^ 2 * y ^ 1 + -a ^ 3)) := by
    funext y; ring
  rw [this, h.heatMean_add hτ.2 x (hi.pow 3) (((hi.pow 2).const_mul _).add (((hi.pow 1).const_mul _).add
      (PolyGrowth.const _))), h.heatMean_add hτ.2 x ((hi.pow 2).const_mul _) (((hi.pow 1).const_mul _).add
      (PolyGrowth.const _)), h.heatMean_add hτ.2 x ((hi.pow 1).const_mul _) (PolyGrowth.const _),
    h.heatMean_const hτ.2, heatMean_const_mul, heatMean_const_mul, ← ha, heatThird, ← ha]
  ring

theorem mean_identity (hτ : τ ∈ Ioc (0 : ℝ) 1) (x : ℝ) : ∫ y, y * Real.exp (-heatJ W τ x y) =
    heatMean W τ x (fun y => y ^ 1) * ∫ y, Real.exp (-heatJ W τ x y) := by
  have hi : PolyGrowth fun y : ℝ => y := by simpa using PolyGrowth.id_sub 0
  rw [h.heatMean_eq hτ.1 (hi.pow 1), div_mul_cancel₀ _ (h.isConvexLine_heatJ hτ x).mass_pos.ne']
  simp only [pow_one]

/-- `(1 - τ (1 - m)) Var Y ≤ τ` -/
theorem heatVar_le (hτ : τ ∈ Ioc (0 : ℝ) 1) (x : ℝ) : (1 - τ * (1 - m)) * heatVar W τ x ≤ τ := by
  have hJ := h.isConvexLine_heatJ hτ x
  have h1 := (hJ.moments (h.mean_identity hτ x)).1
  rw [(h.heatVar_eq hτ x).2, h.heatMean_eq hτ.1 ((PolyGrowth.id_sub _).pow 2), ← mul_div_assoc,
    div_le_iff₀ hJ.mass_pos]
  rw [div_mul_eq_mul_div, div_le_iff₀ hτ.1] at h1
  linarith

theorem neg_inv_le_weightV (hτ : τ ∈ Ioc (0 : ℝ) 1) (x : ℝ) : -(1 / τ) ≤ weightV W τ x := by
  rw [h.weightV_eq_var hτ, neg_div', div_le_div_iff_of_pos_right hτ.1]
  have := div_nonneg (h.heatVar_eq hτ x).1 hτ.1.le
  linarith

theorem weightV_le (hτ : τ ∈ Icc (0 : ℝ) 1) (x : ℝ) : weightV W τ x ≤ 1 / m := by
  have hm := h.convex.pos
  rcases hτ.1.eq_or_lt with h0 | h0
  · subst h0
    have he : heatWeight W x ≠ 0 := (Real.exp_pos (x ^ 2 / 2 - W x)).ne'
    rw [h.weightV_eq zero_le_one, heatMean, heatMean, gaussAvg_zero, gaussAvg_zero, gaussAvg_zero,
      mul_div_cancel_right₀ _ he, mul_div_cancel_right₀ _ he]
    have := h.convex.le x
    have : 1 ≤ 1 / m := by rw [le_div_iff₀ hm]; linarith [h.le_one]
    linarith
  have hτ' : τ ∈ Ioc (0 : ℝ) 1 := ⟨h0, hτ.2⟩
  have h1 := h.heatVar_le hτ' x
  obtain ⟨l1, l2⟩ := h.lam_bounds hτ'
  have h2 := (h.heatVar_eq hτ' x).1
  rw [h.weightV_eq_var hτ', div_le_iff₀ h0, sub_le_iff_le_add, div_le_iff₀ h0]
  have h3 : heatVar W τ x * m ≤ (τ + m) * τ := by
    have h4 : (1 - τ * (1 - m)) * (heatVar W τ x * m) ≤ (1 - τ * (1 - m)) * ((τ + m) * τ) := by
      have h5 : m * τ ≤ (1 - τ * (1 - m)) * ((τ + m) * τ) := by
        have : m ≤ (1 - τ * (1 - m)) * (τ + m) := by
          nlinarith [mul_nonneg h0.le (sub_nonneg.2 h.le_one), mul_nonneg h0.le (sub_nonneg.2 hτ.2),
            mul_nonneg (mul_nonneg h0.le (sub_nonneg.2 h.le_one)) (sub_nonneg.2 hτ.2), mul_nonneg h0.le hm.le]
        nlinarith
      nlinarith
    exact le_of_mul_le_mul_left h4 (hm.trans_le l1)
  have h5 : (1 / m * τ + 1) * τ = (τ + m) * τ / m := by field_simp
  rw [h5, le_div_iff₀ hm]
  exact h3

/-- the pointwise bound behind the `L¹` estimate -/
theorem abs_deriv_weightV_le (hτ : τ ∈ Ioc (0 : ℝ) 1) (x : ℝ) {q : ℝ} (hq : 0 < q) (hq4 : q ^ 4 = τ) :
    |deriv (weightV W τ) x| ≤ 16 / m ^ 3 * (q ^ 3)⁻¹ +
      3 / (2 * m) * (q ^ 7)⁻¹ * (1 - (1 - τ * (1 - m)) * (1 + τ * weightV W τ x)) := by
  have hm := h.convex.pos
  have hJ := h.isConvexLine_heatJ hτ x
  have hZ := hJ.mass_pos
  have hmean := h.mean_identity hτ x
  have h4 := (hJ.moments hmean).2
  have h3 := hJ.third_moment hmean hq
  obtain ⟨l1, l2⟩ := h.lam_bounds hτ
  have hl := hm.trans_le l1
  have hv := h.heatVar_le hτ x
  have hv0 := (h.heatVar_eq hτ x).1
  have ev := (h.heatVar_eq hτ x).2
  have et := h.heatThird_eq hτ x
  have eV := h.weightV_eq_var hτ x
  rw [h.heatMean_eq hτ.1 ((PolyGrowth.id_sub _).pow 2)] at ev
  rw [h.heatMean_eq hτ.1 ((PolyGrowth.id_sub _).pow 3)] at et
  rw [(h.hasDerivAt_weightV hτ x).deriv]
  set a := heatMean W τ x (fun y => y ^ 1)
  set l := 1 - τ * (1 - m)
  set Z := ∫ y, Real.exp (-heatJ W τ x y)
  set M4 := ∫ y, (y - a) ^ 4 * Real.exp (-heatJ W τ x y)
  set v := heatVar W τ x
  set t := heatThird W τ x
  have hτ0 := hτ.1
  rw [eq_div_iff hZ.ne'] at ev et
  rw [← et, ← ev, abs_mul, abs_of_pos hZ] at h3
  have eV' : 1 + τ * weightV W τ x = v / τ := by rw [eV]; field_simp; ring
  rw [eV']
  -- divide by the mass
  have h5 : l ^ 2 * M4 ≤ 32 * τ ^ 2 * Z := by
    have := mul_le_mul_of_nonneg_left h4 (sq_nonneg τ)
    have e : τ ^ 2 * ((l / τ) ^ 2 * M4) = l ^ 2 * M4 := by field_simp
    rw [e] at this
    linarith
  have hM : 0 ≤ M4 := integral_nonneg fun y => mul_nonneg (by positivity) (Real.exp_pos _).le
  have h6 : M4 ≤ 32 * τ ^ 2 / m ^ 2 * Z := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have : m ^ 2 * M4 ≤ l ^ 2 * M4 := by gcongr
    linarith
  have hd : 0 ≤ 1 - l * (v / τ) := by
    rw [← mul_div_assoc, sub_nonneg, div_le_one hτ0]; exact hv
  have h7 : m / τ * |t| ≤ 1 / (2 * q ^ 3) * (32 * τ ^ 2 / m ^ 2) + 3 * q / 2 * (1 - l * (v / τ)) := by
    have h8 : l / τ * |t| ≤ 1 / (2 * q ^ 3) * (32 * τ ^ 2 / m ^ 2) + 3 * q / 2 * (1 - l * (v / τ)) := by
      refine le_of_mul_le_mul_right ?_ hZ
      have h9 : 1 / (2 * q ^ 3) * M4 ≤ 1 / (2 * q ^ 3) * (32 * τ ^ 2 / m ^ 2 * Z) := by gcongr
      have h10 : 3 * q / 2 * (Z - l / τ * (v * Z)) = 3 * q / 2 * (1 - l * (v / τ)) * Z := by field_simp
      rw [h10] at h3
      linarith
    refine le_trans ?_ h8
    gcongr
  rw [abs_div, abs_of_pos (pow_pos hτ0 3), div_le_iff₀ (pow_pos hτ0 3)]
  have h11 : |t| ≤ τ / m * (1 / (2 * q ^ 3) * (32 * τ ^ 2 / m ^ 2) + 3 * q / 2 * (1 - l * (v / τ))) := by
    have := mul_le_mul_of_nonneg_left h7 (div_nonneg hτ0.le hm.le)
    have e : τ / m * (m / τ * |t|) = |t| := by field_simp
    rwa [e] at this
  refine h11.trans (le_of_eq ?_)
  generalize 1 - l * (v / τ) = d
  rw [← hq4]
  field_simp
  ring

omit h in
/-- `∫_{-L}^{L} |𝒱_τ'| ≤ C L τ^{-3/4}` -/
theorem exists_integral_abs_deriv_le (hm : 0 < m) (hC : 0 ≤ C) : ∃ K : ℝ, 0 ≤ K ∧ ∀ W : ℝ → ℝ, IsHeatWeight W m C → ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ L ≥ (1 : ℝ),
    ∫ x in (-L)..L, |deriv (weightV W τ) x| ≤ K * L * τ ^ (-(3 / 4) : ℝ) := by
  obtain ⟨K, hK0, hK'⟩ := exists_weightB_le hm hC
  refine ⟨32 / m ^ 3 + 3 / (2 * m) * (2 + 4 * K), by positivity, fun W h τ hτ L hL => ?_⟩
  have hK := hK' W h
  set q := τ ^ (1 / 4 : ℝ) with hqd
  have hq : 0 < q := Real.rpow_pos_of_pos hτ.1 _
  have hq4 : q ^ 4 = τ := by rw [hqd, ← Real.rpow_natCast, ← Real.rpow_mul hτ.1.le]; norm_num
  have hq3 : τ ^ (-(3 / 4) : ℝ) = (q ^ 3)⁻¹ := by
    rw [Real.rpow_neg hτ.1.le, hqd, ← Real.rpow_natCast, ← Real.rpow_mul hτ.1.le]; norm_num
  have hcV := (h.contDiff_weightV hτ).continuous
  have hcV' := (h.contDiff_weightV hτ).continuous_deriv le_rfl
  obtain ⟨l1, l2⟩ := h.lam_bounds hτ
  have hl := hm.trans_le l1
  set l := 1 - τ * (1 - m) with hld
  have h1 : ∫ x in (-L)..L, weightV W τ x = weightB W τ L - weightB W τ (-L) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (h.hasDerivAt_weightB hτ.2 x).differentiableAt.hasDerivAt) (hcV.intervalIntegrable _ _)
  have h2 : ∫ x in (-L)..L, (1 - l * (1 + τ * weightV W τ x)) =
      2 * L * (τ * (1 - m)) - l * τ * (weightB W τ L - weightB W τ (-L)) := by
    have : (fun x => 1 - l * (1 + τ * weightV W τ x)) = fun x => τ * (1 - m) - l * τ * weightV W τ x := by
      funext x; rw [hld]; ring
    have e1 : ∫ x in (-L)..L, l * τ * weightV W τ x = l * τ * (weightB W τ L - weightB W τ (-L)) := by
      rw [← h1]; exact intervalIntegral.integral_const_mul _ _
    have e2 : ∫ _ in (-L)..L, τ * (1 - m) = 2 * L * (τ * (1 - m)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [this, intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      ((hcV.const_mul _).intervalIntegrable _ _), e1, e2]
  have h3 : ∫ x in (-L)..L, (1 - l * (1 + τ * weightV W τ x)) ≤ (2 + 4 * K) * L * τ := by
    rw [h2]
    have b1 := (abs_le.1 (hK τ ⟨hτ.1.le, hτ.2⟩ L)).1
    have b2 := (abs_le.1 (hK τ ⟨hτ.1.le, hτ.2⟩ (-L))).2
    rw [abs_neg, abs_of_pos (by linarith)] at b2
    rw [abs_of_pos (by linarith)] at b1
    have b3 : -(weightB W τ L - weightB W τ (-L)) ≤ 4 * K * L := by nlinarith
    have b4 : l * τ * -(weightB W τ L - weightB W τ (-L)) ≤ l * τ * (4 * K * L) :=
      mul_le_mul_of_nonneg_left b3 (mul_nonneg hl.le hτ.1.le)
    have b5 : l * (τ * (4 * K * L)) ≤ τ * (4 * K * L) :=
      mul_le_of_le_one_left (mul_nonneg hτ.1.le (by positivity)) l2
    have b6 : 0 ≤ L * τ * m := by have := hτ.1; positivity
    nlinarith
  have hcd : Continuous fun x => 1 - l * (1 + τ * weightV W τ x) := by fun_prop
  calc ∫ x in (-L)..L, |deriv (weightV W τ) x|
      ≤ ∫ x in (-L)..L, (16 / m ^ 3 * (q ^ 3)⁻¹ + 3 / (2 * m) * (q ^ 7)⁻¹ * (1 - l * (1 + τ * weightV W τ x))) :=
        intervalIntegral.integral_mono_on (by linarith) (hcV'.abs.intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _) fun x _ => h.abs_deriv_weightV_le hτ x hq hq4
    _ = 2 * L * (16 / m ^ 3 * (q ^ 3)⁻¹) + 3 / (2 * m) * (q ^ 7)⁻¹ *
          ∫ x in (-L)..L, (1 - l * (1 + τ * weightV W τ x)) := by
        have e1 : ∫ _ in (-L)..L, 16 / m ^ 3 * (q ^ 3)⁻¹ = 2 * L * (16 / m ^ 3 * (q ^ 3)⁻¹) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
          ((hcd.const_mul _).intervalIntegrable _ _), e1]
        congr 1
        exact intervalIntegral.integral_const_mul _ _
    _ ≤ 2 * L * (16 / m ^ 3 * (q ^ 3)⁻¹) + 3 / (2 * m) * (q ^ 7)⁻¹ * ((2 + 4 * K) * L * τ) := by gcongr
    _ = _ := by
        rw [hq3, ← hq4]
        field_simp
        ring

end IsHeatWeight
end SGF
