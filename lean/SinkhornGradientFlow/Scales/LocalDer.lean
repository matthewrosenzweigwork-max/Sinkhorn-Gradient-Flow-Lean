module
public import SinkhornGradientFlow.Scales.Scales
public import SinkhornGradientFlow.Scales.QuantileOrders

/-! # Variation of the local scales: (sc:localder)

Manuscript, lines 12960–12990. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace SGF
namespace RankData
namespace CellScales
variable {S : RankData} {C : ℝ} (hc : S.CellScales C) (hS : S.Valid)
include hc hS

theorem nq_pos (s : ℝ) : 0 < S.n * S.third s := mul_pos hS.n_pos (hS.third_pos s)

theorem one_le_log : 1 ≤ √(Real.log S.n) := by
  have h3 : (3 : ℝ) ≤ S.n := by exact_mod_cast hS.three_le
  rw [Real.one_le_sqrt, Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

theorem one_le_nq (s : ℝ) : 1 ≤ C * (S.n * S.third s) := (hc.one_le_log hS).trans (hc.low s)

/-- the variation of `q² = n μ` -/
theorem abs_mu_sub (s t : ℝ) : |S.mu s - S.mu t| ≤ C * |s - t| := by
  have h := hS.target
  have n0 := hS.n_pos
  have cp := hc.one_le
  set G : ℝ → ℝ := fun u => (S.n : ℝ)⁻¹ * lineDensity S.U (S.p.meas.quantile u) ^ (2 / 3 : ℝ) with hG
  have e (s : ℝ) : S.mu s = G (S.clip s) := by
    simp only [hG]
    rw [hS.mu_eq, third, ← Real.rpow_natCast, ← Real.rpow_mul (h.density_pos _).le, pos]; norm_num; ring
  have hd (u : ℝ) (hu : u ∈ Icc (S.cut 1) (S.cut (S.n - 1))) : HasDerivAt G (-(2 / 3) * deriv S.U (S.pos u) / (S.n * S.third u)) u := by
    have hcu := hS.clip_eq hu.1 hu.2
    have hu' : u ∈ Ioo (0 : ℝ) 1 := by have := hS.clip_mem_Ioo u; rwa [hcu] at this
    have hp : S.pos u = S.p.meas.quantile u := hS.pos_eq hu.1 hu.2
    have h1 := h.hasDerivAt_quantile hu'
    have h2 := (h.hasDerivAt_density (S.p.meas.quantile u)).comp u h1
    have h3 := (h2.rpow_const (p := 2 / 3) (Or.inl (h.density_pos _).ne')).const_mul (S.n : ℝ)⁻¹
    refine h3.congr_deriv ?_
    have cu := hS.third_cube u
    have hq := hS.third_pos u
    simp only [Function.comp_apply]
    rw [← hp, ← cu]
    have e1 : (S.third u ^ 3) ^ ((2 : ℝ) / 3 - 1) = (S.third u)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le, ← Real.rpow_neg_one]; norm_num
    rw [e1]
    field_simp
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := C) (fun u hu => (hd u hu).hasDerivWithinAt) (fun u hu => ?_) (convex_Icc _ _)
    (hS.clip_mem t) (hS.clip_mem s)
  · rw [e, e]
    refine key.trans ?_
    rw [Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (Valid.abs_clip_sub s t) (by linarith)
  · have hq := hc.nq_pos hS u
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_of_pos hq, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3), div_le_iff₀ hq]
    have := hc.slope u
    nlinarith [abs_nonneg (deriv S.U (S.pos u))]

theorem mu_clip (s : ℝ) : S.mu (S.clip s) = S.mu s := by rw [hS.mu_eq, hS.mu_eq, hS.third_clip]

theorem mu_ratio {s u δ : ℝ} (h : |u - s| ≤ δ * S.mu s) : |S.mu u / S.mu s - 1| ≤ C * δ := by
  have cp := hc.one_le
  have m0 := hS.mu_pos s
  rw [div_sub_one m0.ne', abs_div, abs_of_pos m0, div_le_iff₀ m0]
  calc _ ≤ C * |u - s| := hc.abs_mu_sub hS u s
    _ ≤ C * (δ * S.mu s) := by gcongr
    _ = _ := by ring

omit hc in
theorem mu_div (s u : ℝ) : S.mu u / S.mu s = (S.third u / S.third s) ^ 2 := by
  have := hS.third_pos s
  have := hS.n_pos
  rw [hS.mu_eq, hS.mu_eq]; field_simp

/-- lines 12983–12990: comparison of the scales at two ranks at distance `δ μ(s)` -/
theorem small_change {s t δ : ℝ} (hδ : C * δ ≤ 1 / 2) (h : |t - s| ≤ δ * S.mu s) :
    |S.mu t / S.mu s - 1| ≤ C * δ ∧ |S.L t / S.L s - 1| ≤ 2 * (C * δ) ∧ |S.pos t - S.pos s| ≤ 3 * δ * (S.n * S.third s)⁻¹ := by
  have n0 := hS.n_pos
  have cp := hc.one_le
  have m0 := hS.mu_pos s
  have hT := hS.target
  have q1 := hS.third_pos s
  have δ0 : 0 ≤ δ := by
    by_contra hneg
    have := (abs_nonneg _).trans h
    nlinarith [not_le.1 hneg]
  have hx : 0 ≤ C * δ := by positivity
  refine ⟨hc.mu_ratio hS h, ?_, ?_⟩
  · have k := abs_le.1 (hc.mu_ratio hS h)
    have q2 := hS.third_pos t
    have hK := hS.K_pos
    have e : S.L t / S.L s = S.third s / S.third t := by rw [hS.L_eq, hS.L_eq]; field_simp
    rw [mu_div hS] at k
    set r := S.third s / S.third t with hr
    have hr0 : 0 < r := by positivity
    have e2 : (S.third t / S.third s) ^ 2 = (r ^ 2)⁻¹ := by rw [hr]; field_simp
    rw [e2] at k
    rw [e]
    set x := C * δ
    have k1 : 1 ≤ (1 + x) * r ^ 2 := by
      have : (r ^ 2)⁻¹ ≤ 1 + x := by linarith [k.2]
      rwa [inv_le_iff_one_le_mul₀ (by positivity)] at this
    have k2 : (1 - x) * r ^ 2 ≤ 1 := by
      have : 1 - x ≤ (r ^ 2)⁻¹ := by linarith [k.1]
      rwa [le_inv_comm₀ (by linarith) (by positivity), ← one_div, le_div_iff₀ (by linarith), mul_comm] at this
    refine abs_le.2 ⟨?_, ?_⟩
    · by_contra hc'
      have h0 : r < 1 - 2 * x := by linarith [not_le.1 hc']
      have h1 : r ^ 2 ≤ r := by nlinarith
      nlinarith
    · by_contra hc'
      have h0 : 1 + 2 * x < r := by linarith [not_le.1 hc']
      have h1 : (1 + 2 * x) ^ 2 ≤ r ^ 2 := by gcongr
      have h2 : (1 - x) * (1 + 2 * x) ^ 2 ≤ 1 := (mul_le_mul_of_nonneg_left h1 (by linarith)).trans k2
      have h3 : 0 < (1 - x) * (r ^ 2 - (1 + 2 * x) ^ 2) := mul_pos (by linarith) (by nlinarith)
      nlinarith [mul_nonneg hx hx, mul_nonneg (mul_nonneg hx hx) (by linarith : 0 ≤ 1 / 2 - x)]
  · have cl (u : ℝ) (hu : u ∈ Icc (S.cut 1) (S.cut (S.n - 1))) : HasDerivAt S.p.meas.quantile (S.third u ^ 3)⁻¹ u := by
      have hcu := hS.clip_eq hu.1 hu.2
      have hu' : u ∈ Ioo (0 : ℝ) 1 := by have := hS.clip_mem_Ioo u; rwa [hcu] at this
      rw [hS.third_cube, hS.pos_eq hu.1 hu.2]; exact hT.hasDerivAt_quantile hu'
    have hcs : |S.clip t - S.clip s| ≤ δ * S.mu s := (Valid.abs_clip_sub t s).trans h
    have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 3 * (S.third s ^ 3)⁻¹) (s := uIcc (S.clip s) (S.clip t))
      (fun u hu => (cl u (uIcc_subset_Icc (hS.clip_mem s) (hS.clip_mem t) hu)).hasDerivWithinAt) (fun u hu => ?_) (convex_uIcc _ _)
      left_mem_uIcc right_mem_uIcc
    · rw [Real.norm_eq_abs, Real.norm_eq_abs] at key
      refine key.trans ?_
      calc _ ≤ 3 * (S.third s ^ 3)⁻¹ * (δ * S.mu s) := by gcongr
        _ = _ := by rw [hS.mu_eq]; field_simp
    · have k0 : |u - S.clip s| ≤ δ * S.mu (S.clip s) := by
        rw [hc.mu_clip hS]
        exact (abs_sub_left_of_mem_uIcc hu).trans hcs
      have k := abs_le.1 (hc.mu_ratio hS k0)
      rw [mu_div hS, hS.third_clip] at k
      have q2 := hS.third_pos u
      have k1 : 1 / 2 ≤ (S.third u / S.third s) ^ 2 := by linarith [k.1]
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      have e : S.third u = S.third u / S.third s * S.third s := by field_simp
      set r := S.third u / S.third s with hr
      have hr0 : 0 < r := by positivity
      have k2 : 7 / 10 ≤ r := by by_contra hlt; nlinarith [not_le.1 hlt]
      have k3 : 1 / 3 ≤ r ^ 3 := by
        calc (1 / 3 : ℝ) ≤ (7 / 10) ^ 3 := by norm_num
          _ ≤ _ := by gcongr
      rw [e, mul_pow, inv_le_iff_one_le_mul₀ (by positivity)]
      calc (1 : ℝ) ≤ 3 * r ^ 3 := by linarith
        _ = _ := by field_simp

end CellScales
end RankData
end SGF
