module
public import SinkhornGradientFlow.Scales.LocalDer

/-! # The density near a clipped position: (sc:localder), (sc:localp), (sc:logp)

Manuscript, lines 12960–13014. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace SGF

theorem IsRankTarget.abs_potential_sub {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsRankTarget U p) (x y : ℝ) :
    |U y - U x| ≤ |deriv U x| * |y - x| + (y - x) ^ 2 := by
  obtain ⟨h1, h2⟩ := h.taylor x y
  have h3 := abs_le.1 (abs_mul (deriv U x) (y - x)).le
  refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg (y - x), h3.1, h3.2]

/-- the ratio of densities through the potential -/
theorem IsRankTarget.log_density_ratio {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsRankTarget U p) (x y : ℝ) :
    Real.log (lineDensity U y / lineDensity U x) = U x - U y := by
  have hx := h.density_pos x
  rw [h.density_eq x y, mul_div_cancel_left₀ _ hx.ne', Real.log_exp]; ring

namespace RankData
namespace CellScales
variable {S : RankData} {C : ℝ} (hc : S.CellScales C) (hS : S.Valid)
include hc hS

theorem inv_nq_le (s : ℝ) : (S.n * S.third s)⁻¹ ≤ C := by
  rw [inv_le_iff_one_le_mul₀ (hc.nq_pos hS s)]; exact hc.one_le_nq hS s

/-- (sc:localp) in the original units -/
theorem near {R s y : ℝ} (hR : 0 ≤ R) (h : |y - S.pos s| ≤ R * (S.n * S.third s)⁻¹) :
    |S.U y - S.U (S.pos s)| ≤ C * R + (C * R) ^ 2 ∧ |deriv S.U y| ≤ (C + 2 * R * C ^ 2) * (S.n * S.third s) := by
  have hT := hS.target
  have hN := hc.nq_pos hS s
  have h1 := hc.one_le_nq hS s
  have h2 := hc.inv_nq_le hS s
  have h3 := hc.slope s
  have cp := hc.one_le
  set N := S.n * S.third s
  have h0 := abs_nonneg (y - S.pos s)
  constructor
  · refine (hT.abs_potential_sub (S.pos s) y).trans (add_le_add ?_ ?_)
    · calc _ ≤ (C * N) * (R * N⁻¹) := by gcongr; linarith
        _ = _ := by field_simp
    · rw [← sq_abs]
      calc _ ≤ (R * N⁻¹) ^ 2 := by gcongr
        _ ≤ (R * C) ^ 2 := by gcongr
        _ = _ := by ring
  · have h4 := hT.abs_deriv_sub_le (S.pos s) y
    have h5 : N⁻¹ ≤ C ^ 2 * N := by
      calc N⁻¹ ≤ C := h2
        _ = C * 1 := by ring
        _ ≤ C * (C * N) := by gcongr
        _ = _ := by ring
    calc |deriv S.U y| = |deriv S.U (S.pos s) + (deriv S.U y - deriv S.U (S.pos s))| := by ring_nf
      _ ≤ |deriv S.U (S.pos s)| + |deriv S.U y - deriv S.U (S.pos s)| := abs_add_le _ _
      _ ≤ C * N + 2 * (R * (C ^ 2 * N)) := by
          refine add_le_add (by linarith) ?_
          rw [abs_sub_comm]
          rw [abs_sub_comm] at h4
          refine h4.trans ?_
          gcongr
          refine (h.trans (by gcongr))
      _ = _ := by ring

theorem near_density {R s y : ℝ} (hR : 0 ≤ R) (h : |y - S.pos s| ≤ R * (S.n * S.third s)⁻¹) :
    lineDensity S.U y ≤ Real.exp (C * R + (C * R) ^ 2) * S.third s ^ 3 ∧ S.third s ^ 3 ≤ Real.exp (C * R + (C * R) ^ 2) * lineDensity S.U y := by
  have hT := hS.target
  have h1 := abs_le.1 (hc.near hS hR h).1
  rw [hS.third_cube]
  constructor
  · rw [hT.density_eq (S.pos s) y, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (hT.density_pos _).le
  · rw [hT.density_eq y (S.pos s), mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (hT.density_pos _).le

end CellScales
end RankData

/-- **(sc:localder)**, lines 12960–12980: `τ L ≲ (log n)^{-1/2}`, `τ |U'(τ Y_cl)| ≲ 1/L`, `Lip μ ≲ 1`, `L(0), L(1) ≍ K n/√(log n)` -/
theorem local_derivatives : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ S : RankData, S.Valid → N₀ ≤ S.n →
    (∀ s, S.τ * S.L s ≤ C * (√(Real.log S.n))⁻¹) ∧
    (∀ s, S.τ * |deriv S.U (S.τ * S.P.meas.quantile (max (S.cut 1) (min s (S.cut (S.n - 1)))))| ≤ C * (S.L s)⁻¹) ∧
    (∀ s t, |S.mu s - S.mu t| ≤ C * |s - t|) ∧
    ∀ s, s = 0 ∨ s = 1 → C⁻¹ * (S.K * S.n / √(Real.log S.n)) ≤ S.L s ∧ S.L s ≤ C * (S.K * S.n / √(Real.log S.n)) := by
  obtain ⟨C, C1, N₀, hN, hsc⟩ := RankData.exists_cellScales
  have C0 : 0 < C := by linarith
  refine ⟨C, C0, N₀, fun S hS hn => ?_⟩
  have hc := hsc S hS hn
  have n0 := hS.n_pos
  have hg : 0 < √(Real.log S.n) := by linarith [hc.one_le_log hS]
  refine ⟨fun s => ?_, fun s => ?_, hc.abs_mu_sub hS, fun s hs => ?_⟩
  · have hN := hc.nq_pos hS s
    rw [hS.tau_mul_L, ← div_eq_mul_inv, le_div_iff₀ hg, inv_mul_le_iff₀ hN, mul_comm (S.n * S.third s)]
    exact hc.low s
  · have hq := hS.third_pos s
    have ht := hS.tau_pos
    have e : S.τ * S.P.meas.quantile (max (S.cut 1) (min s (S.cut (S.n - 1)))) = S.pos s := by
      have := hS.quantile_P_eq s
      rw [RankData.clip] at this
      rw [this, mul_div_cancel₀ _ ht.ne']
    have e2 : (S.L s)⁻¹ = S.τ * (S.n * S.third s) := by
      have h1 := hS.tau_mul_L s
      have h2 := hS.L_pos s
      field_simp at h1 ⊢; linarith
    rw [e, e2]
    calc _ ≤ S.τ * (C * (S.n * S.third s)) := by gcongr; linarith [hc.slope s]
      _ = _ := by ring
  · have hq := hS.third_pos s
    have hK := hS.K_pos
    have hend : s ≤ S.cut 1 ∨ S.cut (S.n - 1) ≤ s := by
      have h3 := hS.three_le
      rcases hs with rfl | rfl
      · exact Or.inl (hS.cut_pos one_pos (by omega)).le
      · exact Or.inr (hS.cut_lt_one (by omega)).le
    have h1 := hc.low s
    have h2 := hc.ends s hend
    rw [hS.L_eq]
    constructor
    · rw [inv_mul_le_iff₀ C0, div_le_iff₀ hg]
      calc S.K * S.n = S.K / S.third s * (S.n * S.third s) := by field_simp
        _ ≤ S.K / S.third s * (C * √(Real.log S.n)) := by gcongr
        _ = _ := by ring
    · rw [mul_div_assoc', le_div_iff₀ hg]
      calc _ ≤ S.K / S.third s * (C * (S.n * S.third s)) := by gcongr
        _ = _ := by field_simp

/-- **(sc:localp), (sc:logp)**, lines 12993–13014 -/
theorem local_density {R : ℝ} (hR : 1 ≤ R) : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ S : RankData, S.Valid → N₀ ≤ S.n → 1 ≤ S.K →
    ∀ s z : ℝ, |z - S.P.meas.quantile (max (S.cut 1) (min s (S.cut (S.n - 1))))| ≤ R * S.L s →
      S.τ * lineDensity S.U (S.τ * z) ≤ C * S.density s ∧ S.density s ≤ C * (S.τ * lineDensity S.U (S.τ * z)) ∧
      S.τ * |deriv S.U (S.τ * z)| ≤ C / S.L s ∧ S.τ * |z| ≤ C * √(Real.log (2 + S.L s)) ∧
      ∀ t, |Real.log (S.τ * lineDensity S.U (S.τ * (z + t)) / (S.τ * lineDensity S.U (S.τ * z)))| ≤ C * (|t| / S.L s + S.τ ^ 2 * t ^ 2) := by
  obtain ⟨C, C1, N₀, hN, hsc⟩ := RankData.exists_cellScales
  have C0 : 0 < C := by linarith
  have R0 : 0 < R := by linarith
  set B := C * R + (C * R) ^ 2 with hB
  have B0 : 0 < B := by positivity
  set D := Real.exp B + (C + 2 * R * C ^ 2) + (16 + 2 * B) + 1 with hD
  have D0 : 0 < D := by positivity
  have hE := Real.exp_pos B
  have d1 : Real.exp B ≤ D := by have : 0 ≤ (C + 2 * R * C ^ 2) := by positivity; 
                                 linarith
  have d2 : C + 2 * R * C ^ 2 ≤ D := by linarith
  have d3 : 16 + 2 * B ≤ D := by have : 0 ≤ (C + 2 * R * C ^ 2) := by positivity; 
                                 linarith
  have d4 : 1 ≤ D := by have : 0 ≤ (C + 2 * R * C ^ 2) := by positivity; 
                        linarith
  refine ⟨D, D0, N₀, fun S hS hn hK s z hz => ?_⟩
  have hc := hsc S hS hn
  have hT := hS.target
  have n0 := hS.n_pos
  have ht := hS.tau_pos
  have hq := hS.third_pos s
  have hNq := hc.nq_pos hS s
  have hL := hS.L_pos s
  have eL := hS.tau_mul_L s
  have near : |S.τ * z - S.pos s| ≤ R * (S.n * S.third s)⁻¹ := by
    have e := hS.quantile_P_eq s
    rw [RankData.clip] at e
    rw [e] at hz
    rw [← eL]
    calc |S.τ * z - S.pos s| = S.τ * |z - S.pos s / S.τ| := by
          rw [← abs_of_pos ht, ← abs_mul, abs_of_pos ht]; congr 1; field_simp
      _ ≤ S.τ * (R * S.L s) := by gcongr
      _ = _ := by ring
  obtain ⟨k1, k2⟩ := hc.near_density hS R0.le near
  obtain ⟨k3, k4⟩ := hc.near hS R0.le near
  have e2 : (S.L s)⁻¹ = S.τ * (S.n * S.third s) := by
    field_simp at eL ⊢; linarith
  have hp := hT.density_pos (S.τ * z)
  have k5 : S.τ * |deriv S.U (S.τ * z)| ≤ (C + 2 * R * C ^ 2) / S.L s := by
    rw [div_eq_mul_inv, e2]
    calc _ ≤ S.τ * ((C + 2 * R * C ^ 2) * (S.n * S.third s)) := by gcongr
      _ = _ := by ring
  refine ⟨?_, ?_, ?_, ?_, fun t => ?_⟩
  · rw [hS.density_eq]
    calc _ ≤ S.τ * (Real.exp B * S.third s ^ 3) := by gcongr
      _ ≤ S.τ * (D * S.third s ^ 3) := by gcongr
      _ = _ := by ring
  · rw [hS.density_eq]
    calc _ ≤ S.τ * (Real.exp B * lineDensity S.U (S.τ * z)) := by gcongr
      _ ≤ S.τ * (D * lineDensity S.U (S.τ * z)) := by gcongr
      _ = _ := by ring
  · exact k5.trans (by gcongr)
  · -- the position itself
    have hLK : S.K ≤ S.L s := (hS.mu_mul_L_sq s).2.1
    have l1 : 1 ≤ Real.log (2 + S.L s) := by
      rw [Real.le_log_iff_exp_le (by positivity)]; linarith [Real.exp_one_lt_d9]
    have q1 : Real.log (S.third s) ≥ -Real.log (2 + S.L s) := by
      have : S.third s = S.K / S.L s := by rw [hS.L_eq]; field_simp
      rw [this, Real.log_div (by linarith) hL.ne']
      have := Real.log_nonneg hK
      have := Real.log_le_log hL (by linarith : S.L s ≤ 2 + S.L s)
      linarith
    have u1 : S.U (S.τ * z) - S.U (mode S.U) ≤ 3 * Real.log (2 + S.L s) + B := by
      have a1 := (abs_le.1 k3).2
      have a2 : S.U (S.pos s) - S.U (mode S.U) = Real.log (lineDensity S.U (mode S.U)) - 3 * Real.log (S.third s) := by
        have := hT.log_density_ratio (S.pos s) (mode S.U)
        rw [← hS.third_cube, Real.log_div (hT.density_pos _).ne' (by positivity), Real.log_pow] at this
        push_cast at this; linarith
      have a3 : Real.log (lineDensity S.U (mode S.U)) ≤ 0 := Real.log_nonpos (hT.density_pos _).le (hT.density_le_one _)
      linarith
    have u2 := (hT.taylor (mode S.U) (S.τ * z)).1
    rw [hT.deriv_mode, zero_mul, sub_zero] at u2
    have u3 := abs_le.1 hT.abs_mode_le
    have b1 : S.τ * |z| = |S.τ * z| := by rw [abs_mul, abs_of_pos ht]
    rw [b1]
    set l := √(Real.log (2 + S.L s)) with hl
    have l2 : l ^ 2 = Real.log (2 + S.L s) := Real.sq_sqrt (by linarith)
    have l3 : 1 ≤ l := Real.one_le_sqrt.2 l1
    have v1 : |S.τ * z - mode S.U| ≤ (4 + 2 * B) * l := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      have : B * 1 ≤ B * l ^ 2 := by gcongr; nlinarith
      nlinarith [mul_nonneg (mul_nonneg B0.le B0.le) (sq_nonneg l)]
    have v2 : |S.τ * z| ≤ |S.τ * z - mode S.U| + |mode S.U| := by
      have := abs_add_le (S.τ * z - mode S.U) (mode S.U); rwa [sub_add_cancel] at this
    calc _ ≤ (4 + 2 * B) * l + 7 := by linarith [hT.abs_mode_le]
      _ ≤ (16 + 2 * B) * l := by nlinarith
      _ ≤ _ := by gcongr
  · have hp' := hT.density_pos (S.τ * (z + t))
    rw [mul_div_mul_left _ _ ht.ne', hT.log_density_ratio, abs_sub_comm]
    refine (hT.abs_potential_sub _ _).trans ?_
    have e : S.τ * (z + t) - S.τ * z = S.τ * t := by ring
    rw [e, abs_mul, abs_of_pos ht]
    calc _ = (S.τ * |deriv S.U (S.τ * z)|) * |t| + S.τ ^ 2 * t ^ 2 := by ring
      _ ≤ (D / S.L s) * |t| + D * (S.τ ^ 2 * t ^ 2) := by
          refine add_le_add ?_ (le_mul_of_one_le_left (by positivity) d4)
          gcongr
          exact k5.trans (by gcongr)
      _ = _ := by ring

end SGF
