module
public import SinkhornGradientFlow.Scales.Neighbours

/-! # Moments of the distance to the clipped position on ordinary cells

Manuscript, lines 12936–12960. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace SGF

theorem IsRankTarget.density_antitone {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsRankTarget U p) {y y' : ℝ} (hy : mode U ≤ y) (hy' : y ≤ y') :
    lineDensity U y' ≤ lineDensity U y := by
  have := (h.taylor y y').1
  rw [h.density_eq y y']
  refine mul_le_of_le_one_right (h.density_pos _).le (Real.exp_le_one_iff.2 ?_)
  linarith [mul_nonneg (h.deriv_nonneg hy) (sub_nonneg.2 hy'), sq_nonneg (y' - y)]

theorem IsRankTarget.density_monotone {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsRankTarget U p) {y y' : ℝ} (hy : y ≤ mode U) (hy' : y' ≤ y) :
    lineDensity U y' ≤ lineDensity U y := by
  have := (h.taylor y y').1
  have hd : deriv U y ≤ 0 := by have := h.deriv_mono hy; rwa [h.deriv_mode] at this
  rw [h.density_eq y y']
  refine mul_le_of_le_one_right (h.density_pos _).le (Real.exp_le_one_iff.2 ?_)
  linarith [mul_nonneg (neg_nonneg.2 hd) (sub_nonneg.2 hy'), sq_nonneg (y' - y)]

namespace RankData
namespace CellScales
variable {S : RankData} {C : ℝ} (hc : S.CellScales C) (hS : S.Valid)
include hc hS

theorem last_nonneg : 0 ≤ deriv S.U (S.x (S.n - 1)) := hS.target.deriv_nonneg (by linarith [hc.last])

/-- moments of every order `r ≥ 0` in the last cell -/
theorem last_moment {r : ℝ} (hr : 0 ≤ r) : IntegrableOn (fun y => (y - S.x (S.n - 1)) ^ r * lineDensity S.U y) (Ioi (S.x (S.n - 1))) ∧
    ∫ y in Ioi (S.x (S.n - 1)), (y - S.x (S.n - 1)) ^ r * lineDensity S.U y ≤ Real.exp 1 * Real.Gamma (r + 1) * C ^ (r + 1) * (S.mu 1 * S.len 1 ^ r) ∧
    Real.exp (-2) / (r + 1) / C ^ (r + 1) * (S.mu 1 * S.len 1 ^ r) ≤ ∫ y in Ioi (S.x (S.n - 1)), (y - S.x (S.n - 1)) ^ r * lineDensity S.U y := by
  have hT := hS.target
  have hm : mode S.U ≤ S.x (S.n - 1) := by linarith [hc.last]
  have hb := hc.last_nonneg hS
  have e : S.pos 1 = S.x (S.n - 1) := hS.pos_high (hS.cut_lt_one (by have := hS.three_le; omega)).le
  have cu := hS.third_cube 1
  have h1 := hc.slope 1
  have h2 := hc.slope_ends 1 (Or.inr (hS.cut_lt_one (by have := hS.three_le; omega)).le)
  have hN := hc.nq_pos hS 1
  have hq := hS.third_pos 1
  have C0 : 0 < C := by linarith [hc.one_le]
  have n0 := hS.n_pos
  rw [e, abs_of_nonneg hb] at h1 h2
  rw [e] at cu
  obtain ⟨t1, t2, t3⟩ := hT.tail_rpow (α := 1) one_pos hr hm
  simp only [Real.rpow_one, Real.one_rpow, div_one] at t1 t2 t3
  rw [show (-(1 + 1) : ℝ) = -2 by norm_num] at t3
  set b := deriv S.U (S.x (S.n - 1))
  have v0 : 0 < 1 + b := by linarith
  have em : S.mu 1 * S.len 1 ^ r = S.third 1 ^ 3 / (S.n * S.third 1) ^ (r + 1) := by
    rw [hS.mu_eq, len, Real.inv_rpow hN.le, Real.rpow_add_one hN.ne']; field_simp
  have w1 : (S.n * S.third 1) ^ (r + 1) ≤ C ^ (r + 1) * (1 + b) ^ (r + 1) := by
    rw [← Real.mul_rpow C0.le v0.le]
    refine Real.rpow_le_rpow hN.le (h2.trans ?_) (by linarith)
    gcongr; linarith
  have w2 : (1 + b) ^ (r + 1) ≤ C ^ (r + 1) * (S.n * S.third 1) ^ (r + 1) := by
    rw [← Real.mul_rpow C0.le hN.le]
    exact Real.rpow_le_rpow v0.le h1 (by linarith)
  have p1 : 0 < (1 + b) ^ (r + 1) := Real.rpow_pos_of_pos v0 _
  have p2 : 0 < (S.n * S.third 1) ^ (r + 1) := Real.rpow_pos_of_pos hN _
  have p3 : 0 < C ^ (r + 1) := Real.rpow_pos_of_pos C0 _
  have hG : 0 < Real.Gamma (r + 1) := Real.Gamma_pos_of_pos (by linarith)
  refine ⟨t1, t2.trans ?_, le_trans ?_ t3⟩
  · rw [em, ← cu, mul_assoc _ (C ^ (r + 1))]
    gcongr
    rw [mul_div_assoc', div_le_div_iff₀ p1 p2]
    calc _ ≤ S.third 1 ^ 3 * (C ^ (r + 1) * (1 + b) ^ (r + 1)) := by gcongr
      _ = _ := by ring
  · rw [em, ← cu, div_eq_mul_inv _ (C ^ (r + 1)), mul_assoc _ (C ^ (r + 1))⁻¹]
    gcongr
    rw [inv_mul_le_iff₀ p3, mul_div_assoc', div_le_div_iff₀ p2 p1]
    calc _ ≤ S.third 1 ^ 3 * (C ^ (r + 1) * (S.n * S.third 1) ^ (r + 1)) := by gcongr
      _ = _ := by ring

end CellScales

/-- the rank integral over an ordinary cell -/
theorem Valid.integral_ranks {S : RankData} (hS : S.Valid) {i j : ℕ} (hi : i ≤ S.n) (hj : j ≤ S.n) {F : ℝ → ℝ} (hF : AEStronglyMeasurable F S.p.meas) :
    ∫ u in Ioo (S.cut i) (S.cut j), F (S.p.meas.quantile u) = ∫ y in cell (S.z i) (S.z j), F y ∂S.p.meas := by
  rw [hS.cut_eq hi, hS.cut_eq hj]; exact hS.hp.setIntegral_ranks hF _ _

/-- one ordinary cell: `∫ |X - X_cl(s)|² ≲ μ(s) ℓ(s)²` -/
theorem exists_cell_sq : ∃ C : ℝ, 1 ≤ C ∧ ∃ N₀ : ℕ, ∀ S : RankData, S.Valid → N₀ ≤ S.n → ∀ j s, S.InCell j s →
    ∫ u in Ioo (S.cut j) (S.cut (j + 1)), (S.p.meas.quantile u - S.pos s) ^ 2 ≤ C * (S.mu s * S.len s ^ 2) := by
  obtain ⟨C, C1, N₀, -, hsc⟩ := exists_cellScales
  have C0 : 0 < C := by linarith
  set D := Real.exp 1 * Real.Gamma (2 + 1) * C ^ (2 + 1 : ℝ) + C ^ 3 with hD
  have G0 : 0 < Real.exp 1 * Real.Gamma (2 + 1) * C ^ (2 + 1 : ℝ) := by
    have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2 + 1); positivity
  -- the last cell
  have fin (S : RankData) (hS : S.Valid) (hn : N₀ ≤ S.n) (s : ℝ) (h : S.InCell (S.n - 1) s) :
      ∫ u in Ioo (S.cut (S.n - 1)) (S.cut (S.n - 1 + 1)), (S.p.meas.quantile u - S.pos s) ^ 2 ≤ D * (S.mu s * S.len s ^ 2) := by
    have hc := hsc S hS hn
    have h3 := hS.three_le
    have e : S.pos s = S.x (S.n - 1) := hS.pos_high h.2.1
    have e' : S.third s = S.third 1 := by rw [third, third, e, hS.pos_high (hS.cut_lt_one (by omega)).le]
    have em : S.mu s = S.mu 1 := by rw [hS.mu_eq, hS.mu_eq, e']
    have el : S.len s = S.len 1 := by rw [len, len, e']
    rw [e, em, el, show S.n - 1 + 1 = S.n by omega, hS.integral_ranks (F := fun y => (y - S.x (S.n - 1)) ^ 2) (by omega) le_rfl (integrable_sq_PTwo _ _).1,
      hS.lloyd.2.1, hS.z_eq (by omega : 0 < S.n - 1) (by omega), cell_coe_top, hS.hp.setIntegral_density measurableSet_Ioi]
    obtain ⟨-, k, -⟩ := hc.last_moment hS (r := 2) (by norm_num)
    simp only [Real.rpow_ofNat] at k
    refine k.trans ?_
    have := hS.mu_pos 1
    have := hc.len_pos hS 1
    gcongr
    rw [hD]; have : 0 < C ^ 3 := by positivity
    linarith
  refine ⟨D, ?_, N₀, fun S hS hn j s h => ?_⟩
  · have : 1 ≤ C ^ 3 := one_le_pow₀ C1
    linarith
  have hc := hsc S hS hn
  have h3 := hS.three_le
  have m0 := hS.mu_pos s
  have l0 := hc.len_pos hS s
  rcases Nat.lt_or_ge (j + 1) S.n with h2 | h2
  · rcases Nat.eq_zero_or_pos j with rfl | h1
    · -- the first cell, by reflection
      obtain ⟨S', hS', hr⟩ := hS.exists_reflection
      have hrn : S'.n = S.n := hr.1
      have k := fin S' hS' (by rw [hrn]; exact hn) (1 - s) (by
        rw [hrn]
        refine ⟨by omega, ?_, ?_⟩
        · rw [hS.cut_neg hS' hr (by omega), show S.n - (S.n - 1) = 1 by omega]; linarith [h.2.2]
        · rw [show S.n - 1 + 1 = S'.n by omega, hS'.cut_n]; linarith [(hS.inCell_mem h).1])
      have el : S'.len (1 - s) = S.len s := by rw [len, len, hrn, hS.third_neg hS' hr, sub_sub_cancel]
      rw [hS.mu_neg hS' hr, sub_sub_cancel, el, hS.pos_neg hS' hr, sub_sub_cancel, hrn, show S.n - 1 + 1 = S'.n by omega, hS'.cut_n,
        hS.cut_neg hS' hr (by omega), show S.n - (S.n - 1) = 1 by omega] at k
      refine le_trans (le_of_eq ?_) k
      rw [hS.cut_zero, zero_add, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (hS.cut_mem (by omega)).1, ← intervalIntegral.integral_of_le (by linarith [(hS.cut_mem (by omega : 1 ≤ S.n)).1])]
      have hc1 := hS.cut_lt_one (by omega : 1 < S.n)
      have hc0 := hS.cut_pos one_pos (by omega)
      have e1 : ∫ u in (1 - S.cut 1)..1, (S'.p.meas.quantile u - -S.pos s) ^ 2 = ∫ u in (1 - S.cut 1)..1, (S.p.meas.quantile (1 - u) - S.pos s) ^ 2 := by
        rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
        rw [hS.quantile_neg hS' hr ⟨by linarith [hu.1], hu.2⟩]; ring
      rw [e1, intervalIntegral.integral_comp_sub_left (fun v => (S.p.meas.quantile v - S.pos s) ^ 2)]
      simp
    · obtain ⟨c1, -, -⟩ := hc.short j h1 h2
      have hp := hS.pos_mem_cell h1 h2 h.2
      have l := (hc.length j h1 h2 s h.2).2
      have m := (hc.mass j h.1 s h.2).2
      have hN := hc.nq_pos hS s
      have hl : S.x (j + 1) - S.x j ≤ C * S.len s := by rw [len, ← div_eq_mul_inv, le_div_iff₀ hN]; linarith
      have hcu := hS.cut_lt (Nat.lt_succ_self j) h.1
      calc _ ≤ ∫ u in Ioo (S.cut j) (S.cut (j + 1)), (C * S.len s) ^ 2 := by
            refine integral_mono_of_nonneg (ae_of_all _ fun u => sq_nonneg _) (integrable_const _) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
            have hu' : u ∈ Icc (S.cut j) (S.cut (j + 1)) := ⟨hu.1.le, hu.2.le⟩
            have hq := hS.pos_mem_cell h1 h2 hu'
            rw [hS.pos_eq ((hS.cut_mono h1 h.1.le).trans hu.1.le) (hu.2.le.trans (hS.cut_mono (by omega) (by omega)))] at hq
            rw [← sq_abs]
            gcongr
            refine le_trans (abs_le.2 ⟨?_, ?_⟩) hl <;> linarith [hq.1, hq.2, hp.1, hp.2]
        _ = (S.cut (j + 1) - S.cut j) * (C * S.len s) ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hcu.le]
        _ ≤ (C * S.mu s) * (C * S.len s) ^ 2 := by gcongr
        _ = C ^ 3 * (S.mu s * S.len s ^ 2) := by ring
        _ ≤ _ := by gcongr; linarith
  · have : j = S.n - 1 := by have := h.1; omega
    subst this
    exact fin S hS hn s h

end RankData
end SGF
