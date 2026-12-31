module
public import SinkhornGradientFlow.Scales.MassLower

/-! # Intervals of length one in the rank coordinate: (sc:moving), (sc:changes-of-mean), (sc:levelmeans)

Manuscript, lines 13035–13102. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace SGF

/-- Jensen for the mean over ranks -/
theorem sq_mean_sub_le (p : PTwo ℝ) (c : ℝ) {u v : ℝ} (h0 : 0 ≤ u) (huv : u < v) (h1 : v ≤ 1) :
    (rankMean p.meas u v - c) ^ 2 ≤ (v - u)⁻¹ * ∫ y in u..v, (p.meas.quantile y - c) ^ 2 := by
  have hvu : 0 < v - u := sub_pos.2 huv
  have mu : u ∈ Icc (0 : ℝ) 1 := ⟨h0, huv.le.trans h1⟩
  have mv : v ∈ Icc (0 : ℝ) 1 := ⟨h0.trans huv.le, h1⟩
  have i1 := intervalIntegrable_quantile p mu mv
  set m := rankMean p.meas u v with hm
  have e : ∫ y in u..v, p.meas.quantile y = (v - u) * m := by rw [hm, rankMean]; field_simp
  have k : ∫ y in u..v, (2 * (m - c) * p.meas.quantile y - (m ^ 2 - c ^ 2)) ≤ ∫ y in u..v, (p.meas.quantile y - c) ^ 2 := by
    refine intervalIntegral.integral_mono_on huv.le ((i1.const_mul _).sub (by simp)) (intervalIntegrable_quantile_sq p c mu mv) fun y _ => ?_
    nlinarith [sq_nonneg (p.meas.quantile y - m)]
  rw [intervalIntegral.integral_sub (i1.const_mul _) (by simp), intervalIntegral.integral_const_mul, e, intervalIntegral.integral_const, smul_eq_mul] at k
  rw [le_inv_mul_iff₀ hvu]
  linarith

namespace RankData

/-- (sc:moving) in the original units -/
theorem exists_moving : ∃ C : ℝ, 1 ≤ C ∧ ∃ N₀ : ℕ, ∀ S : RankData, S.Valid → N₀ ≤ S.n → ∀ s, 0 ≤ s → s ≤ S.cut (S.n - 1) →
    (C⁻¹ * S.mu s ≤ S.F s - s ∧ S.F s - s ≤ C * S.mu s) ∧ |rankMean S.p.meas s (S.F s) - S.pos s| ≤ C * S.len s ∧
    (0 < s → C⁻¹ * S.len s ≤ rankMean S.p.meas s (S.F s) - S.p.meas.quantile s) ∧
    (S.F s < 1 → C⁻¹ * S.len s ≤ S.p.meas.quantile (S.F s) - rankMean S.p.meas s (S.F s)) := by
  obtain ⟨C, C1, N₁, -, hsc⟩ := exists_cellScales
  obtain ⟨κ, κ0, N₂, hk⟩ := exists_mass_lower
  obtain ⟨W, W1, N₃, hw⟩ := exists_window_sq 1
  have C0 : 0 < C := by linarith
  have W0 : 0 < W := by linarith
  set B := κ⁻¹ + C * (1 + C ^ 4) + (1 + W / κ) + 2 * C ^ 6 / κ with hB
  have hc0 : 0 < C * (1 + C ^ 4) := by positivity
  have hw0 : 0 < W / κ := by positivity
  have hd0 : 0 < 2 * C ^ 6 / κ := by positivity
  have hk0 : 0 < κ⁻¹ := by positivity
  have b1 : κ⁻¹ ≤ B := by linarith
  have b2 : C * (1 + C ^ 4) ≤ B := by linarith
  have b3 : 1 + W / κ ≤ B := by linarith
  have b4 : 2 * C ^ 6 / κ ≤ B := by linarith
  have B1 : 1 ≤ B := by linarith
  refine ⟨B, B1, max N₁ (max N₂ N₃), fun S hS hn s h0 h1 => ?_⟩
  have hc := hsc S hS ((le_max_left _ _).trans hn)
  have hk := hk S hS ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) s h0 h1
  have hw := hw S hS ((le_max_right _ _).trans ((le_max_right _ _).trans hn)) s s (S.F s)
  have h3 := hS.three_le
  have hT := hS.target
  have m0 := hS.mu_pos s
  have l0 := hc.len_pos hS s
  have q0 := hS.third_pos s
  have s1 : s < 1 := h1.trans_lt (hS.cut_lt_one (by omega))
  have hsm : s ∈ Icc (0 : ℝ) 1 := ⟨h0, s1.le⟩
  have hF := (hS.g_F hsm).1
  have hsF := hS.lt_F ⟨h0, s1⟩
  have near := hS.near_F hsm
  have near0 : S.Near 1 s s := hS.near_between near ⟨le_rfl, hsF.le⟩
  have hw := hw hsF.le near0 near
  have up : S.F s - s ≤ C * (1 + C ^ 4) * S.mu s := by
    obtain ⟨j, hj⟩ := hS.exists_inCell hsm
    have a := (hc.mass j hj.1 s hj.2).2
    have mF := hS.mu_pos (S.F s)
    obtain ⟨e1, e2⟩ := hS.inCell_F hj
    have b : S.F s - S.cut (j + 1) ≤ C * S.mu (S.F s) := by
      rcases Nat.lt_or_ge (j + 1) S.n with h | h
      · have := (hc.mass (j + 1) h _ (e1 h).2).2
        linarith [(e1 h).2.2]
      · have e : j + 1 = S.n := by have := hj.1; omega
        rw [e2 h, e, hS.cut_n, sub_self]; rw [e2 h] at mF; positivity
    have c := hc.near_mu hS near.symm
    calc _ ≤ C * S.mu s + C * S.mu (S.F s) := by linarith [hj.2.1]
      _ ≤ C * S.mu s + C * ((C ^ (1 + 1)) ^ 2 * S.mu s) := by gcongr
      _ = _ := by ring
  have hdF : 0 < S.F s - s := sub_pos.2 hsF
  have dens : ∀ u ∈ Ioo s (S.F s), lineDensity S.U (S.p.meas.quantile u) ≤ C ^ 6 * S.third s ^ 3 := fun u hu =>
    (hc.near_density_le hS (hS.near_between near ⟨hu.1.le, hu.2.le⟩) ⟨h0.trans_lt hu.1, hu.2.trans_le hF.2⟩).trans (le_of_eq (by ring))
  have half : B⁻¹ * S.len s ≤ (S.F s - s) / (2 * (C ^ 6 * S.third s ^ 3)) := by
    calc _ ≤ (2 * C ^ 6 / κ)⁻¹ * S.len s := by gcongr
      _ = κ * S.mu s / (2 * (C ^ 6 * S.third s ^ 3)) := by rw [hS.mu_eq_len]; field_simp
      _ ≤ _ := by gcongr
  refine ⟨⟨le_trans ?_ hk, up.trans (by gcongr)⟩, ?_, fun hs => half.trans (hT.mean_sub_ge ⟨hs, s1⟩ hsF hF.2 (by positivity) dens),
    fun hs => half.trans (hT.sub_mean_ge ⟨h0.trans_lt hsF, hs⟩ hsF h0 (by positivity) dens)⟩
  · gcongr; exact inv_le_of_inv_le₀ κ0 b1
  · have a := sq_mean_sub_le S.p (S.pos s) h0 hsF hF.2
    refine le_trans (abs_le_of_sq_le_sq (b := (1 + W / κ) * S.len s) (a.trans ?_) (by positivity)) (by gcongr)
    calc _ ≤ (κ * S.mu s)⁻¹ * (W * (S.mu s * S.len s ^ 2)) := by
          gcongr
          exact intervalIntegral.integral_nonneg hsF.le fun y _ => sq_nonneg _
      _ = W / κ * S.len s ^ 2 := by field_simp
      _ ≤ (1 + W / κ) ^ 2 * S.len s ^ 2 := by gcongr; nlinarith
      _ = _ := by ring

end RankData
end SGF
