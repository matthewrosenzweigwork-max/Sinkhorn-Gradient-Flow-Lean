module
public import SinkhornGradientFlow.Modulus.EndMean

/-! # The increment of `F` through the increment of `A`: (sc:Amod)

Manuscript, lines 13112–13125. The derivative of `w ↦ mean(s,w)` in the text is replaced by the identity
`mean(s,w') - mean(s,w) = (w'-w)/(w'-s) (mean(w,w') - mean(s,w))`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace SGF

theorem IsRankTarget.quantile_le_mean {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsRankTarget U p) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hst : s < t) (ht : t ≤ 1) :
    p.meas.quantile s ≤ rankMean p.meas s t := by
  have := h.mean_sub_ge hs hst ht one_pos fun u _ => h.density_le_one _
  have h2 : 0 ≤ (t - s) / (2 * 1) := by have := sub_pos.2 hst; positivity
  linarith

/-- the mean over a union -/
theorem rankMean_extend (p : PTwo ℝ) {s w w' : ℝ} (h0 : 0 ≤ s) (h1 : s < w) (h2 : w < w') (h3 : w' ≤ 1) :
    (w' - s) * (rankMean p.meas s w' - rankMean p.meas s w) = (w' - w) * (rankMean p.meas w w' - rankMean p.meas s w) := by
  have m1 : s ∈ Icc (0 : ℝ) 1 := ⟨h0, by linarith⟩
  have m2 : w ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have m3 : w' ∈ Icc (0 : ℝ) 1 := ⟨by linarith, h3⟩
  have e := intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_quantile p m1 m2) (intervalIntegrable_quantile p m2 m3)
  have k {a b : ℝ} (hab : a < b) : ∫ u in a..b, p.meas.quantile u = (b - a) * rankMean p.meas a b := by
    have := sub_pos.2 hab
    rw [rankMean]; field_simp
  rw [k h1, k h2, k (h1.trans h2)] at e
  linear_combination -e

namespace RankData

theorem Valid.rankMean_mono' {S : RankData} (hS : S.Valid) {s t s' t' : ℝ} (h0 : 0 ≤ s) (hst : s < t) (hst' : s' < t') (h1 : t' ≤ 1) (hs : s ≤ s') (ht : t ≤ t') :
    rankMean S.p.meas s t ≤ rankMean S.p.meas s' t' := by
  have k := hS.rankMean_mono h0 hst hst' h1 hs ht
  rwa [hS.rankMean_P h0 hst.le (ht.trans h1), hS.rankMean_P (h0.trans hs) hst'.le h1, div_le_div_iff_of_pos_right hS.tau_pos] at k

theorem CellScales.near_mass {S : RankData} {C : ℝ} (hc : S.CellScales C) (hS : S.Valid) {s t : ℝ} (hst : s ≤ t) (h : S.Near 1 s t) :
    t - s ≤ (C + C ^ 5) * S.mu s := by
  have C0 : 0 < C := by linarith [hc.one_le]
  have m0 := hS.mu_pos s
  have m1 := hS.mu_pos t
  have k := hc.near_mu hS h.symm
  obtain ⟨i, j, hi, hj, h1, h2⟩ := h
  have a := (hc.mass i hi.1 s hi.2).2
  have b := (hc.mass j hj.1 t hj.2).2
  have b' : C * S.mu t ≤ C ^ 5 * S.mu s := by
    calc _ ≤ C * ((C ^ (1 + 1)) ^ 2 * S.mu s) := by gcongr
      _ = _ := by ring
  rcases Nat.lt_or_ge i j with hij | hij
  · have e : j = i + 1 := by omega
    subst e
    linarith [hi.2.1, hj.2.2]
  · have : t ≤ S.cut (i + 1) := hj.2.2.trans (hS.cut_mono (by omega) hi.1)
    have : 0 < C ^ 5 * S.mu s := by positivity
    linarith [hi.2.1]

/-- a rank at a small multiple of `μ(s)` lies in the same or in a neighbouring cell -/
theorem CellScales.near_of_small {S : RankData} {C : ℝ} (hc : S.CellScales C) (hS : S.Valid) {s t δ : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hδ : δ ≤ (2 * C ^ 3)⁻¹) (h : |t - s| ≤ δ * S.mu s) : S.Near 1 s t := by
  have C1 := hc.one_le
  have C0 : 0 < C := by linarith
  have key {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) (h : t - s ≤ (C ^ 3)⁻¹ * S.mu s) : S.Near 1 s t := by
    obtain ⟨j, hj⟩ := hS.exists_inCell hs
    rcases le_total t (S.cut (j + 1)) with h1 | h1
    · exact ⟨j, j, hj, ⟨hj.1, hj.2.1.trans hst, h1⟩, by omega, by omega⟩
    rcases Nat.lt_or_ge (j + 1) S.n with h2 | h2
    · refine ⟨j, j + 1, hj, ⟨h2, h1, ?_⟩, by omega, by omega⟩
      have a := (hc.mass (j + 1) h2 (S.cut (j + 1)) ⟨le_rfl, (hS.cut_lt (Nat.lt_succ_self _) h2).le⟩).1
      have b := CellScales.mu_le hS (hc.same j hj.1 s hj.2 (S.cut (j + 1)) ⟨hj.2.1.trans hj.2.2, le_rfl⟩)
      have : (C ^ 3)⁻¹ * S.mu s ≤ C⁻¹ * S.mu (S.cut (j + 1)) := by
        calc _ ≤ (C ^ 3)⁻¹ * (C ^ 2 * S.mu (S.cut (j + 1))) := by gcongr
          _ = _ := by field_simp
      linarith [hj.2.2]
    · have e : j + 1 = S.n := by have := hj.1; omega
      refine ⟨j, j, hj, ⟨hj.1, hj.2.1.trans hst, ?_⟩, by omega, by omega⟩
      rw [e, hS.cut_n]; exact ht.2
  have m0 := hS.mu_pos s
  have h2 : δ * S.mu s ≤ (2 * C ^ 3)⁻¹ * S.mu s := by gcongr
  have e : (C ^ 3)⁻¹ = 2 * (2 * C ^ 3)⁻¹ := by field_simp
  have p0 : 0 < (2 * C ^ 3)⁻¹ * S.mu s := by positivity
  rcases le_total s t with hst | hst
  · rw [abs_of_nonneg (sub_nonneg.2 hst)] at h
    refine key hs ht hst ?_
    rw [e]; linarith
  · -- the scale at `t` is at least half the scale at `s`
    rw [abs_of_nonpos (sub_nonpos.2 hst)] at h
    refine (key ht hs hst ?_).symm
    have a := (abs_le.1 (hc.abs_mu_sub hS s t)).2
    rw [abs_of_nonneg (sub_nonneg.2 hst)] at a
    have b : C * (s - t) ≤ 1 / 2 * S.mu s := by
      calc _ ≤ C * ((2 * C ^ 3)⁻¹ * S.mu s) := by gcongr; linarith
        _ = 1 / 2 * ((C ^ 2)⁻¹ * S.mu s) := by field_simp
        _ ≤ 1 / 2 * (1 * S.mu s) := by gcongr; exact inv_le_one_of_one_le₀ (one_le_pow₀ C1)
        _ = _ := by ring
    have mt : S.mu s ≤ 2 * S.mu t := by linarith
    calc s - t ≤ (2 * C ^ 3)⁻¹ * S.mu s := by linarith
      _ ≤ (2 * C ^ 3)⁻¹ * (2 * S.mu t) := by gcongr
      _ = _ := by field_simp

/-- (sc:Amod) in the original units -/
theorem exists_increment : ∃ C : ℝ, 1 ≤ C ∧ ∃ N₀ : ℕ, ∀ S : RankData, S.Valid → N₀ ≤ S.n → ∀ s t, 0 ≤ s → s < t → t ≤ S.cut (S.n - 1) → S.Near 1 s t →
    S.F t - S.F s ≤ C * (S.mu s / S.len s) * (rankMean S.p.meas t (S.F t) - rankMean S.p.meas s (S.F s)) := by
  obtain ⟨C, C1, N₁, -, hsc⟩ := exists_cellScales
  obtain ⟨M, M1, N₂, hmov⟩ := exists_moving
  have C0 : 0 < C := by linarith
  have M0 : 0 < M := by linarith
  set B := M * (C ^ 4) + (C + C ^ 5) with hB
  have B1 : 1 ≤ B := by have : 0 < M * C ^ 4 := by positivity
                        have : 0 < C ^ 5 := by positivity
                        linarith
  refine ⟨M * B, one_le_mul_of_one_le_of_one_le M1 B1, max N₁ N₂, fun S hS hn s t h0 hst ht hnear => ?_⟩
  have hc := hsc S hS ((le_max_left _ _).trans hn)
  have hmov := hmov S hS ((le_max_right _ _).trans hn)
  have h3 := hS.three_le
  have t1 : t < 1 := ht.trans_lt (hS.cut_lt_one (by omega))
  have hsm : s ∈ Icc (0 : ℝ) 1 := ⟨h0, (hst.trans t1).le⟩
  have htm : t ∈ Icc (0 : ℝ) 1 := ⟨h0.trans hst.le, t1.le⟩
  have hFt := (hS.g_F htm).1
  have hsF := hS.lt_F ⟨h0, hst.trans t1⟩
  have htF := hS.lt_F ⟨htm.1, t1⟩
  have m0 := hS.mu_pos s
  have l0 := hc.len_pos hS s
  have mono := hS.F_monotoneOn hsm htm hst.le
  have mA : rankMean S.p.meas s (S.F s) ≤ rankMean S.p.meas t (S.F t) := hS.rankMean_mono' h0 hsF htF hFt.2 hst.le mono
  have hBM : 0 < M * B := by positivity
  rcases mono.eq_or_lt with e | hlt
  · rw [e, sub_self]
    exact mul_nonneg (by positivity) (sub_nonneg.2 (by rwa [e] at mA))
  have hF1 : S.F s < 1 := hlt.trans_le hFt.2
  have a1 := (hmov s h0 (hst.le.trans ht)).2.2.2 hF1
  have a2 := (hmov t htm.1 ht).1.2
  have a3 := hc.near_mass hS hst.le hnear
  have a4 := hc.near_mu hS hnear.symm
  have a5 : S.F t - s ≤ B * S.mu s := by
    calc _ ≤ M * S.mu t + (C + C ^ 5) * S.mu s := by linarith
      _ ≤ M * ((C ^ (1 + 1)) ^ 2 * S.mu s) + (C + C ^ 5) * S.mu s := by gcongr
      _ = _ := by rw [hB]; ring
  have a6 := rankMean_extend S.p h0 hsF hlt hFt.2
  have a7 := hS.target.quantile_le_mean ⟨h0.trans_lt hsF, hF1⟩ hlt hFt.2
  have a8 : rankMean S.p.meas s (S.F t) ≤ rankMean S.p.meas t (S.F t) := hS.rankMean_mono' h0 (hst.trans htF) htF hFt.2 hst.le le_rfl
  have d0 : 0 < S.F t - S.F s := sub_pos.2 hlt
  have k : (S.F t - S.F s) * (M⁻¹ * S.len s) ≤ B * S.mu s * (rankMean S.p.meas t (S.F t) - rankMean S.p.meas s (S.F s)) := by
    calc _ ≤ (S.F t - S.F s) * (rankMean S.p.meas (S.F s) (S.F t) - rankMean S.p.meas s (S.F s)) := by gcongr; linarith
      _ = (S.F t - s) * (rankMean S.p.meas s (S.F t) - rankMean S.p.meas s (S.F s)) := a6.symm
      _ ≤ (S.F t - s) * (rankMean S.p.meas t (S.F t) - rankMean S.p.meas s (S.F s)) := by gcongr; linarith
      _ ≤ _ := by gcongr
  rw [show M * B * (S.mu s / S.len s) * (rankMean S.p.meas t (S.F t) - rankMean S.p.meas s (S.F s)) =
    (B * S.mu s * (rankMean S.p.meas t (S.F t) - rankMean S.p.meas s (S.F s))) * M / S.len s by ring, le_div_iff₀ l0]
  calc _ = (S.F t - S.F s) * (M⁻¹ * S.len s) * M := by field_simp
    _ ≤ _ := by gcongr

end RankData

/-- **(sc:Amod)**, line 13120, for `s < t ≤ s_{n-1}` with `t - s ≤ δ₀ μ(s)` -/
theorem rank_increment : ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧ ∃ N₀ : ℕ, ∀ S : RankData, S.Valid → N₀ ≤ S.n → ∀ s t, 0 ≤ s → s < t → t ≤ S.cut (S.n - 1) →
    t - s ≤ δ₀ * S.mu s → S.F t - S.F s ≤ C * (S.mu s / S.L s) * (S.A t - S.A s) := by
  obtain ⟨C, C1, N₁, -, hsc⟩ := RankData.exists_cellScales
  obtain ⟨B, B1, N₂, h⟩ := RankData.exists_increment
  refine ⟨B, (2 * C ^ 3)⁻¹, by linarith, by positivity, max N₁ N₂, fun S hS hn s t h0 hst ht hd => ?_⟩
  have hc := hsc S hS ((le_max_left _ _).trans hn)
  have h3 := hS.three_le
  have t1 : t < 1 := ht.trans_lt (hS.cut_lt_one (by omega))
  have near := hc.near_of_small hS (s := s) (t := t) ⟨h0, (hst.trans t1).le⟩ ⟨h0.trans hst.le, t1.le⟩ le_rfl (by rwa [abs_of_pos (sub_pos.2 hst)])
  have k := h S hS ((le_max_right _ _).trans hn) s t h0 hst ht near
  have hτ := hS.tau_pos
  have hL := hS.L_pos s
  rw [hS.A_eq ⟨h0, hst.trans t1⟩, hS.A_eq ⟨h0.trans hst.le, t1⟩, ← sub_div]
  rw [hS.len_eq] at k
  refine k.trans (le_of_eq ?_)
  field_simp

end SGF
