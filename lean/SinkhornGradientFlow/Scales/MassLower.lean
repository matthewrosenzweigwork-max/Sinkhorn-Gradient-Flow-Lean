module
public import SinkhornGradientFlow.Scales.Level

/-! # The lower bound `F(s) - s ≳ μ(s)`

Manuscript, lines 13043–13087. The text argues by contradiction along sequences; here the constants are explicit: if `F(s) - s < κ μ(s)`, the
midpoint equation at `F(s)` forces a mean closer to the end of its interval than the density bound allows. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace SGF
namespace RankData

/-- the balanced equation in the original units -/
theorem Valid.balanced' {S : RankData} (hS : S.Valid) {s : ℝ} (h1 : S.cut 1 ≤ s) (h2 : s ≤ S.cut (S.n - 1)) :
    rankMean S.p.meas s (S.F s) + rankMean S.p.meas (S.Fm s) s = 2 * S.p.meas.quantile s := by
  have h3 := hS.three_le
  have ht := hS.tau_pos
  have hs : s ∈ Ioo (0 : ℝ) 1 := ⟨(hS.cut_pos one_pos (by omega)).trans_le h1, h2.trans_lt (hS.cut_lt_one (by omega))⟩
  have hs' := Ioo_subset_Icc_self hs
  have k := hS.balanced.1 s h1 h2
  rw [RankData.A, RankData.Am, hS.rankMean_P hs.1.le (hS.lt_F ⟨hs.1.le, hs.2⟩).le (hS.g_F hs').1.2,
    hS.rankMean_P (hS.g_Fm hs').1.1 (hS.Fm_lt ⟨hs.1, hs.2.le⟩).le hs.2.le, hS.quantile_P hs.1 hs.2] at k
  field_simp at k; linarith

/-- ranks beyond the first cut have at least the mass of an ordinary cell below them -/
theorem CellScales.rank_ge {S : RankData} {C : ℝ} (hc : S.CellScales C) (hS : S.Valid) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (h1 : S.cut 1 ≤ u) :
    (C ^ 3)⁻¹ * S.mu u ≤ u := by
  have h3 := hS.three_le
  have C0 : 0 < C := by linarith [hc.one_le]
  obtain ⟨j, hj⟩ := hS.exists_inCell hu
  -- a cell with positive index
  obtain ⟨i, hi, h0⟩ : ∃ i, S.InCell i u ∧ 0 < i := by
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · have e : u = S.cut 1 := le_antisymm hj.2.2 h1
      exact ⟨1, ⟨by omega, h1, by rw [e]; exact (hS.cut_lt (by omega) (by omega)).le⟩, one_pos⟩
    · exact ⟨j, hj, h0⟩
  have e : i - 1 + 1 = i := by omega
  have hin := hi.1
  have a := (hc.mass (i - 1) (by omega) (S.cut i) ⟨(hS.cut_lt (by omega) hin.le).le, by rw [e]⟩).1
  rw [e] at a
  have b := (hS.cut_mem (show i - 1 ≤ S.n by omega)).1
  have c := mu_le hS (hc.same i hin u hi.2 (S.cut i) ⟨le_rfl, (hS.cut_lt (Nat.lt_succ_self i) hin).le⟩)
  calc (C ^ 3)⁻¹ * S.mu u ≤ (C ^ 3)⁻¹ * (C ^ 2 * S.mu (S.cut i)) := by gcongr
    _ = C⁻¹ * S.mu (S.cut i) := by field_simp
    _ ≤ u := by linarith [hi.2.1]

theorem CellScales.rank_le {S : RankData} {C : ℝ} (hc : S.CellScales C) (hS : S.Valid) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (h1 : u ≤ S.cut (S.n - 1)) :
    (C ^ 3)⁻¹ * S.mu u ≤ 1 - u := by
  have h3 := hS.three_le
  have C0 : 0 < C := by linarith [hc.one_le]
  obtain ⟨j, hj⟩ := hS.exists_inCell hu
  obtain ⟨i, hi, h0⟩ : ∃ i, S.InCell i u ∧ i + 1 < S.n := by
    rcases Nat.lt_or_ge (j + 1) S.n with h0 | h0
    · exact ⟨j, hj, h0⟩
    · have e' : j = S.n - 1 := by have := hj.1; omega
      subst e'
      have e : u = S.cut (S.n - 1) := le_antisymm h1 hj.2.1
      refine ⟨S.n - 2, ⟨by omega, ?_, ?_⟩, by omega⟩
      · rw [e]; exact (hS.cut_lt (by omega) (by omega)).le
      · rw [show S.n - 2 + 1 = S.n - 1 by omega]; exact h1
  have a := (hc.mass (i + 1) h0 (S.cut (i + 1)) ⟨le_rfl, (hS.cut_lt (by omega) (by omega)).le⟩).1
  have b := (hS.cut_mem (show i + 1 + 1 ≤ S.n by omega)).2
  have c := mu_le hS (hc.same i hi.1 u hi.2 (S.cut (i + 1)) ⟨(hS.cut_lt (Nat.lt_succ_self i) hi.1).le, le_rfl⟩)
  calc (C ^ 3)⁻¹ * S.mu u ≤ (C ^ 3)⁻¹ * (C ^ 2 * S.mu (S.cut (i + 1))) := by gcongr
    _ = C⁻¹ * S.mu (S.cut (i + 1)) := by field_simp
    _ ≤ 1 - u := by linarith [hi.2.2]

/-- the density on `k` cells around `s` -/
theorem CellScales.near_density_le {S : RankData} {C : ℝ} (hc : S.CellScales C) (hS : S.Valid) {k : ℕ} {s u : ℝ} (h : S.Near k s u) (hu : u ∈ Ioo (0 : ℝ) 1) :
    lineDensity S.U (S.p.meas.quantile u) ≤ (C ^ (k + 1)) ^ 3 * S.third s ^ 3 := by
  refine (hc.density_quantile_le hS hu).trans ?_
  rw [← mul_pow]
  have := hS.third_pos u
  have := (hc.near_cells hS h.symm).1
  gcongr

/-- `μ/q³ = ℓ` -/
theorem Valid.mu_eq_len {S : RankData} (hS : S.Valid) (s : ℝ) : S.mu s = S.len s * S.third s ^ 3 := by
  have := hS.third_pos s
  have := hS.n_pos
  rw [hS.mu_eq, len]; field_simp

/-- `F(s) - s ≳ μ(s)` when a full interval of length one follows -/
theorem exists_mass_lower_left : ∃ κ : ℝ, 0 < κ ∧ ∃ N₀ : ℕ, ∀ S : RankData, S.Valid → N₀ ≤ S.n → ∀ s, 0 ≤ s → s ≤ S.cut (S.n - 2) →
    κ * S.mu s ≤ S.F s - s := by
  obtain ⟨C, C1, N₁, -, hsc⟩ := exists_cellScales
  have C0 : 0 < C := by linarith
  obtain ⟨B, B1, N₂, hlev⟩ := exists_level (α := (2 * C ^ 5)⁻¹) (by positivity)
  have B0 : 0 < B := by linarith
  set κ := min (2 * C ^ 5)⁻¹ (8 * C ^ 21 * B)⁻¹ with hκ
  have κ0 : 0 < κ := lt_min (by positivity) (by positivity)
  have κ1 : κ ≤ (2 * C ^ 5)⁻¹ := min_le_left _ _
  have κ2 : κ ≤ (8 * C ^ 21 * B)⁻¹ := min_le_right _ _
  refine ⟨κ, κ0, max N₁ N₂, fun S hS hn s hs0 hs2 => ?_⟩
  have hc := hsc S hS ((le_max_left _ _).trans hn)
  have hlev := hlev S hS ((le_max_right _ _).trans hn)
  have h3 := hS.three_le
  have hT := hS.target
  by_contra hcon
  have hw := not_le.1 hcon
  have m0 := hS.mu_pos s
  have l0 := hc.len_pos hS s
  have q0 := hS.third_pos s
  have hs21 := hS.cut_lt (show S.n - 2 < S.n - 1 by omega) (by omega)
  have hsl : s ≤ S.cut (S.n - 1) := hs2.trans hs21.le
  have hsm : s ∈ Icc (0 : ℝ) 1 := ⟨hs0, hs2.trans (hS.cut_mem (by omega)).2⟩
  -- the cell of `s`
  obtain ⟨j, hj, hj2⟩ : ∃ j, S.InCell j s ∧ j + 2 ≤ S.n := by
    obtain ⟨j, hj⟩ := hS.exists_inCell hsm
    rcases Nat.lt_or_ge (j + 1) S.n with h | h
    · exact ⟨j, hj, h⟩
    · have := hj.1
      have e : j = S.n - 1 := by omega
      subst e
      exact absurd (hj.2.1.trans hs2) (not_le.2 hs21)
  set t := S.F s with ht
  have htj := (hS.inCell_F hj).1 (by omega)
  have htm := hS.inCell_mem htj
  have hst : s < t := hS.lt_F ⟨hs0, hsl.trans_lt (hS.cut_lt_one (by omega))⟩
  have t1 : S.cut 1 ≤ t := by
    have := hS.F_monotoneOn (left_mem_Icc.2 zero_le_one) hsm hs0
    have e := hS.F_cut (show 0 < S.n by omega)
    rw [hS.cut_zero] at e
    rwa [e] at this
  have t2 : t ≤ S.cut (S.n - 1) := by
    have := hS.F_monotoneOn hsm (hS.cut_mem (by omega)) hs2
    rwa [hS.F_cut (by omega), show S.n - 2 + 1 = S.n - 1 by omega] at this
  have hP : 1 ≤ C ^ 2 := one_le_pow₀ C1
  have hP3 : C ^ 3 ≤ C ^ 5 := pow_le_pow_right₀ C1 (by norm_num)
  -- the ranks between `s` and `t`
  have n1 : S.Near 1 s t := ⟨j, j + 1, hj, htj, by omega, by omega⟩
  have low (u : ℝ) (hu : u ∈ Icc s t) : (2 * C ^ 5)⁻¹ * S.mu u ≤ u ∧ (2 * C ^ 5)⁻¹ * S.mu u ≤ 1 - u := by
    have hum : u ∈ Icc (0 : ℝ) 1 := ⟨hs0.trans hu.1, hu.2.trans htm.2⟩
    have mu0 := hS.mu_pos u
    have h2 := hc.rank_le hS hum (hu.2.trans t2)
    have hle : (2 * C ^ 5)⁻¹ ≤ (C ^ 3)⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      linarith [pow_pos C0 5]
    refine ⟨?_, le_trans (by gcongr) h2⟩
    rcases le_total (S.cut 1) u with h | h
    · exact le_trans (by gcongr) (hc.rank_ge hS hum h)
    · -- `u` in the first cell, at distance `< κ μ` from its end
      have a := (hc.mass 0 (by omega) u ⟨by rw [hS.cut_zero]; exact hum.1, h⟩).1
      rw [hS.cut_zero, zero_add, sub_zero] at a
      have e : S.mu s = S.mu u := by rw [hS.mu_eq, hS.mu_eq, third, third, hS.pos_low h, hS.pos_low (hu.1.trans h)]
      have c1 : κ * S.mu s ≤ (2 * C ^ 5)⁻¹ * S.mu u := by rw [e]; gcongr
      have c2 : 2 * ((2 * C ^ 5)⁻¹ * S.mu u) ≤ C⁻¹ * S.mu u := by
        have : 2 * (2 * C ^ 5)⁻¹ = (C ^ 5)⁻¹ := by field_simp
        rw [← mul_assoc, this]
        have : (C ^ 5)⁻¹ ≤ C⁻¹ := inv_anti₀ C0 (le_self_pow₀ C1 (by norm_num))
        gcongr
      linarith [hu.1]
  have s0 : 0 < s := (by have := hS.mu_pos s; positivity : 0 < (2 * C ^ 5)⁻¹ * S.mu s).trans_le (low s ⟨le_rfl, hst.le⟩).1
  have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨s0, hst.trans_le htm.2⟩
  have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨s0.trans hst, t2.trans_lt (hS.cut_lt_one (by omega))⟩
  -- positions of `s` and `t`
  have d1 : S.p.meas.quantile t - S.p.meas.quantile s ≤ κ * (C ^ 6 * B) * S.len s := by
    have hk : 0 < S.third s ^ 3 / (C ^ 6 * B) := by positivity
    refine (hT.quantile_sub_le hs01 ht01 hst.le hk fun u hu => ?_).trans ?_
    · have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨s0.trans_le hu.1, hu.2.trans_lt ht01.2⟩
      have a := (hlev u hu01 (le_min (low u hu).1 (low u hu).2)).2
      have b := (hc.near_cells hS (hS.near_between n1 hu)).1
      rw [div_le_iff₀ (by positivity)]
      calc S.third s ^ 3 ≤ (C ^ (1 + 1) * S.third u) ^ 3 := by gcongr
        _ = C ^ 6 * S.third u ^ 3 := by ring
        _ ≤ C ^ 6 * (B * lineDensity S.U (S.p.meas.quantile u)) := by gcongr
        _ = _ := by ring
    · rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
      calc (t - s) * (C ^ 6 * B) ≤ κ * S.mu s * (C ^ 6 * B) := by gcongr
        _ = _ := by rw [hS.mu_eq_len]; ring
  -- the following interval
  have hFt := hS.g_F htm
  have hj1 : S.InCell j (S.cut (j + 1)) := ⟨hj.1, (hS.cut_lt (Nat.lt_succ_self j) hj.1).le, le_rfl⟩
  have m1 : (C ^ 3)⁻¹ * S.mu s ≤ S.F t - s := by
    have a := (hc.mass (j + 1) (by omega) (S.cut (j + 1)) ⟨le_rfl, (hS.cut_lt (by omega) hj2).le⟩).1
    have b : S.cut (j + 1 + 1) ≤ S.F t := by
      rw [← hS.F_cut (show j + 1 < S.n by omega)]
      exact hS.F_monotoneOn (hS.cut_mem (by omega)) htm htj.2.1
    have c := CellScales.mu_le hS (hc.one_cell hS hj hj1).1
    calc _ ≤ (C ^ 3)⁻¹ * (C ^ 2 * S.mu (S.cut (j + 1))) := by gcongr
      _ = C⁻¹ * S.mu (S.cut (j + 1)) := by field_simp
      _ ≤ _ := by linarith [hj.2.2]
  have m2 : (2 * C ^ 3)⁻¹ * S.mu s ≤ S.F t - t := by
    have : κ * S.mu s ≤ (2 * C ^ 3)⁻¹ * S.mu s := by
      gcongr; refine κ1.trans (inv_anti₀ (by positivity) (by linarith))
    have e : (C ^ 3)⁻¹ * S.mu s = 2 * ((2 * C ^ 3)⁻¹ * S.mu s) := by field_simp
    linarith
  have htF : t < S.F t := hS.lt_F ⟨htm.1, ht01.2⟩
  have d2 : (S.F t - t) / (2 * (C ^ 12 * S.third s ^ 3)) ≤ rankMean S.p.meas t (S.F t) - S.p.meas.quantile t := by
    refine hT.mean_sub_ge ht01 htF hFt.1.2 (by positivity) fun u hu => ?_
    have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨ht01.1.trans hu.1, hu.2.trans_le hFt.1.2⟩
    have a := hc.near_density_le hS (hS.near_between (hS.near_F htm) ⟨hu.1.le, hu.2.le⟩) hu01
    have b := (hc.near_cells hS n1.symm).1
    have := hS.third_pos t
    calc _ ≤ (C ^ (1 + 1)) ^ 3 * (C ^ (1 + 1) * S.third s) ^ 3 := a.trans (by gcongr)
      _ = _ := by ring
  -- the midpoint equation at `t`
  have d3 := hS.balanced' t1 t2
  rw [ht, hS.Fm_F hs0 hsl, ← ht] at d3
  have d4 : 0 ≤ rankMean S.p.meas s t - S.p.meas.quantile s := by
    refine le_trans ?_ (hT.mean_sub_ge (D := C ^ 6 * S.third s ^ 3) hs01 hst htm.2 (by positivity) fun u hu => ?_)
    · have := sub_pos.2 hst; positivity
    · refine (hc.near_density_le hS (hS.near_between n1 ⟨hu.1.le, hu.2.le⟩) ⟨s0.trans hu.1, hu.2.trans ht01.2⟩).trans (le_of_eq (by ring))
  have d5 : (4 * C ^ 15)⁻¹ * S.len s ≤ κ * (C ^ 6 * B) * S.len s := by
    calc _ = (2 * C ^ 3)⁻¹ * S.mu s / (2 * (C ^ 12 * S.third s ^ 3)) := by rw [hS.mu_eq_len]; field_simp; ring
      _ ≤ (S.F t - t) / (2 * (C ^ 12 * S.third s ^ 3)) := by gcongr
      _ ≤ _ := by linarith
  have d6 := le_of_mul_le_mul_right d5 l0
  have d7 : κ * (C ^ 6 * B) ≤ (8 * C ^ 15)⁻¹ := by
    calc _ ≤ (8 * C ^ 21 * B)⁻¹ * (C ^ 6 * B) := by gcongr
      _ = _ := by field_simp
  have d8 : (4 * C ^ 15)⁻¹ = 2 * (8 * C ^ 15)⁻¹ := by field_simp; norm_num
  have : 0 < (8 * C ^ 15)⁻¹ := by positivity
  linarith

/-- `F(s) - s ≳ μ(s)` for all `s ≤ s_{n-1}` -/
theorem exists_mass_lower : ∃ κ : ℝ, 0 < κ ∧ ∃ N₀ : ℕ, ∀ S : RankData, S.Valid → N₀ ≤ S.n → ∀ s, 0 ≤ s → s ≤ S.cut (S.n - 1) →
    κ * S.mu s ≤ S.F s - s := by
  obtain ⟨C, C1, N₁, -, hsc⟩ := exists_cellScales
  have C0 : 0 < C := by linarith
  obtain ⟨κ, κ0, N₂, hk⟩ := exists_mass_lower_left
  refine ⟨κ / C ^ 4, by positivity, max N₁ N₂, fun S hS hn s h0 h1 => ?_⟩
  have hc := hsc S hS ((le_max_left _ _).trans hn)
  have h3 := hS.three_le
  have m0 := hS.mu_pos s
  have hsm : s ∈ Icc (0 : ℝ) 1 := ⟨h0, h1.trans (hS.cut_mem (by omega)).2⟩
  rcases le_total s (S.cut (S.n - 2)) with h2 | h2
  · refine le_trans ?_ (hk S hS ((le_max_right _ _).trans hn) s h0 h2)
    gcongr; exact div_le_self κ0.le (one_le_pow₀ C1)
  · obtain ⟨S', hS', hr⟩ := hS.exists_reflection
    have hF := (hS.g_F hsm).1
    have a := hk S' hS' (by rw [hr.1]; exact (le_max_right _ _).trans hn) (1 - S.F s) (by linarith [hF.2]) (by
      rw [hr.1, hS.cut_neg hS' hr (by omega), show S.n - (S.n - 2) = 2 by omega]
      have := hS.F_monotoneOn (hS.cut_mem (by omega)) hsm ((hS.cut_mono (show 1 ≤ S.n - 2 by omega) (by omega)).trans h2)
      rw [hS.F_cut (by omega)] at this; linarith)
    rw [hS.F_neg hS' hr ⟨by linarith [hF.2], by linarith [hF.1]⟩, hS.mu_neg hS' hr, sub_sub_cancel, hS.Fm_F h0 h1] at a
    have b := hc.near_mu hS (hS.near_F hsm)
    calc κ / C ^ 4 * S.mu s ≤ κ / C ^ 4 * ((C ^ (1 + 1)) ^ 2 * S.mu (S.F s)) := by gcongr
      _ = κ * S.mu (S.F s) := by field_simp; ring
      _ ≤ _ := by linarith

end RankData
end SGF
