module

public import SinkhornGradientFlow.Scales.LocalScales
public import SinkhornGradientFlow.Scales.Level

/-! # Intervals of length one in the rank coordinate, reflected

Manuscript, Appendix B, lines 13034 to 13041: (sc:moving) for `F_-` and `A_-` at the ranks `s ≥ s_1`, used in lines 15219 and 15231. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF.ScaleText

/-- **l. 13034–13041**, reflected; used in l. 15219 and 15231: (sc:moving) for `F_-` and `A_-` at the ranks `s ≥ s_1` -/
theorem rank_shift_reflected : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ S : RankData, S.Valid → N₀ ≤ S.n → ∀ s, S.cut 1 ≤ s → s ≤ 1 →
    (C⁻¹ * S.mu s ≤ s - S.Fm s ∧ s - S.Fm s ≤ C * S.mu s) ∧
    |S.Am s - S.P.meas.quantile (max (S.cut 1) (min s (S.cut (S.n - 1))))| ≤ C * S.L s ∧
    (s < 1 → C⁻¹ * S.L s ≤ S.P.meas.quantile s - S.Am s) ∧
    (0 < S.Fm s → C⁻¹ * S.L s ≤ S.Am s - S.P.meas.quantile (S.Fm s)) := by
  obtain ⟨C, C0, N₀, h⟩ := SGF.rank_shift_orders
  refine ⟨C, C0, N₀, fun S hS hn s h0 h1 => ?_⟩
  obtain ⟨S', hS', hr⟩ := hS.exists_reflection
  have h3 := hS.three_le
  have c0 : 0 < S.cut 1 := hS.cut_pos one_pos (by omega)
  have c1 : S.cut 1 ≤ S.cut (S.n - 1) := hS.cut_mono (by omega) (by omega)
  have c2 : S.cut (S.n - 1) < 1 := hS.cut_lt_one (by omega)
  have cut' : S'.cut (S'.n - 1) = 1 - S.cut 1 := by
    rw [hr.1, hS.cut_neg hS' hr (by omega), show S.n - (S.n - 1) = 1 by omega]
  have cut1' : S'.cut 1 = 1 - S.cut (S.n - 1) := by
    rw [hS.cut_neg hS' hr (by omega)]
  have s0 : 0 < s := c0.trans_le h0
  have hs : s ∈ Ioc (0 : ℝ) 1 := ⟨s0, h1⟩
  obtain ⟨a1, a2, a3, a4⟩ := h S' hS' (by rw [hr.1]; exact hn) (1 - s) (sub_nonneg.2 h1) (by rw [cut']; linarith)
  have eF : S'.F (1 - s) = 1 - S.Fm s := by
    rw [hS.F_neg hS' hr ⟨sub_nonneg.2 h1, by linarith⟩, sub_sub_cancel]
  have eA : S'.A (1 - s) = -S.Am s := by
    rw [hS.A_neg hS' hr ⟨sub_nonneg.2 h1, by linarith⟩, sub_sub_cancel]
  have eμ : S'.mu (1 - s) = S.mu s := by rw [hS.mu_neg hS' hr, sub_sub_cancel]
  have eL : S'.L (1 - s) = S.L s := by rw [hS.L_neg hS' hr, sub_sub_cancel]
  have eQ : S'.P.meas.quantile (max (S'.cut 1) (min (1 - s) (S'.cut (S'.n - 1)))) =
      -S.P.meas.quantile (max (S.cut 1) (min s (S.cut (S.n - 1)))) := by
    have e : max (S'.cut 1) (min (1 - s) (S'.cut (S'.n - 1))) = 1 - max (S.cut 1) (min s (S.cut (S.n - 1))) := by
      rw [cut', cut1', min_eq_left (sub_le_sub_left h0 1)]
      rcases le_total s (S.cut (S.n - 1)) with k | k
      · rw [min_eq_left k, max_eq_right (sub_le_sub_left k 1), max_eq_right h0]
      · rw [min_eq_right k, max_eq_left (sub_le_sub_left k 1), max_eq_right c1]
    have r : max (S'.cut 1) (min (1 - s) (S'.cut (S'.n - 1))) ∈ Ioo (0 : ℝ) 1 := by
      rw [e]
      have l := le_max_left (S.cut 1) (min s (S.cut (S.n - 1)))
      have u := max_le c1 (min_le_right s (S.cut (S.n - 1)))
      exact ⟨by linarith, by linarith⟩
    rw [hS.quantile_P_neg hS' hr r, e, sub_sub_cancel]
  rw [eF, eμ, sub_sub_sub_cancel_left] at a1
  rw [eA, eQ, eL, neg_sub_neg, abs_sub_comm] at a2
  refine ⟨a1, ?_, fun s1 => ?_, fun hF => ?_⟩
  · exact a2
  · have r : 1 - s ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.2 s1, by linarith⟩
    have k := a3 r.1
    rw [eA, eL, hS.quantile_P_neg hS' hr r, sub_sub_cancel] at k
    linarith
  · have m := hS.Fm_lt hs
    have r : 1 - S.Fm s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have k := a4 (by rw [eF]; exact r.2)
    rw [eF, eA, eL, hS.quantile_P_neg hS' hr r, sub_sub_cancel] at k
    linarith

end SGF.ScaleText
