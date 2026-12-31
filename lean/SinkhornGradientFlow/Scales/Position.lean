module
public import SinkhornGradientFlow.Scales.EndOrders
public import SinkhornGradientFlow.Quantizer.Balanced
public import SinkhornGradientFlow.Quantizer.Reflection

/-! # Clipped positions and the local scales

Manuscript, (sc:LM), lines 12921–12931: the scales `L` and `μ` through `q(s) = p(τ Y_cl(s))^{1/3}`:
`L = K/q`, `μ = q²/n`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace SGF
namespace RankData
variable (S : RankData)

/-- the rank `s` moved into `[s_1, s_{n-1}]` -/
@[expose] def clip (s : ℝ) : ℝ := max (S.cut 1) (min s (S.cut (S.n - 1)))

/-- the clipped position `τ Y_cl(s)` in the original units -/
@[expose] def pos (s : ℝ) : ℝ := S.p.meas.quantile (S.clip s)

/-- `p(τ Y_cl(s))^{1/3}` -/
@[expose] def third (s : ℝ) : ℝ := lineDensity S.U (S.pos s) ^ (1 / 3 : ℝ)

/-- the cut `j` in the original units -/
abbrev x (j : ℕ) : ℝ := realCut S.z j

namespace Valid
variable {S} (hS : S.Valid)
include hS

theorem z_eq {j : ℕ} (h0 : 0 < j) (hj : j < S.n) : S.z j = (S.x j : EReal) := coe_realCut hS.lloyd h0 hj

theorem cut_real {j : ℕ} (h0 : 0 < j) (hj : j < S.n) : S.cut j = S.p.meas.real (Iic (S.x j)) := by
  rw [hS.cut_eq hj.le, hS.z_eq h0 hj, rankOf_coe]

theorem quantile_cut {j : ℕ} (h0 : 0 < j) (hj : j < S.n) : S.p.meas.quantile (S.cut j) = S.x j := by
  rw [hS.cut_real h0 hj, ← rankOf_coe]; exact hS.hp.quantile_rankOf _

theorem cut_pos {j : ℕ} (h0 : 0 < j) (hj : j ≤ S.n) : 0 < S.cut j := by
  have := hS.cut_lt h0 hj; rwa [hS.cut_zero] at this

theorem cut_lt_one {j : ℕ} (hj : j < S.n) : S.cut j < 1 := by
  have := hS.cut_lt hj le_rfl; rwa [hS.cut_n] at this

theorem cut_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ S.n) : S.cut i ≤ S.cut j := by
  rcases Nat.eq_or_lt_of_le hij with rfl | h
  · exact le_rfl
  · exact (hS.cut_lt h hj).le

theorem ends_lt : S.cut 1 < S.cut (S.n - 1) := by have := hS.three_le; exact hS.cut_lt (by omega) (by omega)

theorem clip_mem (s : ℝ) : S.clip s ∈ Icc (S.cut 1) (S.cut (S.n - 1)) := ⟨le_max_left _ _, max_le hS.ends_lt.le (min_le_right _ _)⟩

theorem clip_eq {s : ℝ} (h1 : S.cut 1 ≤ s) (h2 : s ≤ S.cut (S.n - 1)) : S.clip s = s := by rw [clip, min_eq_left h2, max_eq_right h1]

theorem clip_low {s : ℝ} (h1 : s ≤ S.cut 1) : S.clip s = S.cut 1 := by rw [clip, min_eq_left (h1.trans hS.ends_lt.le), max_eq_left h1]

theorem clip_high {s : ℝ} (h1 : S.cut (S.n - 1) ≤ s) : S.clip s = S.cut (S.n - 1) := by rw [clip, min_eq_right h1, max_eq_right hS.ends_lt.le]

theorem clip_mem_Ioo (s : ℝ) : S.clip s ∈ Ioo (0 : ℝ) 1 := by
  have h3 := hS.three_le
  exact ⟨(hS.cut_pos one_pos (by omega)).trans_le (hS.clip_mem s).1, (hS.clip_mem s).2.trans_lt (hS.cut_lt_one (by omega))⟩

omit hS in
theorem clip_mono : Monotone S.clip := fun s t h => max_le_max le_rfl (min_le_min h le_rfl)

omit hS in
theorem abs_clip_sub (s t : ℝ) : |S.clip s - S.clip t| ≤ |s - t| := by
  have h1 := le_abs_self (s - t)
  have h2 := neg_abs_le (s - t)
  simp only [clip, max_def, min_def]
  split_ifs <;> refine abs_le.2 ⟨?_, ?_⟩ <;> linarith

theorem quantile_mono {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) (h : s ≤ t) : S.p.meas.quantile s ≤ S.p.meas.quantile t := by
  by_contra hlt
  have := measureReal_mono (μ := S.p.meas) (Iic_subset_Iic.2 (not_le.1 hlt).le)
  rw [hS.target.real_Iic_quantile hs, hS.target.real_Iic_quantile ht] at this
  rcases h.eq_or_lt with rfl | h
  · exact hlt le_rfl
  · linarith

theorem pos_mono : Monotone S.pos := fun s t h => hS.quantile_mono (hS.clip_mem_Ioo s) (hS.clip_mem_Ioo t) (clip_mono h)

theorem pos_cut {j : ℕ} (h0 : 0 < j) (hj : j < S.n) : S.pos (S.cut j) = S.x j := by
  rw [pos, hS.clip_eq (hS.cut_mono h0 hj.le) (hS.cut_mono (by omega) (by omega)), hS.quantile_cut h0 hj]

theorem pos_eq {s : ℝ} (h1 : S.cut 1 ≤ s) (h2 : s ≤ S.cut (S.n - 1)) : S.pos s = S.p.meas.quantile s := by rw [pos, hS.clip_eq h1 h2]

theorem pos_low {s : ℝ} (h1 : s ≤ S.cut 1) : S.pos s = S.x 1 := by
  have h3 := hS.three_le
  rw [pos, hS.clip_low h1, hS.quantile_cut one_pos (by omega)]

theorem pos_high {s : ℝ} (h1 : S.cut (S.n - 1) ≤ s) : S.pos s = S.x (S.n - 1) := by
  have h3 := hS.three_le
  rw [pos, hS.clip_high h1, hS.quantile_cut (by omega) (by omega)]

theorem pos_mem (s : ℝ) : S.pos s ∈ Icc (S.x 1) (S.x (S.n - 1)) := by
  have h3 := hS.three_le
  have h1 := hS.clip_mem s
  constructor
  · rw [← hS.quantile_cut one_pos (by omega)]
    exact hS.quantile_mono ⟨hS.cut_pos one_pos (by omega), hS.cut_lt_one (by omega)⟩ (hS.clip_mem_Ioo s) h1.1
  · rw [← hS.quantile_cut (by omega : 0 < S.n - 1) (by omega)]
    exact hS.quantile_mono (hS.clip_mem_Ioo s) ⟨hS.cut_pos (by omega) (by omega), hS.cut_lt_one (by omega)⟩ h1.2

theorem pos_mem_cell {j : ℕ} (h0 : 0 < j) (hj : j + 1 < S.n) {s : ℝ} (hs : s ∈ Icc (S.cut j) (S.cut (j + 1))) : S.pos s ∈ Icc (S.x j) (S.x (j + 1)) := by
  rw [← hS.pos_cut h0 (by omega), ← hS.pos_cut (by omega : 0 < j + 1) hj]
  exact ⟨hS.pos_mono hs.1, hS.pos_mono hs.2⟩

theorem third_pos (s : ℝ) : 0 < S.third s := hS.target.third_pos _

theorem third_cube (s : ℝ) : S.third s ^ 3 = lineDensity S.U (S.pos s) := by
  rw [third, ← Real.rpow_natCast, ← Real.rpow_mul (hS.target.density_pos _).le]; norm_num

theorem third_le_one (s : ℝ) : S.third s ≤ 1 := Real.rpow_le_one (hS.target.density_pos _).le (hS.target.density_le_one _) (by norm_num)

theorem K_pos : 0 < S.K := by have := hS.tau_pos; have := hS.n_pos; rw [RankData.K]; positivity

theorem K_eq : S.K * (S.n * S.τ) = 1 := by have := hS.tau_pos; have := hS.n_pos; rw [RankData.K]; field_simp

theorem quantile_P_eq (s : ℝ) : S.P.meas.quantile (S.clip s) = S.pos s / S.τ := hS.quantile_P (hS.clip_mem_Ioo s).1 (hS.clip_mem_Ioo s).2

theorem density_eq (s : ℝ) : S.density s = S.τ * S.third s ^ 3 := by
  rw [hS.third_cube, RankData.density]
  have : S.τ * S.P.meas.quantile (max (S.cut 1) (min s (S.cut (S.n - 1)))) = S.pos s := by
    have := hS.quantile_P_eq s
    rw [clip] at this
    rw [this, mul_div_cancel₀ _ hS.tau_pos.ne']
  rw [this]

theorem L_eq (s : ℝ) : S.L s = S.K / S.third s := by
  have hq := hS.third_pos s
  rw [RankData.L, hS.density_eq, mul_div_cancel_left₀ _ hS.tau_pos.ne', ← Real.rpow_natCast, ← Real.rpow_mul hq.le]
  norm_num [Real.rpow_neg_one]; rw [div_eq_mul_inv]

theorem L_pos (s : ℝ) : 0 < S.L s := by rw [hS.L_eq]; exact div_pos hS.K_pos (hS.third_pos s)

theorem mu_eq (s : ℝ) : S.mu s = S.third s ^ 2 / S.n := by
  have hq := hS.third_pos s
  have := hS.n_pos
  rw [RankData.mu, hS.L_eq, hS.density_eq]
  have := hS.K_eq
  field_simp; linear_combination this

theorem mu_pos (s : ℝ) : 0 < S.mu s := by rw [hS.mu_eq]; have := hS.third_pos s; have := hS.n_pos; positivity

/-- `τ L(s) = 1/(n p(τ Y_cl(s))^{1/3})` -/
theorem tau_mul_L (s : ℝ) : S.τ * S.L s = (S.n * S.third s)⁻¹ := by
  have hq := hS.third_pos s
  have := hS.n_pos
  have := hS.K_eq
  rw [hS.L_eq]; field_simp; linarith

/-- lines 12929–12930: `μ(s) L(s)² = K²/n`, `L(s) ≥ K`, `μ(s) ≤ 1/n` -/
theorem mu_mul_L_sq (s : ℝ) : S.mu s * S.L s ^ 2 = S.K ^ 2 / S.n ∧ S.K ≤ S.L s ∧ S.mu s ≤ 1 / S.n := by
  have hq := hS.third_pos s
  have hq1 := hS.third_le_one s
  have := hS.n_pos
  have hK := hS.K_pos
  refine ⟨by rw [hS.mu_eq, hS.L_eq]; field_simp, ?_, ?_⟩
  · rw [hS.L_eq, le_div_iff₀ hq]; nlinarith
  · rw [hS.mu_eq]; gcongr; exact pow_le_one₀ hq.le hq1

/-- every rank lies in an ordinary cell -/
theorem exists_cell {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ∃ j < S.n, s ∈ Icc (S.cut j) (S.cut (j + 1)) := by
  classical
  have h3 := hS.three_le
  have hex : ∃ k, k ≤ S.n ∧ 0 < k ∧ s ≤ S.cut k := ⟨S.n, le_rfl, by omega, by rw [hS.cut_n]; exact hs.2⟩
  obtain ⟨k1, k2, k3⟩ := Nat.find_spec hex
  set k := Nat.find hex
  refine ⟨k - 1, by omega, ?_, by rwa [show k - 1 + 1 = k by omega]⟩
  rcases Nat.eq_or_lt_of_le (show 1 ≤ k from k2) with h1 | h1
  · rw [← h1, Nat.sub_self, hS.cut_zero]; exact hs.1
  · by_contra hc
    exact Nat.find_min hex (show k - 1 < k by omega) ⟨by omega, by omega, (not_le.1 hc).le⟩

theorem clip_clip (s : ℝ) : S.clip (S.clip s) = S.clip s := hS.clip_eq (hS.clip_mem s).1 (hS.clip_mem s).2

theorem pos_clip (s : ℝ) : S.pos (S.clip s) = S.pos s := by rw [pos, hS.clip_clip, pos]

theorem third_clip (s : ℝ) : S.third (S.clip s) = S.third s := by rw [third, hS.pos_clip, third]

section reflect
variable {S' : RankData} (hS' : S'.Valid) (h : S.IsReflection S')
include hS' h

theorem x_neg {j : ℕ} (hj : j ≤ S.n) : S'.x j = -S.x (S.n - j) := by
  rw [x, realCut, hS.z_neg hS' h hj]; exact EReal.toReal_neg_eq

theorem clip_neg (s : ℝ) : S'.clip s = 1 - S.clip (1 - s) := by
  have h3 := hS.three_le
  rw [clip, clip, h.1, hS.cut_neg hS' h (by omega), hS.cut_neg hS' h (by omega), show S.n - (S.n - 1) = 1 by omega]
  have := hS.ends_lt
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem pos_neg (s : ℝ) : S'.pos s = -S.pos (1 - s) := by
  rw [pos, hS.quantile_neg hS' h (hS'.clip_mem_Ioo s), hS.clip_neg hS' h, sub_sub_cancel, pos]

theorem third_neg (s : ℝ) : S'.third s = S.third (1 - s) := by
  have e : S'.U = fun x => S.U (-x) := funext h.2.2.2.2
  rw [third, hS.pos_neg hS' h, e, lineDensity_neg, neg_neg, third]

theorem deriv_neg (y : ℝ) : deriv S'.U (-y) = -deriv S.U y := by
  have e : S'.U = fun x => S.U (-x) := funext h.2.2.2.2
  rw [e, deriv_comp_neg', neg_neg]

end reflect

end Valid
end RankData
end SGF
