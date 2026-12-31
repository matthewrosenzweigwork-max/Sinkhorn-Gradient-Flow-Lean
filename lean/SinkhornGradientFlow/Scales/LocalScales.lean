module
public import SinkhornGradientFlow.Scales.ChangeOfMean

/-! # The local scales in rescaled positions

Manuscript, lines 12920–12960, (sc:LM); (sc:moving), line 13036; (sc:changes-of-mean), line 13089; (sc:levelmeans), line 13096. The quantile
function `Y` of `P` is `S.P.meas.quantile`, and `Y_cl(s) = Y(max(s_1, min(s, s_{n-1})))`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace SGF
namespace RankData

namespace Valid
variable {S : RankData} (hS : S.Valid)
include hS

theorem len_eq (s : ℝ) : S.len s = S.τ * S.L s := by rw [hS.tau_mul_L, len]

theorem Y_clip (s : ℝ) : S.P.meas.quantile (max (S.cut 1) (min s (S.cut (S.n - 1)))) = S.pos s / S.τ := by
  have := hS.quantile_P_eq s; rwa [clip] at this

theorem A_eq {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) : S.A s = rankMean S.p.meas s (S.F s) / S.τ :=
  hS.rankMean_P hs.1 (hS.lt_F hs).le (hS.g_F ⟨hs.1, hs.2.le⟩).1.2

theorem Am_eq {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : S.Am s = rankMean S.p.meas (S.Fm s) s / S.τ :=
  hS.rankMean_P (hS.g_Fm ⟨hs.1.le, hs.2⟩).1.1 (hS.Fm_lt hs).le hs.2

end Valid
end RankData

/-- **(sc:LM)**, lines 12920–12932: `μ = P̂ L = n⁻¹ (P̂/τ)^{2/3}`, `μ L² = K²/n`, `L ≥ K` (hence `≳ K`), `μ ≤ 1/n` -/
theorem local_scale_identities (S : RankData) (hS : S.Valid) (s : ℝ) :
    S.mu s = (S.n : ℝ)⁻¹ * (S.density s / S.τ) ^ (2 / 3 : ℝ) ∧ S.mu s * S.L s ^ 2 = S.K ^ 2 / S.n ∧ S.K ≤ S.L s ∧ S.mu s ≤ (S.n : ℝ)⁻¹ := by
  obtain ⟨h1, h2, h3⟩ := hS.mu_mul_L_sq s
  refine ⟨?_, h1, h2, by rwa [← one_div]⟩
  have hq := hS.third_pos s
  rw [hS.mu_eq, hS.density_eq, mul_div_cancel_left₀ _ hS.tau_pos.ne', ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]
  norm_num; ring

/-- lines 12934–12960: length and mass of the ordinary cells, with `Y(s_j)` the position of the cut, and comparability of the scales in
consecutive cells -/
theorem cell_orders : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ S : RankData, S.Valid → N₀ ≤ S.n →
    (∀ j, 0 < j → j + 1 < S.n → ∀ s ∈ Icc (S.cut j) (S.cut (j + 1)),
      C⁻¹ * S.L s ≤ S.P.meas.quantile (S.cut (j + 1)) - S.P.meas.quantile (S.cut j) ∧
      S.P.meas.quantile (S.cut (j + 1)) - S.P.meas.quantile (S.cut j) ≤ C * S.L s) ∧
    (∀ j < S.n, ∀ s ∈ Icc (S.cut j) (S.cut (j + 1)), C⁻¹ * S.mu s ≤ S.cut (j + 1) - S.cut j ∧ S.cut (j + 1) - S.cut j ≤ C * S.mu s) ∧
    ∀ j, j + 1 < S.n → ∀ s ∈ Icc (S.cut j) (S.cut (j + 2)), ∀ t ∈ Icc (S.cut j) (S.cut (j + 2)), S.L s ≤ C * S.L t ∧ S.mu s ≤ C * S.mu t := by
  obtain ⟨C, C1, N₀, -, hsc⟩ := RankData.exists_cellScales
  have C0 : 0 < C := by linarith
  have hCC : C ≤ C ^ 4 := le_self_pow₀ C1 (by norm_num)
  refine ⟨C ^ 4, by positivity, N₀, fun S hS hn => ⟨fun j h0 hj s hs => ?_, fun j hj s hs => ?_, fun j hj s hs t ht => ?_⟩⟩
  · have hc := hsc S hS hn
    obtain ⟨k1, k2⟩ := hc.length j h0 hj s hs
    have hN := hc.nq_pos hS s
    have ht := hS.tau_pos
    have hL := hS.L_pos s
    have e (i : ℕ) (h0 : 0 < i) (hi : i < S.n) : S.P.meas.quantile (S.cut i) = S.x i / S.τ := by
      rw [hS.quantile_P (hS.cut_pos h0 hi.le) (hS.cut_lt_one hi), hS.quantile_cut h0 hi]
    have eN : S.n * S.third s = (S.τ * S.L s)⁻¹ := by rw [hS.tau_mul_L, inv_inv]
    rw [e _ h0 (by omega), e _ (by omega) hj, ← sub_div]
    rw [eN, inv_mul_eq_div] at k1 k2
    rw [le_div_iff₀ (by positivity)] at k1
    rw [div_le_iff₀ (by positivity)] at k2
    constructor
    · rw [le_div_iff₀ ht]
      calc _ ≤ C⁻¹ * S.L s * S.τ := by gcongr
        _ ≤ _ := by linarith
    · rw [div_le_iff₀ ht]
      calc _ ≤ C * S.L s * S.τ := by linarith
        _ ≤ _ := by gcongr
  · obtain ⟨k1, k2⟩ := (hsc S hS hn).mass j hj s hs
    have := hS.mu_pos s
    exact ⟨le_trans (by gcongr) k1, k2.trans (by gcongr)⟩
  · have hc := hsc S hS hn
    have cell (u : ℝ) (hu : u ∈ Icc (S.cut j) (S.cut (j + 2))) : ∃ i, S.InCell i u ∧ j ≤ i ∧ i ≤ j + 1 := by
      rcases le_total u (S.cut (j + 1)) with h | h
      · exact ⟨j, ⟨by omega, hu.1, h⟩, le_rfl, by omega⟩
      · exact ⟨j + 1, ⟨hj, h, hu.2⟩, by omega, le_rfl⟩
    obtain ⟨i, hi, a1, a2⟩ := cell s hs
    obtain ⟨l, hl, b1, b2⟩ := cell t ht
    have near : S.Near 1 s t := ⟨i, l, hi, hl, by omega, by omega⟩
    have k1 := hc.near_len hS near
    have k2 := hc.near_mu hS near
    have hL := hS.L_pos t
    have hm := hS.mu_pos t
    rw [hS.len_eq, hS.len_eq] at k1
    have hC2 : C ^ (1 + 1) ≤ C ^ 4 := pow_le_pow_right₀ C1 (by norm_num)
    constructor
    · have : S.τ * S.L s ≤ S.τ * (C ^ (1 + 1) * S.L t) := by linarith
      exact (le_of_mul_le_mul_left this hS.tau_pos).trans (by gcongr)
    · exact k2.trans (le_of_eq (by ring))

/-- lines 12944–12958: moments of `|Y - Y(s_{n-1})|` in the last cell, and `A(s_{n-1}) - Y(s_{n-1}) ≍ L(1)`; the first cell by reflection -/
theorem terminal_moments {r : ℝ} (hr : 1 ≤ r) : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ S : RankData, S.Valid → N₀ ≤ S.n →
    (C⁻¹ * S.L 1 ^ r ≤ (1 - S.cut (S.n - 1))⁻¹ * ∫ t in S.cut (S.n - 1)..1, |S.P.meas.quantile t - S.P.meas.quantile (S.cut (S.n - 1))| ^ r ∧
      (1 - S.cut (S.n - 1))⁻¹ * ∫ t in S.cut (S.n - 1)..1, |S.P.meas.quantile t - S.P.meas.quantile (S.cut (S.n - 1))| ^ r ≤ C * S.L 1 ^ r) ∧
    (C⁻¹ * S.L 0 ^ r ≤ (S.cut 1)⁻¹ * ∫ t in (0 : ℝ)..S.cut 1, |S.P.meas.quantile t - S.P.meas.quantile (S.cut 1)| ^ r ∧
      (S.cut 1)⁻¹ * ∫ t in (0 : ℝ)..S.cut 1, |S.P.meas.quantile t - S.P.meas.quantile (S.cut 1)| ^ r ≤ C * S.L 0 ^ r) := by
  obtain ⟨C, C1, N₀, -, hsc⟩ := RankData.exists_cellScales
  have C0 : 0 < C := by linarith
  have G0 : 0 < Real.Gamma (r + 1) := Real.Gamma_pos_of_pos (by linarith)
  have P0 : 0 < C ^ (r + 1) := Real.rpow_pos_of_pos C0 _
  set u := Real.exp 1 * Real.Gamma (r + 1) * C ^ (r + 1) * C with hu
  set l := Real.exp (-2) / (r + 1) / C ^ (r + 1) / C with hl
  have u0 : 0 < u := by positivity
  have l0 : 0 < l := by positivity
  set B := u + l⁻¹ with hB
  have fin (S : RankData) (hS : S.Valid) (hn : N₀ ≤ S.n) :
      B⁻¹ * S.L 1 ^ r ≤ (1 - S.cut (S.n - 1))⁻¹ * ∫ t in S.cut (S.n - 1)..1, |S.P.meas.quantile t - S.P.meas.quantile (S.cut (S.n - 1))| ^ r ∧
      (1 - S.cut (S.n - 1))⁻¹ * ∫ t in S.cut (S.n - 1)..1, |S.P.meas.quantile t - S.P.meas.quantile (S.cut (S.n - 1))| ^ r ≤ B * S.L 1 ^ r := by
    have hc := hsc S hS hn
    have h3 := hS.three_le
    have ht := hS.tau_pos
    have hL := Real.rpow_pos_of_pos (hS.L_pos 1) r
    have hm := hS.mu_pos 1
    have hcl := hS.cut_pos (show 0 < S.n - 1 by omega) (by omega)
    have hcl1 := hS.cut_lt_one (show S.n - 1 < S.n by omega)
    obtain ⟨-, k1, k2⟩ := hc.last_moment hS (r := r) (by linarith)
    obtain ⟨m1, m2⟩ := hc.mass (S.n - 1) (by omega) 1 ⟨hcl1.le, by rw [show S.n - 1 + 1 = S.n by omega, hS.cut_n]⟩
    rw [show S.n - 1 + 1 = S.n by omega, hS.cut_n] at m1 m2
    have e : ∫ t in S.cut (S.n - 1)..1, |S.P.meas.quantile t - S.P.meas.quantile (S.cut (S.n - 1))| ^ r =
        (S.τ ^ r)⁻¹ * ∫ y in Ioi (S.x (S.n - 1)), (y - S.x (S.n - 1)) ^ r * lineDensity S.U y := by
      have a := hS.integral_ranks (i := S.n - 1) (j := S.n) (F := fun y => |y - S.x (S.n - 1)| ^ r) (by omega) le_rfl
        (Measurable.aestronglyMeasurable (by fun_prop))
      rw [hS.lloyd.2.1, hS.z_eq (by omega : 0 < S.n - 1) (by omega), cell_coe_top, hS.hp.setIntegral_density measurableSet_Ioi, hS.cut_n] at a
      have b : ∫ y in Ioi (S.x (S.n - 1)), (y - S.x (S.n - 1)) ^ r * lineDensity S.U y = ∫ y in Ioi (S.x (S.n - 1)), |y - S.x (S.n - 1)| ^ r * lineDensity S.U y :=
        setIntegral_congr_fun measurableSet_Ioi fun y hy => by
          have : 0 < y - S.x (S.n - 1) := sub_pos.2 hy
          simp only [abs_of_pos this]
      rw [b, ← a, intervalIntegral.integral_of_le hcl1.le, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t htt => ?_
      rw [hS.quantile_P (hcl.trans htt.1) htt.2, hS.quantile_P hcl hcl1, hS.quantile_cut (by omega : 0 < S.n - 1) (by omega), ← sub_div, abs_div,
        abs_of_pos ht, Real.div_rpow (abs_nonneg _) ht.le]; ring
    have el : S.len 1 ^ r = S.τ ^ r * S.L 1 ^ r := by rw [hS.len_eq, Real.mul_rpow ht.le (hS.L_pos 1).le]
    rw [el] at k1 k2
    have hd : 0 < 1 - S.cut (S.n - 1) := by linarith
    have hτ := Real.rpow_pos_of_pos ht r
    have G' : 0 < Real.exp 1 * Real.Gamma (r + 1) * C ^ (r + 1) := by positivity
    have H' : 0 < Real.exp (-2) / (r + 1) / C ^ (r + 1) := by positivity
    have hl0 : 0 < l⁻¹ := inv_pos.2 l0
    rw [e]
    constructor
    · rw [le_inv_mul_iff₀ hd, le_inv_mul_iff₀ hτ]
      refine le_trans ?_ k2
      have : B⁻¹ ≤ l := inv_le_of_inv_le₀ l0 (by linarith)
      calc _ ≤ S.τ ^ r * ((C * S.mu 1) * (l * S.L 1 ^ r)) := by gcongr
        _ = _ := by rw [hl]; field_simp
    · rw [inv_mul_le_iff₀ hd, inv_mul_le_iff₀ hτ]
      refine k1.trans ?_
      rw [inv_mul_le_iff₀ C0] at m1
      calc _ ≤ Real.exp 1 * Real.Gamma (r + 1) * C ^ (r + 1) * (C * (1 - S.cut (S.n - 1)) * (S.τ ^ r * S.L 1 ^ r)) := by gcongr
        _ = S.τ ^ r * ((1 - S.cut (S.n - 1)) * (u * S.L 1 ^ r)) := by rw [hu]; ring
        _ ≤ _ := by gcongr; linarith
  refine ⟨B, by positivity, N₀, fun S hS hn => ⟨fin S hS hn, ?_⟩⟩
  obtain ⟨S', hS', hr'⟩ := hS.exists_reflection
  have h3 := hS.three_le
  have k := fin S' hS' (by rw [hr'.1]; exact hn)
  have c0 := hS.cut_pos one_pos (show 1 ≤ S.n by omega)
  have c1 := hS.cut_lt_one (show 1 < S.n by omega)
  rw [hr'.1, hS.L_neg hS' hr', sub_self, hS.cut_neg hS' hr' (by omega), show S.n - (S.n - 1) = 1 by omega, sub_sub_cancel] at k
  have e : ∫ t in (1 - S.cut 1)..1, |S'.P.meas.quantile t - S'.P.meas.quantile (1 - S.cut 1)| ^ r =
      ∫ t in (0 : ℝ)..S.cut 1, |S.P.meas.quantile t - S.P.meas.quantile (S.cut 1)| ^ r := by
    have a : ∫ t in (1 - S.cut 1)..1, |S'.P.meas.quantile t - S'.P.meas.quantile (1 - S.cut 1)| ^ r =
        ∫ t in (1 - S.cut 1)..1, |S.P.meas.quantile (1 - t) - S.P.meas.quantile (S.cut 1)| ^ r := by
      rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      rw [hS.quantile_P_neg hS' hr' ⟨by linarith [ht.1], ht.2⟩, hS.quantile_P_neg hS' hr' ⟨by linarith, by linarith⟩, sub_sub_cancel, neg_sub_neg, abs_sub_comm]
    rw [a, intervalIntegral.integral_comp_sub_left (fun v => |S.P.meas.quantile v - S.P.meas.quantile (S.cut 1)| ^ r)]
    simp
  rw [e] at k
  exact k

/-- **(sc:moving)**, line 13036, for `s ≤ s_{n-1}`; `Y(0) = -∞` and `Y(1) = +∞` in the text -/
theorem rank_shift_orders : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ S : RankData, S.Valid → N₀ ≤ S.n → ∀ s, 0 ≤ s → s ≤ S.cut (S.n - 1) →
    (C⁻¹ * S.mu s ≤ S.F s - s ∧ S.F s - s ≤ C * S.mu s) ∧
    |S.A s - S.P.meas.quantile (max (S.cut 1) (min s (S.cut (S.n - 1))))| ≤ C * S.L s ∧
    (0 < s → C⁻¹ * S.L s ≤ S.A s - S.P.meas.quantile s) ∧
    (S.F s < 1 → C⁻¹ * S.L s ≤ S.P.meas.quantile (S.F s) - S.A s) := by
  obtain ⟨C, C1, N₀, h⟩ := RankData.exists_moving
  refine ⟨C, by linarith, N₀, fun S hS hn s h0 h1 => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := h S hS hn s h0 h1
  have h3 := hS.three_le
  have ht := hS.tau_pos
  have s1 : s < 1 := h1.trans_lt (hS.cut_lt_one (by omega))
  rw [hS.Y_clip, hS.A_eq ⟨h0, s1⟩]
  rw [hS.len_eq] at a2 a3 a4
  refine ⟨a1, ?_, fun hs => ?_, fun hs => ?_⟩
  · rw [← sub_div, abs_div, abs_of_pos ht, div_le_iff₀ ht]; linarith
  · rw [hS.quantile_P hs s1, ← sub_div, le_div_iff₀ ht]; linarith [a3 hs]
  · rw [hS.quantile_P (h0.trans_lt (hS.lt_F ⟨h0, s1⟩)) hs, ← sub_div, le_div_iff₀ ht]; linarith [a4 hs]

/-- **(sc:changes-of-mean)**, line 13089: `J = [s_i, s_j]` is a union of at most `k` consecutive cells containing `s`, and `I = [u,v]`,
`I' = [u',v']` are intervals in `J` with lengths at least `c μ(s)` whose endpoints differ by at most `δ μ(s)` -/
theorem changes_of_mean (k : ℕ) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ S : RankData, S.Valid → N₀ ≤ S.n →
    ∀ i j : ℕ, i < j → j ≤ i + k → j ≤ S.n → ∀ s u v u' v' δ : ℝ, s ∈ Icc (S.cut i) (S.cut j) → S.cut i ≤ u → v ≤ S.cut j →
      S.cut i ≤ u' → v' ≤ S.cut j → c * S.mu s ≤ v - u → c * S.mu s ≤ v' - u' → |u - u'| ≤ δ * S.mu s → |v - v'| ≤ δ * S.mu s →
      |rankMean S.P.meas u v - rankMean S.P.meas u' v'| ≤ C * (√δ + δ) * S.L s := by
  obtain ⟨C, C1, N₀, h⟩ := RankData.exists_change_of_mean k hc
  refine ⟨C, by linarith, N₀, fun S hS hn i j hij hjk hjn s u v u' v' δ hs hu hv hu' hv' h1 h2 h3 h4 => ?_⟩
  have m0 := mul_pos hc (hS.mu_pos s)
  have ci := (hS.cut_mem (hij.le.trans hjn)).1
  have cj := (hS.cut_mem hjn).2
  -- every rank of `J` lies in one of its cells
  have cell (x : ℝ) (hx : x ∈ Icc (S.cut i) (S.cut j)) : ∃ m, S.InCell m x ∧ i ≤ m ∧ m < j := by
    obtain ⟨m, hm⟩ := hS.exists_inCell ⟨ci.trans hx.1, hx.2.trans cj⟩
    rcases Nat.lt_or_ge m i with a | a
    · have : x ≤ S.cut i := hm.2.2.trans (hS.cut_mono (by omega) (by omega))
      exact ⟨i, ⟨by omega, hx.1, this.trans (hS.cut_mono (by omega) (by omega))⟩, le_rfl, hij⟩
    rcases Nat.lt_or_ge m j with b | b
    · exact ⟨m, hm, a, b⟩
    · have : S.cut j ≤ x := (hS.cut_mono b hm.1.le).trans hm.2.1
      exact ⟨j - 1, ⟨by omega, (hS.cut_mono (by omega) hjn).trans this, by rw [show j - 1 + 1 = j by omega]; exact hx.2⟩, by omega, by omega⟩
  have near (x : ℝ) (hx : x ∈ Icc (S.cut i) (S.cut j)) : S.Near k s x := by
    obtain ⟨a, a1, a2, a3⟩ := cell s hs
    obtain ⟨b, b1, b2, b3⟩ := cell x hx
    exact ⟨a, b, a1, b1, by omega, by omega⟩
  have a := h S hS hn s u v u' v' δ (near u ⟨hu, by linarith⟩) (near v ⟨by linarith, hv⟩) (near u' ⟨hu', by linarith⟩) (near v' ⟨by linarith, hv'⟩) h1 h2 h3 h4
  have ht := hS.tau_pos
  rw [hS.rankMean_P (by linarith) (by linarith) (by linarith), hS.rankMean_P (by linarith) (by linarith) (by linarith), ← sub_div, abs_div, abs_of_pos ht,
    div_le_iff₀ ht]
  rw [hS.len_eq] at a
  linarith

/-- **(sc:levelmeans)**, line 13096, at the ranks that satisfy (sc:interior) -/
theorem interior_means {α : ℝ} (hα : 0 < α) : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ S : RankData, S.Valid → N₀ ≤ S.n → ∀ s, α * S.mu s ≤ min s (1 - s) →
    (C⁻¹ * S.L s ≤ S.A s - S.P.meas.quantile s ∧ S.A s - S.P.meas.quantile s ≤ C * S.L s) ∧
    C⁻¹ * S.L s ≤ S.P.meas.quantile s - S.Am s ∧ S.P.meas.quantile s - S.Am s ≤ C * S.L s := by
  obtain ⟨C, C1, N₀, h⟩ := RankData.exists_level_mean hα
  refine ⟨C, by linarith, N₀, fun S hS hn s hi => ?_⟩
  have hm := mul_pos hα (hS.mu_pos s)
  have hs : s ∈ Ioo (0 : ℝ) 1 := ⟨hm.trans_le (hi.trans (min_le_left _ _)), by linarith [hi.trans (min_le_right _ _)]⟩
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := h S hS hn s hs hi
  have ht := hS.tau_pos
  rw [hS.len_eq] at a1 a2 a3 a4
  rw [hS.A_eq ⟨hs.1.le, hs.2⟩, hS.Am_eq ⟨hs.1, hs.2.le⟩, hS.quantile_P hs.1 hs.2, ← sub_div, ← sub_div]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [le_div_iff₀ ht]; linarith
  · rw [div_le_iff₀ ht]; linarith
  · rw [le_div_iff₀ ht]; linarith
  · rw [div_le_iff₀ ht]; linarith

end SGF
