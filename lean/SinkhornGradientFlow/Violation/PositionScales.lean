module
public import SinkhornGradientFlow.Violation.ChainScales
public import SinkhornGradientFlow.Violation.LowDense

/-! # Scales of a rank from its position

Manuscript, Appendix B, lines 14455–14478: the scales at a rank `t` with `Y(t) = Y_cl(u) + O(L(u))`, and the mean over a rank interval compared with its ends. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- the positions increase with the rank -/
theorem position_mono (q : PTwo ℝ) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) (h : s ≤ t) : q.meas.quantile s ≤ q.meas.quantile t :=
  Measure.monotoneOn_quantile q.meas hs ht h

/-- the lower mass bound in the original units -/
theorem mass_ge {S : RankData} (hS : S.Valid) {a b κ : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Ioc a b, κ ≤ lineDensity S.U x) : κ * (b - a) ≤ S.p.meas.real (Ioc a b) := by
  rw [hS.target.potential.real_density measurableSet_Ioc]
  have k := setIntegral_mono_on (μ := volume) (s := Ioc a b) (f := fun _ => κ) (g := fun x => lineDensity S.U x) (by simp) ?_ measurableSet_Ioc h
  · rw [setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul, mul_comm] at k
    exact k
  · exact hS.target.integrable_density.integrableOn

/-- the clipped positions differ by no more than the positions -/
theorem Valid.pos_sub_le {S : RankData} (hS : S.Valid) {t u : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : |S.pos t - S.pos u| ≤ |S.p.meas.quantile t - S.pos u| := by
  have h3 := hS.three_le
  have c1 : S.cut 1 ∈ Ioo (0 : ℝ) 1 := ⟨hS.cut_pos one_pos (by omega), hS.cut_lt_one (by omega)⟩
  have c2 : S.cut (S.n - 1) ∈ Ioo (0 : ℝ) 1 := ⟨hS.cut_pos (by omega) (by omega), hS.cut_lt_one (by omega)⟩
  have m := hS.clip_mem u
  have cu := hS.clip_mem_Ioo u
  rcases le_total t (S.cut 1) with h1 | h1
  · have e : S.pos t = S.p.meas.quantile (S.cut 1) := by rw [pos, hS.clip_low h1]
    have k1 := hS.quantile_mono ht c1 h1
    have k2 := hS.quantile_mono c1 cu m.1
    change S.p.meas.quantile (S.cut 1) ≤ S.pos u at k2
    rw [e, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  rcases le_total t (S.cut (S.n - 1)) with h2 | h2
  · rw [hS.pos_eq h1 h2]
  · have e : S.pos t = S.p.meas.quantile (S.cut (S.n - 1)) := by rw [pos, hS.clip_high h2]
    have k1 := hS.quantile_mono c2 ht h2
    have k2 := hS.quantile_mono cu c2 m.2
    change S.pos u ≤ S.p.meas.quantile (S.cut (S.n - 1)) at k2
    rw [e, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

/-- **lines 14472–14478**: the scales at `t` when `Y(t)` is within `R L(u)` of `Y_cl(u)` -/
theorem position_scales {R : ℝ} (hR : 0 ≤ R) : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ S in big, ∀ u t : ℝ, t ∈ Ioo (0 : ℝ) 1 →
    |S.P.meas.quantile t - S.P.meas.quantile (max (S.cut 1) (min u (S.cut (S.n - 1))))| ≤ R * S.L u →
      C⁻¹ * S.mu u ≤ S.mu t ∧ S.mu t ≤ C * S.mu u ∧ C⁻¹ * S.L u ≤ S.L t ∧ S.L t ≤ C * S.L u ∧ C⁻¹ * S.mu u ≤ min t (1 - t) := by
  have c1 := one_le_cellConst
  have hR1 : 0 ≤ R + 1 := by linarith
  set E := Real.exp (cellConst * (R + 1) + (cellConst * (R + 1)) ^ 2) with hE
  have E0 : 0 < E := Real.exp_pos _
  have E1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have E2 : E ≤ E ^ 2 := le_self_pow₀ E1 two_ne_zero
  refine ⟨E ^ 2, one_le_pow₀ E1, ?_⟩
  filter_upwards [big_cells] with S hS u t ht h
  obtain ⟨hS, hc⟩ := hS
  have τ0 := hS.tau_pos
  have qu := hS.third_pos u
  have qt := hS.third_pos t
  have lu := hc.len_pos hS u
  have mu0 := hS.mu_pos u
  have hX : |S.p.meas.quantile t - S.pos u| ≤ R * S.len u := by
    rw [hS.Y_clip, hS.quantile_P ht.1 ht.2, ← sub_div, abs_div, abs_of_pos τ0, div_le_iff₀ τ0] at h
    rw [hS.len_eq]; linarith
  have dens (y : ℝ) (hy : |y - S.pos u| ≤ (R + 1) * S.len u) := hc.near_density hS hR1 hy
  have hp : |S.pos t - S.pos u| ≤ (R + 1) * S.len u := (hS.pos_sub_le ht).trans (hX.trans (by gcongr; linarith))
  obtain ⟨d1, d2⟩ := dens _ hp
  rw [← hS.third_cube, ← hE] at d1 d2
  have E3 : E ≤ E ^ 3 := le_self_pow₀ E1 (by norm_num)
  have t1 : S.third t ≤ E * S.third u := by
    refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) (d1.trans ?_)
    rw [mul_pow]; gcongr
  have t2 : S.third u ≤ E * S.third t := by
    refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) (d2.trans ?_)
    rw [mul_pow]; gcongr
  have n0 := hS.n_pos
  have K0 := hS.L_pos u
  have m1 : S.mu t ≤ E ^ 2 * S.mu u := by
    rw [hS.mu_eq, hS.mu_eq, ← mul_div_assoc, ← mul_pow]; gcongr
  have m2 : S.mu u ≤ E ^ 2 * S.mu t := by
    rw [hS.mu_eq, hS.mu_eq, ← mul_div_assoc, ← mul_pow]; gcongr
  have Kp : 0 < S.K := by rw [hS.L_eq] at K0; exact (div_pos_iff_of_pos_right qu).1 K0
  have l1 : S.L t ≤ E * S.L u := by
    rw [hS.L_eq, hS.L_eq, ← mul_div_assoc, div_le_div_iff₀ qt qu]
    calc _ ≤ S.K * (E * S.third t) := by gcongr
      _ = _ := by ring
  have l2 : S.L u ≤ E * S.L t := by
    rw [hS.L_eq, hS.L_eq, ← mul_div_assoc, div_le_div_iff₀ qu qt]
    calc _ ≤ S.K * (E * S.third u) := by gcongr
      _ = _ := by ring
  have lt0 := hS.L_pos t
  have p2 : 0 < E ^ 2 := by positivity
  obtain ⟨x1, x2⟩ := abs_le.1 hX
  have eL : E⁻¹ * S.third u ^ 3 * S.len u = E⁻¹ * S.mu u := by rw [hS.mu_eq_len]; ring
  have eI : (E ^ 2)⁻¹ * S.mu u ≤ E⁻¹ * S.mu u := by gcongr
  have low (y : ℝ) (hy : |y - S.pos u| ≤ (R + 1) * S.len u) : E⁻¹ * S.third u ^ 3 ≤ lineDensity S.U y := by rw [inv_mul_le_iff₀ E0]; exact (dens y hy).2
  refine ⟨by rwa [inv_mul_le_iff₀ p2], m1, ?_, l1.trans (by gcongr), eI.trans (le_min ?_ ?_)⟩
  · rw [inv_mul_le_iff₀ p2]; exact l2.trans (by gcongr)
  · have k := mass_ge hS (a := S.p.meas.quantile t - S.len u) (b := S.p.meas.quantile t) (by linarith) fun x hx => low x (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2])
    rw [sub_sub_cancel, eL] at k
    refine k.trans ((measureReal_mono Ioc_subset_Iic_self).trans ?_)
    rw [hS.target.real_Iic_quantile ht]
  · have k := mass_ge hS (a := S.p.meas.quantile t) (b := S.p.meas.quantile t + S.len u) (by linarith) fun x hx => low x (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2])
    rw [add_sub_cancel_left, eL] at k
    refine k.trans ((measureReal_mono Ioc_subset_Ioi_self).trans ?_)
    rw [hS.target.real_Ioi_quantile ht]

/-- the mean over a rank interval of the order of a cell is within `O(L)` of the clipped position -/
theorem mean_near_pos (k : ℕ) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ S in big, ∀ s u v : ℝ, S.Near k s u → S.Near k s v → 0 ≤ u → v ≤ 1 → c * S.mu s ≤ v - u →
    |rankMean S.P.meas u v - S.P.meas.quantile (max (S.cut 1) (min s (S.cut (S.n - 1))))| ≤ C * S.L s := by
  obtain ⟨C, hC, N, h⟩ := exists_window_sq k
  refine ⟨√(C / c), by positivity, ?_⟩
  filter_upwards [big_cells, eventually_of_large ⟨N, h⟩] with S hS h s u v n1 n2 h0 h1 hw
  obtain ⟨hS, hcc⟩ := hS
  have m0 := hS.mu_pos s
  have p : 0 < c * S.mu s := by positivity
  have l0 := hcc.len_pos hS s
  have k1 := sq_mean_sub_le S.p (S.pos s) h0 (by linarith : u < v) h1
  have k2 := h s u v (by linarith) n1 n2
  have k3 : (rankMean S.p.meas u v - S.pos s) ^ 2 ≤ C / c * S.len s ^ 2 := by
    refine k1.trans ?_
    rw [inv_mul_le_iff₀ (by linarith)]
    refine k2.trans ?_
    calc _ = c * S.mu s * (C / c * S.len s ^ 2) := by field_simp
      _ ≤ _ := by gcongr
  have k4 := Real.abs_le_sqrt k3
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq l0.le, hS.len_eq] at k4
  rw [hS.Y_clip, hS.rankMean_P h0 (by linarith) h1, ← sub_div, abs_div, abs_of_pos hS.tau_pos, div_le_iff₀ hS.tau_pos]
  linarith

/-- the upper end of a rank interval of the order of a cell is above the mean by the order of `L` -/
theorem quantile_above_mean (k : ℕ) {c : ℝ} (hc : 0 < c) : ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ S in big, ∀ u v : ℝ, S.Near k u v → 0 ≤ u → v < 1 → c * S.mu u ≤ v - u →
    c' * S.L u ≤ S.P.meas.quantile v - rankMean S.P.meas u v := by
  have c1 := one_le_cellConst
  refine ⟨c / (2 * (cellConst ^ (k + 1)) ^ 3), by positivity, ?_⟩
  filter_upwards [big_cells] with S hS u v n h0 h1 hw
  obtain ⟨hS, hcc⟩ := hS
  have m0 := hS.mu_pos u
  have p : 0 < c * S.mu u := by positivity
  have q0 := hS.third_pos u
  have k1 := hS.target.sub_mean_ge (s := u) (t := v) (D := (cellConst ^ (k + 1)) ^ 3 * S.third u ^ 3) ⟨by linarith, h1⟩ (by linarith) h0 (by positivity) fun r hr =>
    hcc.near_density_le hS (hS.near_between n ⟨hr.1.le, hr.2.le⟩) ⟨h0.trans_lt hr.1, hr.2.trans h1⟩
  have ht := hS.tau_pos
  rw [hS.quantile_P (by linarith) h1, hS.rankMean_P h0 (by linarith) h1.le, ← sub_div, le_div_iff₀ ht]
  refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right hw (by positivity)).trans k1)
  rw [hS.mu_eq_len, hS.len_eq]; field_simp

end RankData
end SGF
