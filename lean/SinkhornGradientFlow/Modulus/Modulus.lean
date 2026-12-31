module
public import SinkhornGradientFlow.Modulus.RankIncrement

/-! # The modulus of `F` and `F_-`: (sc:modulus)

Manuscript, lines 13103–13113 and 13207–13221, with `D = 8` and `β = 1/4`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace SGF

/-- `(log n)^5 ≤ 5^5 n` -/
theorem log_pow_five_le {n : ℝ} (hn : 1 ≤ n) : Real.log n ^ 5 ≤ 5 ^ 5 * n := by
  have hn0 : 0 < n := by linarith
  have h0 := Real.log_nonneg hn
  have h1 : Real.log n = 5 * Real.log (n ^ (1 / 5 : ℝ)) := by rw [Real.log_rpow hn0]; ring
  have h2 : Real.log (n ^ (1 / 5 : ℝ)) ≤ n ^ (1 / 5 : ℝ) := Real.log_le_self (Real.rpow_nonneg hn0.le _)
  calc _ ≤ (5 * n ^ (1 / 5 : ℝ)) ^ 5 := by gcongr; rw [h1]; gcongr
    _ = 5 ^ 5 * (n ^ (1 / 5 : ℝ)) ^ 5 := by ring
    _ = _ := by rw [← Real.rpow_natCast (n ^ (1 / 5 : ℝ)), ← Real.rpow_mul hn0.le]; norm_num

namespace RankData

/-- the terminal ranks: `A(t) - A(s) ≤ C n⁶ δ^{1/4}` in the original units -/
theorem exists_end_increment : ∃ C : ℝ, 1 ≤ C ∧ ∃ N₀ : ℕ, ∀ S : RankData, S.Valid → N₀ ≤ S.n → ∀ s t δ, 0 ≤ s → s < t → t ≤ S.cut 1 → 0 < δ → δ ≤ 1 →
    t - s ≤ δ → rankMean S.p.meas t (S.F t) - rankMean S.p.meas s (S.F s) ≤ C * S.n ^ 6 * δ ^ (1 / 4 : ℝ) := by
  obtain ⟨C, C1, N₁, -, hsc⟩ := exists_cellScales
  obtain ⟨E, E1, N₂, hend⟩ := exists_end_mod
  obtain ⟨Q, Q0, hQ⟩ := density_order
  refine ⟨2 * E + 2 * Q, by linarith, max N₁ (max N₂ (⌈2 * C⌉₊)), fun S hS hn s t δ h0 hst ht δ0 δ1 hd => ?_⟩
  have hc := hsc S hS ((le_max_left _ _).trans hn)
  have hend := hend S hS ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hn2 : 2 * C ≤ S.n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have h3 := hS.three_le
  have hT := hS.target
  have hp := hS.hp
  have n0 := hS.n_pos
  have n1 : (1 : ℝ) ≤ S.n := by exact_mod_cast (by omega : 1 ≤ S.n)
  have n6 : (1 : ℝ) ≤ S.n ^ 6 := one_le_pow₀ n1
  have hc1 := hS.cut_lt_one (show 1 < S.n by omega)
  have hc0 := hS.cut_pos one_pos (show 1 ≤ S.n by omega)
  have t0 : 0 < t := h0.trans_lt hst
  have htm : t ∈ Icc (0 : ℝ) 1 := ⟨t0.le, ht.trans hc1.le⟩
  have hsm : s ∈ Icc (0 : ℝ) 1 := ⟨h0, hst.le.trans htm.2⟩
  have hFt := (hS.g_F htm).1
  have half : S.cut 1 ≤ 1 / 2 := by
    have a := (hc.mass 0 (by omega) 0 ⟨by rw [hS.cut_zero], by rw [zero_add]; exact hc0.le⟩).2
    rw [hS.cut_zero, zero_add, sub_zero] at a
    have b := (hS.mu_mul_L_sq 0).2.2
    refine a.trans ?_
    calc _ ≤ C * (1 / S.n) := by gcongr
      _ ≤ _ := by rw [mul_one_div, div_le_iff₀ n0]; linarith
  -- powers of `δ`
  set r := δ ^ (1 / 4 : ℝ) with hr
  have r0 : 0 < r := Real.rpow_pos_of_pos δ0 _
  have r4 : r ^ 4 = δ := by rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul δ0.le]; norm_num
  have r1 : r ≤ 1 := Real.rpow_le_one δ0.le δ1 (by norm_num)
  rcases le_or_gt s (r ^ 2) with hs | hs
  · -- `s ≤ √δ`
    have k1 := hend t t0 ht
    have mono : rankMean S.p.meas 0 (S.F 0) ≤ rankMean S.p.meas s (S.F s) :=
      hS.rankMean_mono' le_rfl (hS.lt_F ⟨le_rfl, zero_lt_one⟩) (hS.lt_F ⟨h0, hst.trans_le (ht.trans hc1.le) |>.trans_le le_rfl⟩) (hS.g_F hsm).1.2 h0
        (hS.F_monotoneOn (left_mem_Icc.2 zero_le_one) hsm h0)
    have k2 : √t ≤ 2 * r := by
      rw [Real.sqrt_le_left (by positivity)]
      have : r ^ 4 ≤ r ^ 2 := pow_le_pow_of_le_one r0.le r1 (by norm_num)
      nlinarith [sq_nonneg r]
    calc _ ≤ E * S.n ^ 6 * √t := by linarith
      _ ≤ E * S.n ^ 6 * (2 * r) := by gcongr
      _ = 2 * E * S.n ^ 6 * r := by ring
      _ ≤ _ := by gcongr; linarith
  · -- `s > √δ`
    have s0 : 0 < s := lt_of_le_of_lt (by positivity) hs
    have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨s0, hst.trans_le ht |>.trans hc1⟩
    have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨t0, ht.trans_lt hc1⟩
    have k1 : rankMean S.p.meas t (S.F t) - rankMean S.p.meas s (S.F s) ≤ 2 * (S.p.meas.quantile t - S.p.meas.quantile s) := by
      rcases ht.eq_or_lt with e | hlt
      · -- at the first cut the midpoint equation takes the place of the formula
        have b := hS.balanced' e.ge (e.le.trans hS.ends_lt.le)
        have hw := hp.optCuts_lloyd (N := S.n) (EReal.coe_lt_top (S.p.meas.quantile s)) (by omega)
        have f := (hS.end_formula s0 (hst.trans_le ht) hw).1
        have f1 := le_max_left (2 * S.p.meas.quantile s - cellMean S.p.meas ⊥ (S.p.meas.quantile s))
          (cellMean S.p.meas (S.p.meas.quantile s) (optCuts S.p.meas S.n (S.p.meas.quantile s) ⊤ 1))
        have eF : S.Fm t = 0 := hS.Fm_eq_zero ht t0.le
        have e1 : rankMean S.p.meas 0 t = cellMean S.p.meas ⊥ (S.p.meas.quantile t) := by
          conv_lhs => rw [← hp.rankOf_quantile ht01.1 ht01.2, ← rankOf_bot S.p.meas]
          exact hp.rankMean_eq (EReal.bot_lt_coe _)
        rw [eF, e1] at b
        have m := hp.cellMean_mono (EReal.bot_lt_coe (S.p.meas.quantile s)) (EReal.bot_lt_coe (S.p.meas.quantile t)) le_rfl
          (EReal.coe_le_coe_iff.2 (hS.quantile_mono hs01 ht01 hst.le))
        linarith
      · exact hS.end_lipschitz s0 hst.le hlt
    have k2 : S.p.meas.quantile t - S.p.meas.quantile s ≤ (t - s) / (Q⁻¹ * r ^ 2) := by
      refine hT.quantile_sub_le hs01 ht01 hst.le (by positivity) fun u hu => ?_
      have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨s0.trans_le hu.1, hu.2.trans_lt ht01.2⟩
      refine le_trans ?_ (hQ _ _ hT u hu01).1
      have hm : min u (1 - u) = u := min_eq_left (by linarith [hu.2])
      rw [hm]
      have := le_millsFun hu01.1 hu01.2.le
      gcongr
      linarith [hu.1]
    have k3 : (t - s) / (Q⁻¹ * r ^ 2) ≤ Q * r := by
      rw [div_le_iff₀ (by positivity)]
      calc t - s ≤ r ^ 4 := by rw [r4]; exact hd
        _ ≤ r ^ 3 := pow_le_pow_of_le_one r0.le r1 (by norm_num)
        _ = _ := by field_simp
    calc _ ≤ 2 * (Q * r) := by linarith
      _ = 2 * Q * 1 * r := by ring
      _ ≤ _ := by gcongr; linarith

/-- the scale of the terminal cells dominates `n⁶ √(log n)`, line 13212 -/
theorem exists_end_scale : ∃ C : ℝ, 1 ≤ C ∧ ∃ N₀ : ℕ, ∀ S : RankData, S.Valid → N₀ ≤ S.n → 1 ≤ S.K → ∀ s, s ≤ S.cut 1 →
    S.n ^ 6 * (S.len s)⁻¹ ≤ C * S.L s ^ 8 := by
  obtain ⟨C, C1, N₁, -, hsc⟩ := exists_cellScales
  have C0 : 0 < C := by linarith
  refine ⟨5 ^ 5 * C ^ 9, one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ C1), N₁, fun S hS hn hK s hs => ?_⟩
  have hc := hsc S hS hn
  have n0 := hS.n_pos
  have n1 : (1 : ℝ) ≤ S.n := by have := hS.three_le; exact_mod_cast (by omega : 1 ≤ S.n)
  have h1 := hc.ends s (Or.inl hs)
  have hN := hc.nq_pos hS s
  have g1 := hc.one_le_log hS
  have hL := hS.L_pos s
  have hτ := hS.tau_pos
  have hKe := hS.K_eq
  rw [len, inv_inv]
  set N := S.n * S.third s
  set g := √(Real.log S.n) with hg
  have g2 : g ^ 2 = Real.log S.n := Real.sq_sqrt (Real.log_nonneg n1)
  have hLn : S.n ≤ S.L s * N := by
    have e : S.L s * N = S.K * S.n := by
      rw [hS.L_eq]; have := hS.third_pos s; simp only [N]; field_simp
    rw [e]; nlinarith
  -- `n⁶ N ≤ n⁶ (C g) ≤ …`
  have k1 : N ^ 9 ≤ (5 ^ 5 * C ^ 9) * S.n ^ 2 := by
    calc N ^ 9 ≤ (C * g) ^ 9 := by gcongr
      _ = C ^ 9 * g ^ 9 := by ring
      _ ≤ C ^ 9 * g ^ 10 := by gcongr <;> norm_num
      _ = C ^ 9 * Real.log S.n ^ 5 := by rw [← g2]; ring
      _ ≤ C ^ 9 * (5 ^ 5 * S.n) := by gcongr; exact log_pow_five_le n1
      _ ≤ C ^ 9 * (5 ^ 5 * S.n ^ 2) := by gcongr; exact le_self_pow₀ n1 two_ne_zero
      _ = _ := by ring
  have k2 : S.n ^ 8 ≤ S.L s ^ 8 * N ^ 8 := by rw [← mul_pow]; gcongr
  have k3 : S.n ^ 6 * N * N ^ 8 ≤ (5 ^ 5 * C ^ 9) * S.L s ^ 8 * N ^ 8 := by
    calc _ = S.n ^ 6 * N ^ 9 := by ring
      _ ≤ S.n ^ 6 * ((5 ^ 5 * C ^ 9) * S.n ^ 2) := by gcongr
      _ = (5 ^ 5 * C ^ 9) * S.n ^ 8 := by ring
      _ ≤ (5 ^ 5 * C ^ 9) * (S.L s ^ 8 * N ^ 8) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_right k3 (by positivity)

/-- the modulus of `F` for `s < t` -/
theorem exists_F_modulus : ∃ C δ₀ : ℝ, 1 ≤ C ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∃ N₀ : ℕ, ∀ S : RankData, S.Valid → N₀ ≤ S.n → 1 ≤ S.K → ∀ s t δ, 0 ≤ s → s < t → t ≤ 1 →
    0 < δ → δ ≤ δ₀ → t - s ≤ δ * S.mu s → S.F t - S.F s ≤ C * S.L s ^ 8 * S.mu s * δ ^ (1 / 4 : ℝ) := by
  obtain ⟨C, C1, N₁, -, hsc⟩ := exists_cellScales
  obtain ⟨B, B1, N₂, hinc⟩ := exists_increment
  obtain ⟨E, E1, N₃, hend⟩ := exists_end_increment
  obtain ⟨W, W1, N₄, hsca⟩ := exists_end_scale
  have C0 : 0 < C := by linarith
  have B0 : 0 < B := by linarith
  have E0 : 0 < E := by linarith
  have W0 : 0 < W := by linarith
  have hdC : (2 * C ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by have := one_le_pow₀ C1 (n := 3); linarith)
  have hp0 : 0 < B * E * W := by positivity
  refine ⟨6 * B + B * E * W, (2 * C ^ 3)⁻¹, by linarith, by positivity, hdC, max (max N₁ N₂) (max N₃ N₄), fun S hS hn hK s t δ h0 hst t1 δ0 hδ hd => ?_⟩
  have hc := hsc S hS ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
  have hinc := hinc S hS ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
  have hend := hend S hS ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hsca := hsca S hS ((le_max_right _ _).trans ((le_max_right _ _).trans hn)) hK
  have h3 := hS.three_le
  have n1 : (1 : ℝ) ≤ S.n := by exact_mod_cast (by omega : 1 ≤ S.n)
  have δ1 := hδ.trans hdC
  set r := δ ^ (1 / 4 : ℝ) with hr
  have r0 : 0 < r := Real.rpow_pos_of_pos δ0 _
  have dr : δ ≤ r := by
    have := Real.rpow_le_rpow_of_exponent_ge δ0 δ1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have near {s t : ℝ} (h0 : 0 ≤ s) (hst : s < t) (t1 : t ≤ 1) (hd : t - s ≤ δ * S.mu s) : S.Near 1 s t :=
    hc.near_of_small hS ⟨h0, hst.le.trans t1⟩ ⟨h0.trans hst.le, t1⟩ hδ (by rwa [abs_of_pos (sub_pos.2 hst)])
  have hL1 (s : ℝ) : 1 ≤ S.L s := hK.trans (hS.mu_mul_L_sq s).2.1
  -- between the exterior cuts
  have mid {s t : ℝ} (hs : S.cut 1 ≤ s) (hst : s < t) (ht : t ≤ S.cut (S.n - 1)) (hd : t - s ≤ δ * S.mu s) :
      S.F t - S.F s ≤ 6 * B * S.L s ^ 8 * S.mu s * r := by
    have hc0 := hS.cut_pos one_pos (show 1 ≤ S.n by omega)
    have hcl := hS.cut_lt_one (show S.n - 1 < S.n by omega)
    have s0 : 0 < s := hc0.trans_le hs
    have t1 : t < 1 := ht.trans_lt hcl
    have m0 := hS.mu_pos s
    have l0 := hc.len_pos hS s
    have k1 := hinc s t s0.le hst ht (near s0.le hst t1.le hd)
    have b1 := hS.balanced' hs (hst.le.trans ht)
    have b2 := hS.balanced' (hs.trans hst.le) ht
    have hsm : s ∈ Icc (0 : ℝ) 1 := ⟨s0.le, (hst.trans t1).le⟩
    have htm : t ∈ Icc (0 : ℝ) 1 := ⟨(s0.trans hst).le, t1.le⟩
    have b3 := hS.rankMean_mono' (hS.g_Fm hsm).1.1 (hS.Fm_lt ⟨s0, hsm.2⟩) (hS.Fm_lt ⟨s0.trans hst, htm.2⟩) htm.2 (hS.Fm_monotoneOn hsm htm hst.le) hst.le
    have k2 := (hc.small_change hS (s := s) (t := t) (δ := δ) (by
      calc C * δ ≤ C * (2 * C ^ 3)⁻¹ := by gcongr
        _ = 1 / 2 * (C ^ 2)⁻¹ := by field_simp
        _ ≤ 1 / 2 * 1 := by gcongr; exact inv_le_one_of_one_le₀ (one_le_pow₀ C1)
        _ = _ := by ring) (by rwa [abs_of_pos (sub_pos.2 hst)])).2.2
    rw [hS.pos_eq hs (hst.le.trans ht), hS.pos_eq (hs.trans hst.le) ht] at k2
    have k3 := (abs_le.1 k2).2
    change _ ≤ 3 * δ * S.len s at k3
    have k4 : rankMean S.p.meas t (S.F t) - rankMean S.p.meas s (S.F s) ≤ 6 * δ * S.len s := by linarith
    have L8 : 1 ≤ S.L s ^ 8 := one_le_pow₀ (hL1 s)
    calc _ ≤ B * (S.mu s / S.len s) * (6 * δ * S.len s) := k1.trans (by gcongr)
      _ = 6 * B * 1 * S.mu s * δ := by field_simp
      _ ≤ _ := by gcongr
  -- the terminal ranks
  have low {s t : ℝ} (h0 : 0 ≤ s) (hst : s < t) (ht : t ≤ S.cut 1) (hd : t - s ≤ δ * S.mu s) :
      S.F t - S.F s ≤ B * E * W * S.L s ^ 8 * S.mu s * r := by
    have hc1 := hS.cut_lt_one (show 1 < S.n by omega)
    have m0 := hS.mu_pos s
    have l0 := hc.len_pos hS s
    have m1 : S.mu s ≤ 1 := (hS.mu_mul_L_sq s).2.2.trans (by rw [div_le_one hS.n_pos]; exact n1)
    have k1 := hinc s t h0 hst (ht.trans hS.ends_lt.le) (near h0 hst (ht.trans hc1.le) hd)
    have k2 := hend s t δ h0 hst ht δ0 δ1 (hd.trans (by nlinarith))
    have k3 := hsca s (hst.le.trans ht)
    calc _ ≤ B * (S.mu s / S.len s) * (E * S.n ^ 6 * r) := k1.trans (by gcongr)
      _ = B * E * S.mu s * r * (S.n ^ 6 * (S.len s)⁻¹) := by rw [div_eq_mul_inv]; ring
      _ ≤ B * E * S.mu s * r * (W * S.L s ^ 8) := by gcongr
      _ = _ := by ring
  -- all ranks
  have m0 := hS.mu_pos s
  have hL := hS.L_pos s
  have hsm : s ∈ Icc (0 : ℝ) 1 := ⟨h0, hst.le.trans t1⟩
  have p1 : 0 ≤ 6 * B * S.L s ^ 8 * S.mu s * r := by positivity
  have p2 : 0 ≤ B * E * W * S.L s ^ 8 * S.mu s * r := by positivity
  have goal : (6 * B + B * E * W) * S.L s ^ 8 * S.mu s * r = 6 * B * S.L s ^ 8 * S.mu s * r + B * E * W * S.L s ^ 8 * S.mu s * r := by ring
  rw [goal]
  have main {t : ℝ} (hst : s < t) (ht : t ≤ S.cut (S.n - 1)) (hd : t - s ≤ δ * S.mu s) :
      S.F t - S.F s ≤ 6 * B * S.L s ^ 8 * S.mu s * r + B * E * W * S.L s ^ 8 * S.mu s * r := by
    rcases le_total (S.cut 1) s with hs | hs
    · linarith [mid hs hst ht hd]
    rcases le_total t (S.cut 1) with ht1 | ht1
    · linarith [low h0 hst ht1 hd]
    · -- `s ≤ s_1 ≤ t`
      have hc0 := (hS.cut_pos one_pos (show 1 ≤ S.n by omega)).le
      have e3 : S.third (S.cut 1) = S.third s := by rw [third, third, hS.pos_low hs, hS.pos_low le_rfl]
      have eL : S.L (S.cut 1) = S.L s := by rw [hS.L_eq, hS.L_eq, e3]
      have em : S.mu (S.cut 1) = S.mu s := by rw [hS.mu_eq, hS.mu_eq, e3]
      have a1 : S.F (S.cut 1) - S.F s ≤ B * E * W * S.L s ^ 8 * S.mu s * r := by
        rcases hs.eq_or_lt with e | h
        · rw [← e, sub_self]; exact p2
        · exact low h0 h le_rfl (by linarith)
      have a2 : S.F t - S.F (S.cut 1) ≤ 6 * B * S.L s ^ 8 * S.mu s * r := by
        rcases ht1.eq_or_lt with e | h
        · rw [← e, sub_self]; exact p1
        · have := mid le_rfl h ht (by rw [em]; linarith)
          rwa [eL, em] at this
      linarith
  rcases le_total (S.cut (S.n - 1)) s with hs | hs
  · rw [hS.F_eq_one hs hsm.2, hS.F_eq_one (hs.trans hst.le) t1, sub_self]; linarith
  rcases le_total t (S.cut (S.n - 1)) with ht | ht
  · exact main hst ht hd
  · have e : S.F t = S.F (S.cut (S.n - 1)) := by
      rw [hS.F_eq_one ht t1, hS.F_eq_one le_rfl (hS.cut_mem (by omega)).2]
    rw [e]
    rcases hs.eq_or_lt with e | h
    · rw [← e, sub_self]; linarith
    · exact main h le_rfl (by linarith)

end RankData

/-- **(sc:modulus)**, line 13105, with `D = 8` and `β = 1/4` -/
theorem modulus : ∃ C δ₀ K₁ : ℝ, 0 < δ₀ ∧ ∀ S : RankData, S.Valid → K₁ ≤ S.n → K₁ ≤ S.K → S.HasModulus 8 (1 / 4) C δ₀ := by
  obtain ⟨C, C1, N₁, -, hsc⟩ := RankData.exists_cellScales
  obtain ⟨B, δ₁, B1, δ10, δ11, N₂, hF⟩ := RankData.exists_F_modulus
  have C0 : 0 < C := by linarith
  have B0 : 0 < B := by linarith
  refine ⟨2 * (2 ^ 10 * B), min (δ₁ / 2) (4 * C)⁻¹, max 1 (max (N₁ : ℝ) N₂), by positivity, fun S hS hn hK δ δ0 hδ s hs t ht hst => ?_⟩
  have hK1 : 1 ≤ S.K := (le_max_left _ _).trans hK
  have hnN : max N₁ N₂ ≤ S.n := by
    have := (le_max_right _ _).trans hn
    exact_mod_cast this
  have hd1 : 2 * δ ≤ δ₁ := by have := hδ.trans (min_le_left _ _); linarith
  have hd2 : C * δ ≤ 1 / 4 := by
    have := hδ.trans (min_le_right _ _)
    calc _ ≤ C * (4 * C)⁻¹ := by gcongr
      _ = _ := by field_simp
  -- one-sided bounds for a reflected or unreflected target
  have key (S : RankData) (hS : S.Valid) (hn : max N₁ N₂ ≤ S.n) (hK : 1 ≤ S.K) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (hst : |t - s| ≤ δ * S.mu s) : |S.F t - S.F s| ≤ 2 ^ 10 * B * S.L s ^ 8 * S.mu s * δ ^ (1 / 4 : ℝ) := by
    have hc := hsc S hS ((le_max_left _ _).trans hn)
    have hF := hF S hS ((le_max_right _ _).trans hn) hK
    have m0 := hS.mu_pos s
    have L0 := hS.L_pos s
    have r0 : 0 < δ ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos δ0 _
    have p0 : 0 ≤ B * S.L s ^ 8 * S.mu s * δ ^ (1 / 4 : ℝ) := by positivity
    rcases lt_trichotomy s t with h | rfl | h
    · rw [abs_of_pos (sub_pos.2 h)] at hst
      rw [abs_of_nonneg (sub_nonneg.2 (hS.F_monotoneOn hs ht h.le))]
      have := hF s t δ hs.1 h ht.2 δ0 (by linarith) hst
      linarith
    · rw [sub_self, abs_zero]; linarith
    · -- the order interchanged
      obtain ⟨c1, c2, -⟩ := hc.small_change hS (by linarith) hst
      have a1 := abs_le.1 c1
      have a2 := abs_le.1 c2
      have b1 : S.mu s ≤ 2 * S.mu t := by
        have : 1 / 2 ≤ S.mu t / S.mu s := by linarith [a1.1]
        rw [le_div_iff₀ m0] at this; linarith
      have b2 : S.mu t ≤ 2 * S.mu s := by
        have : S.mu t / S.mu s ≤ 2 := by linarith [a1.2]
        rwa [div_le_iff₀ m0] at this
      have b3 : S.L t ≤ 2 * S.L s := by
        have : S.L t / S.L s ≤ 2 := by linarith [a2.2]
        rwa [div_le_iff₀ L0] at this
      have L1 := hS.L_pos t
      have m1 := hS.mu_pos t
      rw [abs_of_neg (sub_neg.2 h)] at hst
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hS.F_monotoneOn ht hs h.le))]
      have k := hF t s (2 * δ) ht.1 h hs.2 (by positivity) hd1 (by
        calc s - t ≤ δ * S.mu s := by linarith
          _ ≤ δ * (2 * S.mu t) := by gcongr
          _ = _ := by ring)
      have e : (2 * δ) ^ (1 / 4 : ℝ) ≤ 2 * δ ^ (1 / 4 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) δ0.le]
        gcongr
        calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      calc _ ≤ B * (2 * S.L s) ^ 8 * (2 * S.mu s) * (2 * δ ^ (1 / 4 : ℝ)) := k.trans (by gcongr)
        _ = _ := by ring
  have a := key S hS hnN hK1 s hs t ht hst
  obtain ⟨S', hS', hr⟩ := hS.exists_reflection
  have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have eK : S'.K = S.K := by rw [RankData.K, RankData.K, hr.1, hr.2.1]
  have b := key S' hS' (by rw [hr.1]; exact hnN) (by rw [eK]; exact hK1) (1 - s) hs' (1 - t) ht' (by
    rw [hS.mu_neg hS' hr, sub_sub_cancel, show 1 - t - (1 - s) = s - t by ring, abs_sub_comm]; exact hst)
  rw [hS.F_neg hS' hr hs', hS.F_neg hS' hr ht', hS.L_neg hS' hr, hS.mu_neg hS' hr, sub_sub_cancel, sub_sub_cancel,
    show 1 - S.Fm t - (1 - S.Fm s) = S.Fm s - S.Fm t by ring, abs_sub_comm] at b
  have e8 : S.L s ^ (8 : ℝ) = S.L s ^ 8 := by exact_mod_cast Real.rpow_natCast (S.L s) 8
  rw [e8]
  linarith

end SGF
