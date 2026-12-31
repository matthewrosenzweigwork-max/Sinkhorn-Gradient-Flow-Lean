module
public import SinkhornGradientFlow.Modulus.EndFormula
public import SinkhornGradientFlow.Modulus.EndTools

/-! # The endpoint estimate (sc:endmod)

Manuscript, lines 13146–13206: `τ (A(s) - A(0)) ≤ C n⁶ √s` for `0 < s ≤ s_1`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace SGF
namespace RankData

/-- the first cut moves by at most the change of the first mean times `n²` -/
theorem Valid.first_cut_shift {S : RankData} (hS : S.Valid) {a E c : ℝ} {w : ℕ → EReal} (hw : IsLloyd S.p.meas a ⊤ S.n w) (hz2 : w 1 ≤ S.z 2)
    (hc : ∀ t, 0 ≤ t → t ≤ S.x 2 - S.x 1 → cellMean S.p.meas ((S.x 1 + t : ℝ)) ((S.x 2 + t : ℝ)) - cellMean S.p.meas (S.x 1) (S.x 2) ≤ (1 - c) * t)
    (hE : ∀ y : ℝ, a < y → S.x 1 ≤ y → cellMean S.p.meas a y ≤ cellMean S.p.meas ⊥ y + E) (hc0 : 0 < c) :
    cellMean S.p.meas a (w 1) - cellMean S.p.meas ⊥ (S.x 1) ≤ E + E / c := by
  have h3 := hS.three_le
  have hp := hS.hp
  have hU := hS.hU
  have hz := hS.lloyd
  have z1 := hS.z_eq one_pos (by omega)
  have z2 := hS.z_eq (show 0 < 2 by omega) (by omega)
  have ew : w 1 = ((w 1).toReal : EReal) := (hw.coe_toReal one_pos (by omega)).symm
  set y := (w 1).toReal
  have hay : a < y := by have := hw.2.2.1 0 (by omega); rwa [hw.1, zero_add, ew, EReal.coe_lt_coe_iff] at this
  have hzw : S.x 1 ≤ y := by
    have := hp.lloyd_mono hU hz hw bot_le le_rfl 1 (by omega)
    rwa [z1, ew, EReal.coe_le_coe_iff] at this
  have hy2 : y ≤ S.x 2 := by rwa [z2, ew, EReal.coe_le_coe_iff] at hz2
  have x12 : S.x 1 < S.x 2 := by have := hz.2.2.1 1 (by omega); rwa [z1, z2, EReal.coe_lt_coe_iff] at this
  set Δ := y - S.x 1 with hΔ
  have Δ0 : 0 ≤ Δ := sub_nonneg.2 hzw
  -- the second cut
  have tw : IsLloyd S.p.meas (w 1) ⊤ (S.n - 1) fun j => w (j + 1) := by
    have := hw; rw [show S.n = S.n - 1 + 1 by omega] at this; exact this.tail
  have tz : IsLloyd S.p.meas (S.z 1) ⊤ (S.n - 1) fun j => S.z (j + 1) := by
    have := hz; rw [show S.n = S.n - 1 + 1 by omega] at this; exact this.tail
  have hw2 : w 2 ≤ ((S.x 2 + Δ : ℝ) : EReal) := by
    have := hp.lloyd_le_add hU tw tz Δ0 (by rw [z1, ew, ← EReal.coe_add]; exact EReal.coe_le_coe_iff.2 (by linarith)) (by rw [EReal.top_add_coe]) 1 (by omega)
    simpa only [z2, ← EReal.coe_add] using this
  have hw12 : ((S.x 1 + Δ : ℝ) : EReal) < w 2 := by
    have := hw.2.2.1 1 (by omega); rw [ew] at this; rwa [show S.x 1 + Δ = y by rw [hΔ]; ring]
  -- the two midpoint equations
  have m1 := hz.2.2.2 0 (by omega)
  have m2 := hw.2.2.2 0 (by omega)
  simp only [zero_add] at m1 m2
  rw [hz.1, z1, z2, EReal.coe_eq_coe_iff] at m1
  rw [hw.1, ew, EReal.coe_eq_coe_iff] at m2
  have k1 := hE y hay hzw
  have k2 : cellMean S.p.meas ⊥ y ≤ cellMean S.p.meas ⊥ (S.x 1) + Δ := by
    rcases Δ0.eq_or_lt with h | h
    · rw [show y = S.x 1 by linarith, ← h, add_zero]
    · have := (hp.cellMean_add_lt hU (EReal.bot_lt_coe (S.x 1)) h).le
      rwa [EReal.bot_add, ← EReal.coe_add, show S.x 1 + Δ = y by rw [hΔ]; ring] at this
  have k3 : cellMean S.p.meas y (w 2) ≤ cellMean S.p.meas (S.x 1) (S.x 2) + (1 - c) * Δ := by
    have a1 := hc Δ Δ0 (by linarith)
    have a2 := hp.cellMean_mono hw12 (EReal.coe_lt_coe_iff.2 (by linarith : S.x 1 + Δ < S.x 2 + Δ)) le_rfl hw2
    rw [show S.x 1 + Δ = y by rw [hΔ]; ring] at a1 a2
    linarith
  have k4 : Δ ≤ E / c := by rw [le_div_iff₀ hc0]; linarith
  rw [ew]; linarith

/-- (sc:endmod) in the original units -/
theorem exists_end_mod : ∃ C : ℝ, 1 ≤ C ∧ ∃ N₀ : ℕ, ∀ S : RankData, S.Valid → N₀ ≤ S.n → ∀ s, 0 < s → s ≤ S.cut 1 →
    rankMean S.p.meas s (S.F s) - rankMean S.p.meas 0 (S.F 0) ≤ C * S.n ^ 6 * √s := by
  obtain ⟨C, C1, N₁, -, hsc⟩ := exists_cellScales
  obtain ⟨M, M1, N₂, hmov⟩ := exists_moving
  obtain ⟨N₃, -, hosc⟩ := exists_cellosc (η := 1 / 2) (by norm_num)
  have C0 : 0 < C := by linarith
  have M0 : 0 < M := by linarith
  set κ := (Real.exp (3 + (2 * Real.exp 3 + (2 * Real.exp 3) ^ 2)) * (1 + 4 * Real.exp 3))⁻¹ with hκ
  have κ0 : 0 < κ := by positivity
  have κ1 : κ ≤ 1 := inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) (by linarith [Real.exp_pos 3]))
  set c := (24 * Real.exp (2 * 52) ^ 2)⁻¹ with hc
  have c0 : 0 < c := by positivity
  set B := 4 * M * C ^ 4 / κ + 28 * C ^ 3 * (1 + C ^ 2 / c) with hB
  have hB1 : 0 < 4 * M * C ^ 4 / κ := by positivity
  have hB2 : 1 ≤ 28 * C ^ 3 * (1 + C ^ 2 / c) := by
    have h1 : 1 ≤ C ^ 3 := one_le_pow₀ C1
    have h2 : 0 < C ^ 2 / c := by positivity
    nlinarith
  refine ⟨B, by linarith, max N₁ (max N₂ N₃), fun S hS hn s h0 h1 => ?_⟩
  have hc' := hsc S hS ((le_max_left _ _).trans hn)
  have hmov := hmov S hS ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  obtain ⟨o1, o2, hosc⟩ := hosc _ _ hS.target _ ((le_max_right _ _).trans ((le_max_right _ _).trans hn)) _ hS.lloyd
  have h3 := hS.three_le
  have hT := hS.target
  have hp := hS.hp
  have n0 := hS.n_pos
  have n1 : (1 : ℝ) ≤ S.n := by exact_mod_cast (by omega : 1 ≤ S.n)
  have hc1 := hS.cut_lt_one (show 1 < S.n by omega)
  have hc0 := hS.cut_pos one_pos (show 1 ≤ S.n by omega)
  have hcn := hS.ends_lt
  -- a lower bound of the first mass
  have s1 : (C ^ 3 * S.n ^ 3)⁻¹ ≤ S.cut 1 := by
    have a := (hc'.mass 0 (by omega) 0 ⟨by rw [hS.cut_zero], by rw [zero_add]; exact hc0.le⟩).1
    rw [hS.cut_zero, zero_add, sub_zero] at a
    refine le_trans ?_ a
    have b := hc'.one_le_nq hS 0
    have q := hS.third_pos 0
    rw [hS.mu_eq, inv_le_iff_one_le_mul₀ (by positivity)]
    calc (1 : ℝ) ≤ (C * (S.n * S.third 0)) ^ 2 := one_le_pow₀ b
      _ = _ := by field_simp
  have sq0 := Real.sqrt_pos.2 h0
  have n6 : (1 : ℝ) ≤ S.n ^ 6 := one_le_pow₀ n1
  have F0 : S.F 0 = S.cut 1 := by have := hS.F_cut (show 0 < S.n by omega); rwa [hS.cut_zero] at this
  rcases le_or_gt (κ / 2 * S.cut 1) s with hbig | hsmall
  · -- `s` comparable to `s_1`
    have a := (hmov s h0.le (h1.trans hcn.le)).2.1
    have b := (hmov 0 le_rfl (hc0.le.trans hcn.le)).2.1
    have e : S.pos s = S.pos 0 := by rw [hS.pos_low h1, hS.pos_low hc0.le]
    have e' : S.len s = S.len 0 := by rw [len, len, third, third, e]
    rw [e, e'] at a
    have l := hc'.inv_nq_le hS 0
    have l0 := hc'.len_pos hS 0
    change S.len 0 ≤ C at l
    have d1 : rankMean S.p.meas s (S.F s) - rankMean S.p.meas 0 (S.F 0) ≤ 2 * M * C := by
      have := (abs_le.1 a).2
      have := (abs_le.1 b).1
      have : M * S.len 0 ≤ M * C := by gcongr
      linarith
    have d2 : κ / (2 * C ^ 3) ≤ S.n ^ 6 * √s := by
      have e1 : s ≤ √s := by rw [Real.le_sqrt' h0]; nlinarith
      calc κ / (2 * C ^ 3) = κ / 2 * (C ^ 3 * S.n ^ 3)⁻¹ * S.n ^ 3 := by field_simp
        _ ≤ κ / 2 * S.cut 1 * S.n ^ 6 := by gcongr <;> norm_num
        _ ≤ √s * S.n ^ 6 := mul_le_mul_of_nonneg_right (hbig.trans e1) (by positivity)
        _ = _ := by ring
    calc _ ≤ 2 * M * C := d1
      _ = 4 * M * C ^ 4 / κ * (κ / (2 * C ^ 3)) := by field_simp; norm_num
      _ ≤ B * (S.n ^ 6 * √s) := by gcongr; linarith
      _ = _ := by ring
  · -- a remote first cut
    have hlt : s < S.cut 1 := by nlinarith
    have hs : s ∈ Ioo (0 : ℝ) 1 := ⟨h0, hlt.trans hc1⟩
    set a := S.p.meas.quantile s with ha
    have ea : S.p.meas.real (Iic a) = s := hT.real_Iic_quantile hs
    have ex : S.p.meas.real (Iic (S.x 1)) = S.cut 1 := (hS.cut_real one_pos (by omega)).symm
    have hw := hp.optCuts_lloyd (N := S.n) (EReal.coe_lt_top a) (by omega)
    obtain ⟨hf, hw2⟩ := hS.end_formula h0 hlt hw
    have eM0 : rankMean S.p.meas 0 (S.F 0) = cellMean S.p.meas ⊥ (S.x 1) := by
      rw [F0, hS.cut_eq (show 1 ≤ S.n by omega), ← rankOf_bot S.p.meas, hS.z_eq one_pos (by omega)]
      exact hp.rankMean_eq (EReal.bot_lt_coe _)
    have hax : a ≤ S.x 1 := by
      rw [← hS.quantile_cut one_pos (by omega)]
      exact hS.quantile_mono hs ⟨hc0, hc1⟩ hlt.le
    rw [hf, eM0]
    set E := 28 * √s / S.cut 1 with hEd
    have E0 : 0 ≤ E := by positivity
    -- the second cell
    obtain ⟨b1, b2, b3⟩ := hosc 1 one_pos (by omega)
    simp only [Nat.reduceAdd] at b1 b2 b3
    have hd : (C * S.n)⁻¹ ≤ S.x 2 - S.x 1 := by
      have k := (hc'.length 1 one_pos (by omega) (S.cut 1) ⟨le_rfl, (hS.cut_lt (by omega) (by omega)).le⟩).1
      have q0 := hS.third_pos (S.cut 1)
      have q1 := hS.third_le_one (S.cut 1)
      have d0 : 0 < S.x 2 - S.x 1 := sub_pos.2 b1
      rw [mul_inv, ← div_eq_mul_inv, div_le_iff₀ n0]
      calc C⁻¹ ≤ S.n * S.third (S.cut 1) * (S.x 2 - S.x 1) := k
        _ ≤ S.n * 1 * (S.x 2 - S.x 1) := by gcongr
        _ = _ := by ring
    have d0 : 0 < S.x 2 - S.x 1 := sub_pos.2 b1
    have shift := hS.first_cut_shift (E := E) (c := c * (S.x 2 - S.x 1) ^ 2) hw hw2 (fun t t0 t1 =>
      hT.mean_contraction (B := 52) b1 b2 (fun y hy => by
        rcases le_total y (S.x 2) with hy2 | hy2
        · linarith [b3 y ⟨hy.1, hy2⟩]
        · have k1 : (1 + |deriv S.U (S.x 2)|) * (S.x 2 - S.x 1) ≤ 50 := b3 (S.x 2) ⟨b1.le, le_rfl⟩
          have k2 := hT.abs_deriv_sub_le (S.x 2) y
          have k3 : |deriv S.U y| ≤ |deriv S.U (S.x 2)| + |deriv S.U y - deriv S.U (S.x 2)| := by
            have := abs_add_le (deriv S.U (S.x 2)) (deriv S.U y - deriv S.U (S.x 2))
            simpa using this
          have k4 : |y - S.x 2| ≤ 1 / 2 := by rw [abs_of_nonneg (sub_nonneg.2 hy2)]; linarith [hy.2]
          have k5 : |deriv S.U y| ≤ |deriv S.U (S.x 2)| + 1 := by linarith
          have b2' : S.x 2 - S.x 1 ≤ 1 / 2 := b2
          calc _ ≤ (1 + |deriv S.U (S.x 2)| + 1) * (S.x 2 - S.x 1) := mul_le_mul_of_nonneg_right (by linarith) d0.le
            _ ≤ _ := by linarith) t0 t1)
      (fun y hy hxy => by
        have := hT.mean_remove_tail (m := S.cut 1) hy hc0 (by rw [← ex]; exact measureReal_mono (Iic_subset_Iic.2 hxy)) (by rw [ea]; nlinarith)
        rwa [ea] at this) (by positivity)
    have n2 : E + E / (c * (S.x 2 - S.x 1) ^ 2) ≤ B * S.n ^ 6 * √s := by
      have e1 : E ≤ 28 * C ^ 3 * S.n ^ 3 * √s := by
        rw [hEd, div_le_iff₀ hc0]
        rw [inv_le_iff_one_le_mul₀ (by positivity)] at s1
        calc 28 * √s = 28 * √s * 1 := by ring
          _ ≤ 28 * √s * (S.cut 1 * (C ^ 3 * S.n ^ 3)) := by gcongr
          _ = _ := by ring
      have e2 : E / (c * (S.x 2 - S.x 1) ^ 2) ≤ E * (C ^ 2 / c * S.n ^ 2) := by
        rw [div_eq_mul_inv]
        gcongr
        calc (c * (S.x 2 - S.x 1) ^ 2)⁻¹ ≤ (c * ((C * S.n)⁻¹) ^ 2)⁻¹ := by gcongr
          _ = _ := by field_simp
      calc _ ≤ E * (S.n ^ 2) + E * (C ^ 2 / c * S.n ^ 2) := add_le_add (le_mul_of_one_le_right E0 (one_le_pow₀ n1)) e2
        _ = E * ((1 + C ^ 2 / c) * S.n ^ 2) := by ring
        _ ≤ 28 * C ^ 3 * S.n ^ 3 * √s * ((1 + C ^ 2 / c) * S.n ^ 2) := by gcongr
        _ = 28 * C ^ 3 * (1 + C ^ 2 / c) * S.n ^ 5 * √s := by ring
        _ ≤ _ := by gcongr <;> first | linarith | norm_num
    refine (sub_le_iff_le_add.2 (max_le ?_ (by linarith)))
    -- the first term does not exceed `m(-∞, z_1)`
    have hle : 2 * a - cellMean S.p.meas ⊥ a ≤ cellMean S.p.meas ⊥ (S.x 1) := by
      by_contra hcon
      have k := hT.tails_comparable_low (z := S.x 1) (a := a) (by linarith) hax (by linarith [not_le.1 hcon])
      rw [ex, ea] at k
      nlinarith
    have : 0 ≤ B * S.n ^ 6 * √s := by positivity
    linarith

end RankData

/-- **(sc:endmod)**, line 13148 -/
theorem end_mean_modulus : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ S : RankData, S.Valid → N₀ ≤ S.n → ∀ s, 0 < s → s ≤ S.cut 1 →
    S.τ * (S.A s - S.A 0) ≤ C * S.n ^ 6 * √s := by
  obtain ⟨C, C1, N₀, h⟩ := RankData.exists_end_mod
  refine ⟨C, by linarith, N₀, fun S hS hn s h0 h1 => ?_⟩
  have h3 := hS.three_le
  rw [hS.A_eq ⟨h0.le, h1.trans_lt (hS.cut_lt_one (by omega))⟩, hS.A_eq ⟨le_rfl, zero_lt_one⟩, ← sub_div, mul_div_cancel₀ _ hS.tau_pos.ne']
  exact h S hS hn s h0 h1

end SGF
