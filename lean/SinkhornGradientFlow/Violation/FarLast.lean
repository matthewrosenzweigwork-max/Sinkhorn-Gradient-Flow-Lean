module
public import SinkhornGradientFlow.Violation.FarSides
public import SinkhornGradientFlow.Violation.NoSecond
public import SinkhornGradientFlow.Violation.Excluded
public import SinkhornGradientFlow.Violation.TerminalClause

/-! # The last cell: returns from the tail

Manuscript, Appendix B, lines 15086–15146. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- `A₀ = a_e + b_e κ₀ L_e = O(τ^{-2})` -/
theorem top_bound (bₑ κ₀ : ℝ) : ∀ᶠ S in big, |S.A (S.cut (S.n - 1)) + bₑ * κ₀ * S.L 1| ≤ 1 / S.τ ^ 3 := by
  have G1 := one_le_cellConst
  set G := cellConst
  have G0 : 0 < G := by linarith
  obtain ⟨C, hC, H⟩ := mean_near_pos 0 (by positivity : 0 < G⁻¹)
  set N := C * G + 98 + 24 * G + |bₑ * κ₀| * G with hN
  have N0 : 0 < N := by positivity
  filter_upwards [big_cells, H, tendsto_K.eventually_ge_atTop 1, tendsto_inv_tau.eventually_ge_atTop (1 + N)] with S hc H hK hu
  obtain ⟨hS, hc⟩ := hc
  have h3 := hS.three_le
  have t0 := hS.tau_pos
  have e : S.n - 1 + 1 = S.n := by omega
  have hcut := hS.cut_mem (show S.n - 1 ≤ S.n by omega)
  set s := S.cut (S.n - 1) with hs
  have m1 : s ∈ Icc (S.cut (S.n - 1)) (S.cut (S.n - 1 + 1)) := ⟨le_rfl, by rw [e, hS.cut_n]; exact hcut.2⟩
  have k1 := H s s 1 (near_self hS hcut) ⟨S.n - 1, S.n - 1, ⟨by omega, m1⟩, ⟨by omega, hcut.2, by rw [e, hS.cut_n]⟩, le_rfl, le_rfl⟩ hcut.1 le_rfl
    (by have := (hc.mass (S.n - 1) (by omega) s m1).1; rwa [e, hS.cut_n] at this)
  rw [hS.Y_clip] at k1
  have eA : S.A s = rankMean S.P.meas s 1 := by rw [RankData.A, hS.F_eq_one le_rfl hcut.2]
  set u := S.τ⁻¹ with hu'
  have u1 : 1 ≤ u := by linarith
  have u0 : 0 < u := by linarith
  have uu : u ≤ u ^ 2 := le_self_pow₀ u1 two_ne_zero
  have L0 := hS.L_pos s
  have l0 := hS.L_pos 1
  have l1 := hc.L_le hS s
  have l2 := hc.L_le hS 1
  have k2 : |S.pos s| ≤ 98 + 24 * S.L s := by
    refine abs_le_of_sq_le_sq ((pos_sq_le hS hK s).trans ?_) (by positivity)
    nlinarith
  have x : S.A s + bₑ * κ₀ * S.L 1 = (rankMean S.P.meas s 1 - S.pos s / S.τ) + S.pos s * u + bₑ * κ₀ * S.L 1 := by rw [eA, div_eq_mul_inv]; ring
  rw [x]
  calc _ ≤ C * S.L s + |S.pos s| * u + |bₑ * κ₀| * S.L 1 := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add k1 ?_)) ?_)
        · rw [abs_mul, abs_of_pos u0]
        · rw [abs_mul, abs_of_pos l0]
    _ ≤ C * (G * u) + (98 + 24 * (G * u)) * u + |bₑ * κ₀| * (G * u) := by gcongr; exact k2.trans (by gcongr)
    _ = C * G * u + 98 * u + 24 * G * u ^ 2 + |bₑ * κ₀| * G * u := by ring
    _ ≤ C * G * u ^ 2 + 98 * u ^ 2 + 24 * G * u ^ 2 + |bₑ * κ₀| * G * u ^ 2 := by gcongr
    _ = N * u ^ 2 := by rw [hN]; ring
    _ ≤ u * u ^ 2 := by gcongr; linarith
    _ = _ := by rw [one_div, ← inv_pow]; ring

/-- the positions left of the branch, when there is no return from the left tail -/
theorem all_left {A c₀ c C R₀ : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 1 ≤ C) (hR : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) :
    ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ → (∀ y, y ≤ -(1 / S.τ ^ 10) → w.T y < w.aj (w.k + 1)) →
      ∀ y ≤ w.x - w.L⁻¹, w.T y < w.aj (w.k + 1) := by
  intro a₀ C₀ ha
  filter_upwards [no_second_preimage hA hc₀ hc hC hR hP a₀ C₀ ha, ends_range (c := c) (C := C) hA hc₀ hR hP a₀ C₀ ha] with S H Hr w hwS hw hl y hy
  obtain ⟨L1, Hr⟩ := Hr w hwS hw
  have Li : 0 < w.L⁻¹ := inv_pos.2 (by linarith)
  have key (h : w.Range y) := (H w hwS hw y h).2.2 hy
  rcases Hr (w.x - w.L⁻¹) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos Li]) with h | h
  · exact key (.inl h)
  rcases le_or_gt y (-(1 / S.τ ^ 10)) with h' | h'
  · exact hl y h'
  · refine key (.inr (abs_le.2 ⟨by rw [hwS]; exact h'.le, hy.trans (abs_le.1 h).2⟩))

/-- lines 15092–15095: then the rank assignment to `I_k` may begin at `u` -/
theorem left_ranks {w : Cfg} (hS : w.S.Valid) {A c₀ c C R₀ a₀ C₀ : ℝ} {P₂ : ℕ} (hc : 0 < c) (L0 : 0 < w.L) (hw : w.Ok A c₀ c C R₀ P₂ a₀ C₀)
    (hl : ∀ y ≤ w.x - w.L⁻¹, w.T y < w.aj (w.k + 1)) : w.q.meas.real (Iio (w.aj w.k)) ≤ w.uj (w.k + 1) := by
  refine le_trans ?_ (hw.chain.ranks (w.k + 1) le_rfl (by omega)).1
  change _ ≤ (out w.q w.ν w.h).real _
  rw [out, step_eq_map, map_measureReal_apply (measurable_mapT _ _ _) measurableSet_Iio]
  obtain ⟨i1, i2, i3⟩ := hw.inside L0
  refine measureReal_mono fun z hz => ?_
  change w.T z < _
  rcases le_or_gt z (w.x - w.L⁻¹) with h | h
  · exact hl z h
  · have hz : z < w.aj w.k := hz
    have := hw.strictMono hS hc L0 ⟨h.le, by linarith⟩ ⟨i1.le, by linarith⟩ hz
    rwa [show w.T (w.aj w.k) = _ from hw.centre.image.1] at this

/-- the changes of the ranks are negligible compared with `η_e` -/
theorem change_eta {A c₀ c C R₀ : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) {P₂ : ℕ} (H₁ : ℕ) (a₀ C₀ : ℝ) : ∀ᶠ S in big,
    ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ → S.cut (S.n - 1) ≤ w.vj (w.k + 1) →
      w.vj (w.k + 1) - w.vj w.k ≤ (1 - S.cut (S.n - 1)) * S.L 1 ^ (-(H₁ : ℤ)) ∧ A * w.m * Real.exp (-(c₀ * w.L ^ 2)) ≤ (1 - S.cut (S.n - 1)) * S.L 1 ^ (-(H₁ : ℤ)) ∧ A⁻¹ * w.L ≤ S.L 1 ∧ S.L 1 ≤ A * w.L := by
  have A0 : 0 < A := by linarith
  have G1 := one_le_cellConst
  set G := cellConst
  have G0 : 0 < G := by linarith
  filter_upwards [big_cells, chain_large A0 ((exp_sq_large (A * A * G * A ^ H₁) H₁ hc₀).and (eventually_ge_atTop 1))] with S hc hL w hwS hw hv
  subst hwS
  obtain ⟨hS, hc⟩ := hc
  obtain ⟨g1, g2⟩ := hL hw.chain
  have h3 := hS.three_le
  have m0 := hw.chain.m_pos hS A0
  have L0 : 0 < w.L := by linarith
  have l1 := hS.L_pos 1
  obtain ⟨m1, -, L2, L3⟩ := hw.chain.scales (w.k + 1) le_rfl (by omega) _ (.inr rfl)
  obtain ⟨b1, b2⟩ := hS.scales_last hv
  rw [b1] at m1
  rw [b2] at L2 L3
  rw [inv_mul_le_iff₀ A0] at m1
  have e : w.S.n - 1 + 1 = w.S.n := by omega
  have a1 := (hc.mass (w.S.n - 1) (by omega) 1 ⟨(hS.cut_lt_one (by omega)).le, by rw [e, hS.cut_n]⟩).1
  rw [e, hS.cut_n, inv_mul_le_iff₀ G0] at a1
  have σ0 : 0 < 1 - w.S.cut (w.S.n - 1) := by linarith [hS.cut_lt_one (show w.S.n - 1 < w.S.n by omega)]
  set σ := 1 - w.S.cut (w.S.n - 1)
  have k1 := hw.chain.stay (w.k + 1) le_rfl (by omega) w.k (by omega) (by omega)
  have key : A * w.m * Real.exp (-(c₀ * w.L ^ 2)) ≤ σ * w.S.L 1 ^ (-(H₁ : ℤ)) := by
    have k2 : Real.exp (-(c₀ * w.L ^ 2)) ≤ (A * A * G * A ^ H₁ * w.L ^ H₁)⁻¹ := by rw [Real.exp_neg]; exact inv_anti₀ (by positivity) g1
    calc _ ≤ A * (A * (G * σ)) * (A * A * G * A ^ H₁ * w.L ^ H₁)⁻¹ := by gcongr; exact m1.trans (by gcongr)
      _ = σ * ((A * w.L) ^ H₁)⁻¹ := by rw [mul_pow]; field_simp
      _ ≤ σ * (w.S.L 1 ^ H₁)⁻¹ := by gcongr
      _ = _ := by rw [zpow_neg, zpow_natCast]
  exact ⟨((le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans k1)).trans key, key, L2, L3⟩

/-- lines 15092–15095 and 15110–15146: an ordinary violation next to the last cell -/
theorem last_right {A c₀ c C R₀ κ₀ bₑ : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 1 ≤ C) (hR : 0 < R₀) (hκ : 0 < κ₀) (hb : 0 < bₑ) {P₂ H₁ : ℕ}
    (hH : 43200 < H₁) (hP : H₁ + 100 < P₂) : ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ → firstTime S.τ ≤ w.k →
      w.uj (w.k + 1) < S.cut (S.n - 1) → 1 - 3 * ((1 - S.cut (S.n - 1)) * S.L 1 ^ (-(H₁ : ℤ))) < w.vj (w.k + 1) →
      S.TerminalRanks bₑ κ₀ H₁ w.q.meas → Barrier S.τ 1 (2 * H₁ + 100) w.q w.ν w.h → (∀ y, y ≤ -(1 / S.τ ^ 10) → w.T y < w.aj (w.k + 1)) →
        ∀ y, 1 / S.τ ^ 10 ≤ y → w.bj (w.k + 1) < w.T y := by
  intro a₀ C₀ ha
  have A0 : 0 < A := by linarith
  have hP' : 43300 < P₂ := by omega
  obtain ⟨D, hD, Hd⟩ := centre_dist (c := c) (C := C) hA hc₀ hR hP'
  have p1 : 0 < A * (D + A) / (bₑ * κ₀) := by positivity
  have p2 : 0 < A ^ 2 / bₑ := by positivity
  filter_upwards [big_valid, eventually_L (eventually_ge_atTop 5), Hd a₀ C₀ ha, top_bound bₑ κ₀, all_left hA hc₀ hc hC hR hP' a₀ C₀ ha,
    change_eta (c := c) (C := C) (R₀ := R₀) (P₂ := P₂) hA hc₀ H₁ a₀ C₀, eta_lower H₁,
    chain_large A0 (eventually_ge_atTop (1 + A * (D + A) / (bₑ * κ₀) + A ^ 2 / bₑ))] with S hS h5 Hd Hb Hl Hc He hL w hwS hw hk hu hv htr hbar hleft y hy
  subst hwS
  have big := hL hw.chain
  have h3 := hS.three_le
  have L1 : 1 ≤ w.L := by linarith
  have L0 : 0 < w.L := by linarith
  have Li : 0 < w.L⁻¹ := inv_pos.2 L0
  have l1 := hS.L_pos 1
  have s1 := hS.cut_lt_one (show w.S.n - 1 < w.S.n by omega)
  have s0 := (hS.cut_mem (show w.S.n - 1 ≤ w.S.n by omega)).1
  have z0 : 0 < w.S.L 1 ^ (-(H₁ : ℤ)) := zpow_pos l1 _
  have z1 : w.S.L 1 ^ (-(H₁ : ℤ)) ≤ 1 / 5 := by
    calc _ ≤ w.S.L 1 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by linarith [h5 1]) (by omega)
      _ ≤ _ := by rw [zpow_neg_one, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) (h5 1)
  set σ := w.S.cut (w.S.n - 1) with hσ
  set η := (1 - σ) * w.S.L 1 ^ (-(H₁ : ℤ)) with hη
  have η0 : 0 < η := mul_pos (by linarith) z0
  have η1 : η ≤ (1 - σ) * (1 / 5) := by rw [hη]; exact mul_le_mul_of_nonneg_left z1 (by linarith)
  obtain ⟨j1, -, j2, j3⟩ := Hc w rfl hw (by linarith)
  rw [inv_mul_le_iff₀ A0] at j2
  obtain ⟨i1, i2, i3⟩ := hw.inside L0
  have r1 := left_ranks hS hc L0 hw (Hl w rfl hw hleft)
  have r2 := (hw.chain.ranks w.k (by omega) (by omega)).2
  change _ ≤ w.q.meas.real _ at r2
  -- the ranks between `s_e` and `1 - 4 η_e` belong to `I_k`
  obtain ⟨ω, -, w1, hd⟩ := ediam_quantile_le (q := w.q.meas) (u := σ) (v := 1 - 4 * η) (r1.trans hu.le) (by linarith) i2
  have k1 : Metric.ediam (w.q.meas.quantile '' Ioo σ (1 - 4 * η)) ≤ ENNReal.ofReal (bₑ / w.S.L 1) := by
    rw [hd]
    refine ENNReal.ofReal_le_ofReal (w1.trans ((hw.chain.width w.k le_rfl (by omega)).trans ?_))
    rw [le_div_iff₀ l1]
    have a1 : A ^ 2 ≤ bₑ * w.L := by
      have : A ^ 2 / bₑ ≤ w.L := by linarith
      rw [div_le_iff₀ hb] at this; linarith
    calc A * w.L ^ (-3 : ℤ) * w.S.L 1 ≤ A * w.L ^ (-2 : ℤ) * (A * w.L) := by
          have : w.L ^ (-3 : ℤ) ≤ w.L ^ (-2 : ℤ) := zpow_le_zpow_right₀ L1 (by norm_num)
          gcongr
      _ = A ^ 2 / w.L := by rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]; field_simp
      _ ≤ _ := by rwa [div_le_iff₀ L0]
  have k2 := terminal_mass w.q htr η0 (by linarith) k1
  rw [← hσ] at k2
  -- `sup I < A₀`
  have k3 : w.bj (w.k + 1) ≤ w.S.A σ + bₑ * κ₀ * w.S.L 1 := by
    obtain ⟨-, -, d2⟩ := Hd w rfl hw hk
    have a1 := (abs_le.1 (hw.chain.mean (w.k + 1) le_rfl (by omega))).1
    obtain ⟨⟨u0, -⟩, ⟨-, v1⟩, -⟩ := hw.chain.rank_mem hS (le_refl (w.k + 1)) (by omega)
    have a2 := hS.rankMean_mono u0 (by linarith : w.uj (w.k + 1) < w.vj (w.k + 1)) s1 le_rfl hu.le v1
    have eA : w.S.A σ = rankMean w.S.P.meas σ 1 := by rw [RankData.A, hS.F_eq_one le_rfl s1.le]
    have a3 : w.L ^ (-20 : ℤ) ≤ w.L⁻¹ := by rw [← zpow_neg_one]; exact zpow_le_zpow_right₀ L1 (by norm_num)
    have a4 : A * w.L ^ (-20 : ℤ) ≤ A * w.L⁻¹ := by gcongr
    have a5 : D * w.L⁻¹ + A * w.L⁻¹ ≤ D + A := by
      rw [← add_mul]; exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ L1)
    have a6 : D + A ≤ bₑ * κ₀ * w.S.L 1 := by
      have b1 : A * (D + A) / (bₑ * κ₀) ≤ w.L := by linarith
      rw [div_le_iff₀ (by positivity)] at b1
      refine le_of_mul_le_mul_left ?_ A0
      calc _ ≤ w.L * (bₑ * κ₀) := b1
        _ ≤ A * w.S.L 1 * (bₑ * κ₀) := by gcongr
        _ = _ := by ring
    rw [eA]
    linarith [(abs_le.1 d2).2]
  refine lt_of_le_of_lt k3 ((hbar _ Hb).1 ?_ y hy)
  exact He.trans (k2.le.trans (measureReal_mono Ioi_subset_Ici_self))

/-- the same on the left, by reflection -/
theorem last_left {A c₀ c C R₀ κ₀ bₑ : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 1 ≤ C) (hR : 0 < R₀) (hκ : 0 < κ₀) (hb : 0 < bₑ) {P₂ H₁ : ℕ}
    (hH : 43200 < H₁) (hP : H₁ + 100 < P₂) : ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ → firstTime S.τ ≤ w.k →
      S.cut 1 < w.vj (w.k + 1) → w.uj (w.k + 1) < 3 * (S.cut 1 * S.L 0 ^ (-(H₁ : ℤ))) →
      S.TerminalRanks bₑ κ₀ H₁ w.q.meas → Barrier S.τ 1 (2 * H₁ + 100) w.q w.ν w.h → (∀ y, 1 / S.τ ^ 10 ≤ y → w.bj (w.k + 1) < w.T y) →
        ∀ y, y ≤ -(1 / S.τ ^ 10) → w.T y < w.aj (w.k + 1) := by
  intro a₀ C₀ ha
  filter_upwards [big_reflect_pair (last_right hA hc₀ hc hC hR hκ hb hH hP a₀ C₀ ha), eventually_L (eventually_ge_atTop 1)] with S H hL w hwS hw hk hv hu htr hbar hright y hy
  obtain ⟨hS, S', hS', hr, H⟩ := H
  subst hwS
  have h3 := hS.three_le
  obtain ⟨o1, o2, o3, -⟩ := ok_neg hS hS' hr hw
  have en : S'.n = w.S.n := hr.1
  have e : S'.τ = w.S.τ := hr.2.1
  have e1 : S'.cut (S'.n - 1) = 1 - w.S.cut 1 := by rw [hS.cut_neg hS' hr (by omega), en]; congr 2; omega
  have e2 : S'.L 1 = w.S.L 0 := by rw [hS.L_neg hS' hr 1, sub_self]
  have k := H (w.neg S') rfl o1 (by rw [e]; exact hk) (by rw [e1]; change 1 - w.vj (w.k + 1) < _; linarith)
    (by rw [e1, e2, sub_sub_cancel]; change _ < 1 - w.uj (w.k + 1); linarith) (by rw [o2]; exact htr.neg hS hS' hr hb.le hL)
    (by rw [e, o2]; exact hbar.neg (hw.data.gmoment hS)) (fun z hz => by
      rw [e] at hz
      have a1 := hright (-z) (by linarith)
      have a2 := o3 (-z)
      rw [neg_neg] at a2
      rw [a2]
      change _ < -w.bj (w.k + 1)
      linarith) (-y) (by rw [e]; linarith)
  rw [o3] at k
  change -w.aj (w.k + 1) < _ at k
  linarith

end RankData
end SGF
