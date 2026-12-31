module
public import SinkhornGradientFlow.Violation.FarMass

/-! # The mass outside the buffer

Manuscript, Appendix B, lines 15053–15084: the ordinary violations away from the last cell, and the left side of a terminal violation. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- (sc:buffer) read as lower bounds for the masses beyond `I_k ± ρ₁L/2` -/
theorem buffer_masses {w : Cfg} {A c₀ c C R₀ a₀ C₀ ρ₁ E : ℝ} {P₂ : ℕ} (hS : w.S.Valid) (hA : 1 ≤ A) (hw : w.Ok A c₀ c C R₀ P₂ a₀ C₀)
    (hb : volume.real {t ∈ Ioo 0 1 | t ∉ Ioo (w.uj w.k) (w.vj w.k) ∧ |w.q.meas.quantile t - w.xk| ≤ ρ₁ * w.L} ≤ E) (hwd : w.bj w.k - w.aj w.k ≤ ρ₁ / 2 * w.L) :
    1 - w.vj w.k - E ≤ w.q.meas.real (Ioi (w.bj w.k + ρ₁ / 2 * w.L)) ∧ w.uj w.k - E ≤ w.q.meas.real (Iio (w.aj w.k - ρ₁ / 2 * w.L)) := by
  have A0 : 0 < A := by linarith
  have m0 := hw.chain.m_pos hS A0
  obtain ⟨⟨u0, u1⟩, ⟨v0, v1⟩, hs⟩ := hw.chain.rank_mem hS (by omega : w.k ≤ w.k + 1) (by omega)
  obtain ⟨g1, g2⟩ := hw.chain.mid w.k (by omega) (by omega)
  have p : 0 < A⁻¹ * w.m := by positivity
  have hx := x_mem A0 m0 hw.chain w.k (by omega) (by omega)
  change w.xk ∈ _ at hx
  set B := {t ∈ Ioo (0 : ℝ) 1 | t ∉ Ioo (w.uj w.k) (w.vj w.k) ∧ |w.q.meas.quantile t - w.xk| ≤ ρ₁ * w.L} with hB
  have fB : volume B ≠ ⊤ := volume_sep_ne_top _ _ _
  have fin (K : Set ℝ) : volume {t ∈ Ioo (0 : ℝ) 1 | w.q.meas.quantile t ∈ K} ≠ ⊤ := volume_sep_ne_top _ _ _
  constructor
  · rw [mass_eq_ranks _ measurableSet_Ioi]
    set K := {t ∈ Ioo (0 : ℝ) 1 | w.q.meas.quantile t ∈ Ioi (w.bj w.k + ρ₁ / 2 * w.L)}
    have sub : Ioo (w.vj w.k) 1 ⊆ K ∪ B := fun t ht => by
      have t0 : t ∈ Ioo (0 : ℝ) 1 := ⟨v0.trans_lt ht.1, ht.2⟩
      by_cases h : w.bj w.k + ρ₁ / 2 * w.L < w.q.meas.quantile t
      · exact .inl ⟨t0, h⟩
      · have h1 : w.xk ≤ w.q.meas.quantile t := position_mono w.q hs t0 (by linarith [ht.1])
        refine .inr ⟨t0, fun h2 => absurd h2.2 (not_lt.2 ht.1.le), ?_⟩
        rw [abs_of_nonneg (by linarith)]
        linarith [hx.1, not_lt.1 h]
    have k := (measureReal_mono sub (measure_union_ne_top (fin _) fB)).trans (measureReal_union_le K B)
    rw [Real.volume_real_Ioo_of_le v1] at k
    linarith
  · rw [mass_eq_ranks _ measurableSet_Iio]
    set K := {t ∈ Ioo (0 : ℝ) 1 | w.q.meas.quantile t ∈ Iio (w.aj w.k - ρ₁ / 2 * w.L)}
    have sub : Ioo 0 (w.uj w.k) ⊆ K ∪ B := fun t ht => by
      have t0 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le u1⟩
      by_cases h : w.q.meas.quantile t < w.aj w.k - ρ₁ / 2 * w.L
      · exact .inl ⟨t0, h⟩
      · have h1 : w.q.meas.quantile t ≤ w.xk := position_mono w.q t0 hs (by linarith [ht.2])
        refine .inr ⟨t0, fun h2 => absurd h2.1 (not_lt.2 ht.2.le), ?_⟩
        rw [abs_of_nonpos (by linarith)]
        linarith [hx.2, not_lt.1 h]
    have k := (measureReal_mono sub (measure_union_ne_top (fin _) fB)).trans (measureReal_union_le K B)
    rw [Real.volume_real_Ioo_of_le u0, sub_zero] at k
    linarith

/-- lines 15059–15074: `1 - v_k - C m L^{1-P₂} ≥ τ^{P₀}` for `v ≤ 1 - 3 η_e` -/
theorem right_mass {A c₀ c C R₀ : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) {P₂ H₁ : ℕ} (hP : H₁ + 100 < P₂) (E : ℝ) (hE : 0 < E) (a₀ C₀ : ℝ) : ∀ᶠ S in big,
    ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ → w.vj (w.k + 1) ≤ 1 - 3 * ((1 - S.cut (S.n - 1)) * S.L 1 ^ (-(H₁ : ℤ))) →
      S.τ ^ (2 * H₁ + 100) ≤ 1 - w.vj w.k - E * w.m * w.L ^ (1 - (P₂ : ℤ)) := by
  have A0 : 0 < A := by linarith
  have G1 := one_le_cellConst
  set G := cellConst
  have G0 : 0 < G := by linarith
  obtain ⟨M, hM, N, hmv⟩ := exists_moving
  have M0 : 0 < M := by linarith
  set X := E + A with hX
  have X0 : 0 < X := by positivity
  filter_upwards [big_cells, eventually_of_large ⟨N, hmv⟩, mu_lower (2 * M * A ^ 2), eta_lower H₁, tendsto_inv_tau.eventually_ge_atTop 1,
    chain_large A0 ((exp_sq_large 1 P₂ hc₀).and (eventually_ge_atTop (1 + 2 * M * A * X + X * A * G * A ^ H₁)))] with S hc hmv hmu heta hu hL w hwS hw hv
  subst hwS
  obtain ⟨hS, hc⟩ := hc
  obtain ⟨g1, g2⟩ := hL hw.chain
  have h3 := hS.three_le
  have t0 := hS.tau_pos
  have t1 : w.S.τ ≤ 1 := (one_le_inv₀ t0).1 hu
  have m0 := hw.chain.m_pos hS A0
  have p1 : 0 < 2 * M * A * X := by positivity
  have p2 : 0 < X * A * G * A ^ H₁ := by positivity
  have L1 : 1 ≤ w.L := by linarith
  have L0 : 0 < w.L := by linarith
  have z0 : 0 < w.L ^ (1 - (P₂ : ℤ)) := zpow_pos L0 _
  -- the change of the ranks
  have k1 := hw.chain.stay w.k (by omega) (by omega) (w.k + 1) le_rfl (by omega)
  have k2 : w.vj w.k - w.vj (w.k + 1) ≤ A * w.m * Real.exp (-(c₀ * w.L ^ 2)) :=
    (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans k1)
  have k3 : Real.exp (-(c₀ * w.L ^ 2)) ≤ w.L ^ (1 - (P₂ : ℤ)) := by
    rw [one_mul] at g1
    calc _ ≤ (w.L ^ P₂)⁻¹ := by rw [Real.exp_neg]; exact inv_anti₀ (by positivity) g1
      _ = w.L ^ (-(P₂ : ℤ)) := by rw [zpow_neg, zpow_natCast]
      _ ≤ _ := zpow_le_zpow_right₀ L1 (by omega)
  have k4 : 1 - w.vj (w.k + 1) - X * w.m * w.L ^ (1 - (P₂ : ℤ)) ≤ 1 - w.vj w.k - E * w.m * w.L ^ (1 - (P₂ : ℤ)) := by
    have : A * w.m * Real.exp (-(c₀ * w.L ^ 2)) ≤ A * w.m * w.L ^ (1 - (P₂ : ℤ)) := by gcongr
    have e : X * w.m * w.L ^ (1 - (P₂ : ℤ)) = E * w.m * w.L ^ (1 - (P₂ : ℤ)) + A * w.m * w.L ^ (1 - (P₂ : ℤ)) := by rw [hX]; ring
    linarith
  refine le_trans ?_ k4
  obtain ⟨-, ⟨v0, v1⟩, -⟩ := hw.chain.rank_mem hS (le_refl (w.k + 1)) (by omega)
  obtain ⟨m1, m2, L2, -⟩ := hw.chain.scales (w.k + 1) le_rfl (by omega) _ (.inr rfl)
  set v := w.vj (w.k + 1) with hv'
  rw [inv_mul_le_iff₀ A0] at m1 L2
  rcases le_or_gt v (w.S.cut (w.S.n - 1)) with h | h
  · -- a full cell to the right of `v`
    have a1 := (hmv v v0 h).1.1
    have a2 := (hS.g_F ⟨v0, v1⟩).1.2
    rw [inv_mul_le_iff₀ M0] at a1
    have a3 : w.m ≤ A * M * (1 - v) := by
      calc _ ≤ A * (M * (w.S.F v - v)) := m1.trans (by gcongr)
        _ ≤ A * (M * (1 - v)) := by gcongr
        _ = _ := by ring
    have a4 : X * w.m * w.L ^ (1 - (P₂ : ℤ)) ≤ (2 * M * A)⁻¹ * w.m := by
      have b1 : w.L ^ (1 - (P₂ : ℤ)) ≤ w.L⁻¹ := by rw [← zpow_neg_one]; exact zpow_le_zpow_right₀ L1 (by omega)
      calc _ ≤ X * w.m * w.L⁻¹ := by gcongr
        _ = X * w.m / w.L := by rw [div_eq_mul_inv]
        _ ≤ _ := by
          rw [div_le_iff₀ L0]
          calc X * w.m = (2 * M * A)⁻¹ * w.m * (2 * M * A * X) := by field_simp
            _ ≤ _ := by gcongr; linarith
    have a5 : (2 * M * A)⁻¹ * w.m ≤ (1 - v) / 2 := by
      calc _ ≤ (2 * M * A)⁻¹ * (A * M * (1 - v)) := by gcongr
        _ = _ := by field_simp
    have a6 : w.S.τ ^ 4 ≤ (2 * M * A)⁻¹ * w.m := by
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
      have b1 := (hmu v).trans m2
      refine le_of_mul_le_mul_left ?_ A0
      calc _ = 2 * M * A ^ 2 * w.S.τ ^ 4 := by ring
        _ ≤ _ := b1
    have a7 : w.S.τ ^ (2 * H₁ + 100) ≤ w.S.τ ^ 4 := pow_le_pow_of_le_one t0.le t1 (by omega)
    linarith
  · obtain ⟨b1, b2⟩ := hS.scales_last h.le
    rw [b1] at m1 m2
    rw [b2] at L2
    have hL2 := (hw.chain.scales (w.k + 1) le_rfl (by omega) _ (.inr rfl)).2.2.2
    rw [← hv', b2] at hL2
    have l1 := hS.L_pos 1
    have e : w.S.n - 1 + 1 = w.S.n := by omega
    have a1 := (hc.mass (w.S.n - 1) (by omega) 1 ⟨(hS.cut_lt_one (by omega)).le, by rw [e, hS.cut_n]⟩).1
    rw [e, hS.cut_n, inv_mul_le_iff₀ G0] at a1
    set σ := 1 - w.S.cut (w.S.n - 1) with hσ
    have σ0 : 0 < σ := by have := hS.cut_lt_one (show w.S.n - 1 < w.S.n by omega); linarith
    have a2 : w.L ^ (-(H₁ : ℤ)) ≤ A ^ H₁ * w.S.L 1 ^ (-(H₁ : ℤ)) := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, inv_le_iff_one_le_mul₀ (by positivity)]
      calc 1 = w.S.L 1 ^ H₁ * (w.S.L 1 ^ H₁)⁻¹ := by field_simp
        _ ≤ (A * w.L) ^ H₁ * (w.S.L 1 ^ H₁)⁻¹ := by gcongr
        _ = _ := by rw [mul_pow]; ring
    have a3 : w.L ^ (1 - (P₂ : ℤ)) ≤ w.L ^ (-(H₁ : ℤ)) * w.L⁻¹ := by
      rw [← zpow_neg_one, ← zpow_add₀ L0.ne']; exact zpow_le_zpow_right₀ L1 (by omega)
    have a4 : X * w.m * w.L ^ (1 - (P₂ : ℤ)) ≤ σ * w.S.L 1 ^ (-(H₁ : ℤ)) := by
      calc _ ≤ X * (A * (G * σ)) * (A ^ H₁ * w.S.L 1 ^ (-(H₁ : ℤ)) * w.L⁻¹) := by
            gcongr
            · exact m1.trans (by gcongr)
            · exact a3.trans (by gcongr)
        _ = X * A * G * A ^ H₁ / w.L * (σ * w.S.L 1 ^ (-(H₁ : ℤ))) := by rw [div_eq_mul_inv]; ring
        _ ≤ 1 * (σ * w.S.L 1 ^ (-(H₁ : ℤ))) := by
            gcongr
            rw [div_le_one L0]; linarith
        _ = _ := one_mul _
    linarith [mul_pos σ0 (zpow_pos l1 (-(H₁ : ℤ)))]

/-- the same on the left, by reflection -/
theorem left_mass {A c₀ c C R₀ : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) {P₂ H₁ : ℕ} (hP : H₁ + 100 < P₂) (E : ℝ) (hE : 0 < E) (a₀ C₀ : ℝ) : ∀ᶠ S in big,
    ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ → 3 * (S.cut 1 * S.L 0 ^ (-(H₁ : ℤ))) ≤ w.uj (w.k + 1) →
      S.τ ^ (2 * H₁ + 100) ≤ w.uj w.k - E * w.m * w.L ^ (1 - (P₂ : ℤ)) := by
  filter_upwards [big_reflect_pair (right_mass (c := c) (C := C) (R₀ := R₀) hA hc₀ hP E hE a₀ C₀)] with S H w hwS hw hu
  obtain ⟨hS, S', hS', hr, H⟩ := H
  subst hwS
  have h3 := hS.three_le
  obtain ⟨o1, -⟩ := ok_neg hS hS' hr hw
  have en : S'.n = w.S.n := hr.1
  have e1 : S'.cut (S'.n - 1) = 1 - w.S.cut 1 := by rw [hS.cut_neg hS' hr (by omega), en]; congr 2; omega
  have e2 : S'.L 1 = w.S.L 0 := by rw [hS.L_neg hS' hr 1, sub_self]
  have k := H (w.neg S') rfl o1 (by
    rw [e1, e2, sub_sub_cancel]
    change 1 - w.uj (w.k + 1) ≤ _
    linarith)
  rw [hr.2.1] at k
  change _ ≤ 1 - (1 - w.uj w.k) - E * w.m * w.L ^ (1 - (P₂ : ℤ)) at k
  linarith

/-- lines 15082–15084: the left side of a violation in the last cell -/
theorem terminal_left_mass {A c₀ c C R₀ : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) {P₂ : ℕ} (P₀ : ℕ) (hP₀ : 4 ≤ P₀) (E : ℝ) (hE : 0 < E) (a₀ C₀ : ℝ) : ∀ᶠ S in big,
    ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ → w.uj (w.k + 1) = S.cut (S.n - 1) → S.τ ^ P₀ ≤ w.uj w.k - E * w.m * w.L ^ (-20 : ℤ) := by
  have A0 : 0 < A := by linarith
  have G1 := one_le_cellConst
  set G := cellConst
  have G0 : 0 < G := by linarith
  set X := E + A with hX
  have X0 : 0 < X := by positivity
  filter_upwards [big_cells, mu_lower (2 * G * A ^ 2), tendsto_inv_tau.eventually_ge_atTop 1,
    chain_large A0 ((exp_sq_large 1 20 hc₀).and (eventually_ge_atTop (1 + 2 * G * A * X)))] with S hc hmu hu hL w hwS hw hv
  subst hwS
  obtain ⟨hS, hc⟩ := hc
  obtain ⟨g1, g2⟩ := hL hw.chain
  have h3 := hS.three_le
  have t0 := hS.tau_pos
  have t1 : w.S.τ ≤ 1 := (one_le_inv₀ t0).1 hu
  have m0 := hw.chain.m_pos hS A0
  have p1 : 0 < 2 * G * A * X := by positivity
  have L1 : 1 ≤ w.L := by linarith
  have L0 : 0 < w.L := by linarith
  have k1 := hw.chain.stay w.k (by omega) (by omega) (w.k + 1) le_rfl (by omega)
  have k2 := (abs_le.1 ((le_add_of_nonneg_right (abs_nonneg _)).trans k1)).1
  have k3 : Real.exp (-(c₀ * w.L ^ 2)) ≤ w.L ^ (-20 : ℤ) := by
    rw [one_mul] at g1
    calc _ ≤ (w.L ^ 20)⁻¹ := by rw [Real.exp_neg]; exact inv_anti₀ (by positivity) g1
      _ = _ := by rw [zpow_neg]; norm_cast
  have k4 : A * w.m * Real.exp (-(c₀ * w.L ^ 2)) ≤ A * w.m * w.L ^ (-20 : ℤ) := by gcongr
  obtain ⟨m1, m2, -⟩ := hw.chain.scales (w.k + 1) le_rfl (by omega) _ (.inl rfl)
  rw [hv] at m1 m2 k2
  rw [inv_mul_le_iff₀ A0] at m1
  have e : w.S.n - 2 + 1 = w.S.n - 1 := by omega
  have a1 := (hc.mass (w.S.n - 2) (by omega) (w.S.cut (w.S.n - 1)) ⟨hS.cut_mono (by omega) (by omega), by rw [e]⟩).1
  rw [e, inv_mul_le_iff₀ G0] at a1
  have a2 := (hS.cut_mem (show w.S.n - 2 ≤ w.S.n by omega)).1
  set σ := w.S.cut (w.S.n - 1)
  have a3 : (G * A)⁻¹ * w.m ≤ σ := by
    rw [inv_mul_le_iff₀ (by positivity)]
    calc _ ≤ A * (G * σ) := m1.trans (by gcongr; exact a1.trans (by gcongr; linarith))
      _ = _ := by ring
  have a4 : X * w.m * w.L ^ (-20 : ℤ) ≤ (2 * G * A)⁻¹ * w.m := by
    have b1 : w.L ^ (-20 : ℤ) ≤ w.L⁻¹ := by rw [← zpow_neg_one]; exact zpow_le_zpow_right₀ L1 (by norm_num)
    calc _ ≤ X * w.m * w.L⁻¹ := by gcongr
      _ = X * w.m / w.L := by rw [div_eq_mul_inv]
      _ ≤ _ := by
        rw [div_le_iff₀ L0]
        calc X * w.m = (2 * G * A)⁻¹ * w.m * (2 * G * A * X) := by field_simp
          _ ≤ _ := by gcongr; linarith
  have a5 : (G * A)⁻¹ * w.m = 2 * ((2 * G * A)⁻¹ * w.m) := by field_simp
  have a6 : w.S.τ ^ 4 ≤ (2 * G * A)⁻¹ * w.m := by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left ?_ A0
    calc _ = 2 * G * A ^ 2 * w.S.τ ^ 4 := by ring
      _ ≤ _ := (hmu _).trans m2
  have a7 : w.S.τ ^ P₀ ≤ w.S.τ ^ 4 := pow_le_pow_of_le_one t0.le t1 hP₀
  have e' : X * w.m * w.L ^ (-20 : ℤ) = E * w.m * w.L ^ (-20 : ℤ) + A * w.m * w.L ^ (-20 : ℤ) := by rw [hX]; ring
  linarith

end RankData
end SGF
