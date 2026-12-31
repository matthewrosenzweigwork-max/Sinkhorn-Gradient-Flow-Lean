module
public import SinkhornGradientFlow.Violation.GoodRanks
public import SinkhornGradientFlow.Violation.Chain

/-! # The cross mean to the right of the chain

Manuscript, Appendix B, lines 14484–14542, (sc:minuslinear). The linear term comes from the mean over `[F₋(v_j), t]`, split at `v_j`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- (sc:goodranks) on `[v_j, s']`, in the form used below -/
theorem good_upto {A c₀ R : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 1 ≤ R) : ∃ κ C : ℝ, 0 < κ ∧ κ ≤ 1 ∧ 1 ≤ C ∧
    ∀ᶠ S in big, ∀ {h m L cs ss : ℝ} {Q : ℕ → PTwo ℝ} {ν : PTwo ℝ} {k J : ℕ} {uj vj aj bj : ℕ → ℝ},
      Chain S A c₀ Q ν h k J m L cs ss uj vj aj bj → ∀ j ≤ k, k ≤ j + J → ∀ s s' : ℝ, vj k ≤ s → s < 1 → |S.P.meas.quantile s - cs| ≤ R * L → |s' - s| ≤ κ * m →
        ∀ t ∈ Icc (vj j) s', t ∈ Ioo (0 : ℝ) 1 ∧ C⁻¹ * m ≤ S.mu t ∧ S.mu t ≤ C * m ∧ C⁻¹ * L ≤ S.L t ∧ S.L t ≤ C * L ∧ S.Interior (C ^ 2)⁻¹ t ∧
          C⁻¹ * L ≤ S.P.meas.quantile t - cs ∧ S.P.meas.quantile t - cs ≤ C * L ∧ t - vj j ≤ C * m := by
  obtain ⟨κ, C, hκ, hC, H⟩ := good_ranks hA hc hR
  have A0 : 0 < A := by linarith
  have C0 : 0 < C := by linarith
  refine ⟨min κ 1, C, by positivity, min_le_right _ _, hC, ?_⟩
  filter_upwards [big_valid, H] with S hS H h m L cs ss Q ν k J uj vj aj bj hch j h1 h2 s s' hs s1 hY hs' t ht
  have m0 := hch.m_pos hS A0
  have km : min κ 1 * m ≤ κ * m := by gcongr; exact min_le_left _ _
  have p : 0 < κ * m := by positivity
  have key : t ∈ Ioo (0 : ℝ) 1 ∧ C⁻¹ * m ≤ S.mu t ∧ S.mu t ≤ C * m ∧ C⁻¹ * L ≤ S.L t ∧ S.L t ≤ C * L ∧ C⁻¹ * m ≤ min t (1 - t) ∧
      C⁻¹ * L ≤ S.P.meas.quantile t - cs ∧ S.P.meas.quantile t - cs ≤ C * L ∧ t - vj j ≤ C * m := by
    rcases le_total t s with hts | hts
    · exact H Q ν h k J m L cs ss uj vj aj bj hch j h1 h2 s hs s1 hY t t (.inr ⟨ht.1, hts⟩) (by rw [sub_self, abs_zero]; exact p.le)
    · refine H Q ν h k J m L cs ss uj vj aj bj hch j h1 h2 s hs s1 hY s t (.inl rfl) ?_
      have := abs_le.1 (hs'.trans km)
      rw [abs_of_nonneg (by linarith)]; linarith [ht.2]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := key
  refine ⟨a1, a2, a3, a4, a5, ?_, a7⟩
  rw [Interior]
  refine le_trans ?_ a6
  calc _ ≤ (C ^ 2)⁻¹ * (C * m) := by gcongr
    _ = _ := by field_simp

/-- the lower end of a rank interval is below the mean -/
theorem quantile_le_mean {S : RankData} (hS : S.Valid) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hst : s < t) (ht : t ≤ 1) : S.P.meas.quantile s ≤ rankMean S.P.meas s t := by
  have k := hS.target.mean_sub_ge hs hst ht one_pos fun r _ => hS.target.density_le_one _
  have p : 0 ≤ (t - s) / (2 * 1) := div_nonneg (by linarith) (by norm_num)
  rw [hS.quantile_P hs.1 hs.2, hS.rankMean_P hs.1.le hst.le ht]
  gcongr
  · exact hS.tau_pos.le
  · linarith

/-- lines 14486–14542, second line of (sc:minuslinear), for every chain with (sc:test) -/
theorem minus_linear_means {A c₀ R R₀ : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 1 ≤ R) (hR₀ : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ κ κR C : ℝ, 0 < κ ∧ 0 < κR ∧ 0 < C ∧
    ∀ᶠ S in big, ∀ {h m L cs ss : ℝ} {Q : ℕ → PTwo ℝ} {ν : PTwo ℝ} {k J : ℕ} {uj vj aj bj : ℕ → ℝ}, (∀ j ≤ k, S.TestHigh R₀ P₂ (Q j).meas) →
      Chain S A c₀ Q ν h k J m L cs ss uj vj aj bj → ∀ j ≤ k, k ≤ j + J → ∀ s s' : ℝ, vj k ≤ s → s < 1 → |S.P.meas.quantile s - cs| ≤ R * L → |s' - s| ≤ κ * m →
        ∀ t ∈ Icc (vj j) s', S.A t ≤ 2 * S.P.meas.quantile t - cs - κR * L * ((t - vj j) / m) + C * L⁻¹ := by
  have A0 : 0 < A := by linarith
  obtain ⟨κ, C, hκ, -, hC, Hg⟩ := good_upto hA hc hR
  have C0 : 0 < C := by linarith
  obtain ⟨M, hM, Hm⟩ := chain_means hA hR₀ hP
  obtain ⟨D, κ₁, hD, hκ₁, -, Hi⟩ := interior_increment (α := (C ^ 2)⁻¹) (by positivity)
  have D0 : 0 < D := by linarith
  have c1 := one_le_cellConst
  set G := ((1 : ℕ) + 1) * (cellConst * (cellConst ^ (1 + 1)) ^ 2) with hG
  have G0 : 0 < G := by positivity
  set W := C + G * C with hW
  have W0 : 0 < W := by positivity
  refine ⟨κ, C⁻¹ / 2 / W, M + 2 * (D * A * C ^ 2), hκ, by positivity, by positivity, ?_⟩
  filter_upwards [big_cells, Hg, Hm, Hi, chain_large A0 (eventually_ge_atTop (1 + 2 * M * C + A * C / κ₁))] with S hS Hg Hm Hi hL h m L cs ss Q ν k J uj vj aj bj hQ hch j h1 h2 s s' hs s1 hY hs' t ht
  obtain ⟨hS, hcc⟩ := hS
  have big := hL hch
  have m0 := hch.m_pos hS A0
  have p1 : 0 < 2 * M * C := by positivity
  have p2 : 0 < A * C / κ₁ := by positivity
  have L1 : 1 ≤ L := by linarith
  have l0 : 0 < L := by linarith
  have good := Hg hch j h1 h2 s s' hs s1 hY hs'
  obtain ⟨tI, t1, t2, t3, t4, t5, t6, t7, t8⟩ := good t ht
  obtain ⟨vI, v1, v2, v3, v4, v5, v6, v7, -⟩ := good (vj j) ⟨le_rfl, ht.1.trans ht.2⟩
  obtain ⟨-, mv⟩ := Hm hQ hch j h1 h2
  obtain ⟨uI, vI', -⟩ := hch.rank_mem hS (by omega : j ≤ k + 1) h2
  have hn := hch.near j (by omega) h2
  have z20 : L ^ (-20 : ℤ) ≤ L⁻¹ := by rw [← zpow_neg_one]; exact zpow_le_zpow_right₀ L1 (by norm_num)
  have mv' := abs_le.1 (mv.trans (by gcongr : M * L ^ (-20 : ℤ) ≤ M * L⁻¹))
  have hn3 := hS.three_le
  have FmI := hS.g_Fm vI'
  have Fml : S.Fm (vj j) < vj j := hS.Fm_lt ⟨vI.1, vI'.2⟩
  -- the lower mean
  have low : cs + C⁻¹ / 2 / W * L * ((t - vj j) / m) - M * L⁻¹ ≤ S.Am t := by
    have Fmt : S.Fm (vj j) ≤ S.Fm t := hS.Fm_monotoneOn vI' (Ioo_subset_Icc_self tI) ht.1
    have k1 : rankMean S.P.meas (S.Fm (vj j)) t ≤ S.Am t :=
      hS.rankMean_mono FmI.1.1 (Fml.trans_le ht.1) (hS.Fm_lt ⟨tI.1, tI.2.le⟩) tI.2.le Fmt le_rfl
    refine le_trans ?_ k1
    rcases ht.1.eq_or_lt with e | hlt
    · rw [← e, sub_self, zero_div, mul_zero]
      change _ ≤ S.Am (vj j)
      linarith
    · have e := rankMean_extend S.P FmI.1.1 Fml hlt tI.2.le
      have k2 : vj j - S.Fm (vj j) ≤ G * C * m := by
        obtain ⟨S', hS', hr⟩ := hS.exists_reflection
        have nn := (hS'.near_F (s := 1 - vj j) ⟨by linarith [vI.2], by linarith [vI.1]⟩).neg hS' hS hr.symm
        rw [hS.F_neg hS' hr ⟨by linarith [vI.2], by linarith [vI.1]⟩, sub_sub_cancel, sub_sub_cancel] at nn
        have := hcc.near_mass_le hS nn
        rw [abs_sub_comm, ← hG] at this
        calc _ ≤ _ := (le_abs_self _).trans this
          _ ≤ G * (C * m) := by gcongr
          _ = _ := by ring
      have k3 : t - S.Fm (vj j) ≤ W * m := by rw [hW, add_mul]; linarith
      have k4 := quantile_le_mean hS vI hlt tI.2.le
      have amv : rankMean S.P.meas (S.Fm (vj j)) (vj j) = S.Am (vj j) := rfl
      rw [amv] at e
      have ml : M * L⁻¹ ≤ C⁻¹ * L / 2 := by
        have : 2 * M * C ≤ L * L := by nlinarith
        rw [← div_eq_mul_inv, div_le_iff₀ l0]
        calc M = C⁻¹ * (2 * M * C) / 2 := by field_simp
          _ ≤ C⁻¹ * (L * L) / 2 := by gcongr
          _ = _ := by ring
      have k5 : C⁻¹ * L / 2 ≤ rankMean S.P.meas (vj j) t - S.Am (vj j) := by linarith
      have q1 : 0 < t - S.Fm (vj j) := by linarith
      have q2 : 0 < t - vj j := by linarith
      have cL : 0 < C⁻¹ * L / 2 := by positivity
      have k6 : (t - vj j) * (C⁻¹ * L / 2) ≤ (W * m) * (rankMean S.P.meas (S.Fm (vj j)) t - S.Am (vj j)) := by
        have k7 : (t - vj j) * (C⁻¹ * L / 2) ≤ (t - S.Fm (vj j)) * (rankMean S.P.meas (S.Fm (vj j)) t - S.Am (vj j)) := by rw [e]; gcongr
        have k8 : 0 < rankMean S.P.meas (S.Fm (vj j)) t - S.Am (vj j) := pos_of_mul_pos_right ((by positivity : 0 < (t - vj j) * (C⁻¹ * L / 2)).trans_le k7) q1.le
        exact k7.trans (by gcongr)
      have k9 : C⁻¹ / 2 / W * L * ((t - vj j) / m) ≤ rankMean S.P.meas (S.Fm (vj j)) t - S.Am (vj j) := by
        rw [show C⁻¹ / 2 / W * L * ((t - vj j) / m) = (t - vj j) * (C⁻¹ * L / 2) / (W * m) by field_simp, div_le_iff₀ (by positivity)]
        linarith
      linarith
  -- (sc:balanced)
  have bal : S.A t ≤ 2 * S.P.meas.quantile t - S.Am t + 2 * (D * A * C ^ 2) * L⁻¹ := by
    have p : 0 < 2 * (D * A * C ^ 2) * L⁻¹ := by positivity
    obtain ⟨b1, -, b3⟩ := hS.balanced
    rcases le_or_gt (S.cut 1) t with hct | hct
    · rcases le_or_gt t (S.cut (S.n - 1)) with hct' | hct'
      · linarith [b1 t hct hct']
      · linarith [b3 t hct' tI.2]
    · have cI : S.cut 1 ∈ Ioo (0 : ℝ) 1 := ⟨hS.cut_pos one_pos (by omega), hS.cut_lt_one (by omega)⟩
      have F1 : S.cut 1 ≤ S.F (uj j) := by
        have := hS.F_monotoneOn (left_mem_Icc.2 zero_le_one) uI uI.1
        rwa [show S.F 0 = S.cut 1 by have := hS.F_cut (j := 0) (by omega); rwa [hS.cut_zero] at this] at this
      have d1 : S.cut 1 - t ≤ A * m * L⁻¹ := by
        have z60 : L ^ (-60 : ℤ) ≤ L⁻¹ := by rw [← zpow_neg_one]; exact zpow_le_zpow_right₀ L1 (by norm_num)
        have : A * m * L ^ (-60 : ℤ) ≤ A * m * L⁻¹ := by gcongr
        linarith [ht.1, le_abs_self (S.F (uj j) - vj j), abs_nonneg (S.Fm (vj j) - uj j)]
      have d2 : |S.cut 1 - t| ≤ A * m * L⁻¹ := by rwa [abs_of_pos (by linarith)]
      have mt := hS.mu_pos t
      have lt := hS.L_pos t
      have mC : m ≤ C * S.mu t := by rwa [inv_mul_le_iff₀ C0] at t1
      have d3 : |S.cut 1 - t| ≤ κ₁ * S.mu t := by
        refine d2.trans ?_
        have : A * C / κ₁ ≤ L := by linarith
        rw [div_le_iff₀ hκ₁] at this
        calc _ ≤ A * (C * S.mu t) * L⁻¹ := by gcongr
          _ = A * C * L⁻¹ * S.mu t := by ring
          _ ≤ _ := by gcongr; rw [← div_eq_mul_inv, div_le_iff₀ l0]; linarith
      obtain ⟨-, -, -, i1⟩ := Hi t t5 (S.cut 1) d3
      -- the error of the cut is a high power, here only its square is needed
      have d4 : |S.cut 1 - t| ≤ A * m * L ^ (-2 : ℤ) := by
        have z60 : L ^ (-60 : ℤ) ≤ L ^ (-2 : ℤ) := zpow_le_zpow_right₀ L1 (by norm_num)
        have : A * m * L ^ (-60 : ℤ) ≤ A * m * L ^ (-2 : ℤ) := by gcongr
        rw [abs_of_pos (by linarith)]
        linarith [ht.1, le_abs_self (S.F (uj j) - vj j), abs_nonneg (S.Fm (vj j) - uj j)]
      have i2 : S.P.meas.quantile (S.cut 1) - S.P.meas.quantile t ≤ D * A * C ^ 2 * L⁻¹ := by
        refine (le_abs_self _).trans (i1.trans ?_)
        have z2 : L ^ (-2 : ℤ) = L⁻¹ * L⁻¹ := by rw [← sq, inv_pow]; exact zpow_neg L 2
        calc _ ≤ D * (A * (C * S.mu t) * L ^ (-2 : ℤ) / S.mu t) * (C * L) := by gcongr; exact d4.trans (by gcongr)
          _ = _ := by rw [z2]; field_simp
      have a1 := hS.A_monotoneOn ⟨tI.1.le, tI.2⟩ ⟨cI.1.le, cI.2⟩ hct.le
      have a2 := hS.Am_monotoneOn ⟨tI.1, tI.2.le⟩ ⟨cI.1, cI.2.le⟩ hct.le
      have a3 := b1 (S.cut 1) le_rfl hS.ends_lt.le
      linarith
  rw [add_mul]
  linarith

/-- **l. 14484–14542, (sc:minuslinear)**, both lines, for `v_j ≤ t ≤ s'` with `s'` a perturbation of `s` -/
theorem minus_linear {A c₀ R R₀ : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 1 ≤ R) (hR₀ : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ κ κR C : ℝ, 0 < κ ∧ 0 < κR ∧ 0 < C ∧
    ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ),
      (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj → ∀ j ≤ k, k ≤ j + J →
        ∀ s s' : ℝ, vj k ≤ s → s < 1 → |S.P.meas.quantile s - cs| ≤ R * L → |s' - s| ≤ κ * m → ∀ t ∈ Icc (vj j) s',
          condMean unitCoeff (orbit ν q₀ h j) ν ((orbit ν q₀ h j).meas.quantile t) ≤ S.A t + C * L⁻¹ ∧
          S.A t ≤ 2 * S.P.meas.quantile t - cs - κR * L * ((t - vj j) / m) + C * L⁻¹ := by
  obtain ⟨κ, C, hκ, -, hC, Hg⟩ := good_upto hA hc hR
  obtain ⟨κ', κR, M, hκ', hκR, hM, Hm⟩ := minus_linear_means hA hc hR hR₀ hP
  obtain ⟨G, hG, Hb⟩ := cross_bound_high hR₀ (show 5 ≤ P₂ by omega)
  have A0 : 0 < A := by linarith
  have C0 : 0 < C := by linarith
  refine ⟨min κ κ', κR, G * C + M, by positivity, hκR, by positivity, fun a₀ C₀ ha => ?_⟩
  filter_upwards [big_valid, Hg, Hm, Hb a₀ C₀, interior_inRange ha C₀ (by positivity : 0 < (C ^ 2)⁻¹), chain_large A0 (eventually_ge_atTop 1)]
    with S hS Hg Hm Hb Hr hL Γ q₀ ν h hd k J m L cs ss uj vj aj bj hQ hch j h1 h2 s s' hs s1 hY hs' t ht
  have L1 := hL hch
  have l0 : 0 < L := by linarith
  have m0 := hch.m_pos hS A0
  obtain ⟨tI, -, -, t3, -, t5, -⟩ := Hg hch j h1 h2 s s' hs s1 hY (hs'.trans (by gcongr; exact min_le_left _ _)) t ht
  have hr := isRank_quantile (q := (orbit ν q₀ h j).meas) tI
  have k1 := (Hb _ ν (hQ j h1) (hd.close j) _ t hr (Hr _ ν (hd.close j) _ t hr t5)).1 tI.2
  have k2 := Hm hQ hch j h1 h2 s s' hs s1 hY (hs'.trans (by gcongr; exact min_le_right _ _)) t ht
  have k3 : G / S.L t ≤ G * C * L⁻¹ := by
    calc _ ≤ G / (C⁻¹ * L) := by gcongr
      _ = _ := by field_simp
  have p1 : 0 < M * L⁻¹ := by positivity
  have p2 : 0 < G * C * L⁻¹ := by positivity
  rw [add_mul]
  exact ⟨by linarith, by linarith⟩

end RankData
end SGF
