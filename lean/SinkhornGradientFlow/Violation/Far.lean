module
public import SinkhornGradientFlow.Violation.FarLast

/-! # No return from the tail for the samples

Manuscript, Appendix B, lines 15053–15146. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- **l. 15053–15146, the ordinary case**: `P₀ = 2 H₁ + 100`. Admissibility at time `k` is used through (sc:terminal-ranks) -/
theorem far_ordinary {A c₀ c C R₀ κ₀ bₑ : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 1 ≤ C) (hR : 0 < R₀) (hκ : 0 < κ₀) (hb : 0 < bₑ) (hb2 : bₑ ≤ 2) {P₂ H₁ : ℕ}
    (hH : 43200 < H₁) (hP : H₁ + 100 < P₂) : ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ → firstTime S.τ ≤ w.k →
      w.m = S.mu (w.uj (w.k + 1)) → w.L = S.L (w.uj (w.k + 1)) → w.cs = S.A (w.uj (w.k + 1)) → w.uj (w.k + 1) < S.cut (S.n - 1) →
      0 < w.vj (w.k + 1) - S.F (w.uj (w.k + 1)) → w.vj (w.k + 1) - S.F (w.uj (w.k + 1)) ≤ A * w.m * Real.exp (-(c₀ * w.L ^ 2)) →
      S.TerminalRanks bₑ κ₀ H₁ w.q.meas → Barrier S.τ 1 (2 * H₁ + 100) w.q w.ν w.h → ∀ y : ℝ,
        (1 / S.τ ^ 10 ≤ y → w.bj (w.k + 1) < w.T y) ∧ (y ≤ -(1 / S.τ ^ 10) → w.T y < w.aj (w.k + 1)) := by
  intro a₀ C₀ ha
  have hP' : 43300 < P₂ := by omega
  have A0 : 0 < A := by linarith
  obtain ⟨ρ₁, E, hρ₁, hE, Hb⟩ := buffer_ordinary hA hc₀ hR hP'
  filter_upwards [big_valid, eventually_L (eventually_ge_atTop 5), Hb a₀ C₀ ha, right_mass (c := c) (C := C) (R₀ := R₀) hA hc₀ hP E hE a₀ C₀, left_mass (c := c) (C := C) (R₀ := R₀) hA hc₀ hP E hE a₀ C₀,
    far_right (c := c) (C := C) hA hc₀ hR hP' (half_pos hρ₁) (2 * H₁ + 100) a₀ C₀ ha, far_left (c := c) (C := C) hA hc₀ hR hP' (half_pos hρ₁) (2 * H₁ + 100) a₀ C₀ ha,
    last_right hA hc₀ hc hC hR hκ hb hH hP a₀ C₀ ha, last_left hA hc₀ hc hC hR hκ hb hH hP a₀ C₀ ha,
    change_eta (c := c) (C := C) (R₀ := R₀) (P₂ := P₂) hA hc₀ H₁ a₀ C₀, chain_large A0 (eventually_ge_atTop (1 + 2 * A / ρ₁))] with
    S hS h5 Hb Hr Hl Fr Fl Lr Ll Hc hL w hwS hw hk _ _ _ hu hv0 hv1 htr hbar y
  subst hwS
  have big := hL hw.chain
  have p : 0 < 2 * A / ρ₁ := by positivity
  have L1 : 1 ≤ w.L := by linarith
  have L0 : 0 < w.L := by linarith
  have h3 := hS.three_le
  have wd : w.bj w.k - w.aj w.k ≤ ρ₁ / 2 * w.L := by
    refine (hw.chain.width w.k le_rfl (by omega)).trans ?_
    have a1 : w.L ^ (-3 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ L1 (by norm_num)
    have a2 : A * w.L ^ (-3 : ℤ) ≤ A := mul_le_of_le_one_right A0.le a1
    have a3 : 2 * A / ρ₁ ≤ w.L := by linarith
    rw [div_le_iff₀ hρ₁] at a3; linarith
  have b := Hb w.Γ w.q₀ w.ν w.h hw.data w.k w.J w.m w.L w.cs w.ss w.uj w.vj w.aj w.bj hw.test hw.chain hu (by rw [abs_of_pos hv0]; exact hv1) w.k le_rfl (by omega)
  obtain ⟨b1, b2⟩ := buffer_masses hS hA hw b wd
  have R (h : w.vj (w.k + 1) ≤ 1 - 3 * ((1 - w.S.cut (w.S.n - 1)) * w.S.L 1 ^ (-(H₁ : ℤ)))) := Fr w rfl hw hk hbar ((Hr w rfl hw h).trans b1)
  have L (h : 3 * (w.S.cut 1 * w.S.L 0 ^ (-(H₁ : ℤ))) ≤ w.uj (w.k + 1)) := Fl w rfl hw hk hbar ((Hl w rfl hw h).trans b2)
  have z (s : ℝ) : 0 < w.S.L s ^ (-(H₁ : ℤ)) ∧ w.S.L s ^ (-(H₁ : ℤ)) ≤ 1 / 5 := by
    refine ⟨zpow_pos (hS.L_pos s) _, ?_⟩
    calc _ ≤ w.S.L s ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by linarith [h5 s]) (by omega)
      _ ≤ _ := by rw [zpow_neg_one, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) (h5 s)
  obtain ⟨⟨u0, u1⟩, -, -⟩ := hw.chain.rank_mem hS (le_refl (w.k + 1)) (by omega)
  have s1 := hS.cut_lt_one (show w.S.n - 1 < w.S.n by omega)
  have s0 := hS.cut_pos (show 0 < 1 by omega) (by omega)
  have gF := hS.g_F ⟨u0, u1⟩
  have F1 : w.S.cut 1 ≤ w.S.F (w.uj (w.k + 1)) := by
    rw [← hS.coordinate.strictMonoOn.le_iff_le (hS.cut_mem (by omega)) gF.1, hS.g_cut (by omega), gF.2]
    have a1 := hS.coordinate.strictMonoOn.monotoneOn (hS.cut_mem (show 0 ≤ w.S.n by omega)) ⟨u0, u1⟩ (by rw [hS.cut_zero]; exact u0)
    rw [hS.g_cut (by omega)] at a1
    have a2 : (3 : ℝ) ≤ w.S.n := by exact_mod_cast h3
    push_cast at a1 ⊢
    exact le_min (by linarith) (by linarith)
  by_cases h : w.vj (w.k + 1) ≤ 1 - 3 * ((1 - w.S.cut (w.S.n - 1)) * w.S.L 1 ^ (-(H₁ : ℤ)))
  · refine ⟨R h y, ?_⟩
    by_cases h' : 3 * (w.S.cut 1 * w.S.L 0 ^ (-(H₁ : ℤ))) ≤ w.uj (w.k + 1)
    · exact L h' y
    · exact Ll w rfl hw hk (by linarith) (not_le.1 h') htr hbar (R h) y
  · -- `v` is in the last cell, so `u` is not in the first one
    push Not at h
    have h' : 3 * (w.S.cut 1 * w.S.L 0 ^ (-(H₁ : ℤ))) ≤ w.uj (w.k + 1) := by
      have a0 : 3 * (w.S.cut 1 * w.S.L 0 ^ (-(H₁ : ℤ))) ≤ w.S.cut 1 := by
        have := mul_le_mul_of_nonneg_left (z 0).2 s0.le
        linarith
      by_contra hne
      push Not at hne
      have a1 : w.uj (w.k + 1) < w.S.cut 1 := hne.trans_le a0
      have F2 : w.S.F (w.uj (w.k + 1)) ≤ w.S.cut (w.S.n - 1) := by
        rw [← hS.coordinate.strictMonoOn.le_iff_le gF.1 (hS.cut_mem (by omega)), hS.g_cut (by omega), gF.2]
        have a2 := hS.coordinate.strictMonoOn ⟨u0, u1⟩ (hS.cut_mem (show 1 ≤ w.S.n by omega)) a1
        rw [hS.g_cut (by omega)] at a2
        have a3 : (3 : ℝ) ≤ w.S.n := by exact_mod_cast h3
        push_cast [Nat.cast_sub (show 1 ≤ w.S.n by omega)] at a2 ⊢
        exact (min_le_right _ _).trans (by linarith)
      have a3 := mul_le_mul_of_nonneg_left (z 1).2 (sub_pos.2 s1).le
      have a4 := (Hc w rfl hw (by linarith)).2.1
      linarith
    exact ⟨Lr w rfl hw hk hu h htr hbar (L h') y, L h' y⟩

/-- **l. 15082–15084 and 15099–15134, the terminal case**: on the right up to the level `A₀ = a_e + b_e κ₀ L_e` -/
theorem far_terminal {A c₀ c C : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 1 ≤ C) : ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ κ₀ : ℝ, 0 < κ₀ → κ₀ ≤ κ₁ → ∀ bₑ : ℝ, 1 ≤ bₑ → bₑ ≤ 2 →
    ∀ R₀ : ℝ, 0 < R₀ → ∀ P₂ H₁ : ℕ, 43200 < H₁ → H₁ + 100 < P₂ → ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ → firstTime S.τ ≤ w.k →
      w.Terminal bₑ κ₀ H₁ → S.TerminalRanks bₑ κ₀ H₁ w.q.meas → Barrier S.τ 1 (2 * H₁ + 100) w.q w.ν w.h → ∀ y : ℝ,
        (1 / S.τ ^ 10 ≤ y → w.top bₑ κ₀ < w.T y) ∧ (y ≤ -(1 / S.τ ^ 10) → w.T y < w.aj (w.k + 1)) := by
  obtain ⟨κ₁, _, hκ₁, _, Hw⟩ := wedge hA hc₀ hc hC
  obtain ⟨κ₂, hκ₂, Hi⟩ := long_inverse hA hc₀ hc hC
  refine ⟨min κ₁ κ₂, by positivity, fun κ₀ hκ hκ' bₑ hb1 hb2 R₀ hR P₂ H₁ hH hP a₀ C₀ ha => ?_⟩
  have hb : 0 < bₑ := by linarith
  have hP' : 43300 < P₂ := by omega
  have A0 : 0 < A := by linarith
  obtain ⟨ρ₁, E, hρ₁, hE, Hb⟩ := buffer hA hc₀ hR hP'
  filter_upwards [big_valid, eventually_L (eventually_ge_atTop 5), Hb a₀ C₀ ha, terminal_left_mass (c := c) (C := C) (R₀ := R₀) (P₂ := P₂) hA hc₀ (2 * H₁ + 100) (by omega) E hE a₀ C₀,
    far_left (c := c) (C := C) hA hc₀ hR hP' (half_pos hρ₁) (2 * H₁ + 100) a₀ C₀ ha, all_left hA hc₀ hc hC hR hP' a₀ C₀ ha, top_bound bₑ κ₀, eta_lower H₁,
    Hw κ₀ hκ (hκ'.trans (min_le_left _ _)) bₑ hb hb2 R₀ hR P₂ H₁ hH hP a₀ C₀ ha, Hi κ₀ hκ (hκ'.trans (min_le_right _ _)) bₑ hb hb2 R₀ hR P₂ H₁ hH hP a₀ C₀ ha,
    chain_large A0 (eventually_ge_atTop (1 + 2 * A / ρ₁)), ends_range (c := c) (C := C) hA hc₀ hR hP' a₀ C₀ ha, tendsto_inv_tau.eventually_ge_atTop 1] with
    S hS h5 Hb Hm Fl Al Ht He Hw Hi hL Hr hu w hwS hw hk hter htr hbar y
  subst hwS
  have big := hL hw.chain
  have p : 0 < 2 * A / ρ₁ := by positivity
  have L1 : 1 ≤ w.L := by linarith
  have L0 : 0 < w.L := by linarith
  have h3 := hS.three_le
  have wd : w.bj w.k - w.aj w.k ≤ ρ₁ / 2 * w.L := by
    refine (hw.chain.width w.k le_rfl (by omega)).trans ?_
    have a1 : w.L ^ (-3 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ L1 (by norm_num)
    have a2 : A * w.L ^ (-3 : ℤ) ≤ A := mul_le_of_le_one_right A0.le a1
    have a3 : 2 * A / ρ₁ ≤ w.L := by linarith
    rw [div_le_iff₀ hρ₁] at a3; linarith
  have b := Hb w.Γ w.q₀ w.ν w.h hw.data w.k w.J w.m w.L w.cs w.ss w.uj w.vj w.aj w.bj hw.test hw.chain w.k le_rfl (by omega)
  have hleft := Fl w rfl hw hk hbar ((Hm w rfl hw hter.rank.1).trans (buffer_masses hS hA hw b wd).2)
  refine ⟨fun hy => ?_, hleft y⟩
  refine (hbar (w.top bₑ κ₀) Ht).1 ?_ y hy
  by_contra hne
  push Not at hne
  obtain ⟨b', b1, b2, mono, im, len, -, r2⟩ := Hi w rfl hw hter
  obtain ⟨-, Hw⟩ := Hw w rfl hw hter
  obtain ⟨i1, i2, i3⟩ := hw.inside L0
  have hle := i2.trans b1
  have r1 := left_ranks hS hc L0 hw (Al w rfl hw hleft)
  rw [hter.rank.1] at r1
  have s1 := hS.cut_lt_one (show w.S.n - 1 < w.S.n by omega)
  have s0 := (hS.cut_mem (show w.S.n - 1 ≤ w.S.n by omega)).1
  have z0 : 0 < w.S.L 1 ^ (-(H₁ : ℤ)) := zpow_pos (hS.L_pos 1) _
  have z1 : w.S.L 1 ^ (-(H₁ : ℤ)) ≤ 1 / 5 := by
    calc _ ≤ w.S.L 1 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by linarith [h5 1]) (by omega)
      _ ≤ _ := by rw [zpow_neg_one, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) (h5 1)
  set σ := w.S.cut (w.S.n - 1) with hσ
  set η := (1 - σ) * w.S.L 1 ^ (-(H₁ : ℤ)) with hη
  have η0 : 0 < η := mul_pos (by linarith) z0
  have t2 : w.T b' = w.top bₑ κ₀ := by
    have m2 := (mono.mono (Icc_subset_Icc i1.le b2.le)).monotoneOn
    have a1 : w.T b' ∈ Icc (w.aj (w.k + 1)) (w.top bₑ κ₀) := im ▸ mem_image_of_mem _ (right_mem_Icc.2 hle)
    have a2 : w.top bₑ κ₀ ∈ w.T '' Icc (w.aj w.k) b' := im ▸ right_mem_Icc.2 (a1.1.trans a1.2)
    obtain ⟨z, hz, ez⟩ := a2
    exact le_antisymm a1.2 (by rw [← ez]; exact m2 hz (right_mem_Icc.2 hle) hz.2)
  have η1 : η < 1 := by
    have := mul_le_mul_of_nonneg_left z1 (sub_pos.2 s1).le
    linarith
  -- the mass to the right of `J⁺`
  have k1 : w.q.meas.real (Ioi b') ≤ 2 * η := by
    have sub : Ioi b' ⊆ w.T ⁻¹' Ioi (w.top bₑ κ₀) ∪ Ici (w.top bₑ κ₀) := fun z hz => by
      have hz : b' < z := hz
      by_cases h : w.top bₑ κ₀ < w.T z
      · exact .inl h
      refine .inr ?_
      rcases le_or_gt z (w.x + w.L⁻¹) with h1 | h1
      · have := mono ⟨by linarith, b2.le⟩ ⟨by linarith, h1⟩ hz
        exact absurd (t2 ▸ this) h
      · have h2 : ¬ w.Range z := fun hr => h (Hw z h1.le hr)
        rw [Cfg.Range, not_or, not_le] at h2
        have h4 : w.top bₑ κ₀ ≤ 1 / w.S.τ ^ 10 := by
          refine (abs_le.1 Ht).2.trans ?_
          have t0 := hS.tau_pos
          exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_of_le_one t0.le ((one_le_inv₀ t0).1 hu) (by norm_num))
        have h5 : 0 ≤ z := by
          have h6 := (Hr w rfl hw).2 (w.x + w.L⁻¹) (by rw [add_sub_cancel_left, abs_of_pos (inv_pos.2 L0)])
          have h7 := (abs_le.1 (h6.resolve_left h2.1)).1
          by_contra hn
          push Not at hn
          rw [abs_of_neg hn] at h2
          linarith [h2.2]
        rw [abs_of_nonneg h5] at h2
        exact h4.trans h2.2.le
    have a1 : w.q.meas.real (Ioi b') ≤ _ := (measureReal_mono sub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    have a2 : w.q.meas.real (w.T ⁻¹' Ioi (w.top bₑ κ₀)) = 1 - (orbit w.ν w.q₀ w.h (w.k + 1)).meas.real (Iic (w.top bₑ κ₀)) := by
      rw [← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic]
      change _ = (out w.q w.ν w.h).real _
      rw [out, step_eq_map, map_measureReal_apply (measurable_mapT _ _ _) measurableSet_Ioi]; rfl
    linarith
  have c2 : w.q.meas.real (Ioi b') = 1 - w.q.meas.real (Iic b') := by rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  obtain ⟨ω, -, w1, hd⟩ := ediam_quantile_le (q := w.q.meas) (u := σ) (v := 1 - 4 * η) r1 (by linarith) hle
  have k2 := terminal_mass w.q htr η0 η1 (by
    rw [← hσ, hd]
    refine ENNReal.ofReal_le_ofReal (w1.trans (len.trans ?_))
    gcongr
    exact (hS.L_pos 1).le)
  have k3 : η < w.q.meas.real (Ici (w.top bₑ κ₀)) := k2.trans_le (measureReal_mono Ioi_subset_Ici_self)
  linarith

end RankData
end SGF
