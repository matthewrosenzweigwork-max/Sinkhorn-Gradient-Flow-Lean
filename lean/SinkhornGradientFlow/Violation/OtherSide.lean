module
public import SinkhornGradientFlow.Violation.SumTwo

/-! # Rearranging the output

Manuscript, Appendix B, lines 14597–14631, (sc:otherside) and one step for the rearranged quantiles. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- **l. 14597–14610, (sc:otherside)**: the ranks below `v_j`, for `k - J ≤ j < k` -/
theorem other_side {A c₀ R R₀ : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 1 ≤ R) (hR₀ : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ),
      (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj → ∀ j < k, k ≤ j + J →
        ∀ s : ℝ, vj k ≤ s → s < 1 → |S.P.meas.quantile s - cs| ≤ R * L →
          volume.real {t ∈ Ioo 0 (vj j) | (orbit ν q₀ h (j + 1)).meas.quantile ss + h * (S.P.meas.quantile s - cs) <
            mapT (orbit ν q₀ h j) ν h ((orbit ν q₀ h j).meas.quantile t)} ≤ C * m * Real.exp (-(c * L ^ 2)) := by
  have A0 : 0 < A := by linarith
  obtain ⟨κ, C, hκ, hC, Hg⟩ := good_ranks hA hc hR
  have C0 : 0 < C := by linarith
  obtain ⟨g, D, hg, hD, Hp⟩ := packet_bounds hA hc hR₀ hP
  obtain ⟨c, T, hc', hT, Ht⟩ := spill
  refine ⟨c * (C⁻¹ / 2) ^ 2, T * A, by positivity, by positivity, fun a₀ C₀ ha => ?_⟩
  filter_upwards [big_valid, Hg, Hp a₀ C₀ ha, Ht a₀ C₀ R₀ ha hR₀ P₂ (by omega), chain_large A0 (eventually_ge_atTop (1 + 4 * (A + D) * C))]
    with S hS Hg Hp Ht hL Γ q₀ ν h hd k J m L cs ss uj vj aj bj hQ hch j h1 h2 s hs s1 hY
  have big := hL hch
  have hh := hd.step
  have m0 := hch.m_pos hS A0
  have p0 : 0 < 4 * (A + D) * C := by positivity
  have L1 : 1 ≤ L := by linarith
  have l0 : 0 < L := by linarith
  have h1' : j ≤ k + 1 := by omega
  obtain ⟨-, -, -, -, -, -, y1, -⟩ := Hg _ ν h k J m L cs ss uj vj aj bj hch j h1.le h2 s hs s1 hY s s (.inl rfl) (by rw [sub_self, abs_zero]; positivity)
  obtain ⟨-, -, pk⟩ := Hp Γ q₀ ν h hd k J m L cs ss uj vj aj bj hQ hch j h1.le h2
  have hx' := x_mem A0 m0 hch (j + 1) (by omega) (by omega)
  obtain ⟨r1, r2⟩ := hch.ranks j h1' h2
  have uv := (hch.pos hS h1' h2).2
  have mv := (hch.scales j h1' h2 _ (.inr rfl)).2.1
  have wd := hch.width (j + 1) (by omega) (by omega)
  obtain ⟨y, hy, ry⟩ := exists_position (hch.le j h1' h2) (r1.trans uv.le) r2
  have ty := hch.image j h1.le h2 ▸ mem_image_of_mem (mapT (orbit ν q₀ h j) ν h) hy
  have by' := abs_le.1 (pk y hy).2.1
  have z3 : L ^ (-3 : ℤ) ≤ L⁻¹ := by rw [← zpow_neg_one]; exact zpow_le_zpow_right₀ L1 (by norm_num)
  have w1 : A * L ^ (-3 : ℤ) ≤ A * L⁻¹ := by gcongr
  have w2 : D * L ^ (-3 : ℤ) ≤ D * L⁻¹ := by gcongr
  set Dd := (S.P.meas.quantile s - cs) / 2 with hDd
  have cL : 0 < C⁻¹ * L := by positivity
  have d1 : C⁻¹ / 2 * L ≤ Dd := by rw [hDd]; linarith
  have d0 : 0 < Dd := by linarith
  have small : (A + D) * L⁻¹ ≤ h * Dd := by
    have k1 : (A + D) * L⁻¹ ≤ 1 / 2 * (C⁻¹ / 2 * L) := by
      rw [← div_eq_mul_inv, div_le_iff₀ l0]
      have : 4 * (A + D) * C ≤ L * L := by nlinarith
      calc A + D = 1 / 2 * (C⁻¹ / 2) * (4 * (A + D) * C) := by field_simp; ring
        _ ≤ 1 / 2 * (C⁻¹ / 2) * (L * L) := by gcongr
        _ = _ := by ring
    exact k1.trans (mul_le_mul hh.1 d1 (by positivity) (by linarith [hh.1]))
  have hB : -(D * L⁻¹) ≤ h * selfDisp (orbit ν q₀ h j) y := by
    have a1 : -(D * L⁻¹) ≤ selfDisp (orbit ν q₀ h j) y := by linarith
    have a2 : 0 ≤ D * L⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left a1 (by linarith [hh.1] : 0 ≤ h), mul_le_of_le_one_left a2 hh.2]
  have Hy : mapH (orbit ν q₀ h j) ν h y ≤ (orbit ν q₀ h (j + 1)).meas.quantile ss + (A + D) * L⁻¹ := by
    have e : mapT (orbit ν q₀ h j) ν h y = mapH (orbit ν q₀ h j) ν h y + h * selfDisp (orbit ν q₀ h j) y := rfl
    rw [add_mul]
    linarith [ty.1, ty.2, hx'.1, hx'.2]
  have k := Ht (orbit ν q₀ h j) ν 1 (by norm_num) (.inr (hQ j h1.le)) (hd.close j) h ⟨by linarith [hh.1], hh.2⟩ y (vj j) Dd ry d0.le
  have fin : volume {t ∈ Ioo 0 (vj j) | mapH (orbit ν q₀ h j) ν h y + h * Dd ≤ mapT (orbit ν q₀ h j) ν h ((orbit ν q₀ h j).meas.quantile t)} ≠ ⊤ :=
    ((measure_mono (sep_subset _ _)).trans_lt (by simp)).ne
  have e2 : h * (S.P.meas.quantile s - cs) = h * Dd + h * Dd := by rw [hDd]; ring
  have sub : {t ∈ Ioo 0 (vj j) | (orbit ν q₀ h (j + 1)).meas.quantile ss + h * (S.P.meas.quantile s - cs) < mapT (orbit ν q₀ h j) ν h ((orbit ν q₀ h j).meas.quantile t)} ⊆
      {t ∈ Ioo 0 (vj j) | mapH (orbit ν q₀ h j) ν h y + h * Dd ≤ mapT (orbit ν q₀ h j) ν h ((orbit ν q₀ h j).meas.quantile t)} := fun t ht => ⟨ht.1, by
    have := ht.2; rw [e2] at this; linarith⟩
  refine (measureReal_mono sub fin).trans (((le_add_of_nonneg_right measureReal_nonneg).trans k).trans ?_)
  · calc _ ≤ T * (A * m) * Real.exp (-(c * (C⁻¹ / 2) ^ 2 * L ^ 2)) := by
          gcongr
          rw [neg_mul, neg_le_neg_iff]
          calc _ = c * (C⁻¹ / 2 * L) ^ 2 := by ring
            _ ≤ _ := by gcongr
      _ = _ := by ring

/-- lines 14623–14631: counting the labels below rank `s'` -/
theorem quantile_next_le {ν q₀ : PTwo ℝ} {h : ℝ} {j : ℕ} {r s₀ s' : ℝ} {B : Set ℝ} (h0 : 0 < s₀) (hs : s₀ ≤ s') (h1 : s' < 1) (hB : volume B ≠ ⊤) (hb : volume.real B ≤ s' - s₀)
    (cover : ∀ t ∈ Ioo 0 s', t ∉ B → mapT (orbit ν q₀ h j) ν h ((orbit ν q₀ h j).meas.quantile t) ≤ r) : (orbit ν q₀ h (j + 1)).meas.quantile s₀ ≤ r := by
  refine (isRank_Iic r).quantile_le ?_ h0 (hs.trans_lt h1)
  have e : (orbit ν q₀ h (j + 1)).meas = out (orbit ν q₀ h j) ν h := rfl
  rw [e, out_real _ _ _ measurableSet_Iic]
  have sub : Ioo 0 s' ⊆ {t ∈ Ioo 0 1 | mapT (orbit ν q₀ h j) ν h ((orbit ν q₀ h j).meas.quantile t) ∈ Iic r} ∪ B := fun t ht => by
    by_cases hb : t ∈ B
    · exact .inr hb
    · exact .inl ⟨⟨ht.1, ht.2.trans h1⟩, cover t ht hb⟩
  have fG : volume {t ∈ Ioo (0 : ℝ) 1 | mapT (orbit ν q₀ h j) ν h ((orbit ν q₀ h j).meas.quantile t) ∈ Iic r} < ⊤ := (measure_mono (sep_subset _ _)).trans_lt (by simp)
  have k1 := measureReal_mono sub ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨fG, hB.lt_top⟩)).ne
  rw [Real.volume_real_Ioo_of_le (h0.le.trans hs), sub_zero] at k1
  linarith [measureReal_union_le (μ := volume) {t ∈ Ioo (0 : ℝ) 1 | mapT (orbit ν q₀ h j) ν h ((orbit ν q₀ h j).meas.quantile t) ∈ Iic r} B]

/-- lines 14612–14617: the ranks `s + i δ` for `i ≤ J`, `δ = m e^{-c' L²}`: they stay below a small multiple of `m`, the target position moves by `O(1/L)`, and
`s + δ ≥ v_j` -/
theorem rank_steps {A c₀ R : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 1 ≤ R) : ∃ C : ℝ, 0 < C ∧ ∀ κ c' : ℝ, 0 < κ → 0 < c' → 2 * c' ≤ c₀ →
    ∀ᶠ S in big, ∀ {h m L cs ss : ℝ} {Q : ℕ → PTwo ℝ} {ν : PTwo ℝ} {k J : ℕ} {uj vj aj bj : ℕ → ℝ},
      Chain S A c₀ Q ν h k J m L cs ss uj vj aj bj → ∀ j ≤ k, k ≤ j + J → ∀ s : ℝ, vj k ≤ s → s < 1 → |S.P.meas.quantile s - cs| ≤ R * L →
        s ∈ Ioo (0 : ℝ) 1 ∧ 0 < S.P.meas.quantile s - cs ∧ vj j ≤ s + m * Real.exp (-(c' * L ^ 2)) ∧
        ∀ i ≤ J, |s + i * (m * Real.exp (-(c' * L ^ 2))) - s| ≤ κ * m ∧ s + i * (m * Real.exp (-(c' * L ^ 2))) ∈ Ioo (0 : ℝ) 1 ∧
          S.P.meas.quantile (s + i * (m * Real.exp (-(c' * L ^ 2)))) - S.P.meas.quantile s ≤ C * L⁻¹ := by
  have A0 : 0 < A := by linarith
  obtain ⟨κ₂, C, hκ₂, hC, H⟩ := good_ranks hA hc hR
  have C0 : 0 < C := by linarith
  obtain ⟨D, κ₃, hD, hκ₃, -, Hi⟩ := interior_increment (α := (C ^ 2)⁻¹) (by positivity)
  have D0 : 0 < D := by linarith
  refine ⟨D * C ^ 2, by positivity, fun κ c' hκ hc' hcc => ?_⟩
  set K := 1 + 1 / κ + C / κ₃ with hK
  have K0 : 0 < K := by positivity
  filter_upwards [big_valid, H, Hi, chain_large A0 (eventually_ge_atTop 1), chain_large A0 (eventually_exp hc' (by positivity : 0 < 1 / A)),
    chain_large A0 (eventually_pow_exp 3 hc' (by positivity : 0 < 1 / (40 * K)))] with S hS H Hi hL hE1 hE2 h m L cs ss Q ν k J uj vj aj bj hch j h1 h2 s hs s1 hY
  have L1 := hL hch
  have hE1 := hE1 hch
  have hE2 := hE2 hch
  have l0 : 0 < L := by linarith
  have m0 := hch.m_pos hS A0
  set e := Real.exp (-(c' * L ^ 2)) with he
  have e0 : 0 < e := Real.exp_pos _
  obtain ⟨sI, sm1, sm2, sl1, sl2, sin, y1, -⟩ := H _ ν h k J m L cs ss uj vj aj bj hch j h1 h2 s hs s1 hY s s (.inl rfl) (by rw [sub_self, abs_zero]; positivity)
  have ms := hS.mu_pos s
  have ls := hS.L_pos s
  have cy : 0 < C⁻¹ * L := by positivity
  have hint : S.Interior (C ^ 2)⁻¹ s := by
    rw [Interior]; refine le_trans ?_ sin
    calc _ ≤ (C ^ 2)⁻¹ * (C * m) := by gcongr
      _ = _ := by field_simp
  have mC : m ≤ C * S.mu s := by rwa [inv_mul_le_iff₀ C0] at sm1
  refine ⟨sI, by linarith, ?_, fun i hi => ?_⟩
  · have st := hch.stay j (by omega) h2 k (by omega) (by omega)
    have a1 := abs_nonneg (uj j - uj k)
    have a2 := le_abs_self (vj j - vj k)
    have r0 : Real.exp (-(c₀ * L ^ 2)) ≤ e * e := by
      rw [he, ← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      have : 2 * c' * L ^ 2 ≤ c₀ * L ^ 2 := by gcongr
      linarith
    have a3 : A * m * Real.exp (-(c₀ * L ^ 2)) ≤ m * e := by
      rw [le_div_iff₀ A0] at hE1
      calc _ ≤ A * m * (e * e) := by gcongr
        _ = m * e * (e * A) := by ring
        _ ≤ m * e * 1 := by gcongr
        _ = _ := mul_one _
    linarith
  · have Jl : (J : ℝ) ≤ 40 * L := by
      have k1 := hch.steps.2
      have k3 : Real.logb 2 L ≤ 2 * L := by
        have a1 := Real.log_two_gt_d9
        rw [Real.logb, div_le_iff₀ (by linarith)]
        have a2 := Real.log_le_sub_one_of_pos l0
        nlinarith
      linarith
    have iJ : (i : ℝ) ≤ J := by exact_mod_cast hi
    have i0 : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
    have mv0 : 0 ≤ i * (m * e) := by positivity
    have mv : i * (m * e) ≤ m * (K⁻¹ * (L⁻¹ * L⁻¹)) := by
      rw [le_div_iff₀ (by positivity)] at hE2
      have k1 : L * e ≤ (40 * K)⁻¹ * (L⁻¹ * L⁻¹) := by
        have : L ^ 3 * e * (40 * K) = L * e * (40 * K) * (L * L) := by ring
        rw [this] at hE2
        rw [← mul_inv, ← mul_inv, ← one_div, le_div_iff₀ (by positivity)]; linarith
      calc _ ≤ 40 * L * (m * e) := by gcongr; linarith
        _ = 40 * m * (L * e) := by ring
        _ ≤ 40 * m * ((40 * K)⁻¹ * (L⁻¹ * L⁻¹)) := by gcongr
        _ = _ := by field_simp
    have iL : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ L1
    have iL0 : 0 < L⁻¹ := by positivity
    have mv1 : i * (m * e) ≤ K⁻¹ * m := by
      refine mv.trans ?_
      have : L⁻¹ * L⁻¹ ≤ 1 := mul_le_one₀ iL iL0.le iL
      calc _ ≤ m * (K⁻¹ * 1) := by gcongr
        _ = _ := by ring
    have pk : 0 < 1 / κ := by positivity
    have pk3 : 0 < C / κ₃ := by positivity
    have K1 : K⁻¹ ≤ κ := inv_le_of_inv_le₀ hκ (by rw [← one_div]; linarith)
    have K3 : K⁻¹ ≤ κ₃ / C := inv_le_of_inv_le₀ (by positivity) (by rw [inv_div]; linarith)
    have iK : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    rw [add_sub_cancel_left, abs_of_nonneg mv0]
    obtain ⟨k0, -, -, k1⟩ := Hi s hint (s + i * (m * e)) (by
      rw [add_sub_cancel_left, abs_of_nonneg mv0]
      calc _ ≤ K⁻¹ * m := mv1
        _ ≤ κ₃ / C * (C * S.mu s) := by gcongr
        _ = _ := by field_simp)
    refine ⟨mv1.trans (by gcongr), k0, (le_abs_self _).trans (k1.trans ?_)⟩
    rw [add_sub_cancel_left, abs_of_nonneg mv0]
    have mv2 : i * (m * e) ≤ (C * S.mu s) * (1 * (L⁻¹ * L⁻¹)) := mv.trans (by gcongr)
    have mv3 : i * (m * e) / S.mu s ≤ (C * S.mu s) * (1 * (L⁻¹ * L⁻¹)) / S.mu s := div_le_div_of_nonneg_right mv2 ms.le
    calc _ ≤ D * ((C * S.mu s) * (1 * (L⁻¹ * L⁻¹)) / S.mu s) * (C * L) := mul_le_mul (mul_le_mul_of_nonneg_left mv3 D0.le) sl2 ls.le (by positivity)
      _ = _ := by field_simp

/-- **l. 14612–14631**: one step for the rearranged quantiles with `2 c' ≤ c₀`, at the ranks `s₀ = s + i δ`, `δ = m e^{-c' L²}`, `0 ≤ i < J` -/
theorem rearranged_step_rate {A c₀ R R₀ : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 1 ≤ R) (hR₀ : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ c' C : ℝ, 0 < c' ∧ 2 * c' ≤ c₀ ∧ 0 < C ∧
    ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ),
      (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj → ∀ j < k, k ≤ j + J →
        ∀ s : ℝ, vj k ≤ s → s < 1 → |S.P.meas.quantile s - cs| ≤ R * L → ∀ i < J, let δ := m * Real.exp (-(c' * L ^ 2)); let s₀ := s + i * δ
          (orbit ν q₀ h (j + 1)).meas.quantile s₀ - (orbit ν q₀ h (j + 1)).meas.quantile ss ≤
            (1 - h) * ((orbit ν q₀ h j).meas.quantile (s₀ + δ) - (orbit ν q₀ h j).meas.quantile ss) + 2 * h * (S.P.meas.quantile s - cs) + C * L⁻¹ := by
  have A0 : 0 < A := by linarith
  obtain ⟨κ₁, c₁, C₁, hκ₁, hc₁, hC₁, H1⟩ := sum_two hA hc hR hR₀ hP
  obtain ⟨c₂, C₂, hc₂, hC₂, H2⟩ := other_side hA hc hR hR₀ hP
  obtain ⟨C₃, hC₃, H3⟩ := recurrence hA hc hR₀ hP
  obtain ⟨C₄, hC₄, H4⟩ := rank_steps hA hc hR
  set c := min c₀ (min c₁ c₂) with hcd
  have c0 : 0 < c := by positivity
  refine ⟨c / 2, C₁ + C₃ + 2 * C₄, by positivity, by linarith [min_le_left c₀ (min c₁ c₂)], by positivity, fun a₀ C₀ ha => ?_⟩
  filter_upwards [big_valid, H1 a₀ C₀ ha, H2 a₀ C₀ ha, H3 a₀ C₀ ha, H4 κ₁ (c / 2) hκ₁ (by positivity) (by linarith [min_le_left c₀ (min c₁ c₂)]), chain_large A0 (eventually_ge_atTop 1),
    chain_large A0 (eventually_exp (by positivity : 0 < c / 2) (by positivity : 0 < 1 / (C₁ + C₂)))]
    with S hS H1 H2 H3 H4 hL hE1 Γ q₀ ν h hd k J m L cs ss uj vj aj bj hQ hch j h1 h2 s hs s1 hY i hi δ s₀
  have L1 := hL hch
  have hE1 := hE1 hch
  have hh := hd.step
  have l0 : 0 < L := by linarith
  have m0 := hch.m_pos hS A0
  have h1' : j ≤ k + 1 := by omega
  obtain ⟨sI, yp, vs, H4⟩ := H4 hch j h1.le h2 s hs s1 hY
  obtain ⟨hs2, s'I, Ys⟩ := H4 (i + 1) hi
  have ex1 := H1 Γ q₀ ν h hd k J m L cs ss uj vj aj bj hQ hch j h1.le h2 s _ hs s1 hY hs2
  have ex2 := H2 Γ q₀ ν h hd k J m L cs ss uj vj aj bj hQ hch j h1 h2 s hs s1 hY
  have rec' := abs_le.1 (H3 Γ q₀ ν h hd k J m L cs ss uj vj aj bj hQ hch j h1.le h2)
  obtain ⟨uI, vI, ssI⟩ := hch.rank_mem hS h1' h2
  have dA := (hch.pos hS h1' h2).1
  have sv := (hch.mid j h1' h2).2
  have δ0 : 0 < δ := mul_pos m0 (Real.exp_pos _)
  have es : s + ((i + 1 : ℕ) : ℝ) * (m * Real.exp (-(c / 2 * L ^ 2))) = s₀ + δ := by push_cast; change _ = s + i * δ + δ; ring
  rw [es] at s'I Ys ex1
  have i0 : 0 ≤ (i : ℝ) * δ := by positivity
  have s₀s : s ≤ s₀ := le_add_of_nonneg_right i0
  have vs' : vj j ≤ s₀ + δ := vs.trans (by linarith : _ ≤ s₀ + (m * Real.exp (-(c / 2 * L ^ 2))))
  have k4 : C₁ * m * Real.exp (-(c₁ * L ^ 2)) + C₂ * m * Real.exp (-(c₂ * L ^ 2)) ≤ δ := by
    have rate {c₃ : ℝ} (h3 : c ≤ c₃) : Real.exp (-(c₃ * L ^ 2)) ≤ Real.exp (-(c / 2 * L ^ 2)) * Real.exp (-(c / 2 * L ^ 2)) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      have : c * L ^ 2 ≤ c₃ * L ^ 2 := by gcongr
      linarith
    have r1 := rate ((min_le_right _ _).trans (min_le_left _ _) : c ≤ c₁)
    have r2 := rate ((min_le_right _ _).trans (min_le_right _ _) : c ≤ c₂)
    rw [le_div_iff₀ (by positivity)] at hE1
    change _ ≤ m * Real.exp (-(c / 2 * L ^ 2))
    set e := Real.exp (-(c / 2 * L ^ 2))
    have e0 : 0 < e := Real.exp_pos _
    calc _ ≤ C₁ * m * (e * e) + C₂ * m * (e * e) := by gcongr
      _ = m * e * (e * (C₁ + C₂)) := by ring
      _ ≤ m * e * 1 := by gcongr
      _ = _ := mul_one _
  have Xs := position_mono (orbit ν q₀ h j) ssI s'I (by linarith)
  clear_value δ s₀
  have fB1 := (measure_mono (μ := volume) (sep_subset (Icc (vj j) (s₀ + δ)) fun t => 2 * S.P.meas.quantile t - cs + C₁ * L⁻¹ <
    condMean unitCoeff (orbit ν q₀ h j) ν ((orbit ν q₀ h j).meas.quantile t) + selfDisp (orbit ν q₀ h j) ((orbit ν q₀ h j).meas.quantile t))).trans_lt (by simp : _ < ⊤)
  have fB2 := (measure_mono (μ := volume) (sep_subset (Ioo 0 (vj j)) fun t => (orbit ν q₀ h (j + 1)).meas.quantile ss + h * (S.P.meas.quantile s - cs) <
    mapT (orbit ν q₀ h j) ν h ((orbit ν q₀ h j).meas.quantile t))).trans_lt (by simp : _ < ⊤)
  have w1 : 0 ≤ C₁ * L⁻¹ := by positivity
  have w3 : 0 ≤ C₃ * L⁻¹ := by positivity
  have w4 : 0 ≤ C₄ * L⁻¹ := by positivity
  have h1h : 0 ≤ 1 - h := by linarith [hh.2]
  have h0 : 0 ≤ h := by linarith [hh.1]
  have p1 := mul_nonneg h1h (sub_nonneg.2 Xs)
  have p2 := mul_nonneg h0 yp.le
  rw [sub_le_iff_le_add]
  refine quantile_next_le (by linarith [sI.1]) (by linarith : s₀ ≤ s₀ + δ) s'I.2 ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨fB1, fB2⟩)).ne
    (((measureReal_union_le _ _).trans (add_le_add ex1 ex2)).trans (by linarith)) fun t ht hb => ?_
  have tI : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans s'I.2⟩
  have eW : (C₁ + C₃ + 2 * C₄) * L⁻¹ = C₁ * L⁻¹ + C₃ * L⁻¹ + 2 * (C₄ * L⁻¹) := by ring
  rw [eW]
  rcases lt_or_ge t (vj j) with htv | htv
  · have k1 : mapT (orbit ν q₀ h j) ν h ((orbit ν q₀ h j).meas.quantile t) ≤ (orbit ν q₀ h (j + 1)).meas.quantile ss + h * (S.P.meas.quantile s - cs) := by
      by_contra hne; exact hb (.inr ⟨⟨ht.1, htv⟩, not_le.1 hne⟩)
    linarith
  · have k1 : condMean unitCoeff (orbit ν q₀ h j) ν ((orbit ν q₀ h j).meas.quantile t) + selfDisp (orbit ν q₀ h j) ((orbit ν q₀ h j).meas.quantile t) ≤
        2 * S.P.meas.quantile t - cs + C₁ * L⁻¹ := by
      by_contra hne; exact hb (.inl ⟨⟨htv, ht.2.le⟩, not_le.1 hne⟩)
    have k2 : mapT (orbit ν q₀ h j) ν h ((orbit ν q₀ h j).meas.quantile t) = (1 - h) * (orbit ν q₀ h j).meas.quantile t +
        h * (condMean unitCoeff (orbit ν q₀ h j) ν ((orbit ν q₀ h j).meas.quantile t) + selfDisp (orbit ν q₀ h j) ((orbit ν q₀ h j).meas.quantile t)) := by
      rw [mapT_eq_self, selfDisp]; ring
    have k3 := mul_le_mul_of_nonneg_left (position_mono (orbit ν q₀ h j) tI s'I ht.2.le) h1h
    have k4 := position_mono S.P tI s'I ht.2.le
    have a1 := mul_le_mul_of_nonneg_left (k1.trans (by linarith : _ ≤ (2 * S.P.meas.quantile s - cs) + (2 * (C₄ * L⁻¹) + C₁ * L⁻¹))) h0
    have a2 : h * (2 * (C₄ * L⁻¹) + C₁ * L⁻¹) ≤ 2 * (C₄ * L⁻¹) + C₁ * L⁻¹ := mul_le_of_le_one_left (by positivity) hh.2
    rw [k2]
    linarith [rec'.1]

/-- **l. 14612–14631**: one step for the rearranged quantiles, at the ranks `s₀ = s + i δ`, `δ = m e^{-c' L²}`, `0 ≤ i < J` -/
theorem rearranged_step {A c₀ R R₀ : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 1 ≤ R) (hR₀ : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ c' C : ℝ, 0 < c' ∧ 0 < C ∧
    ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ),
      (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj → ∀ j < k, k ≤ j + J →
        ∀ s : ℝ, vj k ≤ s → s < 1 → |S.P.meas.quantile s - cs| ≤ R * L → ∀ i < J, let δ := m * Real.exp (-(c' * L ^ 2)); let s₀ := s + i * δ
          (orbit ν q₀ h (j + 1)).meas.quantile s₀ - (orbit ν q₀ h (j + 1)).meas.quantile ss ≤
            (1 - h) * ((orbit ν q₀ h j).meas.quantile (s₀ + δ) - (orbit ν q₀ h j).meas.quantile ss) + 2 * h * (S.P.meas.quantile s - cs) + C * L⁻¹ := by
  obtain ⟨c', C, h1, -, h2, h⟩ := rearranged_step_rate hA hc hR hR₀ hP
  exact ⟨c', C, h1, h2, h⟩

end RankData
end SGF
