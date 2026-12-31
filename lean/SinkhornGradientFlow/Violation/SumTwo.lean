module
public import SinkhornGradientFlow.Violation.MinusLinear
public import SinkhornGradientFlow.Violation.PacketBounds

/-! # The contribution of the self displacement

Manuscript, Appendix B, lines 14549–14595, (sc:sumtwo). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- lines 14565–14577: the positive part of the self displacement comes from the positions to the left -/
theorem self_right : ∃ C : ℝ, 0 < C ∧ ∀ᶠ S in big, ∀ q : PTwo ℝ, S.Spread q.meas 3 → ∀ z s, IsRank q.meas z s → ∀ r M : ℝ, 0 ≤ r → 0 ≤ M →
    q.meas.real (Ico (z - r) z) ≤ M → factorSum q z * selfDisp q z ≤ C * √M + C * √(S.mu s) * Real.exp (-(r ^ 2 / 4)) := by
  obtain ⟨C₁, hC₁, h1⟩ := gauss_small_mass
  obtain ⟨C₂, hC₂, h2⟩ := factor_growth
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  filter_upwards [h2, big_valid] with S h2 hS q hq z s hz r M hr hM hm
  have g0 := factorSum_pos q z
  obtain ⟨i1, e1⟩ := selfDisp_eq q z
  have e2 : factorSum q z * selfDisp q z = ∫ y, (z - y) * wt z y ∂rowFactor q := by rw [e1]; field_simp
  set K := Ico (z - r) z with hK
  have mK : MeasurableSet K := measurableSet_Ico
  have iF := integrable_gauss q z
  set F : ℝ → ℝ := fun y => (1 + |z - y|) ^ 2 * wh z y with hF
  have F0 (y : ℝ) : 0 ≤ F y := by have := wh_pos z y; positivity
  have pt (y : ℝ) : (z - y) * wt z y ≤ K.indicator F y + Real.exp (-(r ^ 2 / 4)) * F y := by
    have w0 := wt_pos z y
    have wh1 : wh z y ≤ 1 := by rw [wh]; exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (z - y)])
    have k := abs_mul_wt_le z y
    have t3 : 0 ≤ Real.exp (-(r ^ 2 / 4)) * F y := mul_nonneg (Real.exp_pos _).le (F0 y)
    have t2 : 0 ≤ K.indicator F y := indicator_nonneg (fun y _ => F0 y) y
    change _ ≤ F y * wh z y at k
    have k' : (z - y) * wt z y ≤ F y * wh z y := (mul_le_mul_of_nonneg_right (le_abs_self _) w0.le).trans k
    rcases le_or_gt z y with h | h
    · have : (z - y) * wt z y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) w0.le
      linarith
    · by_cases hy : z - r ≤ y
      · have e : K.indicator F y = F y := indicator_of_mem (⟨hy, h⟩ : y ∈ K) F
        have : F y * wh z y ≤ F y := mul_le_of_le_one_right (F0 y) wh1
        rw [e]; linarith
      · have w : wh z y ≤ Real.exp (-(r ^ 2 / 4)) := by
          rw [wh]
          refine Real.exp_le_exp.2 ?_
          have := pow_le_pow_left₀ hr (by linarith [not_le.1 hy] : r ≤ z - y) 2
          linarith
        have := mul_le_mul_of_nonneg_left w (F0 y)
        linarith
  have i3 : Integrable (K.indicator F) (rowFactor q) := iF.indicator mK
  have i4 : Integrable (fun y => Real.exp (-(r ^ 2 / 4)) * F y) (rowFactor q) := iF.const_mul _
  have k1 := h1 q K M z mK hM fun j => (measureReal_mono inter_subset_right).trans hm
  have k2 := (h2 q hq z s hz z).2.1
  rw [sub_self, abs_zero, mul_zero, Real.exp_zero, mul_one] at k2
  have m0 := hS.mu_pos s
  have C20 : 0 < C₂ := by linarith
  rw [e2]
  calc _ ≤ ∫ y, (K.indicator F y + Real.exp (-(r ^ 2 / 4)) * F y) ∂rowFactor q := integral_mono i1 (i3.add i4) pt
    _ = ∫ y in K, F y ∂rowFactor q + Real.exp (-(r ^ 2 / 4)) * ∫ y, F y ∂rowFactor q := by
        rw [integral_add i3 i4, integral_const_mul, integral_indicator mK]
    _ ≤ C₁ * √M + Real.exp (-(r ^ 2 / 4)) * (C₂ * √(S.mu s)) := by gcongr
    _ ≤ _ := by
        have p1 : 0 ≤ C₂ * √M := by positivity
        have p2 : 0 ≤ C₁ * √(S.mu s) * Real.exp (-(r ^ 2 / 4)) := by positivity
        linarith

/-- **l. 14549–14578**: at the ranks where the cross mean is nearly as large as `A(t)`, the position is beyond `x_j + ρ₁ L / 2` and the positive part of the self
displacement is at most `C √((t - v_j)/m)` up to an exponentially small error -/
theorem self_plus {A c₀ R R₀ : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 1 ≤ R) (hR₀ : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ κ η ρ₁ c C : ℝ, 0 < κ ∧ 0 < η ∧ 0 < ρ₁ ∧ 0 < c ∧
    0 < C ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ),
      (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj → ∀ j ≤ k, k ≤ j + J →
        ∀ s s' : ℝ, vj k ≤ s → s < 1 → |S.P.meas.quantile s - cs| ≤ R * L → |s' - s| ≤ κ * m → ∀ t ∈ Icc (vj j) s',
          S.A t - η * S.L t ≤ condMean unitCoeff (orbit ν q₀ h j) ν ((orbit ν q₀ h j).meas.quantile t) →
            (orbit ν q₀ h j).meas.quantile ss + ρ₁ * L / 2 < (orbit ν q₀ h j).meas.quantile t ∧
            selfDisp (orbit ν q₀ h j) ((orbit ν q₀ h j).meas.quantile t) ≤ C * √((t - vj j) / m) + C * Real.exp (-(c * L ^ 2)) := by
  have A0 : 0 < A := by linarith
  obtain ⟨κ, C, hκ, -, hC, Hg⟩ := good_upto hA hc hR
  have C0 : 0 < C := by linarith
  obtain ⟨η, ϑ, D₀, hη, hϑ, hD₀, Hd⟩ := dense_right (α := (C ^ 2)⁻¹) (by positivity)
  obtain ⟨ρ₁, E, hρ, hE, Hb⟩ := buffer hA hc hR₀ hP
  obtain ⟨F, hF, Hf⟩ := factor_packet
  obtain ⟨T, hT, Ht⟩ := self_right
  have F0 : 0 < F := by linarith
  set g := ϑ / F * √C⁻¹ with hg
  have g0 : 0 < g := by positivity
  refine ⟨κ, η, ρ₁, ρ₁ ^ 2 / 64, T / g + T * √C / g, hκ, hη, hρ, by positivity, by positivity, fun a₀ C₀ ha => ?_⟩
  filter_upwards [big_valid, Hg, Hd a₀ C₀, Hb a₀ C₀ ha, Hf, Ht, interior_inRange ha C₀ (by positivity : 0 < (C ^ 2)⁻¹), spread_high hR₀ (show 2 ≤ P₂ by omega),
    chain_large A0 (eventually_ge_atTop (1 + D₀ * C + 2 * D₀ * C / ρ₁ + E * C / ϑ + 4 * A / ρ₁))]
    with S hS Hg Hd Hb Hf Ht Hr Hsp hL Γ q₀ ν h hd k J m L cs ss uj vj aj bj hQ hch j h1 h2 s s' hs s1 hY hs' t ht hcm
  have big := hL hch
  have m0 := hch.m_pos hS A0
  have q1 : 0 < D₀ * C := by positivity
  have q2 : 0 < 2 * D₀ * C / ρ₁ := by positivity
  have q3 : 0 < E * C / ϑ := by positivity
  have q4 : 0 < 4 * A / ρ₁ := by positivity
  have L1 : 1 ≤ L := by linarith
  have l0 : 0 < L := by linarith
  obtain ⟨tI, t1, t2, t3, t4, t5, -⟩ := Hg hch j h1 h2 s s' hs s1 hY hs' t ht
  have hbuf := Hb Γ q₀ ν h hd k J m L cs ss uj vj aj bj hQ hch j h1 h2
  have h1' : j ≤ k + 1 := by omega
  have hxm := x_mem A0 m0 hch j h1' h2
  obtain ⟨m1, m2⟩ := hch.mid j h1' h2
  obtain ⟨uI, vI, sI⟩ := hch.rank_mem hS h1' h2
  obtain ⟨r1, r2⟩ := hch.ranks j h1' h2
  have wd := hch.width j h1 h2
  have test := hQ j h1
  have close := hd.close j
  set q := orbit ν q₀ h j
  set x := q.meas.quantile ss
  set z := q.meas.quantile t with hz
  have dA : 0 < A⁻¹ * m := by positivity
  have hr : IsRank q.meas z t := isRank_quantile tI
  have mt := hS.mu_pos t
  have lt := hS.L_pos t
  have hsp := Hsp q.meas test
  have dens := (Hd q ν close z t hr t5 (Hr q ν close z t hr t5)).1 hcm
  have DL : D₀ / S.L t ≤ D₀ * C * L⁻¹ := by
    calc _ ≤ D₀ / (C⁻¹ * L) := by gcongr
      _ = _ := by field_simp
  have DL1 : D₀ * C * L⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_iff₀ l0]; linarith
  have DL2 : D₀ * C * L⁻¹ ≤ ρ₁ * L / 2 := by
    have : 2 * D₀ * C / ρ₁ ≤ L := by linarith
    rw [div_le_iff₀ hρ] at this
    rw [← div_eq_mul_inv, div_le_iff₀ l0]
    have : L * ρ₁ ≤ L * ρ₁ * L := le_mul_of_one_le_right (by positivity) L1
    linarith
  have DLp : 0 < D₀ / S.L t := by positivity
  have xz : x ≤ z := position_mono q sI tI (by linarith [ht.1])
  -- the position is beyond the buffer
  have beyond : x + ρ₁ * L / 2 < z := by
    by_contra hne
    push Not at hne
    have sub : Ioo t (t + ϑ * S.mu t) ⊆ {r ∈ Ioo (0 : ℝ) 1 | r ∉ Ioo (uj j) (vj j) ∧ |q.meas.quantile r - x| ≤ ρ₁ * L} := fun r hr => by
      have r3 : r ≤ q.meas.real (Iic (z + D₀ / S.L t)) := by linarith [hr.2]
      have r4 : r < 1 := by linarith [hr.2, measureReal_le_one (μ := q.meas) (s := Iic (z + D₀ / S.L t))]
      have rI : r ∈ Ioo (0 : ℝ) 1 := ⟨tI.1.trans hr.1, r4⟩
      have b1 := position_mono q tI rI hr.1.le
      have b2 := (isRank_Iic (z + D₀ / S.L t)).quantile_le r3 rI.1 r4
      exact ⟨rI, fun hu => absurd hu.2 (not_lt.2 (ht.1.trans hr.1.le)), by rw [abs_le]; constructor <;> linarith⟩
    have k1 := (measureReal_mono sub ((measure_mono (sep_subset _ _)).trans_lt (by simp)).ne).trans hbuf
    rw [Real.volume_real_Ioo_of_le (by linarith [mul_pos hϑ mt]), add_sub_cancel_left] at k1
    have z20 : L ^ (-20 : ℤ) ≤ L⁻¹ := by rw [← zpow_neg_one]; exact zpow_le_zpow_right₀ L1 (by norm_num)
    have k2 : ϑ * (C⁻¹ * m) ≤ E * m * L⁻¹ := by
      calc _ ≤ ϑ * S.mu t := by gcongr
        _ ≤ _ := k1
        _ ≤ _ := by gcongr
    have k3 : E * C < L * ϑ := by rw [← div_lt_iff₀ hϑ]; linarith
    have k4 : E * m * L⁻¹ < ϑ * (C⁻¹ * m) := by
      rw [← div_eq_mul_inv, div_lt_iff₀ l0]
      calc E * m = E * C * (C⁻¹ * m) := by field_simp
        _ < L * ϑ * (C⁻¹ * m) := by gcongr
        _ = _ := by ring
    linarith
  refine ⟨beyond, ?_⟩
  -- the factor at `z`
  have mass : ϑ * S.mu t ≤ q.meas.real (Icc z (z + D₀ / S.L t)) := dens.trans (ranks_le_mass hr.1 le_rfl)
  obtain ⟨-, f2⟩ := Hf q hsp z t hr z (z + D₀ / S.L t) ϑ ⟨le_rfl, by linarith⟩ (by linarith) hϑ.le mass
  have f3 := f2 z ⟨le_rfl, by linarith⟩
  have f4 : g * √m ≤ factorSum q z := by
    refine le_trans ?_ f3
    calc _ = ϑ / F * (√C⁻¹ * √m) := by rw [hg]; ring
      _ ≤ _ := by gcongr; rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt t1
  -- the positions to the left
  have Al : A * L ^ (-3 : ℤ) < ρ₁ * L / 4 := by
    have z3 : L ^ (-3 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ L1 (by norm_num)
    have : 4 * A / ρ₁ < L := by linarith
    rw [div_lt_iff₀ hρ] at this
    have : A * L ^ (-3 : ℤ) ≤ A * 1 := by gcongr
    linarith
  have t0 : 0 ≤ t - vj j := by linarith [ht.1]
  have left : q.meas.real (Ico (z - ρ₁ * L / 4) z) ≤ t - vj j := by
    have dis : Disjoint (Iic (bj j)) (Ico (z - ρ₁ * L / 4) z) := by
      rw [Set.disjoint_left]; intro y hy hy'
      have := mem_Iic.1 hy
      linarith [hy'.1, hxm.1]
    have u : Iic (bj j) ∪ Ico (z - ρ₁ * L / 4) z ⊆ Iio z := by
      rintro y (hy | hy)
      · have := mem_Iic.1 hy
        have p : 0 < ρ₁ * L := by positivity
        exact mem_Iio.2 (by linarith [hxm.1])
      · exact hy.2
    have := measureReal_mono (μ := q.meas) u
    rw [measureReal_union dis measurableSet_Ico] at this
    linarith [hr.1]
  have B := Ht q hsp z t hr (ρ₁ * L / 4) (t - vj j) (by positivity) t0 left
  have ex : Real.exp (-((ρ₁ * L / 4) ^ 2 / 4)) = Real.exp (-(ρ₁ ^ 2 / 64 * L ^ 2)) := by congr 1; ring
  rw [ex] at B
  set e := Real.exp (-(ρ₁ ^ 2 / 64 * L ^ 2))
  have e0 : 0 < e := Real.exp_pos _
  have sm : 0 < √m := Real.sqrt_pos.2 m0
  have h3 : √(S.mu t) ≤ √C * √m := by rw [← Real.sqrt_mul C0.le]; exact Real.sqrt_le_sqrt t2
  have h4 : √(t - vj j) = √((t - vj j) / m) * √m := by rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ m0.ne']
  have p1 : 0 ≤ T / g * √((t - vj j) / m) := by positivity
  have p2 : 0 ≤ T * √C / g * e := by positivity
  have h5 : factorSum q z * selfDisp q z ≤ (T / g * √((t - vj j) / m) + T * √C / g * e) * factorSum q z := by
    calc _ ≤ T * (√((t - vj j) / m) * √m) + T * (√C * √m) * e := by rw [← h4]; exact B.trans (by gcongr)
      _ = (T / g * √((t - vj j) / m) + T * √C / g * e) * (g * √m) := by field_simp
      _ ≤ _ := by gcongr
  have h6 : selfDisp q z ≤ T / g * √((t - vj j) / m) + T * √C / g * e := le_of_mul_le_mul_left (by linarith) (factorSum_pos q z)
  have p3 : 0 ≤ T * √C / g * √((t - vj j) / m) := by positivity
  have p4 : 0 ≤ T / g * e := by positivity
  linarith

/-- **l. 14579–14595, (sc:sumtwo)**, with its exceptional ranks -/
theorem sum_two {A c₀ R R₀ : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 1 ≤ R) (hR₀ : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ κ c C : ℝ, 0 < κ ∧ 0 < c ∧ 0 < C ∧
    ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ),
      (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj → ∀ j ≤ k, k ≤ j + J →
        ∀ s s' : ℝ, vj k ≤ s → s < 1 → |S.P.meas.quantile s - cs| ≤ R * L → |s' - s| ≤ κ * m →
          volume.real {t ∈ Icc (vj j) s' | 2 * S.P.meas.quantile t - cs + C * L⁻¹ <
            condMean unitCoeff (orbit ν q₀ h j) ν ((orbit ν q₀ h j).meas.quantile t) + selfDisp (orbit ν q₀ h j) ((orbit ν q₀ h j).meas.quantile t)} ≤
              C * m * Real.exp (-(c * L ^ 2)) := by
  have A0 : 0 < A := by linarith
  obtain ⟨κ, C, hκ, -, hC, Hg⟩ := good_upto hA hc hR
  have C0 : 0 < C := by linarith
  obtain ⟨κ₁, κR, M, hκ₁, hκR, hM, Hm⟩ := minus_linear hA hc hR hR₀ hP
  obtain ⟨κ₂, η, ρ₁, c, D, hκ₂, hη, hρ, hc', hD, Hs⟩ := self_plus hA hc hR hR₀ hP
  obtain ⟨T, hT, Ht⟩ := self_exceptions
  have iC : 0 < C⁻¹ := by positivity
  refine ⟨min κ (min κ₁ κ₂), (η * C⁻¹) ^ 2 / 4, 2 * M + D + D ^ 2 / (4 * κR) + 3 * T * C, by positivity, by positivity, by positivity, fun a₀ C₀ ha => ?_⟩
  filter_upwards [big_valid, Hg, Hm a₀ C₀ ha, Hs a₀ C₀ ha, Ht, spread_high hR₀ (show 2 ≤ P₂ by omega), chain_large A0 (eventually_ge_atTop 1), chain_large A0 (eventually_pow_exp 1 hc' one_pos)]
    with S hS Hg Hm Hs Ht Hsp hL hE Γ q₀ ν h hd k J m L cs ss uj vj aj bj hQ hch j h1 h2 s s' hs s1 hY hs'
  have L1 := hL hch
  have hE := hE hch
  have l0 : 0 < L := by linarith
  have m0 := hch.m_pos hS A0
  have b1 : min κ (min κ₁ κ₂) * m ≤ κ * m := by gcongr; exact min_le_left _ _
  have b2 : min κ (min κ₁ κ₂) * m ≤ κ₁ * m := by gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
  have b3 : min κ (min κ₁ κ₂) * m ≤ κ₂ * m := by gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
  have good := Hg hch j h1 h2 s s' hs s1 hY (hs'.trans b1)
  have lin := Hm Γ q₀ ν h hd k J m L cs ss uj vj aj bj hQ hch j h1 h2 s s' hs s1 hY (hs'.trans b2)
  have self := Hs Γ q₀ ν h hd k J m L cs ss uj vj aj bj hQ hch j h1 h2 s s' hs s1 hY (hs'.trans b3)
  set q := orbit ν q₀ h j
  set W := 2 * M + D + D ^ 2 / (4 * κR) + 3 * T * C with hW
  have W0 : 0 < W := by positivity
  set e := Real.exp (-((η * C⁻¹) ^ 2 / 4 * L ^ 2)) with he
  have e0 : 0 < e := Real.exp_pos _
  -- the exceptional ranks have a large self displacement
  have large : ∀ t ∈ Icc (vj j) s', 2 * S.P.meas.quantile t - cs + W * L⁻¹ < condMean unitCoeff q ν (q.meas.quantile t) + selfDisp q (q.meas.quantile t) →
      η * C⁻¹ * L ≤ |selfDisp q (q.meas.quantile t)| := fun t ht hbad => by
    obtain ⟨-, -, -, t3, -⟩ := good t ht
    obtain ⟨n1, n2⟩ := lin t ht
    by_contra hne
    push Not at hne
    have Bb := (le_abs_self _).trans hne.le
    have a0 : 0 ≤ (t - vj j) / m := div_nonneg (by linarith [ht.1]) m0.le
    set a := (t - vj j) / m
    have eL : η * C⁻¹ * L ≤ η * S.L t := by rw [mul_assoc]; gcongr
    have pW : (2 * M + D + D ^ 2 / (4 * κR)) * L⁻¹ ≤ W * L⁻¹ := by
      gcongr; have : 0 < 3 * T * C := by positivity
      linarith
    have p2 : 0 ≤ D * L⁻¹ := by positivity
    have p3 : 0 ≤ D ^ 2 / (4 * κR) * L⁻¹ := by positivity
    have p4 : 0 ≤ M * L⁻¹ := by positivity
    have p5 : 0 ≤ κR * L * a := by positivity
    have ew : (2 * M + D + D ^ 2 / (4 * κR)) * L⁻¹ = M * L⁻¹ + M * L⁻¹ + D * L⁻¹ + D ^ 2 / (4 * κR) * L⁻¹ := by ring
    rcases le_or_gt (S.A t - η * S.L t) (condMean unitCoeff q ν (q.meas.quantile t)) with h3 | h3
    · obtain ⟨-, k1⟩ := self t ht h3
      have k2 : D * √a ≤ κR * L * a + D ^ 2 / (4 * κR) * L⁻¹ := by
        have sq := Real.sq_sqrt a0
        have k3 : 0 ≤ κR * L * (√a - D / (2 * κR * L)) ^ 2 := by positivity
        have k4 : κR * L * (√a - D / (2 * κR * L)) ^ 2 = κR * L * √a ^ 2 - D * √a + D ^ 2 / (4 * κR) * L⁻¹ := by field_simp; ring
        rw [sq] at k4; linarith
      have k5 : D * Real.exp (-(c * L ^ 2)) ≤ D * L⁻¹ := by
        gcongr; rw [pow_one] at hE; rw [← one_div, le_div_iff₀ l0]; linarith
      linarith
    · linarith
  rcases le_or_gt s' (vj j) with hvs | hvs
  · have : {t ∈ Icc (vj j) s' | 2 * S.P.meas.quantile t - cs + W * L⁻¹ < condMean unitCoeff q ν (q.meas.quantile t) + selfDisp q (q.meas.quantile t)} ⊆ {vj j} :=
      fun t ht => mem_singleton_iff.2 (le_antisymm (ht.1.2.trans hvs) ht.1.1)
    refine (measureReal_mono this (by simp)).trans ?_
    rw [measureReal_def, Real.volume_singleton, ENNReal.toReal_zero]
    positivity
  · obtain ⟨vI, -, v2, -⟩ := good (vj j) ⟨le_rfl, hvs.le⟩
    obtain ⟨s'I, -, s2, -, -, -, -, -, s8⟩ := good s' ⟨hvs.le, le_rfl⟩
    have k1 := Ht q (Hsp q.meas (hQ j h1)) (vj j) s' (η * C⁻¹ * L) vI.1.le hvs s'I.2.le (by positivity)
    have fin : volume {u ∈ Ioo (vj j) s' | η * C⁻¹ * L ≤ |selfDisp q (q.meas.quantile u)|} ≠ ⊤ := ((measure_mono (sep_subset _ _)).trans_lt (by simp)).ne
    have sub : {t ∈ Icc (vj j) s' | 2 * S.P.meas.quantile t - cs + W * L⁻¹ < condMean unitCoeff q ν (q.meas.quantile t) + selfDisp q (q.meas.quantile t)} ⊆
        {u ∈ Ioo (vj j) s' | η * C⁻¹ * L ≤ |selfDisp q (q.meas.quantile u)|} ∪ {vj j, s'} := fun t ht => by
      by_cases hb : t = vj j ∨ t = s'
      · exact .inr hb
      · push Not at hb
        exact .inl ⟨⟨lt_of_le_of_ne ht.1.1 hb.1.symm, lt_of_le_of_ne ht.1.2 hb.2⟩, large t ht.1 ht.2⟩
    have two : volume ({vj j, s'} : Set ℝ) = 0 := (Set.toFinite _).measure_zero _
    refine (measureReal_mono sub ((measure_union_le _ _).trans_lt (by rw [two, add_zero]; exact fin.lt_top)).ne).trans ((measureReal_union_le _ _).trans ?_)
    rw [measureReal_def _ ({vj j, s'} : Set ℝ), two, ENNReal.toReal_zero, add_zero]
    refine k1.trans ?_
    have ee : Real.exp (-(η * C⁻¹ * L) ^ 2 / 4) = e := by rw [he]; congr 1; ring
    rw [ee]
    calc _ ≤ T * (C * m + C * m + C * m) * e := by gcongr
      _ = 3 * T * C * m * e := by ring
      _ ≤ _ := by
        gcongr
        have : 0 ≤ 2 * M + D + D ^ 2 / (4 * κR) := by positivity
        linarith

end RankData
end SGF
