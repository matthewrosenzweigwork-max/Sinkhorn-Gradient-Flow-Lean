module
public import SinkhornGradientFlow.Violation.ChainScales
public import SinkhornGradientFlow.Violation.SelfPacket
public import SinkhornGradientFlow.Violation.LowDense
public import SinkhornGradientFlow.Violation.Chain

/-! # The self displacement and the cross mean on the chain

Manuscript, Appendix B, lines 14362–14410: (sc:packetB), (sc:packetC), (sc:recurrence). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- the mass of an interval is at least the length of its ranks -/
theorem ranks_le_mass {q : Measure ℝ} [IsProbabilityMeasure q] {a b u v : ℝ} (h1 : q.real (Iio a) ≤ u) (h2 : v ≤ q.real (Iic b)) : v - u ≤ q.real (Icc a b) := by
  have : q.real (Iic b) ≤ q.real (Iio a) + q.real (Icc a b) := (measureReal_mono fun z hz => by
    rcases lt_or_ge z a with h | h
    · exact .inl h
    · exact .inr ⟨h, hz⟩).trans (measureReal_union_le _ _)
  linarith

/-- the mass of a set of positions is the length of its ranks -/
theorem mass_eq_ranks (q : Measure ℝ) [IsProbabilityMeasure q] {K : Set ℝ} (hK : MeasurableSet K) : q.real K = volume.real {t ∈ Ioo (0 : ℝ) 1 | q.quantile t ∈ K} := by
  have e : q K = volume {t ∈ Ioo (0 : ℝ) 1 | q.quantile t ∈ K} := by
    conv_lhs => rw [← Measure.map_quantile_volume_Ioo q]
    rw [Measure.map_apply (Measure.measurable_quantile q) hK, Measure.restrict_apply (Measure.measurable_quantile q hK), inter_comm]; rfl
  rw [measureReal_def, measureReal_def, e]

/-- **l. 14362–14404, (sc:packetB), (sc:packetC), and l. 14365–14367**: on `I_j` the self factor is at least `c √m`, the self displacement is `O(L^{-3})` and the cross mean is
`c_* + O(1/L)` -/
theorem packet_bounds {A c₀ R₀ : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ →
    ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ),
      (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj → ∀ j ≤ k, k ≤ j + J →
        c * m ≤ (orbit ν q₀ h j).meas.real (Icc (aj j) (bj j)) ∧ ENNReal.ofReal (c * √m) ≤ rowFactor (orbit ν q₀ h j) (Icc (aj j) (bj j)) ∧
        ∀ z ∈ Icc (aj j) (bj j), c * √m ≤ factorSum (orbit ν q₀ h j) z ∧ |selfDisp (orbit ν q₀ h j) z| ≤ C * L ^ (-3 : ℤ) ∧
          |condMean unitCoeff (orbit ν q₀ h j) ν z - cs| ≤ C * L⁻¹ := by
  have A0 : 0 < A := by linarith
  obtain ⟨B, hB, Hs⟩ := chain_scales hA hR hP
  have B0 : 0 < B := by linarith
  obtain ⟨M, hM, Hm⟩ := chain_means hA hR hP
  obtain ⟨F, hF, Hf⟩ := factor_packet
  obtain ⟨D, hD, Hd⟩ := self_packet
  obtain ⟨ρ₁, E, hρ, hE, Hb⟩ := buffer hA hc hR hP
  obtain ⟨G, hG, Hg⟩ := cross_bound_high hR (show 5 ≤ P₂ by omega)
  have F0 : 0 < F := by linarith
  set c := min A⁻¹ ((A * B)⁻¹ / F * √B⁻¹) with hcdef
  have c0 : 0 < c := by positivity
  set W := A + D * √E / c + D * √B / c with hW
  have W0 : 0 < W := by positivity
  set V := 2 * (A + 2 * A + 2 * W) with hV
  have V0 : 0 < V := by positivity
  refine ⟨c, W + (V + M + G * B), c0, by positivity, fun a₀ C₀ ha => ?_⟩
  have rr : 0 < ρ₁ ^ 2 / 16 := by positivity
  filter_upwards [big_valid, Hs, Hm, Hf, Hd, Hb a₀ C₀ ha, Hg a₀ C₀, spread_high hR (show 2 ≤ P₂ by omega), near_inRange ha C₀ (by positivity : 0 < B⁻¹ ^ 2),
    chain_large A0 (eventually_ge_atTop (2 * A + 1 + ρ₁⁻¹)), chain_large A0 (eventually_pow_exp 3 rr one_pos), eventually_range 1]
    with S hS Hs Hm Hf Hd Hb Hg Hsp Hr hL hE' hRa Γ q₀ ν h hd k J m L cs ss uj vj aj bj hQ hch j h1 h2
  have hh := hd.step
  have big := hL hch
  have hE' := hE' hch
  have m0 := hch.m_pos hS A0
  have h1' : j ≤ k + 1 := by omega
  obtain ⟨scal, hint, -⟩ := Hs hQ hch j h1 h2
  obtain ⟨m1, m2⟩ := hch.mid j h1' h2
  obtain ⟨uI, vI, sI⟩ := hch.rank_mem hS h1' h2
  have hxm := x_mem A0 m0 hch j h1' h2
  have ab := hch.le j h1' h2
  have hbuf := Hb Γ q₀ ν h hd k J m L cs ss uj vj aj bj hQ hch j h1 h2
  obtain ⟨r1, r2⟩ := hch.ranks j h1' h2
  have wd := hch.width j h1 h2
  have img := hch.image j h1 h2
  have test := hQ j h1
  have close := hd.close j
  have wd' : bj (j + 1) - aj (j + 1) ≤ A * L⁻¹ := by
    rcases h1.lt_or_eq with hlt | rfl
    · refine (hch.width (j + 1) (by omega) (by omega)).trans ?_
      gcongr
      rw [← zpow_neg_one]; refine zpow_le_zpow_right₀ ?_ (by norm_num)
      have : 0 < ρ₁⁻¹ := by positivity
      linarith
    · exact hch.last
  obtain ⟨mA, mB⟩ := Hm hQ hch j h1 h2
  set q := orbit ν q₀ h j
  set x := q.meas.quantile ss
  have hx : IsRank q.meas x ss := isRank_quantile sI
  have ir : 0 < ρ₁⁻¹ := by positivity
  have L1 : 1 ≤ L := by linarith
  have l0 : 0 < L := by linarith
  have iL : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ L1
  have dA : 0 < A⁻¹ * m := by positivity
  have ssI : ss ∈ Icc (uj j) (vj j) := ⟨by linarith, by linarith⟩
  obtain ⟨-, s1, s2, -, -⟩ := scal ss ssI
  have hsp := Hsp q.meas test
  have z3 : L ^ (-3 : ℤ) = L⁻¹ ^ 3 := by rw [inv_pow]; exact zpow_neg L 3
  have z20 : L ^ (-20 : ℤ) = L⁻¹ ^ 20 := by rw [inv_pow]; exact zpow_neg L 20
  rw [z3] at wd ⊢
  rw [z20] at hbuf mA mB
  set l := L⁻¹ with hl
  have lp : 0 < l := by positivity
  have l3 : l ^ 3 ≤ l := pow_le_of_le_one lp.le iL (by norm_num)
  have Al : A * l ≤ 1 / 2 := by rw [hl, ← div_eq_mul_inv, div_le_iff₀ l0]; linarith
  have w2 : bj j - aj j ≤ 1 / 2 := wd.trans ((by gcongr : A * l ^ 3 ≤ A * l).trans Al)
  -- the mass and the factor
  have mass : 2 * (A⁻¹ * m) ≤ q.meas.real (Icc (aj j) (bj j)) := by linarith [ranks_le_mass r1 r2]
  have mass' : (A * B)⁻¹ * S.mu ss ≤ q.meas.real (Icc (aj j) (bj j)) := by
    have : (A * B)⁻¹ * S.mu ss ≤ A⁻¹ * m := by
      calc _ ≤ (A * B)⁻¹ * (B * m) := by gcongr
        _ = _ := by field_simp
    linarith
  have sm : √B⁻¹ * √m ≤ √(S.mu ss) := by rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt s1
  have cs' : c * √m ≤ (A * B)⁻¹ / F * √(S.mu ss) := by
    calc c * √m ≤ (A * B)⁻¹ / F * √B⁻¹ * √m := by gcongr; exact min_le_right _ _
      _ = (A * B)⁻¹ / F * (√B⁻¹ * √m) := by ring
      _ ≤ _ := by gcongr
  obtain ⟨f1, f2⟩ := Hf q hsp x ss hx (aj j) (bj j) (A * B)⁻¹ hxm (by linarith) (by positivity) mass'
  have g1 : ∀ z ∈ Icc (aj j) (bj j), c * √m ≤ factorSum q z := fun z hz => cs'.trans (f2 z hz)
  -- the self displacement
  have hr1 : 1 ≤ ρ₁ * L := by
    have : ρ₁⁻¹ ≤ L := by linarith
    rwa [inv_le_iff_one_le_mul₀' hρ] at this
  have hK : q.meas.real (Icc (x - ρ₁ * L) (x + ρ₁ * L) \ Icc (aj j) (bj j)) ≤ E * m * l ^ 20 := by
    rw [mass_eq_ranks _ (measurableSet_Icc.diff measurableSet_Icc)]
    refine le_trans (measureReal_mono ?_ ((measure_mono (sep_subset _ _)).trans_lt (by simp)).ne) hbuf
    rintro t ⟨ht, ⟨t1, t2⟩, t3⟩
    refine ⟨ht, fun hu => t3 ⟨(isRank_Iio _).le_quantile (r1.trans_lt hu.1) ht.2, (isRank_Iic _).quantile_le (hu.2.le.trans r2) ht.1 ht.2⟩, ?_⟩
    rw [abs_le]; constructor <;> linarith
  have sB : ∀ z ∈ Icc (aj j) (bj j), |selfDisp q z| ≤ W * l ^ 3 := fun z hz => by
    have g0 := factorSum_pos q z
    have gl := g1 z hz
    have k1 := Hd q hsp x ss hx (aj j) (bj j) (ρ₁ * L) (E * m * l ^ 20) hxm w2 hr1 (by positivity) hK z hz
    have k2 : √(E * m * l ^ 20) ≤ √E * √m * l ^ 3 := by
      rw [show E * m * l ^ 20 = E * m * (l ^ 10) ^ 2 by ring, Real.sqrt_mul (by positivity), Real.sqrt_mul hE.le, Real.sqrt_sq (by positivity)]
      gcongr _ * ?_; exact pow_le_pow_of_le_one lp.le iL (by norm_num)
    have k3 : √(S.mu ss) ≤ √B * √m := by rw [← Real.sqrt_mul B0.le]; exact Real.sqrt_le_sqrt s2
    have k4 : Real.exp (-((ρ₁ * L) ^ 2 / 16)) ≤ l ^ 3 := by
      rw [hl, inv_pow, ← one_div, le_div_iff₀ (by positivity), show (ρ₁ * L) ^ 2 / 16 = ρ₁ ^ 2 / 16 * L ^ 2 by ring]
      linarith
    have k5 : D * √(E * m * l ^ 20) ≤ D * √E / c * l ^ 3 * factorSum q z := by
      calc _ ≤ D * (√E * √m * l ^ 3) := by gcongr
        _ = D * √E / c * l ^ 3 * (c * √m) := by field_simp
        _ ≤ _ := by gcongr
    have k6 : D * √(S.mu ss) * Real.exp (-((ρ₁ * L) ^ 2 / 16)) ≤ D * √B / c * l ^ 3 * factorSum q z := by
      calc _ ≤ D * (√B * √m) * l ^ 3 := by gcongr
        _ = D * √B / c * l ^ 3 * (c * √m) := by field_simp
        _ ≤ _ := by gcongr
    have k7 : (bj j - aj j) * factorSum q z ≤ A * l ^ 3 * factorSum q z := by gcongr
    refine le_of_mul_le_mul_left (k1.trans ?_) g0
    rw [hW]
    linarith [show factorSum q z * ((A + D * √E / c + D * √B / c) * l ^ 3) = A * l ^ 3 * factorSum q z + D * √E / c * l ^ 3 * factorSum q z + D * √B / c * l ^ 3 * factorSum q z by ring]
  -- the oscillation of the cross mean
  have osc : ∀ z ∈ Icc (aj j) (bj j), ∀ y ∈ Icc (aj j) (bj j), condMean unitCoeff q ν z ≤ condMean unitCoeff q ν y + V * l := fun z hz y hy => by
    have t1 : mapT q ν h z ∈ Icc (aj (j + 1)) (bj (j + 1)) := img ▸ mem_image_of_mem _ hz
    have t2 : mapT q ν h y ∈ Icc (aj (j + 1)) (bj (j + 1)) := img ▸ mem_image_of_mem _ hy
    have b1 := abs_le.1 (sB z hz)
    have b2 := abs_le.1 (sB y hy)
    have wl : W * l ^ 3 ≤ W * l := by gcongr
    have al : A * l ^ 3 ≤ A * l := by gcongr
    rw [mapT_eq_self] at t1 t2
    rw [selfDisp] at b1 b2
    by_contra hne
    rw [not_le] at hne
    have k1 : 1 / 2 * (V * l) ≤ h * (condMean unitCoeff q ν z - condMean unitCoeff q ν y) :=
      mul_le_mul hh.1 (by linarith) (by positivity) (by linarith [hh.1])
    have hpos : 0 < condMean unitCoeff q ν z - condMean unitCoeff q ν y := by
      have : 0 < V * l := by positivity
      linarith
    have k1' : 1 / 2 * (condMean unitCoeff q ν z - condMean unitCoeff q ν y) ≤ h * (condMean unitCoeff q ν z - condMean unitCoeff q ν y) := by gcongr; exact hh.1
    have k2 : h * (condMean unitCoeff q q z - condMean unitCoeff q q y) ≤ A * l + 2 * (W * l) := by
      have : condMean unitCoeff q q z - condMean unitCoeff q q y ≤ A * l + 2 * (W * l) := by linarith [hz.2, hy.1]
      refine (mul_le_mul_of_nonneg_left this (by linarith [hh.1])).trans (mul_le_of_le_one_left (by positivity) hh.2)
    have e : V * l = 2 * (A * l + 2 * (A * l) + 2 * (W * l)) := by rw [hV]; ring
    linarith [t1.2, t2.1, hz.1, hy.2]
  have hinR : ∀ y ∈ Icc (aj j) (bj j), InRange S ν y := fun y hy => Hr q ν close x ss hx hint y (by
    have := (hRa ss).2
    rw [abs_le]; constructor <;> linarith [hy.1, hy.2, hxm.1, hxm.2])
  have uv : uj j < vj j := by linarith
  have l20 : M * l ^ 20 ≤ M * l := by gcongr; exact pow_le_of_le_one lp.le iL (by norm_num)
  have lenB (t : ℝ) (ht : t ∈ Icc (uj j) (vj j)) : G / S.L t ≤ G * B * l := by
    obtain ⟨-, -, -, t3, -⟩ := scal t ht
    calc G / S.L t ≤ G / (B⁻¹ * L) := by gcongr
      _ = _ := by rw [hl]; field_simp
  obtain ⟨y, hy, ry⟩ := exists_position ab r1 (uv.le.trans r2)
  obtain ⟨y', hy', ry'⟩ := exists_position ab (r1.trans uv.le) r2
  have c1 := (Hg q ν test close y _ ry (hinR y hy)).1 (by linarith [vI.2])
  have c2 := (Hg q ν test close y' _ ry' (hinR y' hy')).2 (by linarith [uI.1])
  have g2 := lenB _ (left_mem_Icc.2 uv.le)
  have g3 := lenB _ (right_mem_Icc.2 uv.le)
  have a1 := abs_le.1 mA
  have a2 := abs_le.1 mB
  have Q0 : 0 < V + M + G * B := by positivity
  refine ⟨?_, (ENNReal.ofReal_le_ofReal cs').trans f1, fun z hz => ⟨g1 z hz, (sB z hz).trans (by gcongr; linarith), ?_⟩⟩
  · calc c * m ≤ A⁻¹ * m := by gcongr; exact min_le_left _ _
      _ ≤ _ := by linarith
  · have o1 := osc z hz y hy
    have o2 := osc y' hy' z hz
    have w0 : 0 < W * l := by positivity
    rw [show (W + (V + M + G * B)) * l = W * l + V * l + M * l + G * B * l by ring, abs_le]
    constructor <;> linarith

/-- **l. 14405–14410, (sc:recurrence)**, for `k - J ≤ j ≤ k` -/
theorem recurrence {A c₀ R₀ : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ C : ℝ, 0 < C ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ →
    ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ),
      (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj → ∀ j ≤ k, k ≤ j + J →
        |(orbit ν q₀ h (j + 1)).meas.quantile ss - (1 - h) * (orbit ν q₀ h j).meas.quantile ss - h * cs| ≤ C * L⁻¹ := by
  obtain ⟨c, C, hc', hC, H⟩ := packet_bounds hA hc hR hP
  have A0 : 0 < A := by linarith
  refine ⟨A + 2 * C, by positivity, fun a₀ C₀ ha => ?_⟩
  filter_upwards [big_valid, H a₀ C₀ ha, chain_large A0 (eventually_ge_atTop 1)] with S hS H hL Γ q₀ ν h hd k J m L cs ss uj vj aj bj hQ hch j h1 h2
  have hh := hd.step
  have L1 := hL hch
  have m0 := hch.m_pos hS A0
  have l0 : 0 < L := by linarith
  have hx := x_mem A0 m0 hch j (by omega) h2
  have hx' := x_mem A0 m0 hch (j + 1) (by omega) (by omega)
  obtain ⟨-, -, k⟩ := H Γ q₀ ν h hd k J m L cs ss uj vj aj bj hQ hch j h1 h2
  obtain ⟨-, b1, b2⟩ := k _ hx
  have t1 : mapT (orbit ν q₀ h j) ν h _ ∈ Icc (aj (j + 1)) (bj (j + 1)) := hch.image j h1 h2 ▸ mem_image_of_mem _ hx
  have z3 : L ^ (-3 : ℤ) ≤ L⁻¹ := by rw [← zpow_neg_one]; exact zpow_le_zpow_right₀ L1 (by norm_num)
  have wd : bj (j + 1) - aj (j + 1) ≤ A * L⁻¹ := by
    rcases h1.lt_or_eq with hlt | rfl
    · exact (hch.width (j + 1) (by omega) (by omega)).trans (by gcongr)
    · exact hch.last
  set x := (orbit ν q₀ h j).meas.quantile ss
  set x' := (orbit ν q₀ h (j + 1)).meas.quantile ss
  have b1' : |selfDisp (orbit ν q₀ h j) x| ≤ C * L⁻¹ := b1.trans (by gcongr)
  have e : mapT (orbit ν q₀ h j) ν h x - (1 - h) * x - h * cs = h * (condMean unitCoeff (orbit ν q₀ h j) ν x - cs + selfDisp (orbit ν q₀ h j) x) := by
    rw [mapT_eq_self, selfDisp]; ring
  have k1 : |mapT (orbit ν q₀ h j) ν h x - (1 - h) * x - h * cs| ≤ 2 * C * L⁻¹ := by
    rw [e, abs_mul, abs_of_nonneg (by linarith [hh.1] : 0 ≤ h)]
    refine (mul_le_of_le_one_left (abs_nonneg _) hh.2).trans ((abs_add_le _ _).trans ?_)
    linarith
  have k2 : |x' - mapT (orbit ν q₀ h j) ν h x| ≤ A * L⁻¹ := by
    rw [abs_le]; constructor <;> linarith [t1.1, t1.2, hx'.1, hx'.2]
  obtain ⟨c1, c2⟩ := abs_le.1 k1
  obtain ⟨c3, c4⟩ := abs_le.1 k2
  rw [add_mul, abs_le]; constructor <;> linarith

end RankData
end SGF
