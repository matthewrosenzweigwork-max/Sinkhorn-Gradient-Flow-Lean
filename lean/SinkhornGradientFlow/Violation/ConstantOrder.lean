module
public import SinkhornGradientFlow.Violation.OtherSide

/-! # The order of the constants in (sc:buffer), (sc:minuslinear), (sc:sumtwo) and (sc:otherside)

Manuscript, Appendix B, lines 14331–14610. The theorems of `ChainBasic`, `MinusLinear`, `SumTwo` and `OtherSide` choose their constants after `R₀`. Here the
constants that are absolute, or depend on `R` only, are chosen before `R₀`. The proofs are those of the four files with the choices moved. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- N334, l. 14344-14349 and 14360-14361: in the ordinary case both differences of (sc:nearunit) are exponentially small. The hypothesis on
`u_{k+1}`, `v_{k+1}` is (sc:tinywidth), as in `buffer_ordinary` -/
theorem near_ordinary {A c₀ : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) : ∃ c' C : ℝ, 0 < c' ∧ 0 < C ∧ ∀ᶠ S in big, ∀ {h m L cs ss : ℝ} {Q : ℕ → PTwo ℝ} {ν : PTwo ℝ}
    {k J : ℕ} {uj vj aj bj : ℕ → ℝ}, Chain S A c₀ Q ν h k J m L cs ss uj vj aj bj → uj (k + 1) < S.cut (S.n - 1) →
      |vj (k + 1) - S.F (uj (k + 1))| ≤ A * m * Real.exp (-(c₀ * L ^ 2)) → ∀ j ≤ k + 1, k ≤ j + J →
        |S.F (uj j) - vj j| + |S.Fm (vj j) - uj j| ≤ C * m * Real.exp (-(c' * L ^ 2)) := by
  obtain ⟨B, κ, hB, hκ, Hm⟩ := moving_changes
  have A0 : 0 < A := by linarith
  have B0 : 0 < B := by linarith
  set D := (2 * A ^ 2) ^ (1 / 4 : ℝ) with hD
  have D0 : 0 < D := by positivity
  have c8 : 0 < c₀ / 8 := by positivity
  refine ⟨c₀ / 8, B * A ^ 8 * A * D, c8, by positivity, ?_⟩
  filter_upwards [big_valid, chain_large A0 (eventually_ge_atTop 1), Hm, chain_large A0 (eventually_exp hc (by positivity : 0 < κ / (2 * A ^ 2))),
    chain_large A0 (eventually_pow_exp 8 c8 one_pos)] with S hS hL Hm hE1 hE2 h m L cs ss Q ν k J uj vj aj bj hch hu hv j h1 h2
  have L1 := hL hch
  have l0 : 0 < L := by linarith
  have m0 := hch.m_pos hS A0
  have hE1 := hE1 hch
  have hE2 := hE2 hch
  obtain ⟨⟨u0, -⟩, -, -⟩ := hch.rank_mem hS (j := k + 1) le_rfl (by omega)
  obtain ⟨s1, s2, s3, s4⟩ := hch.scales (k + 1) le_rfl (by omega) _ (.inl rfl)
  have st := hch.stay j h1 h2 (k + 1) le_rfl (by omega)
  obtain ⟨p1, p2⟩ := hch.mem j h1 h2
  set u := uj (k + 1)
  have mu0 := hS.mu_pos u
  have lu0 := hS.L_pos u
  set e := Real.exp (-(c₀ * L ^ 2)) with he
  have e0 : 0 < e := Real.exp_pos _
  have mA : m ≤ A * S.mu u := by rwa [inv_mul_le_iff₀ A0] at s1
  have a1 := abs_nonneg (uj j - u)
  have a2 := abs_nonneg (vj j - vj (k + 1))
  have dl : 2 * A * m * e ≤ 2 * A ^ 2 * e * S.mu u := by
    calc _ ≤ 2 * A * (A * S.mu u) * e := by gcongr
      _ = _ := by ring
  have q0 : 0 < A * m * e := by positivity
  have k1 := (Hm u ⟨u0, hu.le⟩ (2 * A ^ 2 * e) (by positivity) (by rw [le_div_iff₀ (by positivity)] at hE1; linarith) (uj j) (vj j) p1 p2 (by linarith)
    (by linarith [abs_sub_le (vj j) (vj (k + 1)) (S.F u)])).2.1
  have r : (2 * A ^ 2 * e) ^ (1 / 4 : ℝ) = D * (Real.exp (-(c₀ / 8 * L ^ 2)) * Real.exp (-(c₀ / 8 * L ^ 2))) := by
    rw [Real.mul_rpow (by positivity) e0.le, he, ← Real.exp_mul, ← Real.exp_add]; congr 2; ring
  rw [r] at k1
  refine k1.trans ?_
  calc _ ≤ B * (A * L) ^ 8 * (A * m) * (D * (Real.exp (-(c₀ / 8 * L ^ 2)) * Real.exp (-(c₀ / 8 * L ^ 2)))) := by gcongr
    _ = B * A ^ 8 * A * D * m * Real.exp (-(c₀ / 8 * L ^ 2)) * (L ^ 8 * Real.exp (-(c₀ / 8 * L ^ 2))) := by ring
    _ ≤ B * A ^ 8 * A * D * m * Real.exp (-(c₀ / 8 * L ^ 2)) * 1 := by gcongr
    _ = _ := mul_one _

/-- `buffer_errors` with its constants -/
theorem buffer_errors_explicit {A R₀ : ℝ} (hA : 1 ≤ A) (hR : 0 < R₀) (P₂ : ℕ) : ∀ᶠ S in big, ∀ (c₀ : ℝ) (q₀ ν : PTwo ℝ) (h : ℝ) (k J : ℕ)
    (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ), (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj →
      ∀ j ≤ k, k ≤ j + J →
        volume.real {t ∈ Ioo 0 1 | t ∉ Ioo (uj j) (vj j) ∧ |(orbit ν q₀ h j).meas.quantile t - (orbit ν q₀ h j).meas.quantile ss| ≤ R₀ / (2 * A) * L} ≤
          |S.F (uj j) - vj j| + |S.Fm (vj j) - uj j| + 2 * A ^ P₂ * R₀ * m * L ^ (1 - (P₂ : ℤ)) := by
  have A0 : 0 < A := by linarith
  set ρ₁ := R₀ / (2 * A) with hρ
  have ρ0 : 0 < ρ₁ := by positivity
  filter_upwards [big_valid, chain_large A0 (eventually_ge_atTop (1 + A * ρ₁⁻¹))] with S hS hL c₀ q₀ ν h k J m L cs ss uj vj aj bj hQ hc j h1 h2
  have big := hL hc
  have m0 := hc.m_pos hS A0
  have h1' : j ≤ k + 1 := by omega
  obtain ⟨xa, xb⟩ := x_mem A0 m0 hc j h1' h2
  obtain ⟨r1, r2⟩ := hc.ranks j h1' h2
  obtain ⟨⟨u0, u1⟩, ⟨v0, v1⟩, s0, s1⟩ := hc.rank_mem hS h1' h2
  have huv := (hc.pos hS h1' h2).2
  have wd := hc.width j h1 h2
  have ab := hc.le j h1' h2
  have sU := hc.scales j h1' h2 _ (.inl rfl)
  have sV := hc.scales j h1' h2 _ (.inr rfl)
  have test := hQ j h1
  set q := (orbit ν q₀ h j).meas
  set x := q.quantile ss
  have ip : 0 < A * ρ₁⁻¹ := by positivity
  have L1 : 1 ≤ L := by linarith
  have l0 : 0 < L := by linarith
  have w1 : bj j - aj j ≤ ρ₁ * L := by
    have : A ≤ ρ₁ * L := by
      have : A * ρ₁⁻¹ ≤ L := by linarith
      rwa [← div_eq_mul_inv, div_le_iff₀ ρ0, mul_comm] at this
    exact (wd.trans (mul_le_of_le_one_right A0.le (zpow_le_one_of_nonpos₀ L1 (by norm_num)))).trans this
  have pL : 0 < ρ₁ * L := by positivity
  -- the error in the test
  have er (t : ℝ) (ht : A⁻¹ * m ≤ S.mu t ∧ S.mu t ≤ A * m ∧ A⁻¹ * L ≤ S.L t ∧ S.L t ≤ A * L) :
      2 * (ρ₁ * L) ≤ R₀ * S.L t ∧ S.mu t * S.L t ^ (-(P₂ : ℤ)) * (2 * (ρ₁ * L)) ≤ 2 * A * A ^ P₂ * ρ₁ * m * L ^ (1 - (P₂ : ℤ)) := by
    obtain ⟨-, t2, t3, -⟩ := ht
    constructor
    · calc 2 * (ρ₁ * L) = R₀ * (A⁻¹ * L) := by rw [hρ]; field_simp
        _ ≤ _ := by gcongr
    · have e1 : S.L t ^ (-(P₂ : ℤ)) ≤ A ^ P₂ * L ^ (-(P₂ : ℤ)) := by
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        calc (S.L t ^ P₂)⁻¹ ≤ ((A⁻¹ * L) ^ P₂)⁻¹ := by gcongr
          _ = _ := by rw [mul_pow, mul_inv, inv_pow, inv_inv]
      have e2 : L ^ (1 - (P₂ : ℤ)) = L * L ^ (-(P₂ : ℤ)) := by rw [sub_eq_add_neg, zpow_add₀ l0.ne', zpow_one]
      have p0 : 0 < S.L t ^ (-(P₂ : ℤ)) := zpow_pos (hS.L_pos t) _
      calc _ ≤ (A * m) * (A ^ P₂ * L ^ (-(P₂ : ℤ))) * (2 * (ρ₁ * L)) := by gcongr
        _ = _ := by rw [e2]; ring
  obtain ⟨eU, eU'⟩ := er _ sU
  obtain ⟨eV, eV'⟩ := er _ sV
  set E := 2 * A * A ^ P₂ * ρ₁ * m * L ^ (1 - (P₂ : ℤ)) with hE
  have E0 : 0 < E := by positivity
  have right : ∀ t ∈ Ioo (0 : ℝ) 1, vj j ≤ t → q.quantile t ≤ x + ρ₁ * L → t ∈ Icc (vj j) (vj j + (|S.F (uj j) - vj j| + E)) := fun t ht a1 a2 => by
    refine ⟨a1, ?_⟩
    have k1 : t ≤ q.real (Iic (x + ρ₁ * L)) := (isRank_quantile ht).2.trans (measureReal_mono (Iic_subset_Iic.2 a2))
    have k2 := (test (aj j) (x + ρ₁ * L) (uj j) t r1 (by linarith) k1 (by linarith)).1 (by linarith)
    have k3 : S.mu (uj j) * S.L (uj j) ^ (-(P₂ : ℤ)) * (x + ρ₁ * L - aj j) ≤ E := by
      refine le_trans ?_ eU'
      have := hS.mu_pos (uj j)
      have := hS.L_pos (uj j)
      gcongr; linarith
    linarith [le_abs_self (S.F (uj j) - vj j)]
  have left : ∀ t ∈ Ioo (0 : ℝ) 1, t ≤ uj j → x - ρ₁ * L ≤ q.quantile t → t ∈ Icc (uj j - (|S.Fm (vj j) - uj j| + E)) (uj j) := fun t ht a1 a2 => by
    refine ⟨?_, a1⟩
    have k1 : q.real (Iio (x - ρ₁ * L)) ≤ t := (measureReal_mono (Iio_subset_Iio a2)).trans (isRank_quantile ht).1
    have k2 := (test (x - ρ₁ * L) (bj j) t (vj j) k1 (by linarith) r2 (by linarith)).2 (by linarith)
    have k3 : S.mu (vj j) * S.L (vj j) ^ (-(P₂ : ℤ)) * (bj j - (x - ρ₁ * L)) ≤ E := by
      refine le_trans ?_ eV'
      have := hS.mu_pos (vj j)
      have := hS.L_pos (vj j)
      gcongr; linarith
    linarith [neg_abs_le (S.Fm (vj j) - uj j)]
  have a1 := abs_nonneg (S.F (uj j) - vj j)
  have a2 := abs_nonneg (S.Fm (vj j) - uj j)
  calc _ ≤ volume.real (Icc (vj j) (vj j + (|S.F (uj j) - vj j| + E)) ∪ Icc (uj j - (|S.Fm (vj j) - uj j| + E)) (uj j)) := by
        refine measureReal_mono ?_ (((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨by simp, by simp⟩)).ne)
        rintro t ⟨ht, t1, t2⟩
        obtain ⟨t2, t3⟩ := abs_le.1 t2
        by_cases hu : uj j < t
        · refine .inl (right t ht ?_ (by linarith))
          by_contra hv
          exact t1 ⟨hu, not_le.1 hv⟩
        · exact .inr (left t ht (not_lt.1 hu) (by linarith))
    _ ≤ _ := measureReal_union_le _ _
    _ = (|S.F (uj j) - vj j| + E) + (|S.Fm (vj j) - uj j| + E) := by
        rw [Real.volume_real_Icc_of_le (by linarith), Real.volume_real_Icc_of_le (by linarith)]; ring
    _ = _ := by rw [hE, hρ]; field_simp; ring

/-- N330: (sc:buffer) with `C` independent of `R₀` -/
theorem buffer_abs {A c₀ : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ C : ℝ, 0 < C ∧ ∀ R₀ : ℝ, 0 < R₀ → R₀ ≤ 1 → ∃ ρ₁ : ℝ, 0 < ρ₁ ∧
    ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ),
      (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj → ∀ j ≤ k, k ≤ j + J →
        volume.real {t ∈ Ioo 0 1 | t ∉ Ioo (uj j) (vj j) ∧ |(orbit ν q₀ h j).meas.quantile t - (orbit ν q₀ h j).meas.quantile ss| ≤ ρ₁ * L} ≤
          C * m * L ^ (-20 : ℤ) ∧
        (uj (k + 1) < S.cut (S.n - 1) → |vj (k + 1) - S.F (uj (k + 1))| ≤ A * m * Real.exp (-(c₀ * L ^ 2)) →
          volume.real {t ∈ Ioo 0 1 | t ∉ Ioo (uj j) (vj j) ∧ |(orbit ν q₀ h j).meas.quantile t - (orbit ν q₀ h j).meas.quantile ss| ≤ ρ₁ * L} ≤
            C * m * L ^ (1 - (P₂ : ℤ))) := by
  obtain ⟨c', C', hc', hC', Ho⟩ := near_ordinary hA hc
  have A0 : 0 < A := by linarith
  refine ⟨A + 1 + 2 * A ^ P₂, by positivity, fun R₀ hR hR1 => ⟨R₀ / (2 * A), by positivity, fun a₀ C₀ _ => ?_⟩⟩
  filter_upwards [big_valid, buffer_errors_explicit hA hR P₂, Ho, chain_large A0 (eventually_ge_atTop 1),
    chain_large A0 (eventually_pow_exp P₂ hc' (by positivity : 0 < 1 / C'))] with S hS H Ho hL hE Γ q₀ ν h _ k J m L cs ss uj vj aj bj hQ hch j h1 h2
  have b := H c₀ q₀ ν h k J m L cs ss uj vj aj bj hQ hch j h1 h2
  have L1 := hL hch
  have hE := hE hch
  have l0 : 0 < L := by linarith
  have m0 := hch.m_pos hS A0
  have p0 : 0 < L ^ (1 - (P₂ : ℤ)) := zpow_pos l0 _
  have e1 : 2 * A ^ P₂ * R₀ * m * L ^ (1 - (P₂ : ℤ)) ≤ 2 * A ^ P₂ * m * L ^ (1 - (P₂ : ℤ)) := by
    calc _ ≤ 2 * A ^ P₂ * 1 * m * L ^ (1 - (P₂ : ℤ)) := by gcongr
      _ = _ := by ring
  refine ⟨b.trans ?_, fun hu hv => b.trans ?_⟩
  · have k1 := hch.near j (by omega) h2
    have z1 : L ^ (-60 : ℤ) ≤ L ^ (-20 : ℤ) := zpow_le_zpow_right₀ L1 (by norm_num)
    have z2 : L ^ (1 - (P₂ : ℤ)) ≤ L ^ (-20 : ℤ) := zpow_le_zpow_right₀ L1 (by omega)
    calc _ ≤ A * m * L ^ (-60 : ℤ) + 2 * A ^ P₂ * m * L ^ (1 - (P₂ : ℤ)) := by linarith
      _ ≤ A * m * L ^ (-20 : ℤ) + 2 * A ^ P₂ * m * L ^ (-20 : ℤ) := by gcongr
      _ ≤ A * m * L ^ (-20 : ℤ) + 2 * A ^ P₂ * m * L ^ (-20 : ℤ) + m * L ^ (-20 : ℤ) := le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  · have k1 := Ho hch hu hv j (by omega) h2
    have z : L ^ (1 - (P₂ : ℤ)) = L * (L ^ P₂)⁻¹ := by rw [sub_eq_add_neg, zpow_add₀ l0.ne', zpow_one, zpow_neg, zpow_natCast]
    have k2 : C' * m * Real.exp (-(c' * L ^ 2)) ≤ m * L ^ (1 - (P₂ : ℤ)) := by
      rw [le_div_iff₀ hC'] at hE
      calc _ = m * (L ^ P₂)⁻¹ * (L ^ P₂ * Real.exp (-(c' * L ^ 2)) * C') := by field_simp
        _ ≤ m * (L ^ P₂)⁻¹ * 1 := by gcongr
        _ ≤ m * (L ^ P₂)⁻¹ * L := by gcongr
        _ = _ := by rw [z]; ring
    calc _ ≤ m * L ^ (1 - (P₂ : ℤ)) + 2 * A ^ P₂ * m * L ^ (1 - (P₂ : ℤ)) := by linarith
      _ ≤ m * L ^ (1 - (P₂ : ℤ)) + 2 * A ^ P₂ * m * L ^ (1 - (P₂ : ℤ)) + A * m * L ^ (1 - (P₂ : ℤ)) := le_add_of_nonneg_right (by positivity)
      _ = _ := by ring

/-- N340, second line of (sc:minuslinear): `κ_R` and `O_R(1/L)` depend on `R` only -/
theorem minus_linear_second {A c₀ R : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 1 ≤ R) : ∃ κ κR C : ℝ, 0 < κ ∧ 0 < κR ∧ 0 < C ∧ ∀ R₀ : ℝ, 0 < R₀ →
    ∀ P₂ : ℕ, 43300 < P₂ → ∀ᶠ S in big, ∀ {h m L cs ss : ℝ} {Q : ℕ → PTwo ℝ} {ν : PTwo ℝ} {k J : ℕ} {uj vj aj bj : ℕ → ℝ},
      (∀ j ≤ k, S.TestHigh R₀ P₂ (Q j).meas) → Chain S A c₀ Q ν h k J m L cs ss uj vj aj bj → ∀ j ≤ k, k ≤ j + J →
        ∀ s s' : ℝ, vj k ≤ s → s < 1 → |S.P.meas.quantile s - cs| ≤ R * L → |s' - s| ≤ κ * m →
          ∀ t ∈ Icc (vj j) s', S.A t ≤ 2 * S.P.meas.quantile t - cs - κR * L * ((t - vj j) / m) + C * L⁻¹ := by
  have A0 : 0 < A := by linarith
  obtain ⟨κ, C, hκ, -, hC, Hg⟩ := good_upto hA hc hR
  have C0 : 0 < C := by linarith
  set M : ℝ := 1 with hM1
  have hM : 0 < M := one_pos
  obtain ⟨D, κ₁, hD, hκ₁, -, Hi⟩ := interior_increment (α := (C ^ 2)⁻¹) (by positivity)
  have D0 : 0 < D := by linarith
  have c1 := one_le_cellConst
  set G := ((1 : ℕ) + 1) * (cellConst * (cellConst ^ (1 + 1)) ^ 2) with hG
  have G0 : 0 < G := by positivity
  set W := C + G * C with hW
  have W0 : 0 < W := by positivity
  refine ⟨κ, C⁻¹ / 2 / W, M + 2 * (D * A * C ^ 2), hκ, by positivity, by positivity, fun R₀ hR₀ P₂ hP => ?_⟩
  obtain ⟨M₀, hM₀, Hm⟩ := chain_means hA hR₀ hP
  filter_upwards [big_cells, Hg, Hm, Hi, chain_large A0 (eventually_ge_atTop (1 + 2 * M * C + A * C / κ₁ + M₀))] with S hS Hg Hm Hi hL h m L cs ss Q ν k J uj vj aj bj hQ hch j h1 h2 s s' hs s1 hY hs' t ht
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
  have z21 : M₀ * L ^ (-20 : ℤ) ≤ M * L⁻¹ := by
    have z2 : L ^ (-20 : ℤ) ≤ L⁻¹ * L⁻¹ := by
      calc _ ≤ L ^ (-2 : ℤ) := zpow_le_zpow_right₀ L1 (by norm_num)
        _ = _ := by rw [← sq, inv_pow]; exact zpow_neg L 2
    have z3 : M₀ ≤ L := by linarith
    calc _ ≤ L * (L⁻¹ * L⁻¹) := by gcongr
      _ = _ := by rw [hM1]; field_simp
  have mv' := abs_le.1 (mv.trans z21)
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

/-- (sc:minuslinear), both lines, with `κ` and `κ_R` depending on `R` only -/
theorem minus_linear_order {A c₀ R : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 1 ≤ R) : ∃ κ κR : ℝ, 0 < κ ∧ 0 < κR ∧
    ∀ R₀ : ℝ, 0 < R₀ → ∀ P₂ : ℕ, 43300 < P₂ → ∃ C : ℝ, 0 < C ∧
    ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ),
      (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj → ∀ j ≤ k, k ≤ j + J →
        ∀ s s' : ℝ, vj k ≤ s → s < 1 → |S.P.meas.quantile s - cs| ≤ R * L → |s' - s| ≤ κ * m → ∀ t ∈ Icc (vj j) s',
          condMean unitCoeff (orbit ν q₀ h j) ν ((orbit ν q₀ h j).meas.quantile t) ≤ S.A t + C * L⁻¹ ∧
          S.A t ≤ 2 * S.P.meas.quantile t - cs - κR * L * ((t - vj j) / m) + C * L⁻¹ := by
  obtain ⟨κ, C, hκ, -, hC, Hg⟩ := good_upto hA hc hR
  obtain ⟨κ', κR, M, hκ', hκR, hM, Hm⟩ := minus_linear_second hA hc hR
  have A0 : 0 < A := by linarith
  have C0 : 0 < C := by linarith
  refine ⟨min κ κ', κR, by positivity, hκR, fun R₀ hR₀ P₂ hP => ?_⟩
  obtain ⟨G, hG, Hb⟩ := cross_bound_high hR₀ (show 5 ≤ P₂ by omega)
  refine ⟨G * C + M, by positivity, fun a₀ C₀ ha => ?_⟩
  filter_upwards [big_valid, Hg, Hm R₀ hR₀ P₂ hP, Hb a₀ C₀, interior_inRange ha C₀ (by positivity : 0 < (C ^ 2)⁻¹), chain_large A0 (eventually_ge_atTop 1)]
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

/-- lines 14549–14578 with `κ` and `η` depending on `R` only -/
theorem self_plus_order {A c₀ R : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 1 ≤ R) : ∃ κ η : ℝ, 0 < κ ∧ 0 < η ∧
    ∀ R₀ : ℝ, 0 < R₀ → ∀ P₂ : ℕ, 43300 < P₂ → ∃ ρ₁ c C : ℝ, 0 < ρ₁ ∧ 0 < c ∧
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
  obtain ⟨F, hF, Hf⟩ := factor_packet
  obtain ⟨T, hT, Ht⟩ := self_right
  have F0 : 0 < F := by linarith
  set g := ϑ / F * √C⁻¹ with hg
  have g0 : 0 < g := by positivity
  refine ⟨κ, η, hκ, hη, fun R₀ hR₀ P₂ hP => ?_⟩
  obtain ⟨ρ₁, E, hρ, hE, Hb⟩ := buffer hA hc hR₀ hP
  refine ⟨ρ₁, ρ₁ ^ 2 / 64, T / g + T * √C / g, hρ, by positivity, by positivity, fun a₀ C₀ ha => ?_⟩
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

/-- N341: (sc:sumtwo) with the exceptional mass `C_R m e^{-c_R L²}`, `C_R`, `c_R` depending on `R` only; `C'` is the constant of `O_{R,ρ}(1/L)` -/
theorem sum_two_mass {A c₀ R : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 1 ≤ R) : ∃ κ c C : ℝ, 0 < κ ∧ 0 < c ∧ 0 < C ∧ ∀ R₀ : ℝ, 0 < R₀ → ∀ P₂ : ℕ, 43300 < P₂ →
    ∃ C' : ℝ, 0 < C' ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h →
      ∀ (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ),
      (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj → ∀ j ≤ k, k ≤ j + J →
        ∀ s s' : ℝ, vj k ≤ s → s < 1 → |S.P.meas.quantile s - cs| ≤ R * L → |s' - s| ≤ κ * m →
          volume.real {t ∈ Icc (vj j) s' | 2 * S.P.meas.quantile t - cs + C' * L⁻¹ <
            condMean unitCoeff (orbit ν q₀ h j) ν ((orbit ν q₀ h j).meas.quantile t) + selfDisp (orbit ν q₀ h j) ((orbit ν q₀ h j).meas.quantile t)} ≤
              C * m * Real.exp (-(c * L ^ 2)) := by
  have A0 : 0 < A := by linarith
  obtain ⟨κ, C, hκ, -, hC, Hg⟩ := good_upto hA hc hR
  have C0 : 0 < C := by linarith
  obtain ⟨κ₁, κR, hκ₁, hκR, Hm⟩ := minus_linear_order hA hc hR
  obtain ⟨κ₂, η, hκ₂, hη, Hs⟩ := self_plus_order hA hc hR
  obtain ⟨T, hT, Ht⟩ := self_exceptions
  have iC : 0 < C⁻¹ := by positivity
  refine ⟨min κ (min κ₁ κ₂), (η * C⁻¹) ^ 2 / 4, 3 * T * C, by positivity, by positivity, by positivity, fun R₀ hR₀ P₂ hP => ?_⟩
  obtain ⟨M, hM, Hm⟩ := Hm R₀ hR₀ P₂ hP
  obtain ⟨ρ₁, c, D, hρ, hc', hD, Hs⟩ := Hs R₀ hR₀ P₂ hP
  refine ⟨2 * M + D + D ^ 2 / (4 * κR) + 3 * T * C, by positivity, fun a₀ C₀ ha => ?_⟩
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

/-- N342: (sc:otherside) with `C_R`, `c_R` depending on `R` only -/
theorem other_side_mass {A c₀ R : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 1 ≤ R) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ R₀ : ℝ, 0 < R₀ → ∀ P₂ : ℕ, 43300 < P₂ →
    ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ),
      (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj → ∀ j < k, k ≤ j + J →
        ∀ s : ℝ, vj k ≤ s → s < 1 → |S.P.meas.quantile s - cs| ≤ R * L →
          volume.real {t ∈ Ioo 0 (vj j) | (orbit ν q₀ h (j + 1)).meas.quantile ss + h * (S.P.meas.quantile s - cs) <
            mapT (orbit ν q₀ h j) ν h ((orbit ν q₀ h j).meas.quantile t)} ≤ C * m * Real.exp (-(c * L ^ 2)) := by
  have A0 : 0 < A := by linarith
  obtain ⟨κ, C, hκ, hC, Hg⟩ := good_ranks hA hc hR
  have C0 : 0 < C := by linarith
  obtain ⟨c, T, hc', hT, Ht⟩ := spill
  refine ⟨c * (C⁻¹ / 2) ^ 2, T * A, by positivity, by positivity, fun R₀ hR₀ P₂ hP a₀ C₀ ha => ?_⟩
  obtain ⟨g, D, hg, hD, Hp⟩ := packet_bounds hA hc hR₀ hP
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

end RankData
end SGF
