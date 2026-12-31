module
public import SinkhornGradientFlow.Violation.PositionScales
public import SinkhornGradientFlow.Admissible.DenseRight

/-! # The ranks to the right of the chain

Manuscript, Appendix B, lines 14455–14482, (sc:goodranks), with the perturbation of the ranks. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- `u_j` and `v_j` belong to neighbouring cells and `c_*` is within `O(L)` of the clipped position of `u_j`, for every chain -/
theorem chain_ends {A : ℝ} (hA : 1 ≤ A) : ∃ B : ℝ, 0 < B ∧ ∀ᶠ S in big, ∀ {c₀ h m L cs ss : ℝ} {Q : ℕ → PTwo ℝ} {ν : PTwo ℝ}
    {k J : ℕ} {uj vj aj bj : ℕ → ℝ}, Chain S A c₀ Q ν h k J m L cs ss uj vj aj bj → ∀ j ≤ k + 1, k ≤ j + J →
      S.Near 3 (uj j) (vj j) ∧ |cs - S.P.meas.quantile (max (S.cut 1) (min (uj j) (S.cut (S.n - 1))))| ≤ B * S.L (uj j) := by
  have A0 : 0 < A := by linarith
  have c1 := one_le_cellConst
  set G := (cellConst ^ (1 + 1)) ^ 2 with hG
  have G1 : 1 ≤ G := one_le_pow₀ (one_le_pow₀ c1)
  have G0 : 0 < G := by linarith
  obtain ⟨D, hD, Hm⟩ := mean_near_pos 3 (c := (A ^ 2)⁻¹) (by positivity)
  refine ⟨D + A ^ 2, by positivity, ?_⟩
  filter_upwards [big_cells, Hm, chain_large A0 (eventually_ge_atTop (1 + A * (A * G) * (2 * cellConst ^ 3)))] with S hS Hm hL c₀ h m L cs ss Q ν k J uj vj aj bj hc j h1 h2
  obtain ⟨hS, hcc⟩ := hS
  have big := hL hc
  have m0 := hc.m_pos hS A0
  obtain ⟨uI, vI, -⟩ := hc.rank_mem hS h1 h2
  obtain ⟨m1, m2⟩ := hc.mid j h1 h2
  obtain ⟨u1, u2, u3, u4⟩ := hc.scales j h1 h2 _ (.inl rfl)
  have hn := hc.near j h1 h2
  have hM := hc.mean j h1 h2
  have p0 : 0 < A * (A * G) * (2 * cellConst ^ 3) := by positivity
  have L1 : 1 ≤ L := by linarith
  have l0 : 0 < L := by linarith
  have FI : S.F (uj j) ∈ Icc (0 : ℝ) 1 := (hS.g_F uI).1
  have nF := hS.near_F uI
  have lu := hS.L_pos (uj j)
  have dA : 0 < A⁻¹ * m := by positivity
  have hnear : S.Near 3 (uj j) (vj j) := by
    have mF : S.mu (uj j) ≤ G * S.mu (S.F (uj j)) := hcc.near_mu hS nF
    have mF0 := hS.mu_pos (S.F (uj j))
    have mm : m ≤ A * G * S.mu (S.F (uj j)) := by
      rw [inv_mul_le_iff₀ A0] at u1
      calc m ≤ _ := u1
        _ ≤ A * (G * S.mu (S.F (uj j))) := by gcongr
        _ = _ := by ring
    have z : L ^ (-60 : ℤ) ≤ L⁻¹ := by rw [← zpow_neg_one]; exact zpow_le_zpow_right₀ L1 (by norm_num)
    have sm : A * (A * G) * L⁻¹ ≤ (2 * cellConst ^ 3)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ l0, inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
    have d : |vj j - S.F (uj j)| ≤ A * (A * G) * L⁻¹ * S.mu (S.F (uj j)) := by
      rw [abs_sub_comm]
      calc _ ≤ A * m * L ^ (-60 : ℤ) := by linarith [abs_nonneg (S.Fm (vj j) - uj j)]
        _ ≤ A * (A * G * S.mu (S.F (uj j))) * L⁻¹ := by gcongr
        _ = _ := by ring
    exact Near.trans hS nF (hcc.near_of_small hS FI vI sm d)
  refine ⟨hnear, ?_⟩
  have w : (A ^ 2)⁻¹ * S.mu (uj j) ≤ vj j - uj j := by
    calc _ ≤ (A ^ 2)⁻¹ * (A * m) := by gcongr
      _ = A⁻¹ * m := by field_simp
      _ ≤ _ := by linarith
  have k1 := Hm (uj j) (uj j) (vj j) ((near_self hS uI).mono (by norm_num)) hnear uI.1 vI.2 w
  have k2 : A * L ^ (-20 : ℤ) ≤ A ^ 2 * S.L (uj j) := by
    have z : L ^ (-20 : ℤ) ≤ L := (zpow_le_one_of_nonpos₀ L1 (by norm_num)).trans L1
    calc _ ≤ A * L := by gcongr
      _ = A ^ 2 * (A⁻¹ * L) := by field_simp
      _ ≤ _ := by gcongr
  rw [add_mul]
  rw [abs_sub_comm] at hM
  linarith [abs_sub_le cs (rankMean S.P.meas (uj j) (vj j)) (S.P.meas.quantile (max (S.cut 1) (min (uj j) (S.cut (S.n - 1)))))]

/-- lines 14455–14478 without perturbation, for `t ≥ v_j - e^{-c L²}` with `Y(t) ≤ c_* + R L` -/
theorem good_base {A c₀ R : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 1 ≤ R) : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ S in big, ∀ {h m L cs ss : ℝ} {Q : ℕ → PTwo ℝ} {ν : PTwo ℝ}
    {k J : ℕ} {uj vj aj bj : ℕ → ℝ}, Chain S A c₀ Q ν h k J m L cs ss uj vj aj bj → ∀ j ≤ k + 1, k ≤ j + J → ∀ t : ℝ, vj j - A * m * Real.exp (-(c₀ * L ^ 2)) ≤ t → t < 1 →
      S.P.meas.quantile t - cs ≤ R * L →
        t ∈ Ioo (0 : ℝ) 1 ∧ C⁻¹ * m ≤ S.mu t ∧ S.mu t ≤ C * m ∧ C⁻¹ * L ≤ S.L t ∧ S.L t ≤ C * L ∧ C⁻¹ * m ≤ min t (1 - t) ∧
          C⁻¹ * L ≤ S.P.meas.quantile t - cs ∧ t - vj j ≤ C * m := by
  have A0 : 0 < A := by linarith
  obtain ⟨B, hB, He⟩ := chain_ends hA
  obtain ⟨g, hg, Hg⟩ := quantile_above_mean 3 (c := (A ^ 2)⁻¹) (by positivity)
  obtain ⟨D, hD, Hd⟩ := mean_change 3 (c := (A ^ 2)⁻¹) (by positivity)
  have R0 : 0 ≤ A * R + B := by positivity
  obtain ⟨C₁, hC₁, Hp⟩ := position_scales R0
  have R1 : 1 ≤ 1 + A * R + B := by linarith
  obtain ⟨C₂, hC₂, Hw⟩ := window_mass R1
  have C10 : 0 < C₁ := by linarith
  have D0 : 0 < D := by linarith
  set C := C₁ * A + 2 * A / g + C₂ * A * (A * R + B + B) with hCdef
  have CA : C₁ * A ≤ C := by
    have : 0 ≤ 2 * A / g + C₂ * A * (A * R + B + B) := by positivity
    linarith
  have C1 : 1 ≤ C := (one_le_mul_of_one_le_of_one_le hC₁ hA).trans CA
  have C0 : 0 < C := by linarith
  refine ⟨C, C1, ?_⟩
  filter_upwards [big_valid, He, Hg, Hd, Hp, Hw, chain_large A0 (eventually_ge_atTop (1 + 8 * A ^ 2 / g)),
    chain_large A0 (eventually_exp hc (by positivity : 0 < min (1 / 2 / A ^ 2) ((g / (8 * D * A)) ^ 2)))]
    with S hS He Hg Hd Hp Hw hL hE h m L cs ss Q ν k J uj vj aj bj hch j h1 h2 t ht t1 hY
  have big := hL hch
  have hE := hE hch
  have m0 := hch.m_pos hS A0
  obtain ⟨uI, vI, -⟩ := hch.rank_mem hS h1 h2
  obtain ⟨m1, m2⟩ := hch.mid j h1 h2
  obtain ⟨u1, u2, u3, u4⟩ := hch.scales j h1 h2 _ (.inl rfl)
  have hM := hch.mean j h1 h2
  obtain ⟨hn, hcs⟩ := He hch j h1 h2
  set e := Real.exp (-(c₀ * L ^ 2)) with he
  have e0 : 0 < e := Real.exp_pos _
  have e1 : e ≤ 1 / 2 / A ^ 2 := hE.trans (min_le_left _ _)
  have e2 : e ≤ (g / (8 * D * A)) ^ 2 := hE.trans (min_le_right _ _)
  have p0 : 0 < 8 * A ^ 2 / g := by positivity
  have L1 : 1 ≤ L := by linarith
  have l0 : 0 < L := by linarith
  have mu0 := hS.mu_pos (uj j)
  have lu0 := hS.L_pos (uj j)
  have dA : 0 < A⁻¹ * m := by positivity
  have em : A * m * e ≤ A⁻¹ * m / 2 := by
    calc _ ≤ A * m * (1 / 2 / A ^ 2) := by gcongr
      _ = _ := by field_simp
  have Lu : L ≤ A * S.L (uj j) := by rwa [inv_mul_le_iff₀ A0] at u3
  have wA (x : ℝ) (hx : A⁻¹ * m ≤ x) : (A ^ 2)⁻¹ * S.mu (uj j) ≤ x := by
    refine le_trans ?_ hx
    calc _ ≤ (A ^ 2)⁻¹ * (A * m) := by gcongr
      _ = _ := by field_simp
  have aem : 0 < A * m * e := by positivity
  set w := min t (vj j) with hw
  have w1 : vj j - A * m * e ≤ w := le_min ht (by linarith)
  have w2 : w ≤ vj j := min_le_right _ _
  have wt : w ≤ t := min_le_left _ _
  have w0 : uj j + A⁻¹ * m ≤ w := by linarith
  have wI : w ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [uI.1], wt.trans_lt t1⟩
  have tI : t ∈ Ioo (0 : ℝ) 1 := ⟨wI.1.trans_le wt, t1⟩
  have hnw : S.Near 3 (uj j) w := hS.near_between hn ⟨by linarith, w2⟩
  have hnu : S.Near 3 (uj j) (uj j) := (near_self hS uI).mono (by norm_num)
  have k1 := Hg (uj j) w hnw uI.1 wI.2 (wA _ (by linarith))
  have k2 := Hd (uj j) (uj j) w (uj j) (vj j) (A ^ 2 * e) hnu hnw hnu hn uI ⟨wI.1.le, wI.2.le⟩ uI vI (wA _ (by linarith)) (wA _ (by linarith)) (by positivity)
    (by calc A ^ 2 * e ≤ A ^ 2 * (1 / 2 / A ^ 2) := by gcongr
          _ = 1 / 2 := by field_simp
          _ ≤ 1 := by norm_num) (by rw [sub_self, abs_zero]; positivity) (by
      rw [abs_le]
      have : A * m * e ≤ A ^ 2 * e * S.mu (uj j) := by
        rw [inv_mul_le_iff₀ A0] at u1
        calc _ ≤ A * (A * S.mu (uj j)) * e := by gcongr
          _ = _ := by ring
      have : 0 ≤ A ^ 2 * e * S.mu (uj j) := by positivity
      constructor <;> linarith)
  have sq : D * √(A ^ 2 * e) * S.L (uj j) ≤ g / 8 * S.L (uj j) := by
    gcongr
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq A0.le]
    have : √e ≤ g / (8 * D * A) := by rw [Real.sqrt_le_left (by positivity)]; exact e2
    calc _ ≤ D * (A * (g / (8 * D * A))) := by gcongr
      _ = _ := by field_simp
  have k3 : A * L ^ (-20 : ℤ) ≤ g / 8 * S.L (uj j) := by
    have z : L ^ (-20 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ L1 (by norm_num)
    have : 8 * A ^ 2 / g ≤ A * S.L (uj j) := by linarith
    rw [div_le_iff₀ hg] at this
    have : 8 * A ≤ S.L (uj j) * g := le_of_mul_le_mul_left (by linarith : A * (8 * A) ≤ A * (S.L (uj j) * g)) A0
    calc _ ≤ A * 1 := by gcongr
      _ ≤ _ := by linarith
  have k4 := abs_le.1 k2
  have k5 := abs_le.1 hM
  have Yw := position_mono S.P wI tI wt
  have low : g / 2 * S.L (uj j) ≤ S.P.meas.quantile w - cs := by
    have : 0 < g * S.L (uj j) := by positivity
    linarith
  have k6 := abs_le.1 hcs
  have gp : 0 < g / 2 * S.L (uj j) := by positivity
  have RL : R * L ≤ A * R * S.L (uj j) := by
    calc _ ≤ R * (A * S.L (uj j)) := by gcongr
      _ = _ := by ring
  set Yu := S.P.meas.quantile (max (S.cut 1) (min (uj j) (S.cut (S.n - 1)))) with hYu
  have BL : 0 < B * S.L (uj j) := by positivity
  have ARL : 0 < A * R * S.L (uj j) := by positivity
  have pos : |S.P.meas.quantile t - Yu| ≤ (A * R + B) * S.L (uj j) := by rw [add_mul, abs_le]; constructor <;> linarith
  obtain ⟨s1, s2, s3, s4, s5⟩ := Hp (uj j) t tI pos
  have cm : C⁻¹ * m ≤ C₁⁻¹ * S.mu (uj j) := by
    calc _ ≤ (C₁ * A)⁻¹ * m := by gcongr
      _ = C₁⁻¹ * (A⁻¹ * m) := by rw [mul_inv]; ring
      _ ≤ _ := by gcongr
  refine ⟨tI, cm.trans s1, ?_, le_trans ?_ s3, ?_, cm.trans s5, ?_, ?_⟩
  · calc _ ≤ C₁ * (A * m) := s2.trans (by gcongr)
      _ = C₁ * A * m := by ring
      _ ≤ _ := by gcongr
  · calc _ ≤ (C₁ * A)⁻¹ * L := by gcongr
      _ = C₁⁻¹ * (A⁻¹ * L) := by rw [mul_inv]; ring
      _ ≤ _ := by gcongr
  · calc _ ≤ C₁ * (A * L) := s4.trans (by gcongr)
      _ = C₁ * A * L := by ring
      _ ≤ _ := by gcongr
  · have : C⁻¹ * L ≤ g / 2 * S.L (uj j) := by
      have ge : 2 * A / g ≤ C := by
        have : 0 ≤ C₁ * A + C₂ * A * (A * R + B + B) := by positivity
        linarith
      calc _ ≤ (2 * A / g)⁻¹ * L := by gcongr
        _ = g / 2 * (A⁻¹ * L) := by field_simp
        _ ≤ _ := by gcongr
    linarith
  · rcases le_or_gt t (vj j) with htv | htv
    · have : 0 < C * m := by positivity
      linarith
    · have ew : w = vj j := min_eq_right htv.le
      rw [ew] at low Yw wI
      have r1 := rank_mass_le S.P (A := Icc (S.P.meas.quantile (vj j)) (S.P.meas.quantile t)) measurableSet_Icc wI.1 tI.2 fun r hr =>
        ⟨position_mono S.P wI ⟨wI.1.trans_le hr.1, hr.2.trans_lt tI.2⟩ hr.1, position_mono S.P ⟨wI.1.trans_le hr.1, hr.2.trans_lt tI.2⟩ tI hr.2⟩
      have e3 : (1 + A * R + B) * S.L (uj j) = S.L (uj j) + A * R * S.L (uj j) + B * S.L (uj j) := by ring
      have r2 := Hw (uj j) _ _ Yw (by rw [e3]; linarith) (by rw [e3]; linarith)
      have r3 : S.P.meas.quantile t - S.P.meas.quantile (vj j) ≤ (A * R + B + B) * S.L (uj j) := by rw [add_mul, add_mul]; linarith
      calc _ ≤ C₂ * (S.mu (uj j) / S.L (uj j)) * ((A * R + B + B) * S.L (uj j)) := (r1.trans r2).trans (by gcongr)
        _ = C₂ * (A * R + B + B) * S.mu (uj j) := by field_simp
        _ ≤ C₂ * (A * R + B + B) * (A * m) := by gcongr
        _ = C₂ * A * (A * R + B + B) * m := by ring
        _ ≤ _ := by
          gcongr
          have : 0 ≤ C₁ * A + 2 * A / g := by positivity
          linarith

/-- **l. 14455–14482, (sc:goodranks)**, with the perturbation of the ranks by a small multiple of `m`, and l. 14520–14521 -/
theorem good_ranks {A c₀ R : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 1 ≤ R) : ∃ κ C : ℝ, 0 < κ ∧ 1 ≤ C ∧
    ∀ᶠ S in big, ∀ (Q : ℕ → PTwo ℝ) (ν : PTwo ℝ) (h : ℝ) (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ),
      Chain S A c₀ Q ν h k J m L cs ss uj vj aj bj → ∀ j ≤ k, k ≤ j + J → ∀ s, vj k ≤ s → s < 1 → |S.P.meas.quantile s - cs| ≤ R * L →
        ∀ t t' : ℝ, t = s ∨ t ∈ Icc (vj j) s → |t' - t| ≤ κ * m →
          t' ∈ Ioo (0 : ℝ) 1 ∧ C⁻¹ * m ≤ S.mu t' ∧ S.mu t' ≤ C * m ∧ C⁻¹ * L ≤ S.L t' ∧ S.L t' ≤ C * L ∧ C⁻¹ * m ≤ min t' (1 - t') ∧
          C⁻¹ * L ≤ S.P.meas.quantile t' - cs ∧ S.P.meas.quantile t' - cs ≤ C * L ∧ t' - vj j ≤ C * m := by
  have A0 : 0 < A := by linarith
  obtain ⟨C, hC, H⟩ := good_base hA hc hR
  have C0 : 0 < C := by linarith
  obtain ⟨D, κ₁, hD, hκ₁, -, Hi⟩ := interior_increment (α := (C ^ 2)⁻¹) (by positivity)
  have D0 : 0 < D := by linarith
  have c1 := one_le_cellConst
  set G := (cellConst ^ (1 + 1)) ^ 2 with hG
  have G1 : 1 ≤ G := one_le_pow₀ (one_le_pow₀ c1)
  have G0 : 0 < G := by linarith
  set κ := min (κ₁ / C) (min 1 (1 / (2 * D * C ^ 3))) with hκ
  have κ0 : 0 < κ := by positivity
  set B := G * C * D * C ^ 2 + 2 * C + R with hB
  have b1 : G * C ≤ G * C * D * C ^ 2 := by
    have : 1 ≤ D * C ^ 2 := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hC)
    calc _ = G * C * 1 := by ring
      _ ≤ G * C * (D * C ^ 2) := by gcongr
      _ = _ := by ring
  have gc : 0 < G * C := by positivity
  have R0 : 0 < R := by linarith
  have B1 : 1 ≤ B := by linarith
  have B0 : 0 < B := by linarith
  refine ⟨κ, B, κ0, B1, ?_⟩
  filter_upwards [big_cells, H, Hi] with S hS H Hi Q ν h k J m L cs ss uj vj aj bj hch j h1 h2 s hs s1 hY t t' ht ht'
  obtain ⟨hS, hcc⟩ := hS
  have m0 := hch.m_pos hS A0
  have hst := hch.stay j (by omega) h2 k (by omega) (by omega)
  have a1 := abs_nonneg (uj j - uj k)
  have a2 := abs_le.1 (by linarith : |vj j - vj k| ≤ A * m * Real.exp (-(c₀ * L ^ 2)))
  have aem : 0 < A * m * Real.exp (-(c₀ * L ^ 2)) := by positivity
  have t0 : vj j - A * m * Real.exp (-(c₀ * L ^ 2)) ≤ t := by
    rcases ht with rfl | ht
    · linarith
    · linarith [ht.1]
  have ts : t ≤ s := by
    rcases ht with rfl | ht
    · exact le_rfl
    · exact ht.2
  have hY' := abs_le.1 hY
  obtain ⟨sI, -⟩ := H hch j (by omega) h2 s (by linarith) s1 hY'.2
  -- the rank `t` is positive
  have tpos : 0 < t := by
    have k1 := hch.mid j (by omega) h2
    have k2 := (hch.mem j (by omega) h2).1
    by_contra hne
    push Not at hne
    -- apply the bound at a positive rank between `t` and `s`
    have r0 : vj j - A * m * Real.exp (-(c₀ * L ^ 2)) ≤ 0 := t0.trans hne
    have hm := (H hch j (by omega) h2 (min s (C⁻¹ * m / 2)) (r0.trans (le_min sI.1.le (by positivity))) ((min_le_left _ _).trans_lt s1) ?_)
    · have x1 := hm.2.2.2.2.2.1.trans (min_le_left _ _)
      have x2 : C⁻¹ * m ≤ C⁻¹ * m / 2 := x1.trans (min_le_right _ _)
      have : 0 < C⁻¹ * m := by positivity
      linarith
    · have : min s (C⁻¹ * m / 2) ∈ Ioo (0 : ℝ) 1 := ⟨lt_min sI.1 (by positivity), (min_le_left _ _).trans_lt s1⟩
      linarith [position_mono S.P this sI (min_le_left _ _)]
  have tI' : t ∈ Ioo (0 : ℝ) 1 := ⟨tpos, ts.trans_lt s1⟩
  have Yt : S.P.meas.quantile t - cs ≤ R * L := by linarith [position_mono S.P tI' sI ts]
  obtain ⟨tI, t1, t2, t3, t4, t5, t6, t7⟩ := H hch j (by omega) h2 t t0 tI'.2 Yt
  have mt := hS.mu_pos t
  have lt := hS.L_pos t
  have l0 : 0 < L := by
    have := lt.trans_le t4
    exact pos_of_mul_pos_right this C0.le
  have hi : S.Interior (C ^ 2)⁻¹ t := by
    rw [Interior]; refine le_trans ?_ t5
    calc _ ≤ (C ^ 2)⁻¹ * (C * m) := by gcongr
      _ = _ := by field_simp
  have mC : m ≤ C * S.mu t := by rwa [inv_mul_le_iff₀ C0] at t1
  have dt : |t' - t| ≤ κ₁ * S.mu t := by
    refine ht'.trans ?_
    calc κ * m ≤ κ₁ / C * (C * S.mu t) := by gcongr; exact min_le_left _ _
      _ = _ := by field_simp
  obtain ⟨t'I, i1, n1, i2⟩ := Hi t hi t' dt
  have d2 : D * (|t' - t| / S.mu t) * S.L t ≤ C⁻¹ * L / 2 := by
    calc _ ≤ D * (κ * (C * S.mu t) / S.mu t) * (C * L) := by gcongr; exact ht'.trans (by gcongr)
      _ = D * κ * C ^ 2 * L := by field_simp
      _ ≤ D * (1 / (2 * D * C ^ 3)) * C ^ 2 * L := by gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
      _ = _ := by field_simp
  have i3 := abs_le.1 (i2.trans d2)
  have mt' := hS.mu_pos t'
  have q1 : S.mu t ≤ G * S.mu t' := hcc.near_mu hS n1
  have q2 : S.mu t' ≤ G * S.mu t := hcc.near_mu hS n1.symm
  have gg : cellConst ^ (1 + 1) ≤ G := le_self_pow₀ (one_le_pow₀ c1) two_ne_zero
  have lt' := hS.L_pos t'
  have q3 : S.L t ≤ G * S.L t' := (hcc.near_L hS n1).trans (by gcongr)
  have q4 : S.L t' ≤ G * S.L t := (hcc.near_L hS n1.symm).trans (by gcongr)
  have cL : 0 < C⁻¹ * L := by positivity
  have cL' : C⁻¹ * L ≤ L := mul_le_of_le_one_left l0.le (inv_le_one_of_one_le₀ hC)
  have κm : κ * m ≤ m := mul_le_of_le_one_left m0.le ((min_le_right _ _).trans (min_le_left _ _))
  have t'' := abs_le.1 ht'
  have CC : 0 ≤ G * C * D * C ^ 2 := by positivity
  have Cm : m ≤ C * m := le_mul_of_one_le_left m0.le hC
  have CL : L ≤ C * L := le_mul_of_one_le_left l0.le hC
  have gCB : G * C ≤ B := by linarith
  refine ⟨t'I, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [inv_mul_le_iff₀ B0]
    calc m ≤ C * (G * S.mu t') := mC.trans (by gcongr)
      _ = G * C * S.mu t' := by ring
      _ ≤ _ := by gcongr
  · calc _ ≤ G * (C * m) := q2.trans (by gcongr)
      _ = G * C * m := by ring
      _ ≤ _ := by gcongr
  · rw [inv_mul_le_iff₀ B0]
    calc L ≤ C * (G * S.L t') := by rw [inv_mul_le_iff₀ C0] at t3; exact t3.trans (by gcongr)
      _ = G * C * S.L t' := by ring
      _ ≤ _ := by gcongr
  · calc _ ≤ G * (C * L) := q4.trans (by gcongr)
      _ = G * C * L := by ring
      _ ≤ _ := by gcongr
  · refine le_trans ?_ i1
    calc B⁻¹ * m ≤ (G * C * D * C ^ 2)⁻¹ * (G * C * S.mu t') := by
          gcongr
          · linarith
          · calc m ≤ C * (G * S.mu t') := mC.trans (by gcongr)
              _ = _ := by ring
      _ = _ := by field_simp
  · have : B⁻¹ * L ≤ C⁻¹ * L / 2 := by
      calc _ ≤ (2 * C)⁻¹ * L := by gcongr; linarith
        _ = _ := by rw [mul_inv]; ring
    linarith
  · have : B * L = G * C * D * C ^ 2 * L + 2 * (C * L) + R * L := by rw [hB]; ring
    have : 0 ≤ G * C * D * C ^ 2 * L := by positivity
    linarith
  · have : B * m = G * C * D * C ^ 2 * m + 2 * (C * m) + R * m := by rw [hB]; ring
    have : 0 ≤ G * C * D * C ^ 2 * m := by positivity
    have : 0 ≤ R * m := by positivity
    linarith

end RankData
end SGF
