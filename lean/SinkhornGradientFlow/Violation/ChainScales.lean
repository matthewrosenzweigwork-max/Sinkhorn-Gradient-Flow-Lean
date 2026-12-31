module
public import SinkhornGradientFlow.Violation.ChainBasic

/-! # Scales and means on the chain

Manuscript, Appendix B, lines 14362–14404: the ranks between `u_j` and `v_j` have the scales of the chain, and the means `A(u_j)`, `A₋(v_j)` are `c_* + O(1/L)`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- every rank between those of `a` and `b` is a rank of a position between them -/
theorem exists_position {q : Measure ℝ} [IsProbabilityMeasure q] {a b t : ℝ} (hab : a ≤ b) (h1 : q.real (Iio a) ≤ t) (h2 : t ≤ q.real (Iic b)) :
    ∃ y ∈ Icc a b, IsRank q y t := by
  have h0 : 0 ≤ t := measureReal_nonneg.trans h1
  rcases le_or_gt t (q.real (Iic a)) with h | h
  · exact ⟨a, left_mem_Icc.2 hab, h1, h⟩
  · have t0 : 0 < t := measureReal_nonneg.trans_lt h
    rcases (h2.trans measureReal_le_one).lt_or_eq with t1 | rfl
    · exact ⟨q.quantile t, ⟨(isRank_Iic a).le_quantile h t1, (isRank_Iic b).quantile_le h2 t0 t1⟩, isRank_quantile ⟨t0, t1⟩⟩
    · exact ⟨b, right_mem_Icc.2 hab, measureReal_le_one, h2⟩

/-- the scales at all ranks between `u_j` and `v_j` -/
theorem chain_scales {A R₀ : ℝ} (hA : 1 ≤ A) (hR : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ S in big, ∀ {c₀ h m L cs ss : ℝ} {Q : ℕ → PTwo ℝ} {ν : PTwo ℝ}
    {k J : ℕ} {uj vj aj bj : ℕ → ℝ}, (∀ j ≤ k, S.TestHigh R₀ P₂ (Q j).meas) → Chain S A c₀ Q ν h k J m L cs ss uj vj aj bj → ∀ j ≤ k, k ≤ j + J →
      (∀ t ∈ Icc (uj j) (vj j), S.Near 3 (uj j) t ∧ B⁻¹ * m ≤ S.mu t ∧ S.mu t ≤ B * m ∧ B⁻¹ * L ≤ S.L t ∧ S.L t ≤ B * L) ∧
      S.Interior (B⁻¹ ^ 2) ss ∧ ∃ y ∈ Icc (aj j) (bj j), IsRank (Q j).meas y ss := by
  have c1 := one_le_cellConst
  set G₁ := cellConst ^ (3 + 1) with hG₁
  have G1 : 1 ≤ G₁ := one_le_pow₀ c1
  set G := G₁ ^ 2 with hG
  have G2 : 1 ≤ G := one_le_pow₀ G1
  have G12 : G₁ ≤ G := le_self_pow₀ G1 two_ne_zero
  have A0 : 0 < A := by linarith
  have G0 : 0 < G := by linarith
  have G10 : 0 < G₁ := by linarith
  have AB : A ≤ G * A := le_mul_of_one_le_left A0.le G2
  refine ⟨G * A, hA.trans AB, ?_⟩
  filter_upwards [big_cells, near_high hR (show 2 ≤ P₂ by omega), chain_large A0 (eventually_ge_atTop (1 + A ^ 2 / R₀))] with S hS hn hL c₀ h m L cs ss Q ν k J uj vj aj bj hQ hc j h1 h2
  obtain ⟨hS, hcell⟩ := hS
  have big := hL hc
  have m0 := hc.m_pos hS A0
  have h1' : j ≤ k + 1 := by omega
  obtain ⟨r1, r2⟩ := hc.ranks j h1' h2
  obtain ⟨uI, vI, sI⟩ := hc.rank_mem hS h1' h2
  have huv := (hc.pos hS h1' h2).2
  have ab := hc.le j h1' h2
  obtain ⟨p1, p2, p3, p4⟩ := hc.scales j h1' h2 _ (.inl rfl)
  have ip : 0 < A ^ 2 / R₀ := by positivity
  have L1 : 1 ≤ L := by linarith
  have l0 : 0 < L := by linarith
  have wd : bj j - aj j ≤ R₀ * S.L (uj j) := by
    have k1 := (hc.width j h1 h2).trans (mul_le_of_le_one_right A0.le (zpow_le_one_of_nonpos₀ L1 (by norm_num)))
    have k2 : A ^ 2 ≤ L * R₀ := by rw [← div_le_iff₀ hR]; linarith
    calc _ ≤ A := k1
      _ ≤ R₀ * (A⁻¹ * L) := by rw [show R₀ * (A⁻¹ * L) = L * R₀ / A by field_simp, le_div_iff₀ A0]; linarith [sq A]
      _ ≤ _ := by gcongr
  have scal : ∀ t ∈ Icc (uj j) (vj j), S.Near 3 (uj j) t ∧ (G * A)⁻¹ * m ≤ S.mu t ∧ S.mu t ≤ G * A * m ∧ (G * A)⁻¹ * L ≤ S.L t ∧ S.L t ≤ G * A * L := fun t ht => by
    have hnear : S.Near 3 (uj j) t := by
      obtain ⟨y, hy, ry⟩ := exists_position ab r1 (huv.le.trans r2)
      obtain ⟨z, hz, rz⟩ := exists_position ab (r1.trans ht.1) (ht.2.trans r2)
      rcases le_or_gt y z with hyz | hyz
      · exact hn _ (hQ j h1) y z _ _ ry rz hyz (by linarith [hy.1, hz.2]) ht.1
      · have := le_antisymm ht.1 (rz.le_of_lt ry hyz)
        rw [← this]; exact (near_self hS uI).mono (by norm_num)
    have t1 : S.mu (uj j) ≤ G * S.mu t := hcell.near_mu hS hnear
    have t2 : S.mu t ≤ G * S.mu (uj j) := hcell.near_mu hS hnear.symm
    have t3 : S.L (uj j) ≤ G₁ * S.L t := hcell.near_L hS hnear
    have t4 : S.L t ≤ G₁ * S.L (uj j) := hcell.near_L hS hnear.symm
    have mt := hS.mu_pos t
    have lt := hS.L_pos t
    have lu := hS.L_pos (uj j)
    have e (x : ℝ) : (G * A)⁻¹ * x = G⁻¹ * (A⁻¹ * x) := by rw [mul_inv]; ring
    refine ⟨hnear, ?_, ?_, ?_, ?_⟩
    · rw [e, inv_mul_le_iff₀ G0]; linarith
    · calc _ ≤ G * (A * m) := t2.trans (by gcongr)
        _ = _ := by ring
    · rw [e, inv_mul_le_iff₀ G0]; exact p3.trans (t3.trans (by gcongr))
    · calc _ ≤ G * (A * L) := t4.trans (by gcongr)
        _ = _ := by ring
  obtain ⟨d1, d2⟩ := hc.mid j h1' h2
  have dA : 0 < A⁻¹ * m := by positivity
  refine ⟨scal, ?_, exists_position ab (by linarith) (by linarith)⟩
  have k1 := (scal ss ⟨by linarith, by linarith⟩).2.2.1
  rw [Interior]
  have k2 : (G * A)⁻¹ ^ 2 * S.mu ss ≤ A⁻¹ * m := by
    calc _ ≤ (G * A)⁻¹ ^ 2 * (G * A * m) := by gcongr
      _ = (G * A)⁻¹ * m := by field_simp
      _ ≤ _ := by gcongr
  exact k2.trans (le_min (by linarith [uI.1]) (by linarith [vI.2]))

/-- (sc:changes-of-mean) for `P`, for small changes -/
theorem mean_change (k : ℕ) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ S in big, ∀ s u v u' v' δ : ℝ, S.Near k s u → S.Near k s v → S.Near k s u' → S.Near k s v' →
    u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → u' ∈ Icc (0 : ℝ) 1 → v' ∈ Icc (0 : ℝ) 1 → c * S.mu s ≤ v - u → c * S.mu s ≤ v' - u' → 0 ≤ δ → δ ≤ 1 →
      |u - u'| ≤ δ * S.mu s → |v - v'| ≤ δ * S.mu s → |rankMean S.P.meas u v - rankMean S.P.meas u' v'| ≤ C * √δ * S.L s := by
  obtain ⟨C, hC, N, h⟩ := exists_change_of_mean k hc
  refine ⟨2 * C, by linarith, ?_⟩
  filter_upwards [big_valid, eventually_of_large ⟨N, h⟩] with S hS h s u v u' v' δ n1 n2 n3 n4 hu hv hu' hv' g1 g2 hδ hδ1 d1 d2
  have k := h s u v u' v' δ n1 n2 n3 n4 g1 g2 d1 d2
  have ht := hS.tau_pos
  have p := mul_pos hc (hS.mu_pos s)
  rw [hS.rankMean_P hu.1 (by linarith) hv.2, hS.rankMean_P hu'.1 (by linarith) hv'.2, ← sub_div, abs_div, abs_of_pos ht, div_le_iff₀ ht]
  rw [hS.len_eq] at k
  have sq : δ ≤ √δ := by
    have := Real.sq_sqrt hδ
    have s1 : √δ ≤ 1 := Real.sqrt_le_one.2 hδ1
    nlinarith [Real.sqrt_nonneg δ]
  have l0 := hS.L_pos s
  refine k.trans ?_
  calc _ ≤ C * (√δ + √δ) * (S.τ * S.L s) := by gcongr
    _ = _ := by ring

/-- lines 14394–14402: the two means at the ends of the rank interval -/
theorem chain_means {A R₀ : ℝ} (hA : 1 ≤ A) (hR : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ S in big, ∀ {c₀ h m L cs ss : ℝ} {Q : ℕ → PTwo ℝ} {ν : PTwo ℝ}
    {k J : ℕ} {uj vj aj bj : ℕ → ℝ}, (∀ j ≤ k, S.TestHigh R₀ P₂ (Q j).meas) → Chain S A c₀ Q ν h k J m L cs ss uj vj aj bj → ∀ j ≤ k, k ≤ j + J →
      |S.A (uj j) - cs| ≤ C * L ^ (-20 : ℤ) ∧ |S.Am (vj j) - cs| ≤ C * L ^ (-20 : ℤ) := by
  obtain ⟨B, hB, H⟩ := chain_scales hA hR hP
  have A0 : 0 < A := by linarith
  have B0 : 0 < B := by linarith
  obtain ⟨D, hD, Hm⟩ := mean_change 4 (c := (A * B)⁻¹) (by positivity)
  obtain ⟨D', hD', Hm'⟩ := mean_change 7 (c := (A * B)⁻¹) (by positivity)
  have D0 : 0 < D := by linarith
  have D0' : 0 < D' := by linarith
  refine ⟨A + (D + D') * (A * B) * B, by positivity, ?_⟩
  filter_upwards [big_valid, H, Hm, Hm', chain_large A0 (eventually_ge_atTop (1 + A ^ 2 + A * B))] with S hS H Hm Hm' hL c₀ h m L cs ss Q ν k J uj vj aj bj hQ hc j h1 h2
  have big := hL hc
  have m0 := hc.m_pos hS A0
  have h1' : j ≤ k + 1 := by omega
  obtain ⟨scal, -, -⟩ := H hQ hc j h1 h2
  obtain ⟨uI, vI, sI⟩ := hc.rank_mem hS h1' h2
  obtain ⟨m1, m2⟩ := hc.mid j h1' h2
  have hn := hc.near j h1' h2
  have hM := hc.mean j h1' h2
  have dA : 0 < A⁻¹ * m := by positivity
  have huv : uj j ≤ vj j := by linarith
  obtain ⟨nu, u1, u2, u3, u4⟩ := scal _ (left_mem_Icc.2 huv)
  obtain ⟨nv, v1, v2, v3, v4⟩ := scal _ (right_mem_Icc.2 huv)
  have pAB : 0 < A * B := by positivity
  have L1 : 1 ≤ L := by nlinarith [sq_nonneg A]
  have l0 : 0 < L := by linarith
  have iL : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ L1
  have z60 : L ^ (-60 : ℤ) = L⁻¹ ^ 60 := by rw [inv_pow]; exact zpow_neg L 60
  have z20 : L ^ (-20 : ℤ) = L⁻¹ ^ 20 := by rw [inv_pow]; exact zpow_neg L 20
  rw [z60] at hn
  rw [z20] at hM ⊢
  set l := L⁻¹ with hl
  have l1 : 0 < l := by positivity
  have small : A * m * l ^ 60 ≤ A⁻¹ * m := by
    have a1 : A ^ 2 * l ≤ 1 := by
      rw [hl, ← div_eq_mul_inv, div_le_iff₀ l0]; linarith
    have a2 : l ^ 60 ≤ l := pow_le_of_le_one l1.le iL (by norm_num)
    calc A * m * l ^ 60 ≤ A * m * l := by gcongr
      _ = A⁻¹ * m * (A ^ 2 * l) := by field_simp
      _ ≤ _ := mul_le_of_le_one_right dA.le a1
  have a1 := abs_nonneg (S.F (uj j) - vj j)
  have a2 := abs_nonneg (S.Fm (vj j) - uj j)
  have hF := abs_le.1 (by linarith : |S.F (uj j) - vj j| ≤ A * m * l ^ 60)
  have hFm := abs_le.1 (by linarith : |S.Fm (vj j) - uj j| ≤ A * m * l ^ 60)
  set δ := A * B * l ^ 60 with hδ
  have δ0 : 0 ≤ δ := by positivity
  have δ1 : δ ≤ 1 := by
    have a1 : A * B * l ≤ 1 := by rw [hl, ← div_eq_mul_inv, div_le_iff₀ l0]; nlinarith [sq_nonneg A]
    have a2 : l ^ 60 ≤ l := pow_le_of_le_one l1.le iL (by norm_num)
    exact (mul_le_mul_of_nonneg_left a2 pAB.le).trans a1
  have dm (t : ℝ) (ht : B⁻¹ * m ≤ S.mu t) : A * m * l ^ 60 ≤ δ * S.mu t := by
    have : m ≤ B * S.mu t := by rwa [inv_mul_le_iff₀ B0] at ht
    calc _ ≤ A * (B * S.mu t) * l ^ 60 := by gcongr
      _ = _ := by rw [hδ]; ring
  have cm (t : ℝ) (ht : S.mu t ≤ B * m) : (A * B)⁻¹ * S.mu t ≤ A⁻¹ * m := by
    calc _ ≤ (A * B)⁻¹ * (B * m) := by gcongr
      _ = _ := by field_simp
  have sδ : √δ ≤ A * B * l ^ 30 := by
    rw [Real.sqrt_le_left (by positivity)]
    have : 1 ≤ A * B := one_le_mul_of_one_le_of_one_le hA hB
    calc δ = A * B * 1 * l ^ 60 := by rw [hδ]; ring
      _ ≤ A * B * (A * B) * l ^ 60 := by gcongr
      _ = _ := by ring
  have fin (t D : ℝ) (hD : 0 < D) (ht : S.L t ≤ B * L) : D * √δ * S.L t ≤ D * (A * B) * B * l ^ 20 := by
    have lt := hS.L_pos t
    calc _ ≤ D * (A * B * l ^ 30) * (B * L) := by gcongr
      _ = D * (A * B) * B * l ^ 29 := by rw [hl]; field_simp
      _ ≤ _ := by gcongr _ * ?_; exact pow_le_pow_of_le_one l1.le iL (by norm_num)
  have E1 := fin _ D D0 u4
  have E2 := fin _ D' D0' u4
  have mv : S.mu (uj j) ≤ B * m := u2
  have FI : S.F (uj j) ∈ Icc (0 : ℝ) 1 := (hS.g_F uI).1
  have FmI : S.Fm (vj j) ∈ Icc (0 : ℝ) 1 := (hS.g_Fm vI).1
  have nFm : S.Near 1 (vj j) (S.Fm (vj j)) := by
    obtain ⟨S', hS', hr⟩ := hS.exists_reflection
    have k := (hS'.near_F (s := 1 - vj j) ⟨by linarith [vI.2], by linarith [vI.1]⟩).neg hS' hS hr.symm
    rwa [hS.F_neg hS' hr ⟨by linarith [vI.2], by linarith [vI.1]⟩, sub_sub_cancel, sub_sub_cancel] at k
  have k1 := Hm (uj j) (uj j) (S.F (uj j)) (uj j) (vj j) δ ((near_self hS uI).mono (by norm_num)) ((hS.near_F uI).mono (by norm_num)) ((near_self hS uI).mono (by norm_num))
    (nv.mono (by norm_num)) uI FI uI vI ((cm _ u2).trans (by linarith)) ((cm _ u2).trans (by linarith)) δ0 δ1 (by rw [sub_self, abs_zero]; have := hS.mu_pos (uj j); positivity)
    ((abs_le.2 hF).trans (dm _ u1))
  have k2 := Hm' (uj j) (S.Fm (vj j)) (vj j) (uj j) (vj j) δ ((Near.trans hS nv nFm).mono (by norm_num)) (nv.mono (by norm_num)) ((near_self hS uI).mono (by norm_num))
    (nv.mono (by norm_num)) FmI vI uI vI ((cm _ u2).trans (by linarith)) ((cm _ u2).trans (by linarith)) δ0 δ1 ((abs_le.2 hFm).trans (dm _ u1))
    (by rw [sub_self, abs_zero]; have := hS.mu_pos (uj j); positivity)
  have q1 : 0 ≤ D * (A * B) * B * l ^ 20 := by positivity
  have q2 : 0 ≤ D' * (A * B) * B * l ^ 20 := by positivity
  have e : (A + (D + D') * (A * B) * B) * l ^ 20 = A * l ^ 20 + D * (A * B) * B * l ^ 20 + D' * (A * B) * B * l ^ 20 := by ring
  rw [e, RankData.A, RankData.Am]
  constructor
  · linarith [abs_sub_le (rankMean S.P.meas (uj j) (S.F (uj j))) (rankMean S.P.meas (uj j) (vj j)) cs]
  · linarith [abs_sub_le (rankMean S.P.meas (S.Fm (vj j)) (vj j)) (rankMean S.P.meas (uj j) (vj j)) cs]

/-- lines 14391–14393: positions near one with an interior rank belong to the range of (sc:approxC) -/
theorem near_inRange {a₀ : ℝ} (ha : 0 < a₀) (C₀ : ℝ) {α : ℝ} (hα : 0 < α) : ∀ᶠ S in big, ∀ q ν : PTwo ℝ, CloseCross S a₀ C₀ q ν →
    ∀ x s, IsRank q.meas x s → S.Interior α s → ∀ y, |y - x| ≤ 1 / S.τ ^ 10 / 2 → InRange S ν y := by
  obtain ⟨c, C, -, -, -, h⟩ := interior_tail ha C₀
  filter_upwards [h α hα] with S h q ν hc x s hx hi y hy
  rcases hc with rfl | ⟨-, hq, -⟩
  · exact .inl rfl
  · refine .inr ?_
    have := h q hq x s hx hi
    have := abs_sub_abs_le_abs_sub y x
    linarith

/-- a multiple of `L` is below the range -/
theorem eventually_range (R : ℝ) : ∀ᶠ S in big, ∀ s : ℝ, R * S.L s ≤ 1 / S.τ ^ 10 / 2 ∧ 1 ≤ 1 / S.τ ^ 10 / 2 := by
  have c1 := one_le_cellConst
  filter_upwards [big_cells, tendsto_inv_tau.eventually_ge_atTop (2 + 2 * (|R| * cellConst))] with S hS hu s
  obtain ⟨hS, hc⟩ := hS
  have ht := hS.tau_pos
  have k1 := hc.L_le hS s
  have l0 := hS.L_pos s
  have p : 0 ≤ |R| * cellConst := by positivity
  have u1 : 1 ≤ S.τ⁻¹ := by linarith
  have u0 : 0 < S.τ⁻¹ := by linarith
  have e : 1 / S.τ ^ 10 = S.τ⁻¹ ^ 10 := by rw [one_div, inv_pow]
  have k2 : S.τ⁻¹ ^ 2 ≤ S.τ⁻¹ ^ 10 := pow_le_pow_right₀ u1 (by norm_num)
  rw [e]
  constructor
  · calc _ ≤ |R| * (cellConst * S.τ⁻¹) := by gcongr; exact le_abs_self R
      _ ≤ S.τ⁻¹ ^ 2 / 2 := by nlinarith
      _ ≤ _ := by linarith
  · nlinarith

end RankData
end SGF
