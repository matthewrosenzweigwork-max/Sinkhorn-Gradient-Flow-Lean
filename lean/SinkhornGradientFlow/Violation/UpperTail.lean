module
public import SinkhornGradientFlow.Violation.FarStats
public import SinkhornGradientFlow.Violation.PositionCoarse
public import SinkhornGradientFlow.Admissible.Wide

/-! # Ranks in the last cell

Manuscript, Appendix B, lines 14269–14280 and 14844–14857, 14897–14905: the upper averages at a rank of the last cell, the logarithm of an upper rank, and `L(s) = o(ℓ)`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

theorem upAvg_eq (P : Measure ℝ) (s : ℝ) : upAvg P.quantile s = rankMean P s 1 := rfl

/-- the upper average of the target exceeds the quantile by at most `C L(1)` on the last cell -/
theorem upper_excess : ∃ C : ℝ, 0 < C ∧ ∀ᶠ S in big, ∀ s : ℝ, S.cut (S.n - 1) ≤ s → s < 1 → upAvg S.P.meas.quantile s - S.P.meas.quantile s ≤ C * S.L 1 := by
  have G1 := one_le_cellConst
  refine ⟨Real.exp 3 * cellConst, by positivity, ?_⟩
  filter_upwards [big_cells] with S hc s h1 h2
  obtain ⟨hS, hc⟩ := hc
  have hT := hS.target
  have t0 := hS.tau_pos
  have h3 := hS.three_le
  have s0 : 0 < s := (hS.cut_pos (by omega) (by omega)).trans_le h1
  have m : s ∈ Ioo (0 : ℝ) 1 := ⟨s0, h2⟩
  set z := S.p.meas.quantile s with hz
  have e1 : S.pos 1 ≤ z := by
    have := hS.quantile_mono (hS.clip_mem_Ioo 1) m (by rw [hS.clip_high (hS.cut_lt_one (by omega)).le]; exact h1)
    exact this
  have md : mode S.U ≤ S.pos 1 := by
    rw [hS.pos_high (hS.cut_lt_one (by omega)).le]; linarith [hc.last]
  have e2 : upAvg S.P.meas.quantile s = cellMean S.p.meas z ⊤ / S.τ := by
    rw [upAvg_eq, ← hS.rankMean_cell (EReal.coe_lt_top z), rankOf_coe, rankOf_top, hz, hT.real_Iic_quantile m]
  rw [e2, hS.quantile_P m.1 m.2, ← hz, ← sub_div]
  have k1 := (hT.mean_excess (md.trans e1)).2
  have q0 := hc.nq_pos hS 1
  have k2 : S.n * S.third 1 ≤ cellConst * (1 + deriv S.U z) := by
    refine (hc.slope_ends 1 (.inr (hS.cut_lt_one (by omega)).le)).trans ?_
    rw [abs_of_nonneg (hT.deriv_nonneg md)]
    have := hT.deriv_mono e1
    gcongr; linarith
  have d0 := hT.deriv_nonneg (md.trans e1)
  have eL : S.L 1 = (S.n * S.third 1)⁻¹ / S.τ := by rw [← hS.tau_mul_L]; field_simp
  rw [eL, mul_div_assoc']
  gcongr
  refine k1.trans ?_
  rw [div_eq_mul_inv, mul_assoc]
  gcongr
  rw [← div_eq_mul_inv, le_div_iff₀ q0, inv_mul_le_iff₀ (by linarith)]
  linarith [k2]

/-- the same for the initial Gaussian law, (sc:gausslip) -/
theorem gaussian_excess : ∃ C : ℝ, 0 < C ∧ ∀ S : RankData, S.Valid → ∀ Γ : PTwo ℝ, Γ.meas = (gaussianReal 0 1).map (fun x => x / S.τ) → ∀ s ∈ Ioo (0 : ℝ) 1,
    upAvg Γ.meas.quantile s - Γ.meas.quantile s ≤ C * (upAvg S.P.meas.quantile s - S.P.meas.quantile s) := by
  obtain ⟨C, hC, H⟩ := gaussian_increment_le
  refine ⟨C, hC, fun S hS Γ hΓ s hs => ?_⟩
  have p : 0 < 1 - s := by linarith [hs.2]
  have I (q : PTwo ℝ) : IntervalIntegrable q.meas.quantile volume s 1 := intervalIntegrable_quantile q ⟨hs.1.le, hs.2.le⟩ ⟨zero_le_one, le_rfl⟩
  have e (q : PTwo ℝ) : upAvg q.meas.quantile s - q.meas.quantile s = (1 - s)⁻¹ * ∫ t in s..1, (q.meas.quantile t - q.meas.quantile s) := by
    rw [intervalIntegral.integral_sub (I q) (by simp), intervalIntegral.integral_const, upAvg, smul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ p.ne', one_mul]
  rw [e, e, mul_left_comm]
  have k : ∫ t in s..1, (Γ.meas.quantile t - Γ.meas.quantile s) ≤ ∫ t in s..1, C * (S.P.meas.quantile t - S.P.meas.quantile s) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hs.2.le ((I Γ).sub (by simp)) (((I S.P).sub (by simp)).const_mul C) fun t ht => ?_
    exact H S hS Γ hΓ s hs t ⟨hs.1.trans ht.1, ht.2⟩ ht.1.le
  rw [intervalIntegral.integral_const_mul] at k
  gcongr

/-- a clipped position of the target, in terms of its scale -/
theorem pos_sq_le {S : RankData} (hS : S.Valid) (hK : 1 ≤ S.K) (u : ℝ) : S.pos u ^ 2 ≤ 98 + 24 * S.L u := by
  have hT := hS.target
  have q0 := hS.third_pos u
  have k := hT.density_le (S.pos u)
  rw [← hS.third_cube, ← Real.log_le_iff_le_exp (by positivity), Real.log_pow] at k
  have k2 : -Real.log (S.third u) ≤ S.L u := by
    rw [← Real.log_inv]
    refine (Real.log_le_self (inv_pos.2 q0).le).trans ?_
    rw [hS.L_eq, div_eq_mul_inv]; exact le_mul_of_one_le_left (inv_pos.2 q0).le hK
  have hm := hT.abs_mode_le
  have m2 : mode S.U ^ 2 ≤ 49 := by rw [← sq_abs]; nlinarith [abs_nonneg (mode S.U)]
  push_cast at k
  nlinarith [sq_nonneg (S.pos u - 2 * mode S.U)]

/-- the positions relative to the clipped position of `u_k` -/
theorem pos_from_centre {A : ℝ} (hA : 1 ≤ A) : ∃ D : ℝ, 0 < D ∧ ∀ᶠ S in big, ∀ {c₀ h m L cs ss : ℝ} {Q : ℕ → PTwo ℝ} {ν : PTwo ℝ} {k J : ℕ}
    {uj vj aj bj : ℕ → ℝ}, Chain S A c₀ Q ν h k J m L cs ss uj vj aj bj → ∀ s ∈ Ioo (0 : ℝ) 1, ∀ l, L ≤ l → |S.P.meas.quantile s - cs| ≤ 2 * l →
      |S.p.meas.quantile s - S.pos (uj k)| ≤ D * (S.τ * l) := by
  have A0 : 0 < A := by linarith
  obtain ⟨B, hB, He⟩ := chain_ends hA
  refine ⟨2 + B * A, by positivity, ?_⟩
  filter_upwards [big_valid, He] with S hS He c₀ h m L cs ss Q ν k J uj vj aj bj hc s hs l hl hY
  have t0 := hS.tau_pos
  obtain ⟨-, e1⟩ := He hc k (by omega) (by omega)
  have L3 := (hc.scales k (by omega) (by omega) _ (.inl rfl)).2.2.2
  rw [hS.Y_clip] at e1
  rw [hS.quantile_P hs.1 hs.2] at hY
  have e : S.p.meas.quantile s - S.pos (uj k) = S.τ * ((S.p.meas.quantile s / S.τ - cs) + (cs - S.pos (uj k) / S.τ)) := by field_simp; ring
  rw [e, abs_mul, abs_of_pos t0]
  calc _ ≤ S.τ * (2 * l + B * (A * L)) := by
        gcongr; exact (abs_add_le _ _).trans (add_le_add hY (e1.trans (by gcongr)))
    _ ≤ S.τ * (2 * l + B * (A * l)) := by gcongr
    _ = _ := by ring

/-- lines 14844–14856: `L(s)` is small compared with `ℓ` if `L` is -/
theorem scale_small {A : ℝ} (hA : 1 ≤ A) : ∀ δ > 0, ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ S in big, ∀ {c₀ h m L cs ss : ℝ} {Q : ℕ → PTwo ℝ} {ν : PTwo ℝ} {k J : ℕ}
    {uj vj aj bj : ℕ → ℝ}, Chain S A c₀ Q ν h k J m L cs ss uj vj aj bj → ∀ s ∈ Ioo (0 : ℝ) 1, ∀ l, R * L ≤ l → |S.P.meas.quantile s - cs| ≤ 2 * l →
      S.L s ≤ δ * l := by
  intro δ hδ
  have A0 : 0 < A := by linarith
  obtain ⟨D, hD, H⟩ := pos_from_centre hA
  set r := D / δ with hr
  set E := Real.exp (cellConst * r + (cellConst * r) ^ 2) with hE
  have E0 : 0 < E := Real.exp_pos _
  refine ⟨1 + E * A / δ, le_add_of_nonneg_right (by positivity), ?_⟩
  filter_upwards [big_cells, H, chain_large A0 (eventually_ge_atTop 1)] with S hc H hL c₀ h m L cs ss Q ν k J uj vj aj bj hch s hs l hl hY
  obtain ⟨hS, hc⟩ := hc
  have t0 := hS.tau_pos
  have L1 := hL hch
  have L0 : 0 < L := by linarith
  have q0 : 0 < E * A / δ := by positivity
  have hl1 : L ≤ l := by nlinarith
  have l0 : 0 < l := by linarith
  by_contra hne
  push Not at hne
  have k1 := (hS.pos_sub_le (u := uj k) hs).trans (H hch s hs l hl1 hY)
  have Ls := hS.L_pos s
  have k2 : |S.pos (uj k) - S.pos s| ≤ r * S.len s := by
    rw [abs_sub_comm, hS.len_eq]
    refine k1.trans ?_
    calc D * (S.τ * l) = r * (S.τ * (δ * l)) := by rw [hr]; field_simp
      _ ≤ _ := by gcongr
  have k3 := hc.mu_of_pos hS (by positivity : 0 ≤ r) k2
  rw [← hE] at k3
  have i1 := (hS.mu_mul_L_sq s).1
  have i2 := (hS.mu_mul_L_sq (uj k)).1
  have m0 := hS.mu_pos s
  have Lu := hS.L_pos (uj k)
  have k4 : S.L s ^ 2 ≤ (E * S.L (uj k)) ^ 2 := by
    refine le_of_mul_le_mul_left ?_ m0
    calc _ = S.mu (uj k) * S.L (uj k) ^ 2 := by rw [i1, i2]
      _ ≤ E ^ 2 * S.mu s * S.L (uj k) ^ 2 := by gcongr
      _ = _ := by ring
  have k5 := (pow_le_pow_iff_left₀ Ls.le (by positivity) two_ne_zero).1 k4
  have L3 := (hch.scales k (by omega) (by omega) _ (.inl rfl)).2.2.2
  have k6 : S.L s ≤ E * A * L := k5.trans (by rw [mul_assoc]; gcongr)
  have k7 : E * A * L ≤ δ * l := by
    calc _ = δ * (E * A / δ * L) := by field_simp
      _ ≤ _ := by gcongr; linarith
  linarith

/-- lines 14900–14904: the logarithm of an upper rank -/
theorem log_upper_rank {A C₁ : ℝ} (hA : 1 ≤ A) (hC₁ : 1 ≤ C₁) : ∀ η > 0, ∀ᶠ S in big, ∀ {c₀ h m L cs ss : ℝ} {Q : ℕ → PTwo ℝ} {ν : PTwo ℝ} {k J : ℕ}
    {uj vj aj bj : ℕ → ℝ}, Chain S A c₀ Q ν h k J m L cs ss uj vj aj bj → ∀ s ∈ Ioo (0 : ℝ) 1, ∀ l, L ≤ l → |S.P.meas.quantile s - cs| ≤ 2 * l →
      √(Real.log (C₁ / (1 - s))) ≤ η * l := by
  intro η hη
  have A0 : 0 < A := by linarith
  obtain ⟨D, hD, H⟩ := pos_from_centre hA
  have lC : 0 ≤ Real.log C₁ := Real.log_nonneg hC₁
  set X := Real.log C₁ + 203 + 8 * 98 + 8 * 24 * A with hX
  have X0 : 0 < X := by positivity
  filter_upwards [big_valid, H, chain_large A0 (eventually_ge_atTop (1 + 2 * X / η ^ 2)), tendsto_K.eventually_ge_atTop 1,
    tendsto_inv_tau.eventually_ge_atTop (4 * D / η)] with S hS H hL hK hu c₀ h m L cs ss Q ν k J uj vj aj bj hch s hs l hl hY
  have t0 := hS.tau_pos
  have big := hL hch
  have p0 : 0 < 2 * X / η ^ 2 := by positivity
  have L1 : 1 ≤ L := by linarith
  have L0 : 0 < L := by linarith
  have l0 : 0 < l := by linarith
  have L3 := (hch.scales k (by omega) (by omega) _ (.inl rfl)).2.2.2
  have k1 := H hch s hs l hl hY
  have k2 := pos_sq_le hS hK (uj k)
  set z := S.p.meas.quantile s with hz
  have k3 := tail_ge hS z
  rw [hz, hS.target.real_Ioi_quantile hs, ← hz] at k3
  have p : 0 < 1 - s := by linarith [hs.2]
  have k4 : Real.log (C₁ / (1 - s)) ≤ Real.log C₁ + (203 + 4 * z ^ 2) := by
    rw [Real.log_div (by linarith) p.ne']
    have := (Real.le_log_iff_exp_le p).2 k3
    linarith
  refine Real.sqrt_le_iff.2 ⟨by positivity, k4.trans ?_⟩
  have z1 : (z - S.pos (uj k)) ^ 2 ≤ D ^ 2 * S.τ ^ 2 * l ^ 2 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) k1 2).trans (le_of_eq (by ring))
  have z2 : z ^ 2 ≤ 2 * S.pos (uj k) ^ 2 + 2 * (D ^ 2 * S.τ ^ 2 * l ^ 2) := by nlinarith [sq_nonneg (z - 2 * S.pos (uj k))]
  have z3 : 8 * (D ^ 2 * S.τ ^ 2 * l ^ 2) ≤ η ^ 2 / 2 * l ^ 2 := by
    have a1 : 4 * D * S.τ ≤ η := by
      have := mul_le_mul_of_nonneg_right hu t0.le
      rw [inv_mul_cancel₀ t0.ne', div_mul_eq_mul_div, div_le_one hη] at this; exact this
    have a2 : (4 * D * S.τ) ^ 2 ≤ η ^ 2 := by gcongr
    nlinarith [sq_nonneg l, mul_le_mul_of_nonneg_right a2 (sq_nonneg l)]
  have z4 : X * L ≤ η ^ 2 / 2 * l ^ 2 := by
    have a1 : 2 * X / η ^ 2 ≤ L := by linarith
    rw [div_le_iff₀ (by positivity)] at a1
    calc X * L ≤ (η ^ 2 / 2 * L) * L := by gcongr; linarith
      _ = η ^ 2 / 2 * L ^ 2 := by ring
      _ ≤ _ := by gcongr
  have z5 : Real.log C₁ + 203 + 8 * 98 ≤ (Real.log C₁ + 203 + 8 * 98) * L := le_mul_of_one_le_right (by positivity) L1
  have z6 : (η * l) ^ 2 = η ^ 2 / 2 * l ^ 2 + η ^ 2 / 2 * l ^ 2 := by ring
  have z7 : X * L = (Real.log C₁ + 203 + 8 * 98) * L + 8 * 24 * (A * L) := by rw [hX]; ring
  linarith

end RankData
end SGF
