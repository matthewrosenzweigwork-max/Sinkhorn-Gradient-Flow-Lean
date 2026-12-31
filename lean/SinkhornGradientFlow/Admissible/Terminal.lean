module
public import SinkhornGradientFlow.Admissible.Ranks

/-! # The terminal condition and the order of the exponents

Manuscript, Appendix B, lines 13413–13438. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- lines 13425–13427: if nearly the whole last cell is compressed, the terminal condition leaves at least `η_e` of the mass above `a_e + b_e κ₀ L_e` -/
theorem terminal_mass {S : RankData} {bₑ κ₀ : ℝ} {H₁ : ℕ} (q : PTwo ℝ) (hq : S.TerminalRanks bₑ κ₀ H₁ q.meas) :
    let η := (1 - S.cut (S.n - 1)) * S.L 1 ^ (-(H₁ : ℤ))
    0 < η → η < 1 → Metric.ediam (q.meas.quantile '' Ioo (S.cut (S.n - 1)) (1 - 4 * η)) ≤ ENNReal.ofReal (bₑ / S.L 1) →
      η < q.meas.real (Ioi (S.A (S.cut (S.n - 1)) + bₑ * κ₀ * S.L 1)) := by
  intro η h0 h1 hd
  have h : ¬ q.meas.quantile (1 - η) ≤ S.A (S.cut (S.n - 1)) + bₑ * κ₀ * S.L 1 := fun h => hq.1 ⟨hd, h⟩
  rw [Measure.quantile_le_iff _ (by linarith) (by linarith), cdf_eq_real, not_le] at h
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  linarith

theorem Valid.scales_last {S : RankData} (hS : S.Valid) {u : ℝ} (hu : S.cut (S.n - 1) ≤ u) : S.mu u = S.mu 1 ∧ S.L u = S.L 1 := by
  have h3 := hS.three_le
  have e : S.third u = S.third 1 := by rw [third, third, hS.pos_high hu, hS.pos_high (hS.cut_lt_one (by omega)).le]
  rw [hS.mu_eq, hS.mu_eq, hS.L_eq, hS.L_eq, e]; exact ⟨rfl, rfl⟩

/-- lines 13430–13438: the two estimates which explain the order of `H₁` and `P₁`. `D`, `β` are those of (sc:modulus) -/
theorem exponent_orders {D β C δ₀ : ℝ} (hD : 0 ≤ D) (hβ : 0 < β) (hδ : 0 < δ₀) {H₁ P₁ P₂ : ℕ} (hH : 100 * (D + 100) / β < H₁) (hP : H₁ + 100 < P₁)
    (hP₂ : P₁ ≤ P₂) {ϑ : ℝ} (hϑ : 0 < ϑ) : ∀ᶠ S in big, S.HasModulus D β C δ₀ →
    let m := 1 - S.cut (S.n - 1)
    let η := m * S.L 1 ^ (-(H₁ : ℤ))
    S.Fm 1 - S.Fm (1 - 4 * η) ≤ ϑ * (m * S.L 1 ^ (-60 : ℤ)) ∧
    ∀ u ∈ Icc (S.cut (S.n - 1)) 1, ∀ R₀ ∈ Icc (0 : ℝ) 1, R₀ * S.mu u * S.L u ^ (1 - (P₂ : ℤ)) ≤ ϑ * η := by
  have c1 := one_le_cellConst
  have hH' : 100 * (D + 100) < β * H₁ := by rw [div_lt_iff₀ hβ] at hH; linarith
  have hH1 : 1 ≤ H₁ := by
    rcases Nat.eq_zero_or_pos H₁ with rfl | h
    · simp only [CharP.cast_eq_zero, mul_zero] at hH'; linarith
    · exact h
  set B := |C| * cellConst * (4 * cellConst) ^ β with hB
  have B0 : 0 ≤ B := by positivity
  filter_upwards [big_cells, eventually_L (eventually_ge_atTop (4 + 4 * cellConst / δ₀ + B / ϑ + cellConst / ϑ))] with S hS hL hM m η
  obtain ⟨hS, hc⟩ := hS
  have h3 := hS.three_le
  have hl := hL 1
  set L := S.L 1
  have p1 : 0 < 4 * cellConst / δ₀ := by positivity
  have p2 : 0 ≤ B / ϑ := by positivity
  have p3 : 0 < cellConst / ϑ := by positivity
  have L4 : 4 ≤ L := by linarith
  have L0 : 0 < L := by linarith
  have L1 : 1 ≤ L := by linarith
  have mu0 := hS.mu_pos 1
  have he := hS.cut_lt_one (j := S.n - 1) (by omega)
  have m0 : 0 < m := by simp only [m]; linarith
  have mass : cellConst⁻¹ * S.mu 1 ≤ m ∧ m ≤ cellConst * S.mu 1 := by
    have := hc.mass (S.n - 1) (by omega) 1 ⟨he.le, by rw [Nat.sub_add_cancel (by omega), hS.cut_n]⟩
    rwa [Nat.sub_add_cancel (by omega), hS.cut_n] at this
  have mass1 : S.mu 1 ≤ cellConst * m := by
    have := mass.1
    rwa [inv_mul_le_iff₀ (by linarith)] at this
  have pH : L ^ (-(H₁ : ℤ)) ≤ L⁻¹ := by
    rw [zpow_neg, zpow_natCast]; exact inv_anti₀ L0 (le_self_pow₀ L1 (by omega))
  have pH0 : 0 < L ^ (-(H₁ : ℤ)) := zpow_pos L0 _
  constructor
  · set δ := 4 * cellConst * L ^ (-(H₁ : ℤ)) with hd
    have d1 : δ ≤ δ₀ := by
      have : 4 * cellConst / δ₀ ≤ L := by linarith
      rw [div_le_iff₀ hδ] at this
      calc δ ≤ 4 * cellConst * L⁻¹ := by rw [hd]; gcongr
        _ ≤ δ₀ := by rw [← div_eq_mul_inv, div_le_iff₀ L0]; linarith
    have L14 : L⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) L4
    have m1 : m ≤ 1 := by have := hS.cut_mem (j := S.n - 1) (by omega); simp only [m]; linarith [this.1]
    have e1 : 4 * η ≤ 1 := by simp only [η]; nlinarith
    have e0 : 0 ≤ η := by positivity
    have := hM δ (by positivity) d1 1 (right_mem_Icc.2 zero_le_one) (1 - 4 * η) ⟨by linarith, by linarith⟩ (by
      rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)]
      calc 4 * η ≤ 4 * (cellConst * S.mu 1 * L ^ (-(H₁ : ℤ))) := by simp only [η]; gcongr; exact mass.2
        _ = _ := by rw [hd]; ring)
    have k1 : S.Fm 1 - S.Fm (1 - 4 * η) ≤ C * L ^ D * S.mu 1 * δ ^ β := by
      have a1 := abs_nonneg (S.F (1 - 4 * η) - S.F 1)
      have a2 := neg_abs_le (S.Fm (1 - 4 * η) - S.Fm 1)
      linarith
    have k2 : δ ^ β = (4 * cellConst) ^ β * L ^ (-(β * H₁)) := by
      rw [hd, Real.mul_rpow (by positivity) pH0.le, ← Real.rpow_intCast, ← Real.rpow_mul L0.le]
      congr 2; push_cast; ring
    have k3 : L ^ D * L ^ (-(β * H₁)) ≤ L ^ (-60 : ℤ) * L⁻¹ := by
      rw [← Real.rpow_add L0, ← zpow_sub_one₀ L0.ne', ← Real.rpow_intCast]
      refine Real.rpow_le_rpow_of_exponent_le L1 ?_
      push_cast; linarith
    have k4 : B * L⁻¹ ≤ ϑ := by
      have : B / ϑ ≤ L := by linarith
      rw [div_le_iff₀ hϑ] at this
      rw [← div_eq_mul_inv, div_le_iff₀ L0]; linarith
    have z0 : 0 < L ^ (-60 : ℤ) := zpow_pos L0 _
    calc _ ≤ C * L ^ D * S.mu 1 * δ ^ β := k1
      _ ≤ |C| * L ^ D * (cellConst * m) * δ ^ β := by gcongr; exact le_abs_self C
      _ = B * m * (L ^ D * L ^ (-(β * H₁))) := by rw [k2, hB]; ring
      _ ≤ B * m * (L ^ (-60 : ℤ) * L⁻¹) := by gcongr
      _ = (B * L⁻¹) * (m * L ^ (-60 : ℤ)) := by ring
      _ ≤ _ := by gcongr
  · intro u hu R hR
    obtain ⟨e1, e2⟩ := hS.scales_last hu.1
    rw [e1, e2]
    have k1 : L ^ (1 - (P₂ : ℤ)) ≤ L ^ (-(H₁ : ℤ)) * L⁻¹ := by
      rw [← zpow_sub_one₀ L0.ne']; exact zpow_le_zpow_right₀ L1 (by omega)
    have k4 : cellConst * L⁻¹ ≤ ϑ := by
      have : cellConst / ϑ ≤ L := by linarith
      rw [div_le_iff₀ hϑ] at this
      rw [← div_eq_mul_inv, div_le_iff₀ L0]; linarith
    calc R * S.mu 1 * L ^ (1 - (P₂ : ℤ)) ≤ 1 * (cellConst * m) * (L ^ (-(H₁ : ℤ)) * L⁻¹) := by gcongr; exact hR.2
      _ = (cellConst * L⁻¹) * η := by simp only [η]; ring
      _ ≤ _ := by gcongr

end RankData
end SGF
