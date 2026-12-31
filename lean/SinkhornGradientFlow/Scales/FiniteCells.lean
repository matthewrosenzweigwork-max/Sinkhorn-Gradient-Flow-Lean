module
public import SinkhornGradientFlow.Scales.Position

/-! # The finite cells against the local scales

Manuscript, lines 12934–12975: with `q(s) = p(τ Y_cl(s))^{1/3}`, the ordinary cell of `s` has length `≍ 1/(n q)` and mass
`≍ q²/n`, the slope of the potential is `O(n q)`, and `n q` is at least of the order of `√log n`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace SGF
namespace RankData

/-- the finite cells: lengths, masses, and the variation of the density -/
theorem finite_cell_scales : ∃ C : ℝ, 1 ≤ C ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ S : RankData, S.Valid → N₀ ≤ S.n →
    S.x 1 ≤ mode S.U - 4 ∧ mode S.U + 4 ≤ S.x (S.n - 1) ∧ ShortCells S.U S.n S.z ∧
    (∀ j < S.n, ∀ s ∈ Icc (S.cut j) (S.cut (j + 1)), ∀ t ∈ Icc (S.cut j) (S.cut (j + 1)), S.third s ≤ C * S.third t) ∧
    ∀ j, 0 < j → j + 1 < S.n → ∀ s ∈ Icc (S.cut j) (S.cut (j + 1)),
      (C⁻¹ ≤ S.n * S.third s * (S.x (j + 1) - S.x j) ∧ S.n * S.third s * (S.x (j + 1) - S.x j) ≤ C) ∧
      C⁻¹ * S.mu s ≤ S.cut (j + 1) - S.cut j ∧ S.cut (j + 1) - S.cut j ≤ C * S.mu s := by
  obtain ⟨C₁, hC₁, N₁, ht⟩ := thirds
  obtain ⟨N₂, hN2, hosc⟩ := exists_cellosc one_pos
  set E := Real.exp 50 with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by norm_num)
  have hE0 : 0 < E := by linarith
  set C := E ^ 3 * C₁ with hC
  have b1 : E ^ 2 * C₁ ≤ C := by rw [hC]; gcongr; norm_num
  have b1' : E * (E ^ 2 * C₁) ≤ C := le_of_eq (by rw [hC]; ring)
  have b0 : 1 ≤ C := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hE1) hC₁
  have bE : E ≤ C := by
    calc E ≤ E ^ 3 := le_self_pow₀ hE1 three_ne_zero
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hC₁
  refine ⟨C, b0, max N₁ N₂, hN2.trans (le_max_right _ _), fun S hS hn => ?_⟩
  have h := hS.target
  have h3 := hS.three_le
  have hzo := hS.coordinate.cuts
  have hz := hS.lloyd
  have hn1 : N₁ ≤ S.n := (le_max_left _ _).trans hn
  have hn2 : N₂ ≤ S.n := (le_max_right _ _).trans hn
  have n0 := hS.n_pos
  obtain ⟨o1, o2, hs⟩ := hosc _ _ h _ hn2 _ hz
  have cp : 0 < C := by linarith
  -- the density on a finite cell
  have q1 {j : ℕ} (h0 : 0 < j) (hj : j + 1 < S.n) {y y' : ℝ} (hy : y ∈ Icc (S.x j) (S.x (j + 1))) (hy' : y' ∈ Icc (S.x j) (S.x (j + 1))) :
      lineDensity S.U y ^ (1 / 3 : ℝ) ≤ E * lineDensity S.U y' ^ (1 / 3 : ℝ) := by
    obtain ⟨a1, a2, a3⟩ := hs j h0 hj
    calc _ ≤ (E * lineDensity S.U y') ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (h.density_pos _).le (h.density_ratio a2 a3 hy' hy).2 (by norm_num)
      _ = E ^ (1 / 3 : ℝ) * lineDensity S.U y' ^ (1 / 3 : ℝ) := Real.mul_rpow (by linarith) (h.density_pos _).le
      _ ≤ _ := by
        gcongr
        · exact (h.third_pos _).le
        · calc _ ≤ E ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hE1 (by norm_num)
            _ = _ := Real.rpow_one _
  have same : ∀ j < S.n, ∀ s ∈ Icc (S.cut j) (S.cut (j + 1)), ∀ t ∈ Icc (S.cut j) (S.cut (j + 1)), S.third s ≤ E * S.third t := by
    intro j hj s hs' t ht'
    have triv (s t : ℝ) (e : S.pos s = S.pos t) : S.third s ≤ E * S.third t := by
      rw [third, third, e]; exact le_mul_of_one_le_left (h.third_pos _).le hE1
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · exact triv _ _ (by rw [hS.pos_low hs'.2, hS.pos_low ht'.2])
    rcases Nat.lt_or_ge (j + 1) S.n with h1 | h1
    · exact q1 h0 h1 (hS.pos_mem_cell h0 h1 hs') (hS.pos_mem_cell h0 h1 ht')
    · have e : j = S.n - 1 := by omega
      subst e
      exact triv _ _ (by rw [hS.pos_high hs'.1, hS.pos_high ht'.1])
  -- lengths
  have len : ∀ j, 0 < j → j + 1 < S.n → ∀ s ∈ Icc (S.cut j) (S.cut (j + 1)),
      (E ^ 2 * C₁)⁻¹ ≤ S.n * S.third s * (S.x (j + 1) - S.x j) ∧ S.n * S.third s * (S.x (j + 1) - S.x j) ≤ E ^ 2 * C₁ := by
    intro j h0 hj s hs'
    obtain ⟨a1, a2, a3⟩ := hs j h0 hj
    obtain ⟨t1, t2⟩ := ht _ _ h _ hn1 _ hzo j (by omega)
    rw [hS.z_eq h0 (by omega), hS.z_eq (by omega : 0 < j + 1) hj] at t1 t2
    obtain ⟨c1, c2⟩ := h.third_cell a1 a2 a3
    have hm : (S.x j + S.x (j + 1)) / 2 ∈ Icc (S.x j) (S.x (j + 1)) := ⟨by linarith, by linarith⟩
    have hp := hS.pos_mem_cell h0 hj hs'
    have m1 := q1 h0 hj hm hp
    have m2 := q1 h0 hj hp hm
    rw [scaledSize] at c1 c2
    have hd : 0 < S.x (j + 1) - S.x j := sub_pos.2 a1
    change lineDensity S.U ((S.x j + S.x (j + 1)) / 2) ^ (1 / 3 : ℝ) ≤ E * S.third s at m1
    change S.third s ≤ E * lineDensity S.U ((S.x j + S.x (j + 1)) / 2) ^ (1 / 3 : ℝ) at m2
    have hQ := h.third_pos ((S.x j + S.x (j + 1)) / 2)
    set Q := lineDensity S.U ((S.x j + S.x (j + 1)) / 2) ^ (1 / 3 : ℝ)
    set δ := S.x (j + 1) - S.x j
    have k1 := c1.trans t2
    have k2 := t1.trans c2
    rw [inv_mul_le_iff₀ (by positivity), mul_div_assoc', le_div_iff₀ n0] at k1
    rw [div_le_iff₀ n0] at k2
    have hE0 : 0 < E := by linarith
    constructor
    · rw [mul_inv, sq, mul_inv]
      calc E⁻¹ * E⁻¹ * C₁⁻¹ ≤ E⁻¹ * E⁻¹ * (E * (δ * Q) * S.n) := by gcongr
        _ = E⁻¹ * (δ * Q) * S.n := by field_simp
        _ ≤ E⁻¹ * (δ * (E * S.third s)) * S.n := by gcongr
        _ = _ := by field_simp
    · calc _ ≤ S.n * (E * Q) * δ := by gcongr
        _ = E * (δ * Q * S.n) := by ring
        _ ≤ E * (E * C₁) := by gcongr
        _ = _ := by ring
  refine ⟨o1, o2, hs, fun j hj s hs' t ht' => ?_, fun j h0 h1 s hs' => ⟨?_, ?_⟩⟩
  · refine (same j hj s hs' t ht').trans ?_
    have := hS.third_pos t
    gcongr
  · obtain ⟨k1, k2⟩ := len j h0 h1 s hs'
    exact ⟨le_trans (by gcongr) k1, k2.trans b1⟩
  · -- mass
    obtain ⟨k1, k2⟩ := len j h0 h1 s hs'
    obtain ⟨c1, c2, c3⟩ := hs j h0 h1
    have hp := hS.pos_mem_cell h0 h1 hs'
    have em : S.cut (j + 1) - S.cut j = ∫ y in S.x j..S.x (j + 1), lineDensity S.U y := by
      rw [← h.mass_cell c1.le, hS.cut_eq (by omega : j + 1 ≤ S.n), hS.cut_eq (by omega : j ≤ S.n), hS.hp.rankOf_eq, hS.hp.rankOf_eq, hS.z_eq h0 (by omega), hS.z_eq (by omega : 0 < j + 1) h1,
        hS.hp.real_cell_split (EReal.bot_lt_coe (S.x j)) (EReal.coe_lt_coe_iff.2 c1)]; ring
    have hq := hS.third_pos s
    have cu := hS.third_cube s
    have hc := h.continuous_density
    have hd : 0 < S.x (j + 1) - S.x j := sub_pos.2 c1
    have m1 : S.cut (j + 1) - S.cut j ≤ E * S.third s ^ 3 * (S.x (j + 1) - S.x j) := by
      rw [em, cu]
      calc _ ≤ ∫ _ in S.x j..S.x (j + 1), E * lineDensity S.U (S.pos s) := intervalIntegral.integral_mono_on c1.le (hc.intervalIntegrable _ _) (by simp)
              fun y hy => (h.density_ratio c2 c3 hp hy).2
        _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have m2 : S.third s ^ 3 * (S.x (j + 1) - S.x j) ≤ E * (S.cut (j + 1) - S.cut j) := by
      rw [em, cu, ← intervalIntegral.integral_const_mul]
      calc _ = ∫ _ in S.x j..S.x (j + 1), lineDensity S.U (S.pos s) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ _ := intervalIntegral.integral_mono_on c1.le (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _)
              fun y hy => (h.density_ratio c2 c3 hy hp).2
    rw [hS.mu_eq]
    set q := S.third s
    set δ := S.x (j + 1) - S.x j
    constructor
    · rw [inv_mul_le_iff₀ cp]
      rw [inv_le_iff_one_le_mul₀ (by positivity)] at k1
      calc q ^ 2 / S.n = q ^ 2 / S.n * 1 := by ring
        _ ≤ q ^ 2 / S.n * (S.n * q * δ * (E ^ 2 * C₁)) := by gcongr
        _ = q ^ 3 * δ * (E ^ 2 * C₁) := by field_simp
        _ ≤ E * (S.cut (j + 1) - S.cut j) * (E ^ 2 * C₁) := by gcongr
        _ = E * (E ^ 2 * C₁) * (S.cut (j + 1) - S.cut j) := by ring
        _ ≤ _ := by gcongr; exact sub_nonneg.2 (hS.cut_lt (Nat.lt_succ_self j) (by omega)).le
    · calc _ ≤ E * q ^ 3 * δ := m1
        _ = E * (q ^ 2 / S.n) * (S.n * q * δ) := by field_simp
        _ ≤ E * (q ^ 2 / S.n) * (E ^ 2 * C₁) := by gcongr
        _ = E * (E ^ 2 * C₁) * (q ^ 2 / S.n) := by ring
        _ ≤ _ := by gcongr

end RankData
end SGF
