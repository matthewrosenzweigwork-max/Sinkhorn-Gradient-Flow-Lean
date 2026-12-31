module
public import SinkhornGradientFlow.Violation.BranchMap
public import SinkhornGradientFlow.Violation.First
public import SinkhornGradientFlow.Admissible.Maps
public import SinkhornGradientFlow.Admissible.Reflect

/-! # The first failure of admissibility, in one orientation

Manuscript, Appendix B, lines 13376–13390 and 13920–13947: (sc:terminal-ranks) and its reflection, and the choice of a violation. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- the two inequalities of (sc:terminal-ranks) in the right cell -/
@[expose] def HighClause (S : RankData) (bₑ κ₀ : ℝ) (H₁ : ℕ) (q : Measure ℝ) : Prop :=
  Metric.ediam (q.quantile '' Ioo (S.cut (S.n - 1)) (1 - 4 * ((1 - S.cut (S.n - 1)) * S.L 1 ^ (-(H₁ : ℤ))))) ≤ ENNReal.ofReal (bₑ / S.L 1) ∧
    q.quantile (1 - (1 - S.cut (S.n - 1)) * S.L 1 ^ (-(H₁ : ℤ))) ≤ S.A (S.cut (S.n - 1)) + bₑ * κ₀ * S.L 1

theorem ediam_neg_le {q : PTwo ℝ} {u v D : ℝ} (h0 : 0 ≤ u) (h1 : v ≤ 1) (hD : 0 ≤ D) (h : Metric.ediam (q.meas.quantile '' Ioo u v) ≤ ENNReal.ofReal D) :
    Metric.ediam ((negLaw q).meas.quantile '' Ioo (1 - v) (1 - u)) ≤ ENNReal.ofReal D := by
  rcases le_or_gt v u with huv | huv
  · rw [Ioo_eq_empty (by linarith)]; simp
  have ht : Metric.ediam (q.meas.quantile '' Ioo u v) ≠ ⊤ := (h.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨a, ha, hb⟩ := exists_span h0 huv h1 ENNReal.toReal_nonneg (ENNReal.ofReal_toReal ht).symm
  set w := (Metric.ediam (q.meas.quantile '' Ioo u v)).toReal
  have w1 : w ≤ D := ENNReal.toReal_le_of_le_ofReal hD h
  have w0 : 0 ≤ w := ENNReal.toReal_nonneg
  obtain ⟨w', -, k1, k2⟩ := ediam_quantile_le (q := (negLaw q).meas) (a := -(a + w)) (b := -a) (u := 1 - v) (v := 1 - u)
    (by rw [negLaw_Iio]; linarith) (by rw [negLaw_Iic]; linarith) (by linarith)
  rw [k2]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- the left cell is the right cell of the reflected data -/
theorem terminalRanks_iff {S S' : RankData} (hS : S.Valid) (hS' : S'.Valid) (hr : S.IsReflection S') {bₑ κ₀ : ℝ} (hb : 0 ≤ bₑ) {H₁ : ℕ} (hL : 1 ≤ S.L 0) (q : PTwo ℝ) :
    S.TerminalRanks bₑ κ₀ H₁ q.meas ↔ ¬ HighClause S bₑ κ₀ H₁ q.meas ∧ ¬ HighClause S' bₑ κ₀ H₁ (negLaw q).meas := by
  have h3 := hS.three_le
  have en : S'.n = S.n := hr.1
  have e1 : S'.cut (S'.n - 1) = 1 - S.cut 1 := by rw [hS.cut_neg hS' hr (by omega), en]; congr 2; omega
  have e2 : S'.L 1 = S.L 0 := by rw [hS.L_neg hS' hr 1, sub_self]
  have s0 := hS.cut_pos (show 0 < 1 by omega) (by omega)
  have s1 := hS.cut_lt_one (show 1 < S.n by omega)
  have e3 : S'.A (1 - S.cut 1) = -S.Am (S.cut 1) := by rw [hS.A_neg hS' hr ⟨by linarith, by linarith⟩, sub_sub_cancel]
  have L0 := hS.L_pos 0
  have q0 : 0 < S.L 0 ^ (-(H₁ : ℤ)) := zpow_pos L0 _
  have q1 : S.L 0 ^ (-(H₁ : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ hL (by omega)
  rw [TerminalRanks, HighClause, HighClause, e1, e2, e3, sub_sub_cancel]
  dsimp only
  set η := S.cut 1 * S.L 0 ^ (-(H₁ : ℤ)) with hη
  have η0 : 0 < η := mul_pos s0 q0
  have η1 : η ≤ S.cut 1 := mul_le_of_le_one_right s0.le q1
  have D0 : 0 ≤ bₑ / S.L 0 := by positivity
  have k1 : Metric.ediam (q.meas.quantile '' Ioo (4 * η) (S.cut 1)) ≤ ENNReal.ofReal (bₑ / S.L 0) ↔
      Metric.ediam ((negLaw q).meas.quantile '' Ioo (1 - S.cut 1) (1 - 4 * η)) ≤ ENNReal.ofReal (bₑ / S.L 0) := by
    refine ⟨fun h => ediam_neg_le (by linarith) s1.le D0 h, fun h => ?_⟩
    have := ediam_neg_le (by linarith) (by linarith) D0 h
    rwa [negLaw_negLaw, sub_sub_cancel, sub_sub_cancel] at this
  have k2 : S.Am (S.cut 1) - bₑ * κ₀ * S.L 0 ≤ q.meas.upperQuantile η ↔ (negLaw q).meas.quantile (1 - η) ≤ -S.Am (S.cut 1) + bₑ * κ₀ * S.L 0 := by
    rw [negLaw_quantile q ⟨η0, by linarith⟩]
    constructor <;> intro h <;> linarith
  rw [k1, k2]

theorem TerminalRanks.neg {S S' : RankData} (hS : S.Valid) (hS' : S'.Valid) (hr : S.IsReflection S') {bₑ κ₀ : ℝ} (hb : 0 ≤ bₑ) {H₁ : ℕ} (hL : ∀ s, 1 ≤ S.L s) {q : PTwo ℝ}
    (h : S.TerminalRanks bₑ κ₀ H₁ q.meas) : S'.TerminalRanks bₑ κ₀ H₁ (negLaw q).meas := by
  have hL' : 1 ≤ S'.L 0 := by rw [hS.L_neg hS' hr]; exact hL _
  rw [terminalRanks_iff hS' hS hr.symm hb hL', negLaw_negLaw]
  exact ((terminalRanks_iff hS hS' hr hb (hL 0) q).1 h).symm

/-- if both inequalities of (sc:terminal-ranks) hold there is a violation in the right cell -/
theorem HighClause.violation {S : RankData} (hS : S.Valid) {R₀ bₑ κ₀ : ℝ} (hb : 0 ≤ bₑ) {P₂ H₁ : ℕ} (hH : 1 ≤ H₁) (hL : 5 ≤ S.L 1) {q : PTwo ℝ}
    (h : HighClause S bₑ κ₀ H₁ q.meas) : ∃ u v a b : ℝ, Violation S R₀ bₑ κ₀ P₂ H₁ q.meas u v a b := by
  have h3 := hS.three_le
  obtain ⟨hd, hq⟩ := h
  have s0 := hS.cut_pos (show 0 < S.n - 1 by omega) (by omega)
  have s1 := hS.cut_lt_one (show S.n - 1 < S.n by omega)
  have L0 : 0 < S.L 1 := by linarith
  have q0 : 0 < S.L 1 ^ (-(H₁ : ℤ)) := zpow_pos L0 _
  have q1 : S.L 1 ^ (-(H₁ : ℤ)) ≤ 1 / 5 := by
    calc _ ≤ S.L 1 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by linarith) (by omega)
      _ ≤ _ := by rw [zpow_neg_one, ← one_div]; gcongr
  set η := (1 - S.cut (S.n - 1)) * S.L 1 ^ (-(H₁ : ℤ)) with hη
  have η0 : 0 < η := mul_pos (by linarith) q0
  have η1 : η ≤ (1 - S.cut (S.n - 1)) * (1 / 5) := by rw [hη]; gcongr
  have ht := (hd.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨a, ha, hb'⟩ := exists_span s0.le (by linarith : S.cut (S.n - 1) < 1 - 4 * η) (by linarith) ENNReal.toReal_nonneg (ENNReal.ofReal_toReal ht).symm
  refine ⟨_, _, a, _, le_add_of_nonneg_right ENNReal.toReal_nonneg, ha, hb', .inr ⟨rfl, rfl, ?_, hq⟩⟩
  rw [add_sub_cancel_left]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hd

/-- **lines 13931–13947**: a failure of the two conditions for `h ≥ 1/2` gives a violation, after a reflection if necessary -/
theorem exists_violation {S : RankData} (hS : S.Valid) {R₀ bₑ κ₀ : ℝ} (hR : 0 < R₀) (hR1 : R₀ ≤ 1) (hb : 0 ≤ bₑ) {P₂ H₁ : ℕ} (hH : 1 ≤ H₁) (hL : ∀ s, 5 ≤ S.L s) {q : PTwo ℝ}
    (h : ¬ (S.TestHigh R₀ P₂ q.meas ∧ S.TerminalRanks bₑ κ₀ H₁ q.meas)) :
    ∃ (S' : RankData) (q' : PTwo ℝ), S'.Valid ∧ ((S' = S ∧ q' = q) ∨ (S.IsReflection S' ∧ q' = negLaw q)) ∧ ∃ u v a b : ℝ, Violation S' R₀ bₑ κ₀ P₂ H₁ q'.meas u v a b := by
  by_cases ht : S.TestHigh R₀ P₂ q.meas
  · have ht : ¬ S.TerminalRanks bₑ κ₀ H₁ q.meas := fun h' => h ⟨ht, h'⟩
    obtain ⟨S', hS', hr⟩ := hS.exists_reflection
    rw [terminalRanks_iff hS hS' hr hb (by linarith [hL 0]) q, not_and_or, not_not, not_not] at ht
    rcases ht with ht | ht
    · exact ⟨S, q, hS, .inl ⟨rfl, rfl⟩, ht.violation hS hb hH (hL 1)⟩
    · exact ⟨S', negLaw q, hS', .inr ⟨hr, rfl⟩, ht.violation hS' hb hH (by rw [hS.L_neg hS' hr]; exact hL _)⟩
  · obtain ⟨S', q', hS', hq', a, b, u, v, h1, h2, h3, h4, h5, h6, h7, h8⟩ := first_high hS hR hR1 ht
    exact ⟨S', q', hS', hq', u, v, a, b, h1, h3, h4, .inl ⟨h5, h6, h2, h7, h8⟩⟩

end RankData
end SGF
