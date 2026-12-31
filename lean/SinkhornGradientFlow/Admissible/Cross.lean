module
public import SinkhornGradientFlow.Admissible.CrossGeneral
public import SinkhornGradientFlow.Admissible.Reflect
public import SinkhornGradientFlow.Modulus.RankIncrement
public import SinkhornGradientFlow.RankEstimate.RescaledTarget

/-! # The cross mean of an admissible law

Manuscript, Appendix B, lines 13693–13738: (sc:crossbound). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- the upper comparison with the mean over all higher ranks -/
theorem Valid.cross_top {S : RankData} (hS : S.Valid) (q : PTwo ℝ) {x s : ℝ} (hx : IsRank q.meas x s) (hs : s < 1) :
    condMean unitCoeff q S.P x ≤ rankMean S.P.meas s 1 := by
  obtain ⟨c₀, h0, H⟩ := cross_mean_bound
  obtain ⟨-, B1⟩ := H S.U S.p hS.target S.τ hS.tau_pos hS.tau_le S.P q hS.rescaled
  have := (B1 x s 1 (1 - s) hx.1 hx.2 one_pos (sub_pos.2 hs) le_rfl (by linarith [measureReal_le_one (μ := q.meas) (s := Iic (x + 1))])).1 rfl
  simpa using this

theorem cross_upper_low : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ S in big, ∀ (q : PTwo ℝ) (b₀ : ℝ), 1 / 2 ≤ b₀ → S.TestLow b₀ q.meas → ∀ x s, IsRank q.meas x s → s < 1 →
    condMean unitCoeff q S.P x ≤ S.A s + C / √(S.L s) := by
  obtain ⟨A, hA, N₁, h1⟩ := exists_moving
  obtain ⟨B, hB, h2⟩ := cross_general 1 (c := A⁻¹) (by positivity)
  refine ⟨4 * B, by linarith, ?_⟩
  filter_upwards [big_valid, eventually_of_large ⟨N₁, h1⟩, h2, eventually_L (eventually_ge_atTop (2 * B))] with S hS h1 h2 hL q b₀ hb ht x s hx hs
  have l0 := hS.L_pos s
  have hm := hx.mem
  have hsq : 0 < √(S.L s) := Real.sqrt_pos.2 l0
  rcases le_total (S.cut (S.n - 1)) s with h | h
  · have := hS.cross_top q hx hs
    rw [RankData.A, hS.F_eq_one h hs.le]
    exact this.trans (le_add_of_nonneg_right (by positivity))
  · obtain ⟨⟨a1, -⟩, -⟩ := h1 s hm.1 h
    have hF := hS.lt_F ⟨hm.1, hs⟩
    have hv : q.meas.real (Iic (x + 1 / 2)) ≤ S.F s := by
      rcases le_or_gt (q.meas.real (Iic (x + 1 / 2))) s with k | k
      · exact k.trans hF.le
      · exact (ht x (x + 1 / 2) s _ hx.1 k le_rfl (by linarith) (by linarith)).1
    have := h2 q x s (1 / 2) (S.F s - s) hx (by rw [add_sub_cancel]; exact hS.near_F hm) a1 (by rw [add_sub_cancel]; exact (hS.g_F hm).1.2)
      (by linarith [hL s]) (by rw [add_sub_cancel]; exact hv)
    rw [add_sub_cancel] at this
    refine this.trans (add_le_add le_rfl ?_)
    have e : √(S.L s) ≤ 2 * √(1 / 2 * S.L s) := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]; linarith
    rw [div_le_div_iff₀ (by positivity) hsq]
    nlinarith [mul_le_mul_of_nonneg_left e (by linarith : 0 ≤ B)]

theorem cross_upper_high {R₀ : ℝ} (hR : 0 < R₀) {P₂ : ℕ} (hP : 5 ≤ P₂) : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ S in big, ∀ q : PTwo ℝ, S.TestHigh R₀ P₂ q.meas →
    ∀ x s, IsRank q.meas x s → s < 1 → condMean unitCoeff q S.P x ≤ S.A s + C / S.L s := by
  obtain ⟨A, hA, N₁, h1⟩ := exists_moving
  obtain ⟨B, hB, h2⟩ := cross_general 3 (c := A⁻¹) (by positivity)
  obtain ⟨M, hM, N₂, h3⟩ := exists_change_of_mean 3 (c := A⁻¹) (by positivity)
  have c1 := one_le_cellConst
  refine ⟨B / (R₀ * √R₀) + M * (√R₀ + R₀) + 1, by
    have : 0 ≤ B / (R₀ * √R₀) + M * (√R₀ + R₀) := by positivity
    linarith, ?_⟩
  filter_upwards [big_cells, eventually_of_large ⟨N₁, h1⟩, h2, eventually_of_large ⟨N₂, h3⟩,
    eventually_L (eventually_ge_atTop (max 1 (max (B / R₀) (R₀ * (cellConst ^ (1 + 1)) ^ 2 * (2 * cellConst ^ 3)))))] with S hc h1 h2 h3 hL q ht x s hx hs
  obtain ⟨hS, hc⟩ := hc
  have l0 := hS.L_pos s
  have l1 : 1 ≤ S.L s := (le_max_left _ _).trans (hL s)
  have l2 : B / R₀ ≤ S.L s := (le_max_left _ _).trans ((le_max_right _ _).trans (hL s))
  have l3 : R₀ * (cellConst ^ (1 + 1)) ^ 2 * (2 * cellConst ^ 3) ≤ S.L s := (le_max_right _ _).trans ((le_max_right _ _).trans (hL s))
  have hm := hx.mem
  have hsq : 0 < √R₀ := Real.sqrt_pos.2 hR
  have ms := hS.mu_pos s
  have ht0 := hS.tau_pos
  rcases le_total (S.cut (S.n - 1)) s with h | h
  · have := hS.cross_top q hx hs
    rw [RankData.A, hS.F_eq_one h hs.le]
    exact this.trans (le_add_of_nonneg_right (by positivity))
  · obtain ⟨⟨a1, -⟩, -⟩ := h1 s hm.1 h
    have hF := hS.lt_F ⟨hm.1, hs⟩
    have hF1 := (hS.g_F hm).1
    set δ := R₀ * S.L s ^ (-4 : ℤ) with hδ
    have δ0 : 0 < δ := by positivity
    set w := min 1 (S.F s + δ * S.mu s)
    have w1 : S.F s ≤ w := le_min hF1.2 (le_add_of_nonneg_right (by positivity))
    have w2 : w - S.F s ≤ δ * S.mu s := by linarith [min_le_right 1 (S.F s + δ * S.mu s)]
    have w3 : w ≤ 1 := min_le_left _ _
    have hv : q.meas.real (Iic (x + R₀ * S.L s)) ≤ w := by
      refine le_min measureReal_le_one ?_
      rcases le_or_gt (q.meas.real (Iic (x + R₀ * S.L s))) s with k | k
      · have : 0 < δ * S.mu s := by positivity
        linarith
      · refine ((ht x (x + R₀ * S.L s) s _ hx.1 k le_rfl (by linarith [show 0 < R₀ * S.L s by positivity])).1 (by linarith)).trans (add_le_add le_rfl ?_)
        have e : S.L s ^ (-(P₂ : ℤ)) * S.L s ≤ S.L s ^ (-4 : ℤ) := by
          rw [← zpow_add_one₀ l0.ne']; exact zpow_le_zpow_right₀ l1 (by omega)
        calc _ = R₀ * (S.L s ^ (-(P₂ : ℤ)) * S.L s) * S.mu s := by ring
          _ ≤ δ * S.mu s := by rw [hδ]; gcongr
    have n1 := hS.near_F hm
    have n2 : S.Near 1 (S.F s) w := by
      refine hc.near_of_small hS hF1 ⟨hF1.1.trans w1, w3⟩ (δ := δ * (cellConst ^ (1 + 1)) ^ 2) ?_ ?_
      · have e : S.L s ^ (-4 : ℤ) ≤ (S.L s)⁻¹ := by rw [← zpow_neg_one]; exact zpow_le_zpow_right₀ l1 (by norm_num)
        calc _ = R₀ * (cellConst ^ (1 + 1)) ^ 2 * S.L s ^ (-4 : ℤ) := by rw [hδ]; ring
          _ ≤ R₀ * (cellConst ^ (1 + 1)) ^ 2 * (S.L s)⁻¹ := by gcongr
          _ ≤ _ := by rw [← div_eq_mul_inv, div_le_iff₀ l0, inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact l3
      · rw [abs_of_nonneg (by linarith), mul_assoc]
        exact w2.trans (by gcongr; exact hc.near_mu hS n1)
    have n3 : S.Near 3 s w := n1.trans hS n2
    have := h2 q x s (R₀ * S.L s) (w - s) hx (by rwa [add_sub_cancel]) (by linarith) (by rwa [add_sub_cancel])
      (by rw [div_le_iff₀ hR] at l2; nlinarith) (by rw [add_sub_cancel]; exact hv)
    rw [add_sub_cancel] at this
    have e1 := h3 s s w s (S.F s) δ ((near_self hS hm).mono (by norm_num)) n3 ((near_self hS hm).mono (by norm_num)) (n1.mono (by norm_num)) (by linarith) a1
      (by rw [sub_self, abs_zero]; positivity) (by rw [abs_of_nonneg (by linarith)]; exact w2)
    have e2 : rankMean S.P.meas s w ≤ S.A s + M * (√δ + δ) * S.L s := by
      rw [hS.A_eq ⟨hm.1, hs⟩, hS.rankMean_P hm.1 (by linarith) w3, ← sub_le_iff_le_add', ← sub_div, div_le_iff₀ ht0]
      have := (le_abs_self _).trans e1
      rw [hS.len_eq] at this
      linarith
    have e3 : (√δ + δ) * S.L s ≤ (√R₀ + R₀) / S.L s := by
      have k1 : √δ = √R₀ * S.L s ^ (-2 : ℤ) := by
        rw [hδ, Real.sqrt_mul hR.le]; congr 1
        rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← zpow_add₀ l0.ne']; norm_num
      have k2 : S.L s ^ (-4 : ℤ) ≤ S.L s ^ (-2 : ℤ) := zpow_le_zpow_right₀ l1 (by norm_num)
      calc _ ≤ (√R₀ * S.L s ^ (-2 : ℤ) + R₀ * S.L s ^ (-2 : ℤ)) * S.L s := by rw [k1, hδ]; gcongr
        _ = _ := by rw [zpow_neg]; field_simp
    have e4 : B / (R₀ * S.L s * √(R₀ * S.L s * S.L s)) ≤ B / (R₀ * √R₀) / S.L s := by
      rw [show R₀ * S.L s * S.L s = R₀ * (S.L s * S.L s) by ring, Real.sqrt_mul hR.le, Real.sqrt_mul_self l0.le, div_div]
      refine div_le_div_of_nonneg_left (by linarith) (by positivity) ?_
      calc R₀ * √R₀ * S.L s = R₀ * √R₀ * S.L s * 1 := by ring
        _ ≤ R₀ * √R₀ * S.L s * S.L s := by gcongr
        _ = _ := by ring
    calc _ ≤ _ := this
      _ ≤ S.A s + M * (√δ + δ) * S.L s + B / (R₀ * √R₀) / S.L s := add_le_add e2 e4
      _ ≤ S.A s + M * ((√R₀ + R₀) / S.L s) + B / (R₀ * √R₀) / S.L s := by rw [mul_assoc]; gcongr
      _ = S.A s + (B / (R₀ * √R₀) + M * (√R₀ + R₀)) / S.L s := by ring
      _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) l0.le)

/-- the lower comparison is the upper one for the reflected data -/
theorem cross_reflect {S S' : RankData} (hS : S.Valid) (hS' : S'.Valid) (h : S.IsReflection S') {q : PTwo ℝ} {x s E : ℝ} (hx : IsRank q.meas x s) (hs : 0 < s)
    (H : condMean unitCoeff (negLaw q) S'.P (-x) ≤ S'.A (1 - s) + E) : S.Am s - E ≤ condMean unitCoeff q S.P x := by
  have hP := hS.target.isStronglyLogConcave hS.tau_pos hS.rescaled
  have ht := hS.tau_pos
  rw [h.P_eq, condMean_neg (.inl (hP.hasGaussianMoment (by positivity))), hS.A_neg hS' h ⟨by linarith [hx.mem.2], by linarith⟩, sub_sub_cancel] at H
  linarith

/-- **(sc:crossbound)** for `h ≤ 1/2` -/
theorem crossbound_low : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ S in big, ∀ (q : PTwo ℝ) (b₀ : ℝ), 1 / 2 ≤ b₀ → S.TestLow b₀ q.meas → ∀ x s, IsRank q.meas x s →
    (s < 1 → condMean unitCoeff q S.P x ≤ S.A s + C / √(S.L s)) ∧ (0 < s → S.Am s - C / √(S.L s) ≤ condMean unitCoeff q S.P x) := by
  obtain ⟨C, hC, h⟩ := cross_upper_low
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, big_valid, big_reflect h] with S h hS hr q b₀ hb ht x s hx
  refine ⟨h q b₀ hb ht x s hx, fun hs => ?_⟩
  obtain ⟨S', hS', h'⟩ := hS.exists_reflection
  refine cross_reflect hS hS' h' hx hs ?_
  have := hr S' hS' h' (negLaw q) b₀ hb (TestLow.neg hS hS' h' ht) (-x) (1 - s) hx.neg (by linarith)
  rwa [hS.L_neg hS' h', sub_sub_cancel] at this

/-- **(sc:crossbound)** for `h > 1/2` -/
theorem crossbound_high {R₀ : ℝ} (hR : 0 < R₀) {P₂ : ℕ} (hP : 5 ≤ P₂) : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ S in big, ∀ q : PTwo ℝ, S.TestHigh R₀ P₂ q.meas →
    ∀ x s, IsRank q.meas x s →
    (s < 1 → condMean unitCoeff q S.P x ≤ S.A s + C / S.L s) ∧ (0 < s → S.Am s - C / S.L s ≤ condMean unitCoeff q S.P x) := by
  obtain ⟨C, hC, h⟩ := cross_upper_high hR hP
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, big_valid, big_reflect h] with S h hS hr q ht x s hx
  refine ⟨h q ht x s hx, fun hs => ?_⟩
  obtain ⟨S', hS', h'⟩ := hS.exists_reflection
  refine cross_reflect hS hS' h' hx hs ?_
  have := hr S' hS' h' (negLaw q) (TestHigh.neg hS hS' h' ht) (-x) (1 - s) hx.neg (by linarith)
  rwa [hS.L_neg hS' h', sub_sub_cancel] at this

end RankData
end SGF
