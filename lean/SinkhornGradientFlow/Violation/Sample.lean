module
public import SinkhornGradientFlow.Violation.Far
public import SinkhornGradientFlow.Violation.Population
public import SinkhornGradientFlow.Independent.CoarseSamples

/-! # The step of the induction for the samples

Manuscript, Appendix B, lines 15187–15197. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- the samples: no violation at time `k + 1`, on the event of the barrier -/
theorem sample_excluded : ∃ κ₁ ρ₀ : ℝ, 0 < κ₁ ∧ 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ ∀ κ₀ : ℝ, 0 < κ₀ → κ₀ ≤ κ₁ → ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → ∀ P₂ H₁ : ℕ, 43200 < H₁ → H₁ + 100 < P₂ →
    ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ) (k : ℕ), Data S a₀ C₀ Γ q₀ ν h → firstTime S.τ ≤ k →
      (∀ j ≤ k, S.TestHigh ρ P₂ (orbit ν q₀ h j).meas) → S.TerminalRanks 1 κ₀ H₁ (orbit ν q₀ h k).meas → Barrier S.τ 1 (2 * H₁ + 100) (orbit ν q₀ h k) ν h →
        ∀ u v a b : ℝ, ¬ Violation S ρ 1 κ₀ P₂ H₁ (orbit ν q₀ h (k + 1)).meas u v a b := by
  obtain ⟨A, c₀, c, C, ρ₁, hA, hc₀, hc, hC, hρ₁, hρ₁1, He⟩ := exists_cfg
  obtain ⟨κ₁, _, hκ₁, _, Hw⟩ := wedge hA hc₀ hc hC
  obtain ⟨κ₂, hκ₂, Ht⟩ := terminal_excluded hA hc₀ hc hC
  obtain ⟨κ₃, hκ₃, Hf⟩ := far_terminal hA hc₀ hc hC
  refine ⟨min κ₁ (min κ₂ κ₃), ρ₁, by positivity, hρ₁, hρ₁1, fun κ₀ hκ hκ' ρ hρ hρ' P₂ H₁ hH hP a₀ C₀ ha => ?_⟩
  have κ1 := hκ'.trans (min_le_left _ _)
  have κ2 := hκ'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have κ3 := hκ'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have b1 : (0 : ℝ) < 1 := one_pos
  obtain ⟨_, _, Hb⟩ := backSteps_lt
  have hP' : 43300 < P₂ := by omega
  filter_upwards [He ρ hρ hρ' P₂ H₁ hH hP 1 κ₀ a₀ C₀ b1 one_le_two ha, Hb, Hw κ₀ hκ κ1 1 b1 one_le_two ρ hρ P₂ H₁ hH hP a₀ C₀ ha,
    Ht κ₀ hκ κ2 1 le_rfl one_le_two ρ hρ P₂ H₁ hH hP a₀ C₀ ha, Hf κ₀ hκ κ3 1 le_rfl one_le_two ρ hρ P₂ H₁ hH hP a₀ C₀ ha,
    no_second_preimage hA hc₀ hc hC hρ hP' a₀ C₀ ha, ordinary_excluded hA hc₀ hc hC hρ hP' a₀ C₀ ha, far_ordinary hA hc₀ hc hC hρ hκ b1 one_le_two hH hP a₀ C₀ ha,
    ends_range (c := c) (C := C) hA hc₀ hρ hP' a₀ C₀ ha, all_left hA hc₀ hc hC hρ hP' a₀ C₀ ha, big_valid]
    with S He Hb Hw Ht Hf Hn Ho Hg Hr Hl hS Γ q₀ ν h k hd hk hQ hT hB u v a b hv
  obtain ⟨w, hwS, hwq, hwν, hwh, hwk, -, hw, r1, r2, r3, r4, sm, sL, sc, hcase⟩ := He Γ q₀ ν h hd k hQ (.inr hk) u v a b hv ((Hb u).2.le.trans hk)
  have hT' : S.TerminalRanks 1 κ₀ H₁ w.q.meas := by rw [hwq]; exact hT
  have hB' : Barrier S.τ 1 (2 * H₁ + 100) w.q w.ν w.h := by rw [hwq, hwν, hwh]; exact hB
  have hk' : firstTime S.τ ≤ w.k := by rw [hwk]; exact hk
  obtain ⟨-, Hr⟩ := Hr w hwS hw
  have rt (y : ℝ) (hy : w.x + w.L⁻¹ ≤ y) : w.Range y ∨ 1 / S.τ ^ 10 ≤ y := by
    have Li : 0 < w.L⁻¹ := by rw [sL, inv_pos]; exact hS.L_pos u
    rcases Hr (w.x + w.L⁻¹) (by rw [add_sub_cancel_left, abs_of_pos Li]) with h | h
    · exact .inl (.inl h)
    rcases le_total y (1 / S.τ ^ 10) with h' | h'
    · exact .inl (.inr (abs_le.2 ⟨(abs_le.1 h).1.trans hy, by rw [hwS]; exact h'⟩))
    · exact .inr h'
  rcases hcase with ⟨o1, o2, o3, o4, o5⟩ | hterm
  · have G := Hg w hwS hw hk' (by rw [r1]; exact sm) (by rw [r1]; exact sL) (by rw [r1]; exact sc) (by rw [r1]; exact o2) (by rw [r1, r2]; exact o4) (by rw [r1, r2]; exact o5) hT' hB'
    exact Ho w hwS hw u v r1 r2 sm sL o1 o2 (by rw [r3, r4]; exact o3) ⟨Hl w hwS hw (fun y hy => (G y).2 hy), fun y hy => (rt y hy).elim (fun h => (Hn w hwS hw y h).2.1 hy) (G y).1⟩
  · have G := Hf w hwS hw hk' hterm hT' hB'
    exact Ht w hwS hw hterm (Hl w hwS hw fun y hy => (G y).2 hy) (fun y hy => (rt y hy).elim ((Hw w hwS hw hterm).2 y hy) (G y).1) hT'

/-- one step for the samples, in the form of the tests on positions -/
theorem sample_tests : ∃ κ₁ ρ₀ : ℝ, 0 < κ₁ ∧ 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ ∀ κ₀ : ℝ, 0 < κ₀ → κ₀ ≤ κ₁ → ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → ∀ P₂ H₁ : ℕ, 43200 < H₁ → H₁ + 100 < P₂ →
    ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ) (k : ℕ), Data S a₀ C₀ Γ q₀ ν h → firstTime S.τ ≤ k →
      (∀ j ≤ k, S.TestHigh ρ P₂ (orbit ν q₀ h j).meas) → S.TerminalRanks 1 κ₀ H₁ (orbit ν q₀ h k).meas → Barrier S.τ 1 (2 * H₁ + 100) (orbit ν q₀ h k) ν h →
        S.TestHigh ρ P₂ (orbit ν q₀ h (k + 1)).meas ∧ S.TerminalRanks 1 κ₀ H₁ (orbit ν q₀ h (k + 1)).meas := by
  obtain ⟨κ₁, ρ₀, hκ₁, hρ₀, hρ₀1, H⟩ := sample_excluded
  refine ⟨κ₁, ρ₀, hκ₁, hρ₀, hρ₀1, fun κ₀ hκ hκ' ρ hρ hρ' P₂ H₁ hH hP a₀ C₀ ha => ?_⟩
  have H := H κ₀ hκ hκ' ρ hρ hρ' P₂ H₁ hH hP a₀ C₀ ha
  filter_upwards [big_valid, H, big_reflect H, eventually_L (eventually_ge_atTop 5)] with S hS H H' hL Γ q₀ ν h k hd hk hQ hT hB
  by_contra hne
  obtain ⟨S', q', hS', hq', u, v, a, b, hv⟩ := exists_violation hS hρ (hρ'.trans hρ₀1) zero_le_one (by omega : 1 ≤ H₁) hL hne
  rcases hq' with ⟨rfl, rfl⟩ | ⟨hr, rfl⟩
  · exact H Γ q₀ ν h k hd hk hQ hT hB u v a b hv
  · have e := orbit_neg ν q₀ h
    have et : S'.τ = S.τ := hr.2.1
    rw [← e] at hv
    refine H' S' hS' hr Γ (negLaw q₀) (negLaw ν) h k (QuantileText.data_neg hS hS' hr hd) (by rw [et]; exact hk) (fun j hj => ?_) ?_ ?_ u v a b hv
    · rw [e]; exact (hQ j hj).neg hS hS' hr
    · rw [e]; exact hT.neg hS hS' hr zero_le_one fun s => by linarith [hL s]
    · rw [e, et]; exact hB.neg (hd.gmoment hS)

/-- **l. 15187–15197, second line**: the step of the induction for the samples, `1/2 ≤ h ≤ 1`, `k ≥ J_τ` -/
theorem sample_step (H₁ P₁ : ℕ) (hH : 43200 < H₁) (hP : H₁ + 100 < P₁) : ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ κ₀ : ℝ, 0 < κ₀ → κ₀ ≤ κ₁ → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ →
    ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ) (k : ℕ), Data S a₀ C₀ Γ q₀ ν h → firstTime S.τ ≤ k →
      (∀ j ≤ k, S.AdmissibleEmp ρ κ₀ H₁ P₁ h (orbit ν q₀ h j).meas) → Barrier S.τ 1 (2 * H₁ + 100) (orbit ν q₀ h k) ν h →
        S.AdmissibleEmp ρ κ₀ H₁ P₁ h (orbit ν q₀ h (k + 1)).meas := by
  obtain ⟨κ₁, ρ₀, hκ₁, hρ₀, -, H⟩ := sample_tests
  refine ⟨κ₁, hκ₁, fun κ₀ hκ hκ' => ⟨ρ₀, hρ₀, fun ρ hρ hρ' a₀ C₀ ha => ?_⟩⟩
  filter_upwards [big_valid, H κ₀ hκ hκ' (ρ / 2) (by linarith) (by linarith) P₁ H₁ hH hP a₀ C₀ ha, step_low' a₀ C₀ ha] with S hS H Hl Γ q₀ ν h k hd hk hQ hB
  refine ⟨fun h2 => shortIntervals_low_iff.2 ?_, fun h2 => ?_⟩
  · exact Hl (orbit ν q₀ h k) ν (1 / 2) le_rfl (by norm_num) (shortIntervals_low_iff.1 ((hQ k le_rfl).1 h2)) (hd.close k) h ⟨by linarith [hd.step.1], h2⟩
  · obtain ⟨k1, k2⟩ := H Γ q₀ ν h k hd hk (fun j hj => (shortIntervals_high_iff hS).1 ((hQ j hj).2 h2).1) ((hQ k le_rfl).2 h2).2 hB
    exact ⟨(shortIntervals_high_iff hS).2 k1, k2⟩

end RankData
end SGF
