module
public import SinkhornGradientFlow.Violation.Excluded
public import SinkhornGradientFlow.Violation.NoSecond
public import SinkhornGradientFlow.Violation.Configuration
public import SinkhornGradientFlow.Violation.TerminalClause
public import SinkhornGradientFlow.Violation.BackwardTime
public import SinkhornGradientFlow.Admissible.Initial

/-! # The population iterates are admissible

Manuscript, Appendix B, lines 15148–15186. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- the population: no violation at time `k + 1` -/
theorem population_excluded : ∃ κ₁ ρ₀ : ℝ, 0 < κ₁ ∧ 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ ∀ κ₀ : ℝ, 0 < κ₀ → κ₀ ≤ κ₁ → ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → ∀ P₂ H₁ : ℕ, 43200 < H₁ → H₁ + 100 < P₂ →
    ∀ᶠ S in big, ∀ (Γ : PTwo ℝ) (h : ℝ) (k : ℕ), Γ.meas = (gaussianReal 0 1).map (fun x => x / S.τ) → h ∈ Icc (1 / 2 : ℝ) 1 →
      (∀ j ≤ k, S.TestHigh ρ P₂ (orbit S.P Γ h j).meas) → S.TerminalRanks 2 κ₀ H₁ (orbit S.P Γ h k).meas →
        ∀ u v a b : ℝ, ¬ Violation S ρ 2 κ₀ P₂ H₁ (orbit S.P Γ h (k + 1)).meas u v a b := by
  obtain ⟨A, c₀, c, C, ρ₁, hA, hc₀, hc, hC, hρ₁, hρ₁1, He⟩ := exists_cfg
  obtain ⟨ρ₂, hρ₂, -, Hb⟩ := backward_time
  obtain ⟨κ₁, _, hκ₁, _, Hw⟩ := wedge hA hc₀ hc hC
  obtain ⟨κ₂, hκ₂, Ht⟩ := terminal_excluded hA hc₀ hc hC
  refine ⟨min κ₁ κ₂, min ρ₁ ρ₂, by positivity, by positivity, (min_le_left _ _).trans hρ₁1, fun κ₀ hκ hκ' ρ hρ hρ' P₂ H₁ hH hP => ?_⟩
  have b2 : (0 : ℝ) < 2 := two_pos
  have hP' : 43300 < P₂ := by omega
  filter_upwards [He ρ hρ (hρ'.trans (min_le_left _ _)) P₂ H₁ hH hP 2 κ₀ 1 1 b2 le_rfl one_pos, Hb ρ hρ (hρ'.trans (min_le_right _ _)) P₂ H₁ (by omega) (by omega) 2 κ₀ b2 le_rfl,
    Hw κ₀ hκ (hκ'.trans (min_le_left _ _)) 2 b2 le_rfl ρ hρ P₂ H₁ hH hP 1 1 one_pos, Ht κ₀ hκ (hκ'.trans (min_le_right _ _)) 2 one_le_two le_rfl ρ hρ P₂ H₁ hH hP 1 1 one_pos,
    no_second_preimage hA hc₀ hc hC hρ hP' 1 1 one_pos, ordinary_excluded hA hc₀ hc hC hρ hP' 1 1 one_pos] with S He Hb Hw Ht Hn Ho Γ h k hΓ hh hQ hT u v a b hv
  have hd : Data S 1 1 Γ Γ S.P h := ⟨hΓ, hh, .inl ⟨rfl, rfl⟩⟩
  obtain ⟨w, hwS, hwq, -, -, -, hpop, hw, r1, r2, r3, r4, sm, sL, -, hcase⟩ :=
    He Γ Γ S.P h hd k hQ (.inl ⟨rfl, rfl⟩) u v a b hv (Hb Γ h k hΓ hh hQ u v a b hv).le
  have rg : ∀ y, w.Range y := fun y => .inl (hpop ⟨rfl, rfl⟩)
  have hl : ∀ y ≤ w.x - w.L⁻¹, w.T y < w.aj (w.k + 1) := fun y hy => (Hn w hwS hw y (rg y)).2.2 hy
  rcases hcase with ⟨o1, o2, o3, -⟩ | hterm
  · exact Ho w hwS hw u v r1 r2 sm sL o1 o2 (by rw [r3, r4]; exact o3) ⟨hl, fun y hy => (Hn w hwS hw y (rg y)).2.1 hy⟩
  · exact Ht w hwS hw hterm hl (fun y hy => (Hw w hwS hw hterm).2 y hy (rg y)) (by rw [hwq]; exact hT)

/-- one step for the population, in the form of the tests on positions -/
theorem population_tests : ∃ κ₁ ρ₀ : ℝ, 0 < κ₁ ∧ 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ ∀ κ₀ : ℝ, 0 < κ₀ → κ₀ ≤ κ₁ → ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → ∀ P₂ H₁ : ℕ, 43200 < H₁ → H₁ + 100 < P₂ →
    ∀ᶠ S in big, ∀ (Γ : PTwo ℝ) (h : ℝ) (k : ℕ), Γ.meas = (gaussianReal 0 1).map (fun x => x / S.τ) → h ∈ Icc (1 / 2 : ℝ) 1 →
      (∀ j ≤ k, S.TestHigh ρ P₂ (orbit S.P Γ h j).meas) → S.TerminalRanks 2 κ₀ H₁ (orbit S.P Γ h k).meas →
        S.TestHigh ρ P₂ (orbit S.P Γ h (k + 1)).meas ∧ S.TerminalRanks 2 κ₀ H₁ (orbit S.P Γ h (k + 1)).meas := by
  obtain ⟨κ₁, ρ₀, hκ₁, hρ₀, hρ₀1, H⟩ := population_excluded
  refine ⟨κ₁, ρ₀, hκ₁, hρ₀, hρ₀1, fun κ₀ hκ hκ' ρ hρ hρ' P₂ H₁ hH hP => ?_⟩
  have H := H κ₀ hκ hκ' ρ hρ hρ' P₂ H₁ hH hP
  filter_upwards [big_valid, H, big_reflect H, eventually_L (eventually_ge_atTop 5)] with S hS H H' hL Γ h k hΓ hh hQ hT
  by_contra hne
  obtain ⟨S', q', hS', hq', u, v, a, b, hv⟩ := exists_violation hS hρ (hρ'.trans hρ₀1) zero_le_two (by omega : 1 ≤ H₁) hL hne
  rcases hq' with ⟨rfl, rfl⟩ | ⟨hr, rfl⟩
  · exact H Γ h k hΓ hh hQ hT u v a b hv
  · have eΓ : negLaw Γ = Γ := PTwo.ext_meas (gaussian_neg hΓ)
    have e (j : ℕ) : orbit S'.P Γ h j = negLaw (orbit S.P Γ h j) := by
      have := orbit_neg S.P Γ h j
      rwa [eΓ, ← IsReflection.P_eq hr] at this
    rw [← e] at hv
    refine H' S' hS' hr Γ h k (by rw [hr.2.1]; exact hΓ) hh (fun j hj => ?_) ?_ u v a b hv
    · rw [e]; exact (hQ j hj).neg hS hS' hr
    · rw [e]; exact hT.neg hS hS' hr zero_le_two fun s => by linarith [hL s]

/-- **l. 15148–15177 for the population**: the step of the induction for `1/2 ≤ h ≤ 1` -/
theorem population_step (H₁ P₁ : ℕ) (hH : 43200 < H₁) (hP : H₁ + 100 < P₁) : ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ κ₀ : ℝ, 0 < κ₀ → κ₀ ≤ κ₁ → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ →
    ∀ᶠ S in big, ∀ (Γ : PTwo ℝ) (h : ℝ) (k : ℕ), Γ.meas = (gaussianReal 0 1).map (fun x => x / S.τ) → h ∈ Icc (1 / 2 : ℝ) 1 →
      (∀ j ≤ k, S.AdmissiblePop ρ κ₀ H₁ P₁ h (orbit S.P Γ h j).meas) → S.AdmissiblePop ρ κ₀ H₁ P₁ h (orbit S.P Γ h (k + 1)).meas := by
  obtain ⟨κ₁, ρ₀, hκ₁, hρ₀, -, H⟩ := population_tests
  refine ⟨κ₁, hκ₁, fun κ₀ hκ hκ' => ⟨ρ₀, hρ₀, fun ρ hρ hρ' => ?_⟩⟩
  filter_upwards [big_valid, H κ₀ hκ hκ' ρ hρ hρ' (P₁ + 1) H₁ hH (by omega), step_low' 1 1 one_pos] with S hS H Hl Γ h k hΓ hh hQ
  have low (hh2 : h ≤ 1 / 2) : S.ShortIntervals False 1 ρ (P₁ + 1) (orbit S.P Γ h (k + 1)).meas :=
    shortIntervals_low_iff.2 (Hl (orbit S.P Γ h k) S.P 1 (by norm_num) le_rfl (shortIntervals_low_iff.1 ((hQ k le_rfl).1 hh2)) (.inl rfl) h ⟨by linarith [hh.1], hh2⟩)
  obtain ⟨k1, k2⟩ := H Γ h k hΓ hh (fun j hj => (shortIntervals_high_iff hS).1 ((hQ j hj).2 hh.1).1) ((hQ k le_rfl).2 hh.1).2
  exact ⟨low, fun _ => ⟨(shortIntervals_high_iff hS).2 k1, k2⟩⟩

/-- **l. 15179–15186**: the population iterates are admissible at all times, with one threshold for `n` and `K`, uniform in the target, the step and the time -/
theorem population_admissible (H₁ P₁ : ℕ) (hH : 43200 < H₁) (hP : H₁ + 100 < P₁) : ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ κ₀ : ℝ, 0 < κ₀ → κ₀ ≤ κ₁ → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ →
    ρ ≤ ρ₀ → ∀ᶠ S in big, ∀ Γ : PTwo ℝ, Γ.meas = (gaussianReal 0 1).map (fun x => x / S.τ) → ∀ h ∈ Ioc (0 : ℝ) 1, ∀ k : ℕ,
      S.AdmissiblePop ρ κ₀ H₁ P₁ h (orbit S.P Γ h k).meas := by
  obtain ⟨κ₁, hκ₁, H⟩ := population_step H₁ P₁ hH hP
  obtain ⟨ρ₂, hρ₂, Hg⟩ := gaussian_admissible
  refine ⟨κ₁, hκ₁, fun κ₀ hκ hκ' => ?_⟩
  obtain ⟨ρ₁, hρ₁, H⟩ := H κ₀ hκ hκ'
  refine ⟨min ρ₁ ρ₂, by positivity, fun ρ hρ hρ' => ?_⟩
  filter_upwards [H ρ hρ (hρ'.trans (min_le_left _ _)), Hg ρ κ₀ H₁ P₁ hρ (hρ'.trans (min_le_right _ _)) (by omega), step_low' 1 1 one_pos] with S H Hg Hl Γ hΓ h hh k
  rcases le_or_gt (1 / 2) h with h2 | h2
  · induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases k with - | k
      · exact Hg Γ hΓ h
      · exact H Γ h k hΓ ⟨h2, hh.2⟩ fun j hj => ih j (by omega)
  · refine ⟨fun _ => ?_, fun h3 => absurd h3 (not_le.2 h2)⟩
    induction k with
    | zero => exact (Hg Γ hΓ h).1 h2.le
    | succ k ih => exact shortIntervals_low_iff.2 (Hl (orbit S.P Γ h k) S.P 1 (by norm_num) le_rfl (shortIntervals_low_iff.1 ih) (.inl rfl) h ⟨hh.1.le, h2.le⟩)

end RankData
end SGF
