module
public import SinkhornGradientFlow.Violation.PositionCoarse
public import SinkhornGradientFlow.Independent.CoarseQuant

/-! # The positions at time `k` and the sharp bound for the rearranged quantiles

Manuscript, Appendix B, lines 14410–14439 and 14632–14650, (sc:xposition), (sc:sharpquant). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- (sc:coarsequant) for the ranks interior at a given level -/
theorem coarse_at {α₁ : ℝ} (h : 0 < α₁) : ∃ D : ℝ, 0 < D ∧ ∀ a₀ C₀ R₀ : ℝ, 0 < a₀ → 0 < R₀ → ∀ P₂ : ℕ, 5 ≤ P₂ →
    ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ k J : ℕ, (∀ i ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h i).meas) →
      ∀ s, S.Interior α₁ s → |(orbit ν q₀ h (k - J)).meas.quantile s - barX S Γ h (k - J) s| ≤ D * S.L s := by
  obtain ⟨α₀, hα, H⟩ := QuantileText.coarse_quant
  obtain ⟨D, hD, H⟩ := H (min α₀ α₁) (by positivity) (min_le_left _ _)
  refine ⟨D, hD, fun a₀ C₀ R₀ ha hR P₂ hP => ?_⟩
  filter_upwards [big_valid, H a₀ C₀ R₀ ha hR P₂ hP] with S hS H Γ q₀ ν h hd k J hQ s hs
  refine H Γ q₀ ν h hd (k - J) (fun i hi => hQ i (by omega)) s ?_
  rw [Interior] at hs ⊢
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (hS.mu_pos s).le).trans hs

/-- **l. 14410–14422, (sc:xposition)**, for `k ≥ J` -/
theorem x_position {A c₀ R₀ : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ C : ℝ, 0 < C ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ →
    ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ), J ≤ k →
      (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj →
        |(orbit ν q₀ h k).meas.quantile ss - (1 - h) ^ k * Γ.meas.quantile ss - (1 - (1 - h) ^ k) * cs| ≤ C * L⁻¹ := by
  obtain ⟨α₁, h1, H⟩ := x_position_coarse hA hc hR hP
  obtain ⟨D, hD, Hd⟩ := coarse_at h1
  obtain ⟨C, hC, H⟩ := H D hD
  refine ⟨C, hC, fun a₀ C₀ ha => ?_⟩
  filter_upwards [H a₀ C₀ ha, Hd a₀ C₀ R₀ ha hR P₂ (by omega)] with S H Hd Γ q₀ ν h hd k J m L cs ss uj vj aj bj hJ hQ hch
  exact H Γ q₀ ν h hd k J m L cs ss uj vj aj bj hJ hQ hch (Hd Γ q₀ ν h hd k J hQ)

/-- **l. 14423–14432**: `x_k = c_* + O(1/L)` for `k ≥ J_τ`, which is the case of the samples, and for a violation in the first or last cell -/
theorem x_late {A c₀ R₀ : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ C : ℝ, 0 < C ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ →
    ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ), J ≤ k →
      (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj →
        ⌈1 / S.τ ^ 2⌉₊ ≤ k ∨ S.cut (S.n - 1) ≤ ss ∨ ss ≤ S.cut 1 → |(orbit ν q₀ h k).meas.quantile ss - cs| ≤ C * L⁻¹ := by
  obtain ⟨C, hC, H⟩ := x_position hA hc hR hP
  obtain ⟨D, hD, Hd⟩ := start_gap (c₀ := c₀) hA hR hP
  refine ⟨C + D, by positivity, fun a₀ C₀ ha => ?_⟩
  filter_upwards [H a₀ C₀ ha, Hd] with S H Hd Γ q₀ ν h hd k J m L cs ss uj vj aj bj hJ hQ hch hcase
  have k1 := H Γ q₀ ν h hd k J m L cs ss uj vj aj bj hJ hQ hch
  have k2 := Hd hJ hd.step hd.gauss hQ hch hcase
  have h0 : 0 ≤ (1 - h) ^ k := pow_nonneg (by linarith [hd.step.2]) k
  have e : (orbit ν q₀ h k).meas.quantile ss - cs = ((orbit ν q₀ h k).meas.quantile ss - (1 - h) ^ k * Γ.meas.quantile ss - (1 - (1 - h) ^ k) * cs) +
      (1 - h) ^ k * (Γ.meas.quantile ss - cs) := by ring
  rw [e, add_mul]
  refine (abs_add_le _ _).trans (add_le_add k1 ?_)
  rwa [abs_mul, abs_of_nonneg h0]

/-- **l. 14434–14439 and 14632–14650, (sc:sharpquant)**: the error is `O_{R,ρ}(1/L)`, without a logarithm -/
theorem sharp_quant {A c₀ R R₀ : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 1 ≤ R) (hR₀ : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ C : ℝ, 0 < C ∧
    ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ), J ≤ k →
      (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj →
        ∀ s : ℝ, vj k ≤ s → s < 1 → |S.P.meas.quantile s - cs| ≤ R * L →
          (orbit ν q₀ h k).meas.quantile s - (orbit ν q₀ h k).meas.quantile ss ≤ 2 * (S.P.meas.quantile s - cs) + C * L⁻¹ := by
  obtain ⟨α₁, h1, H⟩ := sharp_quant_coarse hA hc hR hR₀ hP
  obtain ⟨D, hD, Hd⟩ := coarse_at h1
  obtain ⟨C, hC, H⟩ := H D hD
  refine ⟨C, hC, fun a₀ C₀ ha => ?_⟩
  filter_upwards [H a₀ C₀ ha, Hd a₀ C₀ R₀ ha hR₀ P₂ (by omega)] with S H Hd Γ q₀ ν h hd k J m L cs ss uj vj aj bj hJ hQ hch
  exact H Γ q₀ ν h hd k J m L cs ss uj vj aj bj hJ hQ hch (Hd Γ q₀ ν h hd k J hQ)

end RankData
end SGF
