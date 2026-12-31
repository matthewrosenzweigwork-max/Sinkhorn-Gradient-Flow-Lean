module
public import SinkhornGradientFlow.Flow.StartDefs
import SinkhornGradientFlow.Flow.StartDilate
import SinkhornGradientFlow.Flow.StartTests
import SinkhornGradientFlow.Flow.RawGap
import SinkhornGradientFlow.Flow.Empirical
import SinkhornGradientFlow.Independent.Dilation

/-! # Theorem 2.11 with the covariance of the target, from the single test

Manuscript, l. 8778–8799: the data of the single test at a small initial variance `σ²` are dilated by `1/σ`, with `σ² = ε_*/ε`. The
statement of the single test is a hypothesis here. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.StartText

/-- **l. 8778–8799** from the single test of l. 8693–8714 -/
theorem start_failure_cov_of (H : ∀ᶠ d : ℕ in atTop, ∀ δ > 0, ∃ (m₀ : ℝ) (r : ℝ≥0) (ε : Coeff) (p : PTwo (E d)) (φ : E d → ℝ),
    0 < m₀ ∧ 0 < r ∧ r < 1 ∧ p ∈ targetClass ⊤ m₀ ((1 + δ) * m₀) ∧ HasAnalyticDensity p.meas ∧ ∫ x, x ∂p.meas = 0 ∧
      (∀ v : E d, 1 / 2 * ‖v‖ ^ 2 ≤ covarianceBilin p.meas v v ∧ covarianceBilin p.meas v v ≤ 2 * ‖v‖ ^ 2) ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ LipschitzWith r⁻¹ φ ∧ ∫ x, φ x ∂p.meas ≤ 0.01 ∧
      ∀ᶠ σ in 𝓝[>] (0 : ℝ), TestAtLeast ε p φ m₀ σ) :
    ∀ᶠ d : ℕ in atTop, ∀ δ > 0, ∃ es ε₀ : ℝ, 0 < es ∧ ∀ ε : Coeff, ε₀ ≤ ε.1 →
    ∀ γ : PTwo (E d), γ.meas = stdGaussian (E d) → ∃ p : PTwo (E d), FailsAt ε δ (4 / 5) γ p ∧
      ∀ v : E d, ε.1 / (2 * es) * ‖v‖ ^ 2 ≤ covarianceBilin p.meas v v ∧
        covarianceBilin p.meas v v ≤ 2 * ε.1 / es * ‖v‖ ^ 2 := by
  filter_upwards [H] with d Hd δ hδ
  obtain ⟨m₀, r, εs, ps, φ, hm, hr, -, h1, h2, h3, h4, h5, h6, h7, h8⟩ := Hd δ hδ
  have hmM : m₀ ≤ (1 + δ) * m₀ := by nlinarith
  obtain ⟨σ₀, hσ₀, h9⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h8
  have hr0 : (0 : ℝ) < r := NNReal.coe_pos.2 hr
  have hσ₀' : (0 : ℝ) < σ₀ := hσ₀
  set s : ℝ := min (σ₀ / 2) (r / 10)
  have hs : 0 < s := by positivity
  have hes := εs.2
  refine ⟨εs.1, εs.1 / s ^ 2, hes, fun ε hε γ hγ => ?_⟩
  have hε0 := ε.2
  set σ : ℝ := √(εs.1 / ε.1)
  have hσ : 0 < σ := Real.sqrt_pos.2 (by positivity)
  have hσ2 : σ ^ 2 = εs.1 / ε.1 := Real.sq_sqrt (by positivity)
  have hσs : σ ≤ s := by
    refine Real.sqrt_le_iff.2 ⟨hs.le, ?_⟩
    rw [div_le_iff₀ (by positivity)] at hε ⊢; linarith
  have hT : TestAtLeast εs ps φ m₀ σ := h9 ⟨hσ, (hσs.trans (min_le_left _ _)).trans_lt (half_lt_self hσ₀')⟩
  obtain ⟨γσ, hγσ⟩ := Dil.exists_scaled σ γ
  rw [hγ] at hγσ
  obtain ⟨h₀, hh, hh1, 𝒱, 𝒰, o1, o2, o3, o4, o5⟩ := raw_gap hm hmM hγσ h1 h5 h6 h7 hT
  have hN : NearFail εs 0.96 h₀ m₀ ((1 + δ) * m₀) φ γσ ps := ⟨𝒱, 𝒰, o1, o2, o3, o4, fun q₀ hq₀ p hp => (o5 q₀ hq₀ p hp).2⟩
  obtain ⟨U, u1, u2, u3, u4⟩ := exists_analytic_potential h2 h1
  obtain ⟨p, hp⟩ := Dil.exists_scaled σ⁻¹ ps
  obtain ⟨d1, d2⟩ := dilated_laws (d := d) hσ
  obtain ⟨-, d3⟩ := d2 ps p hp
  set s' : ℝ≥0 := ⟨σ, hσ.le⟩
  obtain ⟨t1, t2, t3⟩ := dilated_test h5 hr (show 0 < s' from hσ) h6
  have ht3 := t3 (by rw [← NNReal.coe_le_coe]; push_cast; exact hσs.trans (min_le_right _ _))
  have hl : 0 < σ⁻¹ := inv_pos.2 hσ
  refine ⟨p, failsAt_dilate u1 u2 u3 u4 h3 hm hh hh1 hN hl ?_ ?_ hp t1 fun q q₁ q' q₁' hq hq₁ hk => ?_, fun v => ?_⟩
  · rw [inv_pow, hσ2]; field_simp
  · rw [hγ, hγσ]; exact d1.symm
  · rw [t2 q q₁ q' q₁' hq hq₁]
    refine ht3.le.trans ?_
    have : (0 : ℝ) < 1 + s' / r := by positivity
    gcongr
  · rw [d3, hσ2]
    obtain ⟨v1, v2⟩ := h4 v
    have e : (εs.1 / ε.1)⁻¹ = ε.1 / εs.1 := inv_div _ _
    rw [e]
    have h10 : 0 < ε.1 / εs.1 := by positivity
    constructor
    · calc ε.1 / (2 * εs.1) * ‖v‖ ^ 2 = ε.1 / εs.1 * (1 / 2 * ‖v‖ ^ 2) := by field_simp
        _ ≤ _ := by gcongr
    · calc _ ≤ ε.1 / εs.1 * (2 * ‖v‖ ^ 2) := by gcongr
        _ = _ := by ring

end SGF.StartText
