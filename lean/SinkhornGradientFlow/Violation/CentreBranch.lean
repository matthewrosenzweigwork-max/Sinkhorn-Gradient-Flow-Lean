module
public import SinkhornGradientFlow.Violation.RemoteSetting
public import SinkhornGradientFlow.Violation.ChainBasic
public import SinkhornGradientFlow.Violation.MainBranch

/-! # The branch at time `k`, centred

Manuscript, Appendix B, lines 14092–14157, 14693–14698, (sc:trim), and its reflection, lines 14664–14691. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- **l. 14092–14157, 14693–14698 and (sc:trim)**: the branch at time `k` gives `Centre` -/
theorem centre : ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ → ∀ c C : ℝ, 0 < c → 1 ≤ C → ∃ ϑ C' : ℝ, 0 < ϑ ∧ 1 ≤ C' ∧ ∀ R₀ : ℝ, 0 < R₀ → R₀ ≤ 1 → ∀ P₂ : ℕ, 5 ≤ P₂ →
    ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ q ν : PTwo ℝ, S.TestHigh R₀ P₂ q.meas → CloseCross S a₀ C₀ q ν → ∀ h ∈ Icc (1 / 2 : ℝ) 1,
      ∀ u u' v' a b x a' b' : ℝ, Packet S ϑ (out q ν h) u u' v' a b → Branch S α c C R₀ q ν h u u' v' a b x a' b' →
        Centre c C' q ν h (S.mu u) (S.L u) a b a' b' x := by
  obtain ⟨α₀, hα, H⟩ := trim
  refine ⟨α₀, hα, fun α h0 h1 c C hc hC => ?_⟩
  obtain ⟨ϑ, D, hϑ, hD, H⟩ := H α h0 h1
  refine ⟨ϑ, C + D, hϑ, by linarith, fun R₀ hR _ P₂ hP a₀ C₀ ha => ?_⟩
  filter_upwards [big_valid, H a₀ C₀ R₀ ha hR P₂ hP] with S hS H q ν hQ hcl h hh u u' v' a b x a' b' hp hb
  have m0 := hS.mu_pos u
  obtain ⟨s, hs, rfl⟩ := hb.mem
  obtain ⟨t1, t2⟩ := H q ν 1 (by norm_num) (.inr hQ) hcl h ⟨by linarith [hh.1], hh.2⟩ u u' v' a b hp s hs
  have hD1 : h * D ≤ D := mul_le_of_le_one_left hD.le hh.2
  refine ⟨⟨hb.half.1, hb.le, hb.half.2⟩, hb.image, fun z hz => ?_, ⟨by linarith, by linarith⟩, hb.ends, hb.right, hb.left, hb.other.trans ?_⟩
  · obtain ⟨k1, -, k2⟩ := hb.slope z hz
    exact ⟨k1, by linarith⟩
  · gcongr; linarith

/-- reflection of the branch at time `k` -/
theorem Centre.neg {c C : ℝ} {q ν : PTwo ℝ} (hν : HasGaussianMoment ν.meas) {h m L a b a' b' x : ℝ} (hc : Centre c C q ν h m L a b a' b' x) :
    Centre c C (negLaw q) (negLaw ν) h m L (-b) (-a) (-b') (-a') (-x) := by
  have T (z : ℝ) : mapT (negLaw q) (negLaw ν) h z = -mapT q ν h (-z) := by have := mapT_neg (q := q) (h := h) hν (-z); rwa [neg_neg] at this
  have H (z : ℝ) : mapH (negLaw q) (negLaw ν) h z = -mapH q ν h (-z) := by have := mapH_neg (q := q) (h := h) hν (-z); rwa [neg_neg] at this
  have M (z : ℝ) : condMean unitCoeff (negLaw q) (negLaw ν) z = -condMean unitCoeff q ν (-z) := by have := condMean_neg (q := q) (.inl hν) (-z); rwa [neg_neg] at this
  have B (z : ℝ) : selfDisp (negLaw q) z = -selfDisp q (-z) := by have := selfDisp_neg q (-z); rwa [neg_neg] at this
  have dT (z : ℝ) : deriv (mapT (negLaw q) (negLaw ν) h) z = deriv (mapT q ν h) (-z) := by
    have : mapT (negLaw q) (negLaw ν) h = fun z => -mapT q ν h (-z) := funext T
    rw [this, deriv.fun_neg, deriv_comp_neg, neg_neg]
  have mm := measurable_mapT q ν h
  refine ⟨⟨by linarith [hc.half.2.2], by linarith [hc.half.2.1], by linarith [hc.half.1]⟩, ⟨by rw [T, neg_neg, hc.image.2], by rw [T, neg_neg, hc.image.1]⟩, fun z hz => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dT, B, abs_neg]
    refine hc.slope (-z) ?_
    rw [sub_neg_eq_add] at hz
    rwa [← abs_neg, neg_sub, sub_neg_eq_add, add_comm x z]
  · rw [H, neg_neg]; have := hc.trim; constructor <;> linarith
  · have := hc.ends
    rw [H, H, show -(-x + L⁻¹) = x - L⁻¹ by ring, show -(-x - L⁻¹) = x + L⁻¹ by ring]
    constructor <;> linarith
  · intro y hy
    rw [M, M, neg_neg]; have := hc.left (-y) (by linarith); linarith
  · intro y hy
    rw [M, M, neg_neg]; have := hc.right (-y) (by linarith); linarith
  · have e1 : (negLaw q).meas.real {z | z < -x - L⁻¹ ∧ -b ≤ mapT (negLaw q) (negLaw ν) h z} = q.meas.real {z | x + L⁻¹ < z ∧ mapT q ν h z ≤ b} := by
      have m1 : MeasurableSet {z | z < -x - L⁻¹ ∧ -b ≤ mapT (negLaw q) (negLaw ν) h z} :=
        measurableSet_Iio.inter (measurableSet_le measurable_const (measurable_mapT _ _ h))
      rw [negLaw_meas, map_measureReal_apply measurable_neg m1]
      congr 1; ext z
      simp only [mem_preimage, mem_setOf_eq, T, neg_neg]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have e2 : (negLaw q).meas.real {z | -x + L⁻¹ < z ∧ mapT (negLaw q) (negLaw ν) h z ≤ -a} = q.meas.real {z | z < x - L⁻¹ ∧ a ≤ mapT q ν h z} := by
      have m1 : MeasurableSet {z | -x + L⁻¹ < z ∧ mapT (negLaw q) (negLaw ν) h z ≤ -a} :=
        measurableSet_Ioi.inter (measurableSet_le (measurable_mapT _ _ h) measurable_const)
      rw [negLaw_meas, map_measureReal_apply measurable_neg m1]
      congr 1; ext z
      simp only [mem_preimage, mem_setOf_eq, T, neg_neg]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [e1, e2, add_comm]; exact hc.other

end RankData
end SGF
