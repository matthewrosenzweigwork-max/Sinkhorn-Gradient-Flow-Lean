module
public import SinkhornGradientFlow.Violation.TinyWidth

/-! # The data of a violation, and the map on a branch

Manuscript, Appendix B, lines 13931–13947 and 14122–14127. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- the violations for `h > 1/2`: (sc:first) for the ordinary case, and l. 13943–13947 for the terminal case. `[a,b]` is the interval `I` -/
@[expose] def Violation (S : RankData) (R₀ bₑ κ₀ : ℝ) (P₂ H₁ : ℕ) (μ' : Measure ℝ) (u v a b : ℝ) : Prop :=
  a ≤ b ∧ μ'.real (Iio a) ≤ u ∧ v ≤ μ'.real (Iic b) ∧
  ((0 ≤ u ∧ u < S.cut (S.n - 1) ∧ b - a ≤ R₀ * S.L u ∧ S.mu u * S.L u ^ (-(P₂ : ℤ)) * (b - a) < v - S.F u ∧
      v - S.F u ≤ 2 * S.mu u * S.L u ^ (1 - (P₂ : ℤ))) ∨
    (u = S.cut (S.n - 1) ∧ v = 1 - 4 * ((1 - u) * S.L 1 ^ (-(H₁ : ℤ))) ∧ b - a ≤ bₑ / S.L 1 ∧
      μ'.quantile (1 - (1 - u) * S.L 1 ^ (-(H₁ : ℤ))) ≤ S.A u + bₑ * κ₀ * S.L 1))

/-- `J = ⌈10 log₂ L⌉`, l. 14180 -/
@[expose] def backSteps (S : RankData) (u : ℝ) : ℕ := ⌈10 * Real.logb 2 (S.L u)⌉₊

theorem Branch.mono {S : RankData} (hS : S.Valid) {α c C R₀ : ℝ} {q ν : PTwo ℝ} {h u u' v' a b x a' b' c₁ C₁ : ℝ} (hc : 0 < c₁) (hc' : c₁ ≤ c)
    (hC : 0 ≤ C) (hC' : C ≤ C₁) (hR : 0 ≤ R₀) (hab : a ≤ b) (hb : S.Branch α c C R₀ q ν h u u' v' a b x a' b') : S.Branch α c₁ C₁ R₀ q ν h u u' v' a b x a' b' := by
  have l0 := hS.L_pos u
  have m0 := hS.mu_pos u
  have C10 : 0 ≤ C₁ := hC.trans hC'
  have cL : c₁ * S.L u ≤ c * S.L u := by gcongr
  have cL2 : c₁ * S.L u ^ 2 ≤ c * S.L u ^ 2 := by gcongr
  have e : C * S.mu u * Real.exp (-(c * S.L u ^ 2)) ≤ C₁ * S.mu u * Real.exp (-(c₁ * S.L u ^ 2)) := by gcongr
  exact ⟨hb.mem, cL.trans hb.sd, fun s hs => (hb.near s hs).trans (by gcongr), fun s hs => by
      have k := hb.dense s hs
      rw [DenseAt] at k ⊢
      exact (mul_le_mul_of_nonneg_right hc' (hS.mu_pos s).le).trans (k.trans (measureReal_mono (Icc_subset_Icc (by linarith) (by linarith)))),
    fun z hz => by
      obtain ⟨k1, k2, k3⟩ := hb.slope z hz
      exact ⟨cL2.trans k1, cL.trans k2, k3.trans hC'⟩,
    hb.le, hb.half, hb.image, hb.width.trans (div_le_div_of_nonneg_left (by linarith) (by positivity) cL2), fun t ht => by
      obtain ⟨k1, k2⟩ := hb.scales t ht
      exact ⟨k1.trans (by gcongr), k2.trans (mul_le_mul_of_nonneg_right hC' (hS.mu_pos t).le)⟩,
    ⟨cL.trans hb.ends.1, cL.trans hb.ends.2⟩, hb.other.trans e, hb.lower.trans (by linarith), le_trans (by linarith) hb.upper,
    fun y hy => cL.trans (hb.right y hy), fun y hy => cL.trans (hb.left y hy)⟩

/-- the map increases strictly on the branch -/
theorem Branch.strictMonoOn {S : RankData} (hS : S.Valid) {α c C R₀ : ℝ} {q ν : PTwo ℝ} (hν : HasGaussianMoment ν.meas) {h u u' v' a b x a' b' : ℝ} (hc : 0 < c)
    (hb : S.Branch α c C R₀ q ν h u u' v' a b x a' b') : StrictMonoOn (mapT q ν h) (Icc (x - (S.L u)⁻¹) (x + (S.L u)⁻¹)) := by
  have l0 := hS.L_pos u
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_mapT q hν h).continuousOn fun z hz => ?_
  have hz := interior_subset hz
  exact lt_of_lt_of_le (by positivity) (hb.slope z (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩)).1

theorem Branch.subset {S : RankData} (hS : S.Valid) {α c C R₀ : ℝ} {q ν : PTwo ℝ} {h u u' v' a b x a' b' : ℝ}
    (hb : S.Branch α c C R₀ q ν h u u' v' a b x a' b') : Icc a' b' ⊆ Icc (x - (S.L u)⁻¹) (x + (S.L u)⁻¹) := by
  have iL : 0 < (S.L u)⁻¹ := inv_pos.2 (hS.L_pos u)
  have k := hb.half
  have e2 : (2 * S.L u)⁻¹ = (S.L u)⁻¹ / 2 := by rw [mul_inv]; ring
  rw [e2] at k
  exact Icc_subset_Icc (by linarith [k.1]) (by linarith [k.2])

/-- the inverse interval is mapped onto the interval -/
theorem Branch.image_eq {S : RankData} (hS : S.Valid) {α c C R₀ : ℝ} {q ν : PTwo ℝ} (hν : HasGaussianMoment ν.meas) {h u u' v' a b x a' b' : ℝ} (hc : 0 < c)
    (hb : S.Branch α c C R₀ q ν h u u' v' a b x a' b') : mapT q ν h '' Icc a' b' = Icc a b := by
  have hm := ((hb.strictMonoOn hS hν hc).mono (hb.subset hS)).monotoneOn
  obtain ⟨e1, e2⟩ := hb.image
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨by rw [← e1]; exact hm (left_mem_Icc.2 hb.le) hz hz.1, by rw [← e2]; exact hm hz (right_mem_Icc.2 hb.le) hz.2⟩
  · have := intermediate_value_Icc hb.le (continuous_mapT q hν h).continuousOn
    rwa [e1, e2] at this

end RankData
end SGF
