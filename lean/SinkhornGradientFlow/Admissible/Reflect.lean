module
public import SinkhornGradientFlow.Admissible.Ranks
public import SinkhornGradientFlow.Admissible.SelfFactor
public import SinkhornGradientFlow.Flow.Isometry
import SinkhornGradientFlow.Flow.IsometryFlow

/-! # Reflection of a law

Manuscript, Appendix B, lines 13376–13381 and 14657–14678: the ranks, the conditional means and the two bounds under `x ↦ -x`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF

/-- the map `x ↦ -x` -/
@[expose] def negIso : ℝ ≃ᵃⁱ[ℝ] ℝ := (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv

theorem negIso_apply (x : ℝ) : negIso x = -x := rfl

/-- the image of a law under `x ↦ -x` -/
@[expose] def negLaw (q : PTwo ℝ) : PTwo ℝ := PTwo.mapIso negIso q

theorem negLaw_meas (q : PTwo ℝ) : (negLaw q).meas = q.meas.map Neg.neg := PTwo.mapIso_meas _ q

theorem negLaw_eq {q q' : PTwo ℝ} (h : q'.meas = q.meas.map Neg.neg) : q' = negLaw q := PTwo.ext_meas (h.trans (negLaw_meas q).symm)

theorem negLaw_negLaw (q : PTwo ℝ) : negLaw (negLaw q) = q := PTwo.ext_meas (by
  rw [negLaw_meas, negLaw_meas, Measure.map_map measurable_neg measurable_neg]
  have : (Neg.neg ∘ Neg.neg : ℝ → ℝ) = id := funext fun x => neg_neg x
  rw [this, Measure.map_id])

theorem negLaw_Iic (q : PTwo ℝ) (x : ℝ) : (negLaw q).meas.real (Iic (-x)) = 1 - q.meas.real (Iio x) := by
  rw [negLaw_meas, map_measureReal_apply measurable_neg measurableSet_Iic, ← probReal_compl_eq_one_sub measurableSet_Iio, compl_Iio]
  congr 1; ext z; simp

theorem negLaw_Iio (q : PTwo ℝ) (x : ℝ) : (negLaw q).meas.real (Iio (-x)) = 1 - q.meas.real (Iic x) := by
  rw [negLaw_meas, map_measureReal_apply measurable_neg measurableSet_Iio, ← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic]
  congr 1; ext z; simp

theorem IsRank.neg {q : PTwo ℝ} {x s : ℝ} (h : IsRank q.meas x s) : IsRank (negLaw q).meas (-x) (1 - s) := by
  constructor
  · rw [negLaw_Iio]; linarith [h.2]
  · rw [negLaw_Iic]; linarith [h.1]

theorem hasGaussianMoment_neg {q : PTwo ℝ} (h : HasGaussianMoment q.meas) : HasGaussianMoment (negLaw q).meas := hasGaussianMoment_mapIso _ h

theorem condMean_neg {q ν : PTwo ℝ} (h : HasGaussianMoment ν.meas ∨ ν = q) (x : ℝ) :
    condMean unitCoeff (negLaw q) (negLaw ν) (-x) = -condMean unitCoeff q ν x := condMean_mapIso negIso unitCoeff h x

theorem selfDisp_neg (q : PTwo ℝ) (x : ℝ) : selfDisp (negLaw q) (-x) = -selfDisp q x := by
  rw [selfDisp, selfDisp, condMean_neg (Or.inr rfl)]; ring

namespace RankData
variable {S S' : RankData} (hS : S.Valid) (hS' : S'.Valid) (h : S.IsReflection S') {q : PTwo ℝ}
include h

theorem IsReflection.P_eq : S'.P = negLaw S.P := negLaw_eq h.2.2.2.1

theorem IsReflection.K_eq : S'.K = S.K := by rw [RankData.K, RankData.K, h.1, h.2.1]

include hS hS'

theorem TestLow.neg {b₀ : ℝ} (ht : S.TestLow b₀ q.meas) : S'.TestLow b₀ (negLaw q).meas := by
  intro a b u v hu huv hv hab hw
  have hu0 : 0 ≤ u := measureReal_nonneg.trans hu
  have hv1 : v ≤ 1 := hv.trans measureReal_le_one
  have k1 := negLaw_Iio q (-a)
  have k2 := negLaw_Iic q (-b)
  rw [neg_neg] at k1 k2
  obtain ⟨a1, a2⟩ := ht (-b) (-a) (1 - v) (1 - u) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  rw [hS.F_neg hS' h ⟨hu0, by linarith⟩, hS.Fm_neg hS' h ⟨by linarith, hv1⟩]
  constructor <;> linarith

theorem TestHigh.neg {R₀ : ℝ} {P₂ : ℕ} (ht : S.TestHigh R₀ P₂ q.meas) : S'.TestHigh R₀ P₂ (negLaw q).meas := by
  intro a b u v hu huv hv hab
  have hu0 : 0 ≤ u := measureReal_nonneg.trans hu
  have hv1 : v ≤ 1 := hv.trans measureReal_le_one
  have k1 := negLaw_Iio q (-a)
  have k2 := negLaw_Iic q (-b)
  rw [neg_neg] at k1 k2
  obtain ⟨a1, a2⟩ := ht (-b) (-a) (1 - v) (1 - u) (by linarith) (by linarith) (by linarith) (by linarith)
  rw [hS.F_neg hS' h ⟨hu0, by linarith⟩, hS.Fm_neg hS' h ⟨by linarith, hv1⟩, hS.L_neg hS' h, hS.L_neg hS' h, hS.mu_neg hS' h, hS.mu_neg hS' h]
  rw [neg_sub_neg] at a1 a2
  exact ⟨fun hw => by linarith [a2 hw], fun hw => by linarith [a1 hw]⟩

theorem Spread.neg {k : ℕ} (hq : S.Spread q.meas k) : S'.Spread (negLaw q).meas k := by
  intro x y s t hx hy hxy
  have hx' := hx.neg
  have hy' := hy.neg
  rw [negLaw_negLaw] at hx' hy'
  have := RankData.Near.neg hS hS' h (hq _ _ _ _ hx' hy' (by rwa [neg_sub_neg, abs_sub_comm]))
  simpa using this

omit hS hS' h in
/-- a statement along `RankData.big` holds also for the reflected data -/
theorem big_reflect {Q : RankData → Prop} (hQ : ∀ᶠ S in big, Q S) : ∀ᶠ S in big, ∀ S', S'.Valid → S.IsReflection S' → Q S' := by
  obtain ⟨K₀, hK⟩ := eventually_big.1 hQ
  refine eventually_big.2 ⟨K₀, fun S _ h1 h2 S' hS' h => hK S' hS' (by rw [h.1]; exact h1) (by rw [h.K_eq]; exact h2)⟩

end RankData
end SGF
