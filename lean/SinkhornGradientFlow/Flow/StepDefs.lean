module
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.DefsB.Thms
import SinkhornGradientFlow.Plans.Moments

/-! # Definitions for the proof of Theorem 2.10 (N046): ranks, rank error, unregularized iteration -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.StepText

/-- Lebesgue measure on the ranks `(0,1)` -/
def ranks : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
/-- `‖B_{q,ν}(X_q) - X_p‖` in `L²(0,1)`, l. 1892 and 8446 -/
def rankError (ε : Coeff) (p q ν : PTwo ℝ) : ℝ≥0∞ := eLpNorm (fun u => condMean ε q ν (q.meas.quantile u) - p.meas.quantile u) 2 ranks
/-- the unregularized iteration of l. 1857 and 8437 -/
def IsPath (γ p : PTwo ℝ) (h : ℝ) (Qbar : ℕ → PTwo ℝ) : Prop := ∀ k, (Qbar k).meas = quantileMix ((1 - h) ^ k) γ p

instance : IsProbabilityMeasure ranks := ⟨by simp [ranks]⟩

theorem measurePreserving_ranks (q : PTwo ℝ) : MeasurePreserving q.meas.quantile ranks q.meas := Measure.measurePreserving_quantile q.meas

theorem memLp_quantile (q : PTwo ℝ) : MemLp q.meas.quantile 2 ranks := (q.memLp_id).comp_measurePreserving (measurePreserving_ranks q)

end SGF.StepText
