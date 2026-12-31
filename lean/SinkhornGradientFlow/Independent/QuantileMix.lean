module
public import Mathlib
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.Flow.LabelPlan
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry

/-!
# The quantile interpolation is in `P₂` (F10), and the path of Theorem 2.10 exists
-/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF

theorem quantileMix_mem_aux {a : ℝ} (q p : PTwo ℝ) :
    ∃ r : PTwo ℝ, r.meas = quantileMix a q p := by
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have hq := (hasFiniteMoment_iff_memLp_quantile q.meas).1 q.hasFiniteMoment
  have hp := (hasFiniteMoment_iff_memLp_quantile p.meas).1 p.hasFiniteMoment
  have h : MemLp (fun u => a * (q.meas).quantile u + (1 - a) * (p.meas).quantile u) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) := (hq.const_mul a).add (hp.const_mul (1 - a))
  refine ⟨lawOf (h.toLp _), ?_⟩
  rw [lawOf_meas, Measure.map_congr h.coeFn_toLp, quantileMix]

theorem existsUnique_quantilePath (γ p : PTwo ℝ) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) :
    ∃! Qbar : ℕ → PTwo ℝ, ∀ k, (Qbar k).meas = quantileMix ((1 - h) ^ k) γ p := by
  choose Q hQ using fun k : ℕ => quantileMix_mem_aux (a := (1 - h) ^ k) γ p
  refine ⟨Q, hQ, fun Q' hQ' => funext fun k => ?_⟩
  exact WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective ((hQ' k).trans (hQ k).symm))

end SGF
