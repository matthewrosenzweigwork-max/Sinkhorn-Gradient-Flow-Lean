module
public import SinkhornGradientFlow.Flow.Limits
public import SinkhornGradientFlow.Flow.LimitEnergy

/-! # The distance of a flow from its target is bounded

Companion to Theorem 2.13 and to l. 671–680 of the manuscript: a real `limsup` in Lean is zero for a function that is unbounded above, so the upper
bounds there are stated together with the boundedness of `t ↦ W₂(q_t,p)`. It holds for all `t ≥ 0` and every target with a Gaussian moment, from the
precompactness of the orbit; the initial law need not have a density. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V}
  {q : ℝ → PTwo V}

theorem IsFlow.exists_dist_le (hp : HasGaussianMoment p.meas) (hq : IsFlow (fun _ => ε) p q) : ∃ R : ℝ, ∀ t ≥ 0, dist (q t) p ≤ R := by
  obtain ⟨R, hR⟩ := (hq.isCompact_closure hp).isBounded.subset_closedBall p
  exact ⟨R, fun t ht => Metric.mem_closedBall.1 (hR (subset_closure ⟨t, ht, rfl⟩))⟩

theorem IsFlow.isBoundedUnder_dist (hp : HasGaussianMoment p.meas) (hq : IsFlow (fun _ => ε) p q) :
    IsBoundedUnder (· ≤ ·) atTop fun t => dist (q t) p := by
  obtain ⟨R, hR⟩ := hq.exists_dist_le hp
  exact isBoundedUnder_of_eventually_le ((eventually_ge_atTop (0 : ℝ)).mono hR)

/-- the hypotheses of Theorem 2.13; neither `m < L` nor the density of the initial law is needed -/
theorem isBoundedUnder_dist_flow {m L : ℝ} (hm : 0 < m) (ε : Coeff) {p : PTwo V} (hp : p ∈ targetClass 2 m L) {q : ℝ → PTwo V}
    (hq : IsFlow (fun _ => ε) p q) : IsBoundedUnder (· ≤ ·) atTop fun t => dist (q t) p := by
  obtain ⟨U, hU, h1, _, hp⟩ := hp
  exact hq.isBoundedUnder_dist (IsStronglyLogConcave.hasGaussianMoment hm ⟨U, hU, h1, hp⟩)

end SGF
