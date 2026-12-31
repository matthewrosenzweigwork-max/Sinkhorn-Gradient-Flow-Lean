module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.DefsB.Rest2
public import SinkhornGradientFlow.DefsB.Rest3
import SinkhornGradientFlow.RankEstimate.CrossLemma
import SinkhornGradientFlow.RankEstimate.RescaledTarget
import SinkhornGradientFlow.Plans.DualPair

/-! Lemma B.1 of the manuscript (`sc:crosslemma`, lines 13221–13362). -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem cross_mean_bound : ∃ c₀ > 0, ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsRankTarget U p →
    ∀ τ : ℝ, 0 < τ → τ ^ 2 ≤ min 1 (totalVar p) → ∀ P q : PTwo ℝ, IsRescaled τ p P →
    (∀ f g, IsDualPair unitCoeff q P f g → ∀ x,
      c₀ ≤ (rowLaw unitCoeff P g x).real (Iic (condMean unitCoeff q P x)) ∧
      c₀ ≤ (rowLaw unitCoeff P g x).real (Ici (condMean unitCoeff q P x))) ∧
    ∀ x s Δ m : ℝ, q.meas.real (Iio x) ≤ s → s ≤ q.meas.real (Iic x) → 0 < Δ → 0 < m → m ≤ 1 - s →
      q.meas.real (Iic (x + Δ)) - s ≤ m →
      let a := rankMean P.meas s (s + m)
      let J (δ t : ℝ) : ℝ := ∫ u in Ici t, Real.exp (-δ * (u - t)) ∂P.meas
      (m = 1 - s → condMean unitCoeff q P x ≤ a) ∧
      (m < 1 - s → a < condMean unitCoeff q P x →
        c₀ ^ 2 * m ≤ J Δ a ∨
        ∃ t ∈ Icc a (P.meas.quantile (s + m)),
          condMean unitCoeff q P x - a ≤ 8 / Δ * √(J (Δ / 2) t / m)) := by
  obtain ⟨c₀, h0, H⟩ := exists_halfmass
  refine ⟨c₀, h0, fun U p hU τ hτ _ P q hP => ?_⟩
  have hm : 0 < τ ^ 2 / 2 := by positivity
  have hc := hU.isStronglyLogConcave hτ hP
  refine ⟨fun f g h x => H hm hc h x, fun x s Δ m hs _ hΔ hl hl1 hx => ?_⟩
  obtain ⟨f, g, h⟩ := exists_isDualPair unitCoeff q P
  exact ⟨fun e => condMean_le_rankMean h hc hm hs hl hl1 e, fun hlt ha =>
    cross_mean_cases h hc hm hs hl hl1 (H hm hc h x).2 h0 hΔ hx hlt ha⟩

end SGF
