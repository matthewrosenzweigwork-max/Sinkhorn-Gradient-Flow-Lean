module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
import SinkhornGradientFlow.Interval.ExpandingAtom
import SinkhornGradientFlow.Ranks.RankAtom
import SinkhornGradientFlow.Flow.StationaryDensity
import SinkhornGradientFlow.Flow.Limits

/-! Theorem 2.8 of the manuscript (`s2:line`; proof in lines 8016–8030 and 8128–8137). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- by relative compactness, a weak limit of the flow is a limit in `W₂` -/
theorem IsFlow.tendsto_of_weak {ε : Coeff} {p : PTwo V} (hp : HasGaussianMoment p.meas) {q : ℝ → PTwo V} (hq : IsFlow (fun _ => ε) p q)
    {s : ProbabilityMeasure V} (hs : Tendsto (fun t => (q t : ProbabilityMeasure V)) atTop (𝓝 s)) :
    ∃ s' : PTwo V, (s' : ProbabilityMeasure V) = s ∧ Tendsto q atTop (𝓝 s') := by
  have hc := WassersteinSpace.continuous_toProbabilityMeasure (p := 2) (X := V)
  have key (σ : ℕ → ℝ) (hσ : Tendsto σ atTop atTop) : ∃ (r : PTwo V) (k : ℕ → ℕ), Tendsto (fun n => q (σ (k n))) atTop (𝓝 r) ∧ (r : ProbabilityMeasure V) = s := by
    obtain ⟨r, -, k, hk, hr⟩ := (hq.isCompact_closure hp).tendsto_subseq' (x := fun n => q (σ n)) (by
      refine Eventually.frequently ?_
      filter_upwards [hσ.eventually_ge_atTop 0] with n hn using subset_closure (mem_image_of_mem q hn))
    exact ⟨r, k, hr, tendsto_nhds_unique ((hc.tendsto r).comp hr) (hs.comp (hσ.comp hk.tendsto_atTop))⟩
  obtain ⟨s', -, -, hs'⟩ := key _ tendsto_natCast_atTop_atTop
  refine ⟨s', hs', tendsto_of_subseq_tendsto fun σ hσ => ?_⟩
  obtain ⟨r, k, hr, hrs⟩ := key σ hσ
  have : r = s' := PTwo.ext_meas (congrArg (fun μ : ProbabilityMeasure V => (μ : Measure V)) (hrs.trans hs'.symm))
  exact ⟨k, this ▸ hr⟩

/-- **Theorem 2.8** -/
theorem line_expanding_atom (ε : Coeff) {m L : ℝ} (hm : 0 < m) {p : PTwo ℝ}
    (hp : p ∈ targetClass 2 m L) :
    (∀ s : PTwo ℝ, IsStationary ε s p → s ≠ p →
      ∃ x, 0 < s.meas {x} ∧ 0 < deriv (velocity ε s p) x) ∧
    ∀ q, IsFlow (fun _ => ε) p q → (∀ x, (q 0).meas {x} = 0) →
      (∃ s : ProbabilityMeasure ℝ, Tendsto (fun t => (q t : ProbabilityMeasure ℝ)) atTop (𝓝 s)) →
      Tendsto q atTop (𝓝 p) := by
  obtain ⟨U, hU, hge, hle, hpU⟩ := hp
  have hexp (s : PTwo ℝ) (hs : IsStationary ε s p) (hne : s ≠ p) : ∃ x, 0 < s.meas {x} ∧ 0 < deriv (velocity ε s p) x := by
    obtain ⟨x, -, h1, h2⟩ := exists_expanding_atom ε hm hU hge hle hpU hs hne
    exact ⟨x, h1, h2⟩
  have hlc : IsStronglyLogConcave m p := ⟨U, hU, hge, hpU⟩
  have hG := hlc.hasGaussianMoment hm
  refine ⟨hexp, fun q hq h0 ⟨s, hs⟩ => ?_⟩
  obtain ⟨s', rfl, hs'⟩ := hq.tendsto_of_weak hG hs
  have hst := hq.isStationary_of_mapClusterPt hm hlc hG hs'.mapClusterPt
  by_cases hsp : s' = p
  · rwa [hsp] at hs'
  obtain ⟨x, h1, h2⟩ := hexp s' hst hsp
  have h3 := ((rank_atom ε hG h1 h2).1 q hq hs).2
  simp only [h0, ciSup_const, nonpos_iff_eq_zero] at h3
  exact absurd h3 h1.ne'

end SGF
