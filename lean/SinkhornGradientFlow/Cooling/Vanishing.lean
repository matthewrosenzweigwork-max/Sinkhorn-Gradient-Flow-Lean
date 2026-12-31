module
public import SinkhornGradientFlow.Cooling.AverageDistance

/-! # The distance to the target vanishes (l. 10728–10733) -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
noncomputable section
namespace SGF.CoolText
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- the squared distance has a limit, and its averages tend to zero -/
theorem tendsto_target {p : PTwo V} (hp : HasGaussianMoment p.meas) (e : ℝ → Coeff) (he : AntitoneOn (fun t => (e t).1) (Ici 0))
    (hlim : Tendsto (fun t => (e t).1) atTop (𝓝 0)) {q : ℝ → PTwo V} (hq : IsFlow e p q) (hd : (q 0).meas ≪ volume) : Tendsto q atTop (𝓝 p) := by
  have h1 := average_distance hp e he hlim hq hd
  obtain ⟨C, -, hC⟩ := corrected_action hp e he hq
  obtain ⟨l, hl, -⟩ := (hC C le_rfl).2.2.2 hlim
  have hl2 : Tendsto (fun t => dist (q t) p ^ 2) atTop (𝓝 (2 * l)) := by
    refine (hl.const_mul 2).congr fun t => ?_
    ring
  obtain ⟨Ω, _, P, _, X, hX, hqX⟩ := hq
  have hqc : ContinuousOn q (Ici 0) := (continuous_lawOf.comp_continuousOn hX.continuousOn).congr hqX
  have h2 := tendsto_average (fun T hT => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hT]
    exact ((continuous_id.dist continuous_const : Continuous fun r : PTwo V => dist r p).comp_continuousOn
      (hqc.mono (Icc_subset_Ici_self : Icc 0 T ⊆ Ici 0))).pow 2) hl2
  rw [tendsto_nhds_unique h2 h1] at hl2
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  refine (by simpa using hl2.sqrt : Tendsto (fun t => √(dist (q t) p ^ 2)) atTop (𝓝 0)).congr fun t => Real.sqrt_sq dist_nonneg

end SGF.CoolText
