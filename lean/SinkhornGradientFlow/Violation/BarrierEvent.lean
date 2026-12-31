module
public import SinkhornGradientFlow.Violation.TailEvent
public import SinkhornGradientFlow.DefsB.Rest4
import SinkhornGradientFlow.Violation.BarrierProof
import SinkhornGradientFlow.Violation.SampleEvent
import SinkhornGradientFlow.Flow.SampleTailBoth
import SinkhornGradientFlow.Flow.SampleMean
import SinkhornGradientFlow.Independent.Dilation

/-! # No return from the tails for the samples

Manuscript, Appendix B, lines 12243–12247, 12302–12314 and 12377–12391. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- **l. 12243–12247, 12302–12314 and 12377–12391 for the samples**: at fixed `τ` the event has probability close to one, for sample sizes above a threshold that does not
depend on the target -/
theorem barrier_event {H₀ : ℝ} (hH : 0 < H₀) (P₀ : ℕ) : ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ δ > 0, ∃ n₀ : ℕ, ∀ (U : ℝ → ℝ) (p γ : PTwo ℝ),
    IsRankTarget U p → γ.meas = gaussianReal 0 1 → ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] (ξ ζ : ℕ → Ω → ℝ),
      IsSampling Pr γ p ξ ζ → ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
        Pr {w | ¬ ∀ h ∈ Icc (1 / 2 : ℝ) 1, ∀ j : ℕ, firstTime τ ≤ j →
          Barrier τ H₀ P₀ (orbit (empirical fun i : Fin M => ζ i w / τ) (empirical fun i : Fin N => ξ i w / τ) h j) (empirical fun i : Fin M => ζ i w / τ) h} ≤
            ENNReal.ofReal δ := by
  obtain ⟨c, Cm, hc, HM⟩ := IterationText.sample_gaussian_moments
  obtain ⟨ct, Ct, zt, hct, HT⟩ := IterationText.sample_tail
  obtain ⟨C, hC⟩ : ∃ C, C = max (max Cm 1) (max Ct (1 / ct ^ 2)) := ⟨_, rfl⟩
  have c1 : Cm ≤ C := by rw [hC]; exact (le_max_left _ _).trans (le_max_left _ _)
  have C0 : 0 < C := by rw [hC]; exact one_pos.trans_le ((le_max_right _ _).trans (le_max_left _ _))
  have c2 : Ct ≤ C := by rw [hC]; exact (le_max_left _ _).trans (le_max_right _ _)
  have c3 : 1 / ct ^ 2 ≤ C := by rw [hC]; exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨t₁, t10, HB⟩ := barrier (c := c) (C := C) (z₀ := max zt 1) (ξ₀ := 1 / 1000) hc C0 (lt_max_of_lt_right one_pos) (by norm_num) le_rfl hH P₀
  refine ⟨min t₁ 1, by positivity, fun τ τ0 hτ δ hδ => ?_⟩
  obtain ⟨n₁, HM⟩ := HM (δ / 2) (by positivity)
  obtain ⟨n₂, HT⟩ := HT (1 / 1000) (by norm_num) (by norm_num) τ τ0 (hτ.trans (min_le_right _ _)) (δ / 2) (by positivity)
  refine ⟨max n₁ n₂, fun U p γ hU hγ Ω _ Pr _ ξ ζ hs N M _ _ hN hM => ?_⟩
  obtain ⟨P, hP⟩ := Dil.exists_scaled τ⁻¹ p
  replace hP : IsRescaled τ p P := by
    rw [IsRescaled, hP]
    congr 1; funext x; rw [smul_eq_mul, div_eq_inv_mul]
  have a1 := HM τ τ0 U p γ hU hγ Ω Pr ξ ζ hs N M ((le_max_left _ _).trans hN) ((le_max_left _ _).trans hM)
  have a2 := HT U p P hU hP Ω Pr ζ hs.hasLaw_target hs.iIndep_target M ((le_max_right _ _).trans hM)
  have hsum : ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) = ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans ((add_le_add a1 a2).trans hsum.le))
  intro w hw
  by_contra hcon
  rw [mem_union, not_or] at hcon
  obtain ⟨g, g'⟩ := hcon
  replace g := not_not.1 g
  replace g' := not_not.1 g'
  obtain ⟨g1, g2, -, g3, g4, g5, -, g6⟩ := g'
  refine hw fun h hh j hj => ?_
  have i1 : 0 ≤ ∫ t, Real.exp (c * τ ^ 2 * t ^ 2) ∂(empirical fun i : Fin N => ξ i w / τ).meas := integral_nonneg fun _ => (Real.exp_pos _).le
  have i2 : 0 ≤ ∫ t, Real.exp (c * τ ^ 2 * t ^ 2) ∂(empirical fun i : Fin M => ζ i w / τ).meas := integral_nonneg fun _ => (Real.exp_pos _).le
  have mq := empirical_moment (fun i : Fin N => ξ i w / τ) (C := C) ((le_add_of_nonneg_right i2).trans (g.trans c1))
  have mν := empirical_moment (fun i : Fin M => ζ i w / τ) (C := C) ((le_add_of_nonneg_left i1).trans (g.trans c1))
  exact HB τ τ0 (hτ.trans (min_le_left _ _)) U p P _ _ M _ _ hU hP (tailEvent_right _ τ0 hct c3 c2 (le_max_left _ _) mq mν g1 g2 g3)
    (tailEvent_left _ τ0 hct c3 c2 (le_max_left _ _) mq mν g4 g5 g6) h hh j hj

end RankData
end SGF
