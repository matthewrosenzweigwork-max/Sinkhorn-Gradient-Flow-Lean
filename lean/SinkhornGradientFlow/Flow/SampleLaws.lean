module
public import SinkhornGradientFlow.Flow.Empirical
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Empirical

/-! # Empirical laws of independent samples converge in `W₂`

Used in the last statement of Theorem 2.2 of the manuscript (lines 3786–3795). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem empirical_meas_succ (x : ℕ → V) (n : ℕ) :
    (empirical fun i : Fin (n + 1) => x i).meas = (Probability.empiricalMeasure x n : Measure V) := by
  rw [empirical_meas, Probability.empiricalMeasure_toMeasure_eq_empiricalFiniteMeasure,
    Probability.empiricalFiniteMeasure_toMeasure, empiricalMeasure, Finset.smul_sum, Fintype.card_fin]

/-- almost surely the empirical laws of independent samples of `q` converge to `q` in `W₂` -/
theorem ae_forall_exists_dist_empirical_le {q : PTwo V} {ξ : ℕ → Ω → V} (hξ : ∀ i, HasLaw (ξ i) q.meas P)
    (hi : iIndepFun ξ P) :
    ∀ᵐ w ∂P, ∀ δ > 0, ∃ n₀ : ℕ, ∀ (N : ℕ) [NeZero N], n₀ ≤ N → dist (empirical fun i : Fin N => ξ i w) q ≤ δ := by
  filter_upwards [tendsto_wassersteinEDist_empiricalMeasure_ae (p := 2) two_ne_zero ENNReal.ofNat_ne_top
    q.hasFiniteMoment hi hξ] with w hw δ hδ
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hw.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hδ)))
  refine ⟨n₀ + 1, fun N _ hN => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have h1 := hn₀ n (by omega)
  rw [← empirical_meas_succ (fun i => ξ i w) n, ← WassersteinSpace.edist_def] at h1
  rw [dist_edist]
  exact ENNReal.toReal_le_of_le_ofReal hδ.le h1

end SGF
