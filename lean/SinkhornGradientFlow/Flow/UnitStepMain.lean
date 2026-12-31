module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
import SinkhornGradientFlow.Independent.RankEstimate
import SinkhornGradientFlow.Flow.StepUpdate
import SinkhornGradientFlow.Flow.SamplingEvent

/-! # Theorem 2.10 of the manuscript: the unregularized iteration on the line

The rank estimate at every iterate, for the population and for the particles, is summed over the steps by `iterated_error`. For the particles the
initial distance of the sample to `γ` is at most `√ε` by `sampling_event` with scale one. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem unit_step_line : ∃ C : ℝ, ∀ (γ p : PTwo ℝ), γ.meas = gaussianReal 0 1 →
    p ∈ targetClass 2 (1 / 2) 2 → ∫ x, x ∂p.meas = 0 → ∀ ε : Coeff, ε.1 ≤ min 1 (totalVar p) →
    (∀ (h : ℝ) (Qbar : ℕ → PTwo ℝ), 0 < h → h ≤ 1 →
      (∀ k, (Qbar k).meas = quantileMix ((1 - h) ^ k) γ p) → ∀ k,
      dist (iterate ε p (fun _ => h) γ k) (Qbar k) ≤ C * √ε.1 ∧
      dist (iterate ε p (fun _ => h) γ k) p ≤ (1 - h) ^ k * dist γ p + C * √ε.1) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ξ ζ : ℕ → Ω → ℝ),
      IsSampling P γ p ξ ζ → ∀ δ > 0, ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M],
      n₀ ≤ N → n₀ ≤ M → P {w | ¬ ∀ (h : ℝ) (Qbar : ℕ → PTwo ℝ), 0 < h → h ≤ 1 →
        (∀ k, (Qbar k).meas = quantileMix ((1 - h) ^ k) γ p) → ∀ k,
        dist (particleLaw ε (fun _ => h) ξ ζ N M k w) (Qbar k) ≤ C * √ε.1 ∧
        dist (particleLaw ε (fun _ => h) ξ ζ N M k w) p ≤ (1 - h) ^ k * dist γ p + C * √ε.1}
        ≤ ENNReal.ofReal δ := by
  obtain ⟨C₀, hC, H⟩ := StepText.rank_estimate
  obtain ⟨c, C, c', C', -, -, Hev⟩ := IterationText.sampling_event
  refine ⟨C₀ + 1, fun γ p hγ hp h0 ε hε => ?_⟩
  obtain ⟨H1, H2⟩ := H γ p hγ hp h0 ε hε
  have e0 : 0 < √ε.1 := Real.sqrt_pos.2 ε.2
  -- the errors of one path, from the rank estimate at all its iterates
  have key (h : ℝ) (Qbar : ℕ → PTwo ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (hQ : ∀ k, (Qbar k).meas = quantileMix ((1 - h) ^ k) γ p) (ν : PTwo ℝ)
      (r : ℕ → PTwo ℝ) (hr : ∀ k, r (k + 1) = step ε ν h (r k)) (hi : dist (r 0) γ ≤ √ε.1)
      (hE : ∀ k, StepText.rankError ε p (r k) ν ≤ ENNReal.ofReal (C₀ * √ε.1)) (k : ℕ) :
      dist (r k) (Qbar k) ≤ (C₀ + 1) * √ε.1 ∧ dist (r k) p ≤ (1 - h) ^ k * dist γ p + (C₀ + 1) * √ε.1 := by
    obtain ⟨a, b⟩ := (StepText.iterated_error ε hh hh1 (Qbar := Qbar) hQ hr hC.le hE k).2.2.1 hi
    exact ⟨a, b.trans_eq (add_comm _ _)⟩
  refine ⟨fun h Qbar hh hh1 hQ => key h Qbar hh hh1 hQ p (iterate ε p (fun _ => h) γ) (fun _ => rfl) ((dist_self γ).trans_le e0.le) (H1 h hh hh1), ?_⟩
  intro Ω _ P _ ξ ζ hs δ hδ
  obtain ⟨U, u1, u2, u3, u4⟩ := hp
  have hU : IsRankTarget U p := ⟨u1, u2, u3, u4, h0⟩
  have r1 (q : PTwo ℝ) : IsRescaled 1 q q := by simp [IsRescaled]
  obtain ⟨n₁, H2⟩ := H2 Ω P ξ ζ hs (δ / 2) (by positivity)
  obtain ⟨n₂, Hev⟩ := Hev 1 one_pos le_rfl 1 (√ε.1) (1 / 4) e0 (by norm_num) (δ / 2) (by positivity)
  refine ⟨max n₁ n₂, fun N M _ _ hN hM => ?_⟩
  have a1 := H2 N M ((le_max_left _ _).trans hN) ((le_max_left _ _).trans hM)
  have a2 := Hev U p p γ γ hU (r1 p) hγ (r1 γ) Ω P ξ ζ hs N M ((le_max_right _ _).trans hN) ((le_max_right _ _).trans hM)
  have hsum : ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) = ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  refine (measure_mono fun w hw => ?_).trans ((measure_union_le _ _).trans ((add_le_add a1 a2).trans_eq hsum))
  by_contra hcon
  rw [mem_union, not_or, notMem_ofPred_iff, notMem_ofPred_iff, not_not, not_not] at hcon
  obtain ⟨g1, -, -, -, g2⟩ := hcon
  simp only [div_one] at g2
  -- the sample of the initial law is within `√ε` of it
  have g3 : dist (empirical fun i : Fin N => ξ i w) γ ≤ √ε.1 := by
    have g : edist (empirical fun i : Fin N => ξ i w) γ ≤ ENNReal.ofReal (√ε.1) := by
      rw [WassersteinSpace.edist_def]
      exact (wassersteinEDist_mono_exponent (by norm_num) _ _).trans ((le_self_add.trans le_self_add).trans g2)
    rw [edist_dist] at g
    exact (ENNReal.ofReal_le_ofReal_iff e0.le).1 g
  exact hw fun h Qbar hh hh1 hQ => key h Qbar hh hh1 hQ (empirical fun j : Fin M => ζ j w) (fun k => particleLaw ε (fun _ => h) ξ ζ N M k w)
    (fun _ => rfl) g3 (g1 h hh hh1)

end SGF
