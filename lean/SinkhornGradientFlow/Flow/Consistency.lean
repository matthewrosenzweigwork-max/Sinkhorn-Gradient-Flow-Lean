module
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.Flow.ConditionalMeanL2
public import SinkhornGradientFlow.Flow.SampleLaws

/-! # Consistency of the iteration for a fixed number of steps

(s2:fixedk) and (consistency) of the manuscript (lines 938 and 3654). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- almost surely the fixed iterates of the samples converge; any target of finite second moment and any steps -/
theorem ae_forall_exists_dist_particleLaw_le (ε : Coeff) {q₀ p : PTwo V} (h : ℕ → ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ ζ : ℕ → Ω → V} (hs : IsSampling P q₀ p ξ ζ) :
    ∀ᵐ w ∂P, ∀ k : ℕ, ∀ δ > 0, ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
      dist (particleLaw ε h ξ ζ N M k w) (iterate ε p h q₀ k) ≤ δ := by
  filter_upwards [ae_forall_exists_dist_empirical_le hs.hasLaw_init hs.iIndep_init,
    ae_forall_exists_dist_empirical_le hs.hasLaw_target hs.iIndep_target] with w h1 h2 k δ hδ
  obtain ⟨η, hη, h3⟩ := Metric.continuousAt_iff.1 ((continuous_iterate ε h k).continuousAt (x := (p, q₀))) δ hδ
  obtain ⟨n₁, hn₁⟩ := h1 (η / 2) (half_pos hη)
  obtain ⟨n₂, hn₂⟩ := h2 (η / 2) (half_pos hη)
  refine ⟨max n₁ n₂, fun N M _ _ hN hM => (h3 (x := (empirical fun j : Fin M => ζ j w, empirical fun i : Fin N => ξ i w)) ?_).le⟩
  rw [Prod.dist_eq]
  exact max_lt ((hn₂ M ((le_max_right _ _).trans hM)).trans_lt (half_lt_self hη))
    ((hn₁ N ((le_max_left _ _).trans hN)).trans_lt (half_lt_self hη))

/-- **consistency** (lines 938 and 3654): for `q₀` of finite second moment, `p` with a Gaussian moment and fixed positive
steps, almost surely `W₂(q_k^{N,M}, Q_k) → 0` as `min(N,M) → ∞`, for every fixed `k` -/
theorem consistency (ε : Coeff) {q₀ p : PTwo V} (_hp : HasGaussianMoment p.meas) {h : ℕ → ℝ} (_hh : ∀ j, 0 < h j)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ ζ : ℕ → Ω → V}
    (hs : IsSampling P q₀ p ξ ζ) (k : ℕ) :
    ∀ᵐ w ∂P, ∀ δ > 0, ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ min N M →
      dist (particleLaw ε h ξ ζ N M k w) (iterate ε p h q₀ k) ≤ δ := by
  filter_upwards [ae_forall_exists_dist_particleLaw_le ε h hs] with w hw δ hδ
  obtain ⟨n₀, hn₀⟩ := hw k δ hδ
  exact ⟨n₀, fun N M _ _ hNM => hn₀ N M (hNM.trans (min_le_left _ _)) (hNM.trans (min_le_right _ _))⟩

end SGF
