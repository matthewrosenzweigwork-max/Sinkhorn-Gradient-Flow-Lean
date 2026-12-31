module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.Flow.TrackingGlobal
public import SinkhornGradientFlow.Flow.SampleLaws

/-! # Theorem 2.2 of the manuscript (`track`, line 966) -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem tracking (ε : Coeff) {m : ℝ} (hm : 0 < m) {p : PTwo V} (hp : IsStronglyLogConcave m p)
    {q : ℝ → PTwo V} (hq : IsFlow (fun _ => ε) p q) :
    (∀ (N : ℕ → ℕ) [∀ n, NeZero (N n)] (x : ∀ n, Fin (N n) → V) (pn : ℕ → PTwo V),
      Tendsto N atTop atTop → (∀ n, (pn n).meas.support.Finite) →
      Tendsto (fun n => dist (empirical (x n)) (q 0) + dist (pn n) p) atTop (𝓝 0) →
      (∀ T : ℝ, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ h : ℕ → ℝ,
        (∀ j, 0 < h j ∧ h j ≤ τ) → ∀ k, time h k ≤ T →
        dist (iterate ε (pn n) h (empirical (x n)) k) (q (time h k)) ^ 2 ≤
          C * (dist (empirical (x n)) (q 0) ^ 2 + dist (pn n) p + τ)) ∧
      (Tendsto q atTop (𝓝 p) → ∀ δ > 0, ∀ᶠ n in atTop, ∀ h : ℕ → ℝ,
        (∀ j, 0 < h j ∧ h j ≤ (descentConst (N n))⁻¹) → ∀ k,
        dist (iterate ε (pn n) h (empirical (x n)) k) (q (time h k)) ≤ δ)) ∧
    (Tendsto q atTop (𝓝 p) → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (ξ ζ : ℕ → Ω → V), IsSampling P (q 0) p ξ ζ →
      ∀ᵐ w ∂P, ∀ δ > 0, ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
        ∀ h : ℕ → ℝ, (∀ j, 0 < h j ∧ h j ≤ (descentConst N)⁻¹) → ∀ k,
        dist (particleLaw ε h ξ ζ N M k w) (q (time h k)) ≤ δ) := by
  refine ⟨fun N _ x pn hN _ hlim => ⟨fun T => ?_, fun hq' δ hδ => ?_⟩, fun hq' Ω _ P _ ξ ζ hs => ?_⟩
  · obtain ⟨C, -, hC⟩ := hq.exists_local_tracking hm hp T
    refine ⟨C, ?_⟩
    filter_upwards [hlim.eventually (ge_mem_nhds one_pos)] with n hn τ hτ hτ1 h hh k hk
    have h1 : 0 ≤ dist (empirical (x n)) (q 0) := dist_nonneg
    have h2 : 0 ≤ dist (pn n) p := dist_nonneg
    exact hC _ _ (by linarith) (by linarith) τ hτ hτ1 h (fun j => ⟨(hh j).1.le, (hh j).2⟩) k hk
  · obtain ⟨η, hη, N₀, h0⟩ := hq.exists_global_tracking hm hp hq' hδ
    filter_upwards [hlim.eventually (ge_mem_nhds hη), hN.eventually_ge_atTop N₀] with n hn hn' h hh k
    exact h0 (N n) hn' (x n) (pn n) hn h hh k
  · filter_upwards [ae_forall_exists_dist_empirical_le hs.hasLaw_init hs.iIndep_init,
      ae_forall_exists_dist_empirical_le hs.hasLaw_target hs.iIndep_target] with w h1 h2 δ hδ
    obtain ⟨η, hη, N₀, h0⟩ := hq.exists_global_tracking hm hp hq' hδ
    obtain ⟨n₁, hn₁⟩ := h1 (η / 2) (half_pos hη)
    obtain ⟨n₂, hn₂⟩ := h2 (η / 2) (half_pos hη)
    refine ⟨max N₀ (max n₁ n₂), fun N M _ _ hN hM h hh k => ?_⟩
    have a1 := hn₁ N ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
    have a2 := hn₂ M ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
    exact h0 N ((le_max_left _ _).trans hN) _ _ (by linarith) h hh k

end SGF
