module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
import SinkhornGradientFlow.Background.Convergence
import SinkhornGradientFlow.Background.AnalyticDensity
import SinkhornGradientFlow.Background.NonGaussian
import SinkhornGradientFlow.Background.SiteInjective

/-! # Proposition 5.5 (manuscript, Section 5.4, line 6134) -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem background {d : ℕ} [NeZero d] (ε : Coeff) {lam α : Fin d → ℝ} (hα : ∀ i, 0 < α i ∧ α i < 1)
    (hlam : ∀ i, ε.1 * lam i = (1 - α i ^ 2) / α i) {u : E d → ℝ} (hu : IsFactor u) {b : PTwo (E d)}
    (hb : IsBackground ε lam α u b) (𝓛 : Submodule ℤ (E d)) [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛]
    {M n₀ : ℝ} {J : ℕ} (hcub : HasInterpolatedCubature 𝓛 M n₀ J False)
    (hrange : ∀ i, n₀ / α i ^ 2 < M) :
    ∃ (p s : ℝ → PTwo (E d)) (v : ℝ → E d → ℝ), (∀ᶠ a in 𝓝[>] 0, ¬ IsGaussian (p a).meas ∧
        HasAnalyticDensity (p a).meas ∧ HasStrictEquilibrium ε (p a) (s a) ∧ HasLogRatio (p a) b (v a)) ∧
      (∀ j : ℕ, ∀ δ > 0, ∀ᶠ a in 𝓝[>] 0, ∀ x, ‖iteratedFDeriv ℝ j (v a) x‖ ≤ δ) ∧
      Tendsto s (𝓝[>] 0) (𝓝 b) := by
  obtain ⟨N, D, hD, hA, hDu⟩ := exists_spec hα hu 𝓛 hcub hrange
  have := hD.finite
  have ha : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  -- the background law in the coordinate `w`
  have hua := analyticOnNhd_factor hD.band hD.meas hD.phase hD.fourier
  have hH : ∀ w, 0 < heat 1 D.u w := fun w =>
    hD.cu_pos.trans_le (heat_mem_Icc hua.1.continuous hD.cu_le hD.le_U w).1
  obtain ⟨K, hK, hbK⟩ := exists_background_eq (u := D.u) hα hlam (ArraySpec.u_pos hD) hua.1.continuous hH
    hua.2.continuous (hDu ▸ hb)
  rw [← hA] at hbK
  have hT : ∀ z w, ⟪rootMap ε α z, rootMap ε α w⟫ = ε.1 * ⟪D.A z, w⟫ := by rw [hA]; exact inner_rootMap hα
  -- the two laws at each small scale
  have h1 : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ t : (Fin N × 𝓛 → E d) × PTwo (E d) × PTwo (E d), D.IsMotion a t.1 ∧
      HasStrictEquilibrium ε t.2.1 t.2.2 ∧
      t.2.2.meas = ∑ j ∈ D.sites a, ENNReal.ofReal (D.mass a j.1 * D.wt a t.1 (D.pos a t.1 j) / D.Zn a t.1) •
        Measure.dirac (rootMap ε α (D.pos a t.1 j)) ∧
      t.2.1.meas = (volume.withDensity fun w => ENNReal.ofReal (D.pd a t.1 w / D.Zn a t.1)).map (rootMap ε α) := by
    filter_upwards [ArraySpec.eventually_good hD, ArraySpec.eventually_injective hD] with a g1 g2
    obtain ⟨X, hX, s, p, h⟩ := ArraySpec.exists_laws hD g1 hT (rootMap_rootInv hα) (rootInv_rootMap hα) g2
    exact ⟨(X, p, s), hX, h⟩
  obtain ⟨t, ht⟩ := h1.choice
  have hX : ∀ᶠ a in 𝓝[>] (0 : ℝ), D.IsMotion a (t a).1 := ht.mono fun a h => h.1
  obtain ⟨h2, h3⟩ := ArraySpec.logV_small hD ha hX hT (rootInv_rootMap hα) hK (ht.mono fun a h => h.2.2.2) hbK
  refine ⟨fun a => (t a).2.1, fun a => (t a).2.2, fun a => D.logV a (t a).1 K (rootInv ε α), ?_, fun j δ hδ => ?_, ?_⟩
  · filter_upwards [ArraySpec.eventually_good hD, ht, h2] with a g1 g2 g3
    have g4 : HasAnalyticDensity (t a).2.1.meas := by
      rw [g2.2.2.2]
      exact ArraySpec.hasAnalyticDensity_second hD g1 g2.1 hT (rootMap_rootInv hα) (rootInv_rootMap hα)
    refine ⟨g2.2.1.not_isGaussian ?_, g4, g2.2.1, g3⟩
    obtain ⟨ρ, -, -, h⟩ := g4
    rw [h]; exact withDensity_absolutelyContinuous _ _
  · exact (h3 j δ hδ).mono fun a h x => h x j le_rfl
  · exact ArraySpec.tendsto_first hD ha hX (ht.mono fun a h => h.2.2.1) hK hbK

end SGF
