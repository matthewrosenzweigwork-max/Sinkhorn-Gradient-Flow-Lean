module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
import SinkhornGradientFlow.Terminal.Orbits
import SinkhornGradientFlow.Terminal.OneLabel
import SinkhornGradientFlow.Terminal.Limit

/-! Theorem 2.9 of the manuscript (`s2:terminal`; proof in lines 8160–8385). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Theorem 2.9** -/
theorem terminal_line (ε : Coeff) {m L : ℝ} (hm : 0 < m) {p : PTwo ℝ} (hp : p ∈ targetClass 2 m L)
    (pM : ℕ → PTwo ℝ) (hfin : ∀ M, (pM M).meas.support.Finite) (hlim : Tendsto pM atTop (𝓝 p))
    (hmom : ∃ a > 0, ∃ C : ℝ, ∀ M, Integrable (fun y => Real.exp (a * y ^ 2)) (pM M).meas ∧
      ∫ y, Real.exp (a * y ^ 2) ∂(pM M).meas ≤ C) :
    (∀ (N M : ℕ) [NeZero N] (x : Fin N → ℝ) (h : ℝ), Function.Injective x → 0 < h →
      h < (descentConst N)⁻¹ → ∃ y, Tendsto (fun k => (particleStep ε (pM M) h)^[k] x) atTop (𝓝 y)) ∧
    (∀ δ > 0, ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N], n₀ ≤ N → n₀ ≤ M → ∀ (x y : Fin N → ℝ) (h : ℝ),
      Function.Injective x → 0 < h → h < (descentConst N)⁻¹ →
      Tendsto (fun k => (particleStep ε (pM M) h)^[k] x) atTop (𝓝 y) → dist (empirical y) p ≤ δ) ∧
    (∀ (N M : ℕ) [NeZero N] (x₀ : Fin N → ℝ), Function.Injective x₀ → ∃ x : ℝ → Fin N → ℝ, x 0 = x₀ ∧
      ∀ t ≥ 0, HasDerivWithinAt x (fun i => velocity ε (empirical (x t)) (pM M) (x t i)) (Ici 0) t) ∧
    (∀ (N M : ℕ) [NeZero N] (x : ℝ → Fin N → ℝ), Function.Injective (x 0) →
      (∀ t ≥ 0, HasDerivWithinAt x (fun i => velocity ε (empirical (x t)) (pM M) (x t i)) (Ici 0) t) →
      ∃ y, Tendsto x atTop (𝓝 y)) ∧
    ∀ δ > 0, ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N], n₀ ≤ N → n₀ ≤ M → ∀ (x : ℝ → Fin N → ℝ) (y : Fin N → ℝ),
      Function.Injective (x 0) →
      (∀ t ≥ 0, HasDerivWithinAt x (fun i => velocity ε (empirical (x t)) (pM M) (x t i)) (Ici 0) t) →
      Tendsto x atTop (𝓝 y) → dist (empirical y) p ≤ δ := by
  have hit : ∀ (N M : ℕ) [NeZero N] (x : Fin N → ℝ) (h : ℝ) (k : ℕ),
      (particleStep ε (pM M) h)^[k + 1] x = particleStep ε (pM M) h ((particleStep ε (pM M) h)^[k] x) :=
    fun N M _ x h k => Function.iterate_succ_apply' _ _ _
  have hG : ∀ M, HasGaussianMoment (pM M).meas := fun M => hasGaussianMoment_of_finite_support (hfin M)
  refine ⟨fun N M _ x h _ hh hh' => exists_tendsto_of_step ε (hfin M) hh hh' (hit N M x h), fun δ hδ => ?_,
    fun N M _ x₀ _ => exists_posVelocity_flow ε (hfin M) x₀, fun N M _ x _ hx => exists_tendsto_of_flow ε (hfin M) hx,
    fun δ hδ => ?_⟩
  · obtain ⟨n₀, h0⟩ := exists_forall_dist_empirical_le ε hm hp hlim hmom hδ
    refine ⟨n₀, fun N M _ hN hM x y h hx hh hh' hy => h0 N M hN hM y ?_ fun z hz => ?_⟩
    · exact isStationary_empirical (posVelocity_eq_zero_of_step ε (hfin M) hh (hit N M x h) hy)
    · exact one_label_step ε (hG M) hh hh' (hit N M x h) hx hy hz
  · obtain ⟨n₀, h0⟩ := exists_forall_dist_empirical_le ε hm hp hlim hmom hδ
    refine ⟨n₀, fun N M _ hN hM x y hx hx' hy => h0 N M hN hM y ?_ fun z hz => ?_⟩
    · exact isStationary_empirical (posVelocity_eq_zero_of_flow ε (hfin M) hx' hy)
    · exact one_label_flow ε (hG M) hx' hx hy hz

end SGF
