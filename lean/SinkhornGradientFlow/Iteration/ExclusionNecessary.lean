module
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.DefsB.Rest1
import SinkhornGradientFlow.Iteration.Exclusion

/-! # A necessary condition for (s2:open)

Manuscript, lines 9448–9457: the contrapositive of Theorem 2.12. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF

/-- `P(inf_{k ≥ K} ∫ φ d(q_k^{N,M} - p) ≥ c)`, for given samples -/
@[expose] def persistProb {d : ℕ} (ε : Coeff) (p : PTwo (E d)) (φ : E d → ℝ) (c h : ℝ) (K : ℕ) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ ζ : ℕ → Ω → E d) (N M : ℕ) [NeZero N] [NeZero M] : ℝ≥0∞ :=
  P {w | ∀ k ≥ K, c ≤ gap φ (particleLaw ε (fun _ => h) ξ ζ N M k w) p}

/-- (s2:open), l. 2035: the probability tends to one as the sample sizes tend to infinity -/
@[expose] def IsPersistent {d : ℕ} (ε : Coeff) (p : PTwo (E d)) (φ : E d → ℝ) (c h : ℝ) (K : ℕ) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ ζ : ℕ → Ω → E d) : Prop :=
  ∀ δ > 0, ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
    1 - ENNReal.ofReal δ ≤ persistProb ε p φ c h K P ξ ζ N M

/-- **l. 9448–9457**: let `c > m_φ(p)`, and let `b, h₀` be the constants of Theorem 2.12, so that the first conclusion below holds. If
(s2:open) holds for some samples, with `h > 0` and `K` fixed, then `h > h₀` or `K > e^{b/(2h)}`; under the product assumption `h > h₀` -/
theorem persistent_necessary {d : ℕ} [NeZero d] {ε : Coeff} {γ p : PTwo (E d)} (hγ : γ.meas = stdGaussian (E d)) {U : E d → ℝ}
    (hU : IsMatchedTarget ε p U) {φ : E d → ℝ} (hφ : IsTest φ) :
    ∃ μ, IsGreatest ((fun s => gap φ s p) '' stationaryAbove ε p) μ ∧ ∀ c > μ, ∃ b h₀ : ℝ, 0 < b ∧ 0 < h₀ ∧
      (∀ h, 0 < h → h ≤ h₀ → ∀ K : ℕ, ((K : ℝ) ≤ Real.exp (b / (2 * h)) ∨ IsProductOfLineOrRadial p) →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ξ ζ : ℕ → Ω → E d), IsSampling P γ p ξ ζ →
          ∀ δ > 0, ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
            persistProb ε p φ c h K P ξ ζ N M ≤ ENNReal.ofReal δ) ∧
      ∀ h, 0 < h → ∀ K : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ξ ζ : ℕ → Ω → E d),
        IsSampling P γ p ξ ζ → IsPersistent ε p φ c h K P ξ ζ →
          (h₀ < h ∨ Real.exp (b / (2 * h)) < K) ∧ (IsProductOfLineOrRadial p → h₀ < h) := by
  obtain ⟨μ, hμ, H⟩ := exclusion ε hγ hU.analytic hU.potential hU.lower hU.upper hU.centred hU.cov hU.coeff hφ
  refine ⟨μ, hμ, fun c hc => ?_⟩
  obtain ⟨b, h₀, hb, hh₀, h1⟩ := H c hc
  have h2 : ∀ h, 0 < h → h ≤ h₀ → ∀ K : ℕ, ((K : ℝ) ≤ Real.exp (b / (2 * h)) ∨ IsProductOfLineOrRadial p) →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ξ ζ : ℕ → Ω → E d), IsSampling P γ p ξ ζ →
          ∀ δ > 0, ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
            persistProb ε p φ c h K P ξ ζ N M ≤ ENNReal.ofReal δ := by
    intro h h0 hh K hK
    rcases hK with hK | hK
    · exact (h1 h h0 hh).1 K hK
    · exact (h1 h h0 hh).2 hK K
  refine ⟨b, h₀, hb, hh₀, h2, fun h h0 K Ω _ P _ ξ ζ hs hop => ?_⟩
  have key : ¬ (h ≤ h₀ ∧ ((K : ℝ) ≤ Real.exp (b / (2 * h)) ∨ IsProductOfLineOrRadial p)) := by
    rintro ⟨hh, hK⟩
    obtain ⟨n₁, k1⟩ := h2 h h0 hh K hK Ω P ξ ζ hs (1 / 4) (by norm_num)
    obtain ⟨n₂, k2⟩ := hop (1 / 4) (by norm_num)
    have a1 := k1 (n₁ + n₂ + 1) (n₁ + n₂ + 1) (by omega) (by omega)
    have a2 := k2 (n₁ + n₂ + 1) (n₁ + n₂ + 1) (by omega) (by omega)
    have a3 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) := tsub_le_iff_right.1 (a2.trans a1)
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at a3
    norm_num at a3
  refine ⟨?_, fun hp => ?_⟩
  · by_contra hn
    push Not at hn
    exact key ⟨hn.1, Or.inl hn.2⟩
  · by_contra hn
    exact key ⟨not_lt.1 hn, Or.inr hp⟩

end SGF
