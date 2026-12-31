module
public import SinkhornGradientFlow.Flow.ScalarDelay
public import SinkhornGradientFlow.Flow.Travel
public import SinkhornGradientFlow.Inverse.FourierInverse

/-! # The displacement of each factor

N112 (manuscript lines 4852–4856, `onedtravel`): the flow on the line between the factor of `scalar_delay` and the
standard Gaussian law, in either direction, moves by at most `C t ν⁻² e^{-κ ν²}` in squared distance. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF

/-- **the displacement of a flow in terms of the divergence**, for either choice of the initial law and the target -/
theorem IsFlow.dist_sq_le_of_pair {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p γ q₀ s : PTwo V} {q : ℝ → PTwo V}
    (h : (q₀, s) = (p, γ) ∨ (q₀, s) = (γ, p)) (hq : IsFlow (fun _ => ε) s q) (h0 : q 0 = q₀) {t : ℝ} (ht : 0 ≤ t) :
    dist (q t) (q 0) ^ 2 ≤ t * sinkhornDiv ε p γ := by
  have h1 := hq.dist_sq_le ht
  refine h1.1.trans (h1.2.trans_eq ?_)
  rw [h0]
  rcases h with h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  · rfl
  · rw [sinkhornDiv_comm]

/-- **the scalar delay with the displacement of the flow** -/
theorem scalar_delay_travel (ε : Coeff) {m L ρ : ℝ} (hm : m < 1) (hL : 1 < L) (hρ : IsCorrelation ε 1 ρ) :
    ∃ a₀ > 0, ∃ C > 0, ∃ ν₀ ≥ 1, ∀ ν ≥ ν₀, ∃ U : ℝ → ℝ,
      (AnalyticOnNhd ℝ U univ ∧ (∀ x, U (-x) = U x) ∧ (∀ x, m ≤ iteratedDeriv 2 U x ∧ iteratedDeriv 2 U x ≤ L) ∧
        ∫ x, Real.exp (-U x) = 1 ∧ ∫ x, x ^ 2 * Real.exp (-U x) = 1) ∧
      ∀ p γ : PTwo ℝ, HasPotential p U → γ.meas = gaussianReal 0 1 →
        a₀ / (3 * ν ^ 2) ≤ ∫ x, Real.cos (ν * x) ∂p.meas - ∫ x, Real.cos (ν * x) ∂γ.meas ∧
        sinkhornDiv ε p γ ≤ C * a₀ * (ν ^ 2)⁻¹ * Real.exp (-((1 - ρ ^ 2) / 2 * ν ^ 2)) ∧
        ∀ q₀ s, (q₀, s) = (p, γ) ∨ (q₀, s) = (γ, p) → ∀ q, IsFlow (fun _ => ε) s q → q 0 = q₀ → ∀ t, 0 ≤ t →
          dist (q t) (q 0) ^ 2 ≤ C * a₀ * t * (ν ^ 2)⁻¹ * Real.exp (-((1 - ρ ^ 2) / 2 * ν ^ 2)) := by
  obtain ⟨a₀, ha₀, C, hC, ν₀, hν₀, H⟩ := scalar_delay ε hm hL hρ
  refine ⟨a₀, ha₀, C, hC, ν₀, hν₀, fun ν hν => ?_⟩
  obtain ⟨U, hU, h⟩ := H ν hν
  refine ⟨U, hU, fun p γ hp hγ => ⟨(h p γ hp hγ).1, (h p γ hp hγ).2, fun q₀ s hqs q hq h0 t ht => ?_⟩⟩
  refine (hq.dist_sq_le_of_pair hqs h0 ht).trans ?_
  refine (mul_le_mul_of_nonneg_left (h p γ hp hγ).2 ht).trans_eq (by ring)

end SGF
