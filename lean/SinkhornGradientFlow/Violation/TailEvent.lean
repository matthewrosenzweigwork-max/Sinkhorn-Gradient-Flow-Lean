module
public import SinkhornGradientFlow.Violation.Setting

/-! # The event for the samples and the assertion about returns from the tail

Manuscript, Appendix B, lines 12243–12314 and 12377–12391: definitions only. No claim is proved here. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- the conclusions of l. 12243–12247 and 12302–12313 for one sample: `b = b_*` is the largest rescaled target observation, `ν` has at least the mass `1/M` there,
and (sc:sample-tail) holds up to `(1-ξ₀) b_*`. The left side is this structure for the reflected laws -/
structure TailEvent (c C z₀ ξ₀ τ : ℝ) (P q₀ ν : PTwo ℝ) (M : ℕ) (b : ℝ) : Prop where
  source : GaussianMomentLE (c * τ ^ 2) C q₀.meas
  target : GaussianMomentLE (c * τ ^ 2) C ν.meas
  top : 0 < M ∧ ν.meas (Ioi b) = 0 ∧ 1 / (M : ℝ) ≤ ν.meas.real {b}
  size : 1 / τ ^ 30 ≤ b ∧ Real.log M ≤ C * (τ * b) ^ 2
  tail : ∀ z, z₀ ≤ τ * z → z ≤ (1 - ξ₀) * b →
    P.meas.real (Ici z) / 2 ≤ ν.meas.real (Ici z) ∧ ∫ t, max (t - z) 0 ∂ν.meas ≤ C * P.meas.real (Ici z) / τ

/-- `J_τ = ⌈τ^{-2}⌉` -/
def firstTime (τ : ℝ) : ℕ := ⌈1 / τ ^ 2⌉₊

/-- the assertion of (sc:barrierS) at one time, on both sides -/
def Barrier (τ H₀ : ℝ) (P₀ : ℕ) (q ν : PTwo ℝ) (h : ℝ) : Prop := ∀ A₀ : ℝ, |A₀| ≤ H₀ / τ ^ 3 →
  (τ ^ P₀ ≤ q.meas.real (Ici A₀) → ∀ y : ℝ, 1 / τ ^ 10 ≤ y → A₀ < mapT q ν h y) ∧
  (τ ^ P₀ ≤ q.meas.real (Iic A₀) → ∀ y : ℝ, y ≤ -(1 / τ ^ 10) → mapT q ν h y < A₀)

end RankData
end SGF
