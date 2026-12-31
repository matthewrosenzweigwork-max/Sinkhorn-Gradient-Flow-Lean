module
public import Mathlib
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.Independent.CodeQuadrature

/-! # Lemma C.4, `ng:lem:code-quadrature` (line 15878) -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem code_quadrature (B : ℝ) (hB : 0 < B) (r : ℕ) (hr : 120 ≤ r) : ∃ J₀ : ℕ, ∀ J : ℕ, J.Prime → J₀ ≤ J →
    ∀ [NeZero J], ∃ h : ZMod J → ℝ, Function.Injective h ∧
      (∀ k ≤ r, (J : ℝ)⁻¹ * ∑ s, h s ^ k = ∫ x, x ^ k ∂(gaussianReal 0 ⟨B ^ 2, sq_nonneg B⟩)) ∧
      ∀ n : ZMod J, n ≠ 0 → ∀ P Q : Polynomial ℂ, P.natDegree ≤ 52 → Q.natDegree ≤ 52 →
        (∀ s : ZMod J, P.eval (h s : ℂ) +
          Complex.exp (2 * Real.pi * Complex.I * (n * s : ZMod J).val / J) * Q.eval (h s : ℂ) = 0) →
        P = 0 ∧ Q = 0 := SGF.Quad.code_quadrature_aux B hB r hr

end SGF
