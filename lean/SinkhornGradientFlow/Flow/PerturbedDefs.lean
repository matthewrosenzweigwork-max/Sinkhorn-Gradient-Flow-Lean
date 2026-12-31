module
public import SinkhornGradientFlow.Independent.EndSetup

/-! # The perturbed target of l. 18446–18472 -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.EndText
variable {J e e' : ℕ} [NeZero J]

/-- the target `p̃_t` of l. 18454–18472 and 18565–18568, with its curvature, covariance and distance to `p_t` -/
structure Setup.IsPerturbed (D : Setup J e e') (ξ t : ℝ)
    (p' : PTwo (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e'))) : Prop where
  curvature : p' ∈ targetClass ⊤ (1 - 3 * ξ / 4) (1 + 3 * ξ / 4)
  analytic : HasAnalyticDensity p'.meas
  centered : ∫ z, z ∂p'.meas = 0
  covariance : ∀ u w, covarianceBilin p'.meas u w =
    (1 - D.θ₀ * t ^ 30) * ⟪blocks u, blocks w⟫ + D.B ^ 2 * (lastCoord u * lastCoord w)
  close : dist p' (D.p t) ≤ t ^ 30000

end SGF.EndText
