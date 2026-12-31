module
public import SinkhornGradientFlow.Flow.PerturbedDefs
public import SinkhornGradientFlow.Flow.Characteristic
public import SinkhornGradientFlow.Flow.EndHypotheses
import SinkhornGradientFlow.Flow.StartStage
import SinkhornGradientFlow.Flow.FlowStage
import SinkhornGradientFlow.Independent.StartupFinal

/-! # The start and the flow up to `T₂`, l. 18446–18541 -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.EndText
variable {J e e' : ℕ} [NeZero J]

/-- Lemma C.10, as the hypothesis of the implications in `Flow` -/
theorem startupText : StartupText := fun _ => SGF.startup

/-- **l. 18446–18495**, with the bound of l. 18456 for the Hessian of the log ratio -/
theorem start_stage_ratio (D : Setup J e e') {Λ : ℝ} (hΛ : 1000 ≤ Λ) {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ < 0.01)
    (hD : ∀ t ∈ Ioo 0 D.t₁, HessianGE (1 - ξ / 2) (fun z => -Real.log (D.r t z)) ∧
      HessianLE (1 + ξ / 2) fun z => -Real.log (D.r t z)) (K : ℝ) :
    ∃ Ks : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ε : Coeff, ε.1 = t⁻¹ → ∀ Z Z', D.OrbitPair K t ε Z Z' →
      ∀ start : PTwo (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')),
        start.meas = (labelMeasure D.B D.S D.S').map (D.path Z Z' (cutL Λ t) (-timeA t)) →
      ∃ p', D.IsPerturbed ξ t p' ∧ (∃ ρ, HasDensity p'.meas ρ ∧ AnalyticOnNhd ℝ ρ univ ∧ (∀ z, 0 < ρ z) ∧
        ∀ z, ‖iteratedFDeriv ℝ 2 (fun z => Real.log (ρ z / D.r t z)) z‖ ≤ ξ / 4) ∧ ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ q, IsFlow (fun _ => ε) p' q →
        (q 0).meas = (stdGaussian (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e'))).map (fun z => σ • z) →
        ∃ T₁ ≥ 0, dist (q T₁) start ≤ Ks * t ^ 6860 + t ^ 50000 ∧
          ∀ u ∈ Icc 0 T₁, √(∫ z, ‖blocks z‖ ^ 2 ∂(q u).meas) ≤ Ks * t ^ 4655 :=
  start_stage_ratio_of startupText D hΛ hξ hξ1 hD K

/-- **l. 18446–18495**: the perturbation of the target, and the flow of `p̃_t` from `N(0,σ²I)` up to the time `T₁` at
which it is close to the law of `R(-A)`; here `α = t^4900`, `α^1.4 = t^6860` and `α^0.95 = t^4655` -/
theorem start_stage (D : Setup J e e') {Λ : ℝ} (hΛ : 1000 ≤ Λ) {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ < 0.01)
    (hD : ∀ t ∈ Ioo 0 D.t₁, HessianGE (1 - ξ / 2) (fun z => -Real.log (D.r t z)) ∧
      HessianLE (1 + ξ / 2) fun z => -Real.log (D.r t z)) (K : ℝ) :
    ∃ Ks : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ε : Coeff, ε.1 = t⁻¹ → ∀ Z Z', D.OrbitPair K t ε Z Z' →
      ∀ start : PTwo (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')),
        start.meas = (labelMeasure D.B D.S D.S').map (D.path Z Z' (cutL Λ t) (-timeA t)) →
      ∃ p', D.IsPerturbed ξ t p' ∧ ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ q, IsFlow (fun _ => ε) p' q →
        (q 0).meas = (stdGaussian (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e'))).map (fun z => σ • z) →
        ∃ T₁ ≥ 0, dist (q T₁) start ≤ Ks * t ^ 6860 + t ^ 50000 ∧
          ∀ u ∈ Icc 0 T₁, √(∫ z, ‖blocks z‖ ^ 2 ∂(q u).meas) ≤ Ks * t ^ 4655 :=
  start_stage_of startupText D hΛ hξ hξ1 hD K

/-- **l. 18514–18541**: the flow from `N(0,σ²I)` up to `T₂ = T₁ + (A+D)/t`. The first block stays near `Γ_t` in `L²`,
and at `T₂` the flow is within `t^1000` in `L²` of positions `X^b` that are uniformly within `t^27` of `(z_*, G_L)` -/
theorem flow_stage (D : Setup J e e') {Λ : ℝ} (hΛ : 1000 ≤ Λ) {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ < 0.01)
    (hD : ∀ t ∈ Ioo 0 D.t₁, HessianGE (1 - ξ / 2) (fun z => -Real.log (D.r t z)) ∧
      HessianLE (1 + ξ / 2) fun z => -Real.log (D.r t z)) (K : ℝ) :
    ∃ Ks : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ε : Coeff, ε.1 = t⁻¹ → ∀ Z Z', D.OrbitPair K t ε Z Z' →
      ∃ p', D.IsPerturbed ξ t p' ∧ ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ q, IsFlow (fun _ => ε) p' q →
        (q 0).meas = (stdGaussian (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e'))).map (fun z => σ • z) →
        ∃ T₁ T₂ : ℝ, 0 ≤ T₁ ∧ T₂ = T₁ + (timeA t + timeD t) / t ∧
          (∀ u ∈ Icc 0 T₁, √(∫ z, Metric.infDist (blockOne z) (D.tube Z) ^ 2 ∂(q u).meas) ≤ Ks * t ^ 4655) ∧
          (∀ u ∈ Icc T₁ T₂, √(∫ z, Metric.infDist (blockOne z) (D.tube Z) ^ 2 ∂(q u).meas) ≤ t ^ 28 + t ^ 1000) ∧
          ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
            (lab : Ω → (Fin D.S.n × Fin D.S'.n) × ℝ)
            (X Xb : Lp (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')) 2 P),
            HasLaw lab (labelMeasure D.B D.S D.S') P ∧ lawOf X = q T₂ ∧ ‖X - Xb‖ ≤ t ^ 1000 ∧
            eLpNorm (fun w => Xb w - D.goal (cutL Λ t) (lab w)) ⊤ P ≤ ENNReal.ofReal (t ^ 27) :=
  flow_stage_of startupText D hΛ hξ hξ1 hD K

end SGF.EndText
