module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.Flow.GaussianConvergence
public import SinkhornGradientFlow.Flow.TimeIntegralMain
public import SinkhornGradientFlow.Flow.UpperRate
public import SinkhornGradientFlow.Flow.LowerRate

/-! # Theorem 2.3 of the manuscript (`s2:gaussian`): convergence to a Gaussian target -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem gaussian_convergence {d : ℕ} [NeZero d] (ε : Coeff) (b : E d) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) {γ : PTwo (E d)} (hγ : γ.meas = multivariateGaussian b S) :
    (∀ q, IsFlow (fun _ => ε) γ q → (q 0).meas ≪ volume → Tendsto q atTop (𝓝 γ)) ∧
    (∀ β ρ : ℝ, IsGreatest (spectrum ℝ S) β → 0 < ρ → ρ < 1 → β * (1 - ρ ^ 2) = ε.1 * ρ →
      ∀ q, IsFlow (fun _ => ε) γ q → (q 0).meas ≪ volume →
        InformationTheory.klDiv (q 0).meas γ.meas ≠ ⊤ →
        IntegrableOn (fun t => sinkhornDiv ε (q t) γ) (Ici 0) ∧
        ∫ t in Ici (0 : ℝ), sinkhornDiv ε (q t) γ ≤
          β / ε.1 * (ε.1 + ρ * β) * (InformationTheory.klDiv (q 0).meas γ.meas).toReal ∧
        (∀ t > 0, t * sinkhornDiv ε (q t) γ ≤
          β / ε.1 * (ε.1 + ρ * β) * (InformationTheory.klDiv (q 0).meas γ.meas).toReal) ∧
        (fun t => sinkhornDiv ε (q t) γ) =o[atTop] fun t : ℝ => t⁻¹) ∧
    (∀ M > 0, ∃ C : ℝ, ∀ q, IsFlow (fun _ => ε) γ q →
      InformationTheory.klDiv (q 0).meas γ.meas ≤ ENNReal.ofReal M →
      ∀ t ≥ 2, dist (q t) γ ≤ C / √(1 + Real.log t)) ∧
    (b = 0 → S = 1 → ∀ M > 0, ∃ c > 0, ∀ T ≥ 2, ∃ q, IsFlow (fun _ => ε) γ q ∧
      InformationTheory.klDiv (q 0).meas γ.meas ≤ ENNReal.ofReal M ∧
      (∃ u : E d → ℝ, AnalyticOnNhd ℝ u univ ∧ (∀ x, 1 / 2 ≤ u x ∧ u x ≤ 2) ∧
        (q 0).meas = γ.meas.withDensity fun x => ENNReal.ofReal (u x)) ∧
      ∀ t, 0 ≤ t → t ≤ T → c / √(1 + Real.log T) ≤ dist (q t) γ) := by
  refine ⟨fun q hq hac => hq.tendsto_gaussian hS hγ hac, fun β ρ hβ hρ0 hρ1 hρ q hq _ hKL =>
    gaussian_time_integral hS hγ hβ ⟨hρ0, hρ1, hρ⟩ hq hKL, fun M _ => gaussian_rate_upper hS hγ ε M, ?_⟩
  rintro rfl rfl M hM
  exact gaussian_rate_lower ε hγ hM

end SGF
