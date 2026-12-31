module
public import Mathlib
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.Empirical.ConditionalCovariance
public import SinkhornGradientFlow.Empirical.ConditionalGrowth

/-! # N045 and N047 -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem row_covariance {ε : Coeff} {q ν : PTwo V} {f g : V → ℝ} (h : IsDualPair ε q ν f g)
    (hν : HasGaussianMoment ν.meas ∨ ν = q) :
    AnalyticOnNhd ℝ (condMean ε q ν) univ ∧
    ∀ x v w, ε.1 * ⟪fderiv ℝ (condMean ε q ν) x v, w⟫ =
        ∫ y, ⟪y, v⟫ * ⟪y, w⟫ ∂(rowLaw ε ν g x) - ⟪condMean ε q ν x, v⟫ * ⟪condMean ε q ν x, w⟫ ∧
      ε.1 * ⟪fderiv ℝ (condMean ε q ν) x v, w⟫ = cov[fun y => ⟪y, v⟫, fun y => ⟪y, w⟫; rowLaw ε ν g x] :=
  ⟨analyticOnNhd_condMean ε hν, fun x v w => h.inner_fderiv_condMean_eq_covariance hν x v w⟩

theorem row_growth {K : Set (PTwo V)} (hK : IsTightMeasureSet ((fun q : PTwo V => q.meas) '' K))
    {a : ℝ} (ha : 0 < a) {M : ℝ≥0∞} (hM : M ≠ ⊤) {e₀ e₁ : ℝ} (he : 0 < e₀) (j : ℕ) (hj : 1 ≤ j) :
    ∃ C : ℝ, ∀ ε : Coeff, ε.1 ∈ Icc e₀ e₁ → ∀ q ∈ K, ∀ r : PTwo V,
      (∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂r.meas ≤ M ∨ r = q) → ∀ f g, IsDualPair ε q r f g → ∀ x,
        Integrable (fun y => ‖y‖ ^ j) (rowLaw ε r g x) ∧ ∫ y, ‖y‖ ^ j ∂(rowLaw ε r g x) ≤ C * (1 + ‖x‖ ^ j) := by
  obtain ⟨C, hC⟩ := exists_rowLaw_moment_le hK ha hM (e₁ := e₁) he j
  refine ⟨C, fun ε hε q hq r hr f g h x => ?_⟩
  rcases hr with hr | rfl
  · exact (hC ε hε q hq).1 r hr f g h x
  · exact (hC ε hε r hq).2 f g h x

end SGF
