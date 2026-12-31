module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
import SinkhornGradientFlow.Scaling.Assembly

/-! # Lemma 5.11: self-localization

Lemma 5.11 of the manuscript (l. 7405–7580). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem self_localization {d : ℕ} (ε : Coeff) {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) (hα1 : α < 1)
    (h : ε.1 * lam = (1 - α ^ 2) / α) {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {p₀ : PTwo (E d)} (hp₀ : p₀.meas = (multivariateGaussian 0 (lam⁻¹ • 1)).tilted f) :
    ∃ (u v : ℕ → E d → ℝ) (b : ℕ → PTwo (E d)),
      (∀ j, IsFactor (u j) ∧ IsBackground ε (fun _ => lam) (fun _ => α) (u j) (b j) ∧ HasLogRatio (b j) p₀ (v j)) ∧
      ∀ k : ℕ, ∀ δ > 0, ∀ᶠ j in atTop, ∀ x, ‖iteratedFDeriv ℝ k (v j) x‖ ≤ δ := by
  have H := fun j : ℕ => Scaling.exists_background_near ε hα hα1 hf hfc hp₀ j (e := 1 / ((j : ℝ) + 1)) (by positivity)
  choose u v b h1 h2 h3 h4 using H
  refine ⟨u, v, b, fun j => ⟨h1 j, h2 j, h3 j⟩, fun k δ hδ => ?_⟩
  filter_upwards [eventually_ge_atTop k, tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iic_mem_nhds hδ)] with j hj hj' x
  exact (h4 j k hj x).trans hj'


end SGF
