module
public import SinkhornGradientFlow.Defs.Basic
import SinkhornGradientFlow.Plans.DualPair

/-! # Existence statements used by the definitions

A finite sum of weighted atoms is a probability measure with a finite second moment, and the normalized logarithm of the
forward partition function does not depend on the dual pair (l. 14300). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem isProbabilityMeasure_sum_dirac {n : ℕ} {a : Fin n → ℝ} (h0 : ∀ i, 0 ≤ a i) (h1 : ∑ i, a i = 1) (u : Fin n → V) :
    IsProbabilityMeasure (∑ i, ENNReal.ofReal (a i) • Measure.dirac (u i)) := ⟨by
  simp only [sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => h0 i, h1, ENNReal.ofReal_one]⟩

theorem hasFiniteMoment_sum_dirac {n : ℕ} (a : Fin n → ℝ) (u : Fin n → V) :
    HasFiniteMoment 2 (∑ i, ENNReal.ofReal (a i) • Measure.dirac (u i)) := by
  have : IsFiniteMeasure (∑ i, ENNReal.ofReal (a i) • Measure.dirac (u i)) := ⟨by
    simp only [sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.sum_lt_top.2 fun i _ => ENNReal.ofReal_lt_top⟩
  refine hasFiniteMoment_iff_memLp_id.2 ((memLp_two_iff_integrable_sq_norm (by fun_prop)).2 ?_)
  exact integrable_finsetSum_measure.2 fun i _ => (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

/-- the ratio of two values of the partition function is the same for all dual pairs -/
theorem existsUnique_log_ratio (ε : Coeff) (q ν : PTwo V) : ∃! w : V → ℝ, ∃ f g, IsDualPair ε q ν f g ∧ ∀ x, w x = Real.log
    ((∫ y, Real.exp ((⟪x, y⟫ - g y) / ε.1) ∂ν.meas) / ∫ y, Real.exp ((⟪(0 : V), y⟫ - g y) / ε.1) ∂ν.meas) := by
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q ν
  refine ⟨_, ⟨f, g, h, fun x => rfl⟩, ?_⟩
  rintro w ⟨f', g', h', hw⟩
  obtain ⟨a, -, hg⟩ := h.unique h'
  have e : ∀ x : V, ∫ y, Real.exp ((⟪x, y⟫ - g' y) / ε.1) ∂ν.meas =
      Real.exp (-a / ε.1) * ∫ y, Real.exp ((⟪x, y⟫ - g y) / ε.1) ∂ν.meas := fun x => by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hg] with y hy
    rw [hy, ← Real.exp_add]; congr 1; ring
  funext x
  rw [hw, e, e, mul_div_mul_left _ _ (Real.exp_pos _).ne']

end SGF
