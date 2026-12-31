module
public import SinkhornGradientFlow.Background.FactorVelocity
import SinkhornGradientFlow.Plans.DensityCoupling
import SinkhornGradientFlow.Flow.Empirical

/-! # The two laws of an atomic factor and a factor with a Gaussian moment

Support for Proposition 5.5 (manuscript, Section 5.4, line 6260): for `σ = ∑ c_i δ_{x_i}` and `β` with
a Gaussian moment the laws `s = (G/Z) σ` and `p = (H/Z) β` exist, and their conditional means are the means of the
tilts. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {n : ℕ}

/-- the atomic factor -/
def atomic (c : Fin n → ℝ) (x : Fin n → V) : Measure V := ∑ i, ENNReal.ofReal (c i) • Measure.dirac (x i)
/-- the Laplace transform at `x/ε` -/
def lap (ε : Coeff) (μ : Measure V) (x : V) : ℝ := laplace (fun _ => 1) μ ((ε.1)⁻¹ • x)
/-- the normalising constant `Z` -/
def facZ (ε : Coeff) (c : Fin n → ℝ) (x : Fin n → V) : ℝ := ∑ i, c i * lap ε (atomic c x) (x i)
/-- the density `H` of the second law, without the constant -/
def facH (ε : Coeff) (β : Measure V) (c : Fin n → ℝ) (x : Fin n → V) (y : V) : ℝ :=
  ∑ i, c i * (lap ε (atomic c x) (x i) / lap ε β (x i) * Real.exp (⟪x i, y⟫ / ε.1))

variable {c : Fin n → ℝ} {x : Fin n → V}

instance : IsFiniteMeasure (atomic c x) := ⟨by
  simp only [atomic, sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.sum_lt_top.2 fun i _ => ENNReal.ofReal_lt_top⟩

theorem integrable_atomic (f : V → ℝ) : Integrable f (atomic c x) :=
  integrable_finsetSum_measure.2 fun i _ => (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

theorem integral_atomic (hc : ∀ i, 0 < c i) (f : V → ℝ) : ∫ y, f y ∂(atomic c x) = ∑ i, c i * f (x i) := by
  rw [atomic, integral_finsetSum_measure fun i _ => (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hc i).le, smul_eq_mul]

theorem atomic_ne_zero [Nonempty (Fin n)] (hc : ∀ i, 0 < c i) : NeZero (atomic c x) := ⟨fun h => by
  have h1 := integral_atomic (x := x) hc fun _ => (1 : ℝ)
  rw [h, integral_zero_measure] at h1
  have h2 : 0 < ∑ i, c i * (1 : ℝ) := Finset.sum_pos (fun i _ => by simpa using hc i) Finset.univ_nonempty
  exact h2.ne h1⟩

theorem lap_atomic (ε : Coeff) (hc : ∀ i, 0 < c i) (z : V) :
    lap ε (atomic c x) z = ∑ i, c i * Real.exp (⟪z, x i⟫ / ε.1) := by
  rw [lap, laplace_smul_one, integral_atomic hc]

theorem withDensity_atomic {f : V → ℝ} (hf : Measurable f) (hc : ∀ i, 0 < c i) :
    (atomic c x).withDensity (fun y => ENNReal.ofReal (f y)) =
      ∑ i, ENNReal.ofReal (c i * f (x i)) • Measure.dirac (x i) := by
  ext s hs
  rw [withDensity_apply _ hs, ← lintegral_indicator hs, atomic, lintegral_finsetSum_measure, Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ ((by fun_prop : Measurable fun y => ENNReal.ofReal (f y)).indicator hs),
    smul_apply, Measure.dirac_apply' _ hs, ENNReal.ofReal_mul (hc i).le, smul_eq_mul, smul_eq_mul, mul_assoc]
  by_cases h : x i ∈ s <;> simp [h]

variable {β : Measure V} [NeZero β] {b : ℝ}

theorem lap_pos {ε : Coeff} (hb : 0 < b) (hβ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) β) (z : V) :
    0 < lap ε β z := laplace_one_pos hb hβ _

theorem measurable_lap {ε : Coeff} (hb : 0 < b) (hβ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) β) :
    Measurable (lap ε β) :=
  ((analyticOnNhd_laplace hb hβ aestronglyMeasurable_const (M := 1) (fun _ => by simp)).continuous.comp
    (continuous_const_smul _)).measurable

section pair
variable {ε : Coeff} [Nonempty (Fin n)] (hc : ∀ i, 0 < c i) (hb : 0 < b)
  (hβ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) β)

omit [NeZero β] [Nonempty (Fin n)] in
include hb hβ in
theorem integrable_exp_div (z : V) (r : ℝ) : Integrable (fun y => Real.exp (⟪z, y⟫ / ε.1 + r * ‖y‖)) β := by
  refine (integrable_exp_inner_add hb hβ ((ε.1)⁻¹ • z) r).congr (ae_of_all _ fun y => ?_)
  simp only [real_inner_smul_left]; congr 2; ring

include hc in
theorem lap_atomic_pos (z : V) : 0 < lap ε (atomic c x) z := by
  have := atomic_ne_zero (x := x) hc
  exact lap_pos one_pos (integrable_atomic _) z

include hc in
theorem facZ_pos : 0 < facZ ε c x :=
  Finset.sum_pos (fun i _ => mul_pos (hc i) (lap_atomic_pos hc _)) Finset.univ_nonempty

include hc hb hβ in
theorem facH_pos (y : V) : 0 < facH ε β c x y := Finset.sum_pos (fun i _ => mul_pos (hc i)
  (mul_pos (div_pos (lap_atomic_pos hc _) (lap_pos hb hβ _)) (Real.exp_pos _))) Finset.univ_nonempty

omit [NeZero β] [Nonempty (Fin n)] in
theorem measurable_facH : Measurable (facH ε β c x) := by unfold facH; fun_prop

include hc hb hβ in
/-- the second law -/
theorem exists_facH_law : ∃ p : PTwo V, p.meas = β.withDensity (fun y => ENNReal.ofReal (facH ε β c x y / facZ ε c x)) := by
  have hF := fun z => lap_pos (ε := ε) hb hβ z
  have hG := fun z => lap_atomic_pos (ε := ε) (x := x) hc z
  have hZ := facZ_pos (ε := ε) (x := x) hc
  have hH := facH_pos (ε := ε) (x := x) hc hb hβ
  have hHm := measurable_facH (ε := ε) (β := β) (c := c) (x := x)
  have hexp0 : ∀ z : V, Integrable (fun y => Real.exp (⟪z, y⟫ / ε.1)) β := fun z => by
    simpa using integrable_exp_div (ε := ε) hb hβ z 0
  have hHi : Integrable (facH ε β c x) β := integrable_finsetSum _ fun i _ => ((hexp0 _).const_mul _).const_mul _
  have hHint : ∫ y, facH ε β c x y ∂β = facZ ε c x := by
    unfold facH
    rw [integral_finsetSum _ fun i _ => ((hexp0 _).const_mul _).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_const_mul, ← laplace_smul_one, ← lap, div_mul_cancel₀ _ (hF _).ne']
  have hp : IsProbabilityMeasure (β.withDensity fun y => ENNReal.ofReal (facH ε β c x y / facZ ε c x)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal
      (hHi.div_const _) (ae_of_all _ fun y => (div_pos (hH y) hZ).le), integral_div, hHint, div_self hZ.ne',
      ENNReal.ofReal_one]
  suffices hm : HasFiniteMoment 2 (β.withDensity fun y => ENNReal.ofReal (facH ε β c x y / facZ ε c x)) from
    ⟨.mk ⟨_, hp⟩ hm, PTwo.meas_mk _ _⟩
  refine hasFiniteMoment_iff_memLp_id.2 ((memLp_two_iff_integrable_sq_norm (by fun_prop)).2 ?_)
  refine (integrable_withDensity_ofReal_iff (by fun_prop) fun y => (div_pos (hH y) hZ).le).2 ?_
  have h1 : Integrable (fun y => ∑ i, c i * (lap ε (atomic c x) (x i) / lap ε β (x i) *
      (2 * Real.exp (⟪x i, y⟫ / ε.1 + 1 * ‖y‖))) / facZ ε c x) β :=
    integrable_finsetSum _ fun i _ =>
      ((((integrable_exp_div hb hβ _ 1).const_mul 2).const_mul _).const_mul _).div_const _
  refine h1.mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (div_pos (hH y) hZ).le (sq_nonneg _)), ← Finset.sum_div, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hZ.le
  rw [facH, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h2 : ‖y‖ ^ 2 ≤ 2 * Real.exp ‖y‖ := by
    have := Real.quadratic_le_exp_of_nonneg (norm_nonneg y)
    nlinarith [norm_nonneg y]
  have h3 := div_pos (hG (x i)) (hF (x i))
  have h4 := hc i
  rw [Real.exp_add, one_mul]
  calc _ = c i * (lap ε (atomic c x) (x i) / lap ε β (x i) * (Real.exp (⟪x i, y⟫ / ε.1) * ‖y‖ ^ 2)) := by
        simp only [id]; ring
    _ ≤ c i * (lap ε (atomic c x) (x i) / lap ε β (x i) * (Real.exp (⟪x i, y⟫ / ε.1) * (2 * Real.exp ‖y‖))) := by
        gcongr
    _ = _ := by ring

omit [NeZero β] in
include hc in
/-- the first law -/
theorem exists_atomic_law : ∃ s : PTwo V,
    s.meas = ∑ i, ENNReal.ofReal (c i * (lap ε (atomic c x) (x i) / facZ ε c x)) • Measure.dirac (x i) := by
  have hZ := facZ_pos (ε := ε) (x := x) hc
  have hs1 : ∑ i, c i * (lap ε (atomic c x) (x i) / facZ ε c x) = 1 := by
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div]; exact div_self hZ.ne'
  have hs0 : ∀ i, 0 ≤ c i * (lap ε (atomic c x) (x i) / facZ ε c x) := fun i =>
    (mul_pos (hc i) (div_pos (lap_atomic_pos hc _) hZ)).le
  exact ⟨discrete ⟨_, hs0, hs1⟩ x, PTwo.meas_mk _ _⟩

variable (ε) (x) in
include hc hb hβ in
/-- the two laws of the factors -/
theorem exists_factor_pair : ∃ s p : PTwo V,
      s.meas = ∑ i, ENNReal.ofReal (c i * (lap ε (atomic c x) (x i) / facZ ε c x)) • Measure.dirac (x i) ∧
      p.meas = β.withDensity (fun y => ENNReal.ofReal (facH ε β c x y / facZ ε c x)) ∧
      (∀ z, condMean ε s p z = tiltMean β ((ε.1)⁻¹ • z)) ∧
      ∀ z, condMean ε s s z = tiltMean (atomic c x) ((ε.1)⁻¹ • z) := by
  obtain ⟨p, ep⟩ := exists_facH_law (ε := ε) (x := x) hc hb hβ
  obtain ⟨s, es⟩ := exists_atomic_law (ε := ε) (x := x) hc
  have hσ := integrable_atomic (c := c) (x := x) fun y => Real.exp (b * ‖y‖ ^ 2)
  have := atomic_ne_zero (x := x) hc
  have hF := fun z => lap_pos (ε := ε) hb hβ z
  have hG := fun z => lap_atomic_pos (ε := ε) (x := x) hc z
  have hZ := facZ_pos (ε := ε) (x := x) hc
  have hH := facH_pos (ε := ε) (x := x) hc hb hβ
  have hHm := measurable_facH (ε := ε) (β := β) (c := c) (x := x)
  have hGm := measurable_lap (ε := ε) hb hσ
  have hexp0 : ∀ z : V, Integrable (fun y => Real.exp (⟪z, y⟫ / ε.1)) β := fun z => by
    simpa using integrable_exp_div (ε := ε) hb hβ z 0
  have es' : s.meas = (atomic c x).withDensity fun z => ENNReal.ofReal (lap ε (atomic c x) z / facZ ε c x) :=
    es.trans (withDensity_atomic (hGm.div_const _) hc).symm
  refine ⟨s, p, es, ep, ?_, ?_⟩
  · refine condMean_of_factors hHm hH hZ ep (isDualPair_of_factors (measurable_lap hb hβ) hGm hHm hF hG hH hZ hexp0
      (fun z => (laplace_smul_one ε β z).symm) (fun y => integrable_atomic _) (fun y => ?_) es' ep)
    exact integral_atomic hc _
  · refine condMean_of_factors hGm hG hZ es' (isDualPair_of_factors hGm hGm hGm hG hG hG hZ
      (fun z => integrable_atomic _) (fun z => (laplace_smul_one ε _ z).symm) (fun y => integrable_atomic _) (fun y => ?_)
      es' es')
    rw [integral_atomic hc, lap_atomic ε hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_self (hG _).ne', one_mul, real_inner_comm]
end pair
end SGF
