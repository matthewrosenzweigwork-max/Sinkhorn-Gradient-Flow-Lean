module
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.Empirical.WeightedPoints
public import SinkhornGradientFlow.Flow.Energy

/-! # Weighted labels

The space of labels `{1,…,n}` with weights `a_i`, for the motion of the centers in Section 5.2 (l. 5528–5600). The energy
`u ↦ S_ε(s_u,p)` is differentiable with gradient `-𝒱` in the inner product `⟨b,c⟩_a`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {n : ℕ} {ε : Coeff} {p : PTwo V}

theorem discrete_meas (a : Weights n) (u : Fin n → V) : (discrete a u).meas = weightedPoints a.1 u := PTwo.meas_mk _ _

/-- the law of the labels -/
def weightLaw (a : Weights n) : Measure (Fin n) := weightedPoints a.1 id

instance (a : Weights n) : IsProbabilityMeasure (weightLaw a) := ⟨by
  simp only [weightLaw, weightedPoints, sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => a.2.1 i, a.2.2, ENNReal.ofReal_one]⟩

theorem integral_weightLaw (a : Weights n) (F : Fin n → ℝ) : ∫ i, F i ∂weightLaw a = ∑ i, a.1 i * F i := by
  rw [weightLaw, weightedPoints,
    integral_finsetSum_measure fun i _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (a.2.1 i), smul_eq_mul, id]

theorem forall_of_ae_weightedPoints {S : Type*} [MeasurableSpace S] {J : Type} [Fintype J] {a : J → ℝ} (ha : ∀ i, 0 < a i)
    {x : J → S} {P : S → Prop} (h : ∀ᵐ s ∂weightedPoints a x, P s) (i : J) : P (x i) := by
  obtain ⟨t, ht, htm, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  by_contra hP
  rw [weightedPoints, sum_apply] at h0
  have h1 := (Finset.sum_eq_zero_iff.1 h0) i (Finset.mem_univ i)
  rw [smul_apply, Measure.dirac_apply' _ htm, indicator_of_mem (ht hP), Pi.one_apply, smul_eq_mul, mul_one,
    ENNReal.ofReal_eq_zero] at h1
  exact absurd h1 (not_le.2 (ha i))

theorem forall_of_ae_weightLaw {a : Weights n} (ha : ∀ i, 0 < a.1 i) {P : Fin n → Prop} (h : ∀ᵐ i ∂weightLaw a, P i)
    (i : Fin n) : P i := forall_of_ae_weightedPoints (x := id) ha h i

/-- labelled points as an element of `L²` of the labels -/
def labelMap (a : Weights n) : (Fin n → V) →L[ℝ] Lp V 2 (weightLaw a) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => (MemLp.of_discrete (f := u)).toLp u
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem coeFn_labelMap (a : Weights n) (u : Fin n → V) : labelMap a u =ᵐ[weightLaw a] u :=
  (MemLp.of_discrete (f := u)).coeFn_toLp

theorem lawOf_labelMap (a : Weights n) (u : Fin n → V) : lawOf (labelMap a u) = discrete a u := by
  refine PTwo.ext_meas ?_
  have hu := measurable_of_finite u
  rw [lawOf_meas, discrete_meas, Measure.map_congr (coeFn_labelMap a u), weightLaw, weightedPoints, weightedPoints,
    ← Measure.mapₗ_apply_of_measurable hu, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Measure.mapₗ_apply_of_measurable hu, Measure.map_dirac' hu, id]

theorem inner_labelMap (a : Weights n) {F : Lp V 2 (weightLaw a)} {v : Fin n → V} (hF : F =ᵐ[weightLaw a] v) (b : Fin n → V) :
    ⟪F, labelMap a b⟫ = ∑ i, a.1 i * ⟪v i, b i⟫ := by
  rw [inner_eq_integral, ← integral_weightLaw a fun i => ⟪v i, b i⟫]
  refine integral_congr_ae ?_
  filter_upwards [hF, coeFn_labelMap a b] with i h1 h2
  rw [h1, h2]

theorem norm_labelMap (a : Weights n) (b : Fin n → V) : ‖labelMap a b‖ = weightedNorm a b := by
  rw [weightedNorm, ← Real.sqrt_sq (norm_nonneg (labelMap a b)), ← real_inner_self_eq_norm_sq,
    inner_labelMap a (coeFn_labelMap a b)]
  simp only [real_inner_self_eq_norm_sq]

variable (V) in
/-- the inner product `⟨b,c⟩_a` -/
def weightedForm (a : Weights n) : (Fin n → V) →L[ℝ] (Fin n → V) →L[ℝ] ℝ :=
  (innerSL ℝ (E := Lp V 2 (weightLaw a))).bilinearComp (labelMap a) (labelMap a)

theorem weightedForm_apply (a : Weights n) (b c : Fin n → V) : weightedForm V a b c = ∑ i, a.1 i * ⟪b i, c i⟫ :=
  inner_labelMap a (coeFn_labelMap a b) c

/-- **(labelgradient) on weighted labels**: `∇_a S_ε(s_u,p) = -𝒱(u)` -/
theorem hasFDerivAt_sinkhornDiv_discrete (ε : Coeff) (p : PTwo V) (a : Weights n) (u : Fin n → V) :
    HasFDerivAt (fun u : Fin n → V => sinkhornDiv ε (discrete a u) p) (-weightedForm V a (centerVelocity ε p a u)) u := by
  have h := (hasFDerivAt_sinkhornDiv ε p (labelMap a u)).comp u (labelMap (V := V) a).hasFDerivAt
  simp only [Function.comp_def, lawOf_labelMap] at h
  refine h.congr_fderiv ?_
  ext b
  have h1 : drift ε p (labelMap a u) =ᵐ[weightLaw a] centerVelocity ε p a u := by
    filter_upwards [coeFn_drift ε p (labelMap a u), coeFn_labelMap a u] with i h1 h2
    rw [h1, h2, lawOf_labelMap, centerVelocity]
  simp only [ContinuousLinearMap.comp_apply, neg_apply, weightedForm_apply, innerSL_apply_apply, inner_labelMap a h1]

end SGF
