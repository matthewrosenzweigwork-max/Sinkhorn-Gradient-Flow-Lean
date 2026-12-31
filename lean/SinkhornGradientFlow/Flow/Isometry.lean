module
public import SinkhornGradientFlow.Flow.Empirical
public import SinkhornGradientFlow.Plans.ConditionalMeanSpec
public import SinkhornGradientFlow.Plans.SelfFactor
public import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.MeasureTheory.Measure.Tilted
public import TauCeti.MeasureTheory.Measure.WithDensity
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! # Invariance under affine isometries: laws, plans and conditional means

The change of variables used at the beginning of Section 4 of the manuscript (lines 3826–3831) and elsewhere: an affine
isometry preserves the distance, the relative entropy, the divergence and strong log-concavity, and transforms the
conditional means by the isometry and the velocity by its linear part. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {ε : Coeff} {q ν p : PTwo V} {f g : V → ℝ} {m : ℝ}

/-! ## Laws -/

/-- image of laws under an affine isometry, as an isometry of the Wasserstein spaces -/
@[expose] def PTwo.mapIso (T : V ≃ᵃⁱ[ℝ] W) : PTwo V ≃ᵢ PTwo W :=
  WassersteinSpace.mapIsometryEquiv T.toHomeomorph.toMeasurableEquiv T.isometry

variable (T : V ≃ᵃⁱ[ℝ] W)

theorem PTwo.mapIso_meas (q : PTwo V) : (PTwo.mapIso T q).meas = q.meas.map T := by
  have h := congrArg PTwo.meas (WassersteinSpace.mapIsometryEquiv_apply (p := 2) T.toHomeomorph.toMeasurableEquiv
    T.isometry q)
  refine h.trans ?_
  rw [PTwo.meas, WassersteinSpace.coe_map, ProbabilityMeasure.toMeasure_map]
  rfl

theorem PTwo.mapIso_symm : (PTwo.mapIso T).symm = PTwo.mapIso T.symm := by
  refine IsometryEquiv.ext fun q => ((PTwo.mapIso T).symm_apply_eq.2 (PTwo.ext_meas ?_))
  rw [PTwo.mapIso_meas, PTwo.mapIso_meas, Measure.map_map T.continuous.measurable T.symm.continuous.measurable,
    show T ∘ T.symm = id from funext T.apply_symm_apply, Measure.map_id]

@[simp] theorem PTwo.mapIso_symm_mapIso (q : PTwo V) : PTwo.mapIso T.symm (PTwo.mapIso T q) = q := by
  rw [← PTwo.mapIso_symm, IsometryEquiv.symm_apply_apply]

@[simp] theorem PTwo.mapIso_mapIso_symm (q : PTwo W) : PTwo.mapIso T (PTwo.mapIso T.symm q) = q := by
  rw [← PTwo.mapIso_symm, IsometryEquiv.apply_symm_apply]

theorem dist_mapIso (q ν : PTwo V) : dist (PTwo.mapIso T q) (PTwo.mapIso T ν) = dist q ν := (PTwo.mapIso T).dist_eq q ν

theorem measurePreserving_mapIso (q : PTwo V) : MeasurePreserving T q.meas (PTwo.mapIso T q).meas :=
  ⟨T.continuous.measurable, (PTwo.mapIso_meas T q).symm⟩

theorem integral_mapIso {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (q : PTwo V) (F : W → E) :
    ∫ y, F y ∂(PTwo.mapIso T q).meas = ∫ x, F (T x) ∂q.meas := by
  rw [PTwo.mapIso_meas]
  exact integral_map_equiv T.toHomeomorph.toMeasurableEquiv F

theorem integrable_mapIso_iff {E : Type*} [NormedAddCommGroup E] (q : PTwo V) (F : W → E) :
    Integrable F (PTwo.mapIso T q).meas ↔ Integrable (fun x => F (T x)) q.meas := by
  rw [PTwo.mapIso_meas]
  exact integrable_map_equiv T.toHomeomorph.toMeasurableEquiv F

theorem ae_mapIso_iff (q : PTwo V) {Q : W → Prop} : (∀ᵐ y ∂(PTwo.mapIso T q).meas, Q y) ↔ ∀ᵐ x ∂q.meas, Q (T x) := by
  rw [PTwo.mapIso_meas]
  exact T.toHomeomorph.toMeasurableEquiv.measurableEmbedding.ae_map_iff

/-- the relative entropy is invariant -/
theorem klDiv_mapIso (q ν : PTwo V) : InformationTheory.klDiv (PTwo.mapIso T q).meas (PTwo.mapIso T ν).meas =
    InformationTheory.klDiv q.meas ν.meas := by
  have key {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
      [BorelSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W]
      [BorelSpace W] (T : V ≃ᵃⁱ[ℝ] W) (q ν : PTwo V) :
      InformationTheory.klDiv (PTwo.mapIso T q).meas (PTwo.mapIso T ν).meas ≤ InformationTheory.klDiv q.meas ν.meas := by
    rw [PTwo.mapIso_meas, PTwo.mapIso_meas]
    exact InformationTheory.klDiv_map_le _ _ T.continuous.measurable
  exact le_antisymm (key T q ν) (by simpa using key T.symm (PTwo.mapIso T q) (PTwo.mapIso T ν))

/-- absolute continuity is invariant -/
theorem absolutelyContinuous_mapIso_iff (q : PTwo V) : (PTwo.mapIso T q).meas ≪ volume ↔ q.meas ≪ volume := by
  have key {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
      [BorelSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W]
      [BorelSpace W] (T : V ≃ᵃⁱ[ℝ] W) (q : PTwo V) (h : q.meas ≪ volume) : (PTwo.mapIso T q).meas ≪ volume := by
    rw [PTwo.mapIso_meas, ← T.measurePreserving.map_eq]
    exact h.map T.continuous.measurable
  exact ⟨fun h => by simpa using key T.symm _ h, key T q⟩

/-! ## The inner product after an affine isometry -/

theorem isometry_apply (x : V) : T x = T.linearIsometryEquiv x + T 0 := by
  have := T.map_vadd 0 x
  simpa using this

theorem isometry_sub (x y : V) : T x - T y = T.linearIsometryEquiv (x - y) := by
  rw [isometry_apply T x, isometry_apply T y, add_sub_add_right_eq_sub, map_sub]

/-- the affine correction of the potentials -/
def isoShift (x : V) : ℝ := ⟪T.linearIsometryEquiv x, T 0⟫ + ‖T 0‖ ^ 2 / 2

@[fun_prop]
theorem continuous_isoShift : Continuous (isoShift T) := by unfold isoShift; fun_prop

theorem inner_isometry (x y : V) : ⟪T x, T y⟫ = ⟪x, y⟫ + isoShift T x + isoShift T y := by
  rw [isometry_apply T x, isometry_apply T y, inner_add_left, inner_add_right, inner_add_right,
    LinearIsometryEquiv.inner_map_map, real_inner_self_eq_norm_sq, isoShift, isoShift,
    real_inner_comm (T.linearIsometryEquiv y) (T 0)]
  ring

theorem integrable_isoShift (q : PTwo V) : Integrable (isoShift T) q.meas := by
  have hi : Integrable (fun x : V => x) q.meas := q.memLp_id.integrable (by norm_num)
  exact (((T.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hi).inner_const (T 0))).add
    (integrable_const _)

/-! ## Dual pairs, plans and conditional means -/

/-- the potentials after an affine isometry -/
theorem IsDualPair.mapIso (h : IsDualPair ε q ν f g) : IsDualPair ε (PTwo.mapIso T q) (PTwo.mapIso T ν)
    (fun x => f (T.symm x) + isoShift T (T.symm x)) (fun y => g (T.symm y) + isoShift T (T.symm y)) := by
  have hT : Measurable T.symm := T.symm.continuous.measurable
  have hT' : Measurable T := T.continuous.measurable
  have hf := h.measurable_left
  have hg := h.measurable_right
  have hf' : Measurable fun x => f (T.symm x) + isoShift T (T.symm x) :=
    (hf.comp hT).add ((continuous_isoShift T).measurable.comp hT)
  have hg' : Measurable fun x => g (T.symm x) + isoShift T (T.symm x) :=
    (hg.comp hT).add ((continuous_isoShift T).measurable.comp hT)
  refine ⟨hf', hg', ?_⟩
  have e : ((PTwo.mapIso T q).meas.prod (PTwo.mapIso T ν).meas).withDensity (fun z => ENNReal.ofReal (Real.exp
      ((⟪z.1, z.2⟫ - (f (T.symm z.1) + isoShift T (T.symm z.1)) - (g (T.symm z.2) + isoShift T (T.symm z.2))) / ε.1))) =
      ((q.meas.prod ν.meas).withDensity fun z => ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - f z.1 - g z.2) / ε.1))).map
        (Prod.map T T) := by
    rw [PTwo.mapIso_meas, PTwo.mapIso_meas, Measure.map_prod_map _ _ hT' hT',
      ← Measure.map_withDensity_comp (hT'.prodMap hT').aemeasurable (by fun_prop : Measurable _).aemeasurable]
    congr 2
    funext z
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, T.symm_apply_apply, inner_isometry]
    congr 3
    ring
  rw [e, PTwo.mapIso_meas, PTwo.mapIso_meas]
  exact h.isCoupling.map hT' hT'

/-- the conditional laws after an affine isometry -/
theorem rowLaw_mapIso (ε : Coeff) (ν : PTwo V) (hg : Measurable g) (x : V) :
    rowLaw ε (PTwo.mapIso T ν) (fun y => g (T.symm y) + isoShift T (T.symm y)) (T x) = (rowLaw ε ν g x).map T := by
  have hT : Measurable T.symm := T.symm.continuous.measurable
  have hg' : Measurable fun x => g (T.symm x) + isoShift T (T.symm x) :=
    (hg.comp hT).add ((continuous_isoShift T).measurable.comp hT)
  rw [rowLaw, rowLaw, PTwo.mapIso_meas, ← Measure.map_tilted _ T.continuous.measurable (by fun_prop)]
  congr 1
  have e : ((fun y => (⟪T x, y⟫ - (g (T.symm y) + isoShift T (T.symm y))) / ε.1) ∘ T) =
      fun y => (⟪x, y⟫ - g y) / ε.1 + isoShift T x / ε.1 := funext fun y => by
    simp only [Function.comp_apply, T.symm_apply_apply, inner_isometry]
    ring
  rw [e, Measure.tilted, Measure.tilted]
  congr 1
  funext y
  simp only [Real.exp_add, integral_mul_const]
  rw [mul_div_mul_right _ _ (Real.exp_pos _).ne']

/-- the conditional mean after an affine isometry, wherever the conditional law and its mean are finite -/
theorem IsDualPair.condMean_mapIso (h : IsDualPair ε q ν f g) {x : V} (hx : RowFinite ε ν g x) :
    condMean ε (PTwo.mapIso T q) (PTwo.mapIso T ν) (T x) = T (condMean ε q ν x) := by
  have hP : IsProbabilityMeasure (rowLaw ε ν g x) := isProbabilityMeasure_tilted hx.1
  have hi : Integrable (fun y : V => y) (rowLaw ε ν g x) := by
    refine (integrable_tilted_iff hx.1 _).2 ?_
    refine (integrable_norm_iff ?_).1 (hx.2.congr (ae_of_all _ fun y => ?_))
    · have := h.measurable_right
      exact (by fun_prop : Measurable _).aestronglyMeasurable
    · simp only [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  rw [(h.mapIso T).condMean_eq, h.condMean_eq, rowLaw_mapIso T ε ν h.measurable_right,
    integral_map T.continuous.measurable.aemeasurable (by fun_prop)]
  rw [isometry_apply T (∫ y, y ∂rowLaw ε ν g x), integral_congr_ae (ae_of_all _ (isometry_apply T)), integral_add _ (integrable_const _), integral_const, probReal_univ, one_smul]
  · congr 1
    exact T.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hi
  · exact T.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hi

theorem ae_condMean_mapIso (ε : Coeff) (q ν : PTwo V) :
    ∀ᵐ x ∂q.meas, condMean ε (PTwo.mapIso T q) (PTwo.mapIso T ν) (T x) = T (condMean ε q ν x) := by
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q ν
  filter_upwards [h.ae_rowFinite] with x hx using h.condMean_mapIso T hx

theorem condMean_mapIso (ε : Coeff) (hν : HasGaussianMoment ν.meas ∨ ν = q) (x : V) :
    condMean ε (PTwo.mapIso T q) (PTwo.mapIso T ν) (T x) = T (condMean ε q ν x) := by
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q ν
  exact h.condMean_mapIso T (h.rowFinite hν x)

/-- the velocity is transformed by the linear part -/
theorem ae_velocity_mapIso (ε : Coeff) (q p : PTwo V) :
    ∀ᵐ x ∂q.meas, velocity ε (PTwo.mapIso T q) (PTwo.mapIso T p) (T x) = T.linearIsometryEquiv (velocity ε q p x) := by
  filter_upwards [ae_condMean_mapIso T ε q p, ae_condMean_mapIso T ε q q] with x h1 h2
  rw [velocity, velocity, h1, h2, isometry_sub]

/-- the velocity is transformed by the linear part, at every point if the target has a Gaussian moment -/
theorem velocity_mapIso (ε : Coeff) (q : PTwo V) (hp : HasGaussianMoment p.meas) (x : V) :
    velocity ε (PTwo.mapIso T q) (PTwo.mapIso T p) (T x) = T.linearIsometryEquiv (velocity ε q p x) := by
  rw [velocity, velocity, condMean_mapIso T ε (Or.inl hp), condMean_mapIso T ε (Or.inr rfl), isometry_sub]

/-! ## Payoff and divergence -/

theorem payoff_mapIso (ε : Coeff) (q ν : PTwo V) : payoff ε (PTwo.mapIso T q) (PTwo.mapIso T ν) =
    payoff ε q ν + ∫ x, isoShift T x ∂q.meas + ∫ x, isoShift T x ∂ν.meas := by
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q ν
  rw [(payoff_spec ε _ _).1 _ _ (h.mapIso T), (payoff_spec ε q ν).1 f g h, integral_mapIso, integral_mapIso]
  simp only [T.symm_apply_apply]
  rw [integral_add h.integrable.1 (integrable_isoShift T q), integral_add h.integrable.2 (integrable_isoShift T ν)]
  ring

/-- **the divergence is invariant under affine isometries** -/
theorem sinkhornDiv_mapIso (ε : Coeff) (q ν : PTwo V) :
    sinkhornDiv ε (PTwo.mapIso T q) (PTwo.mapIso T ν) = sinkhornDiv ε q ν := by
  rw [sinkhornDiv_eq_payoff, sinkhornDiv_eq_payoff, payoff_mapIso, payoff_mapIso, payoff_mapIso]
  ring

end SGF
