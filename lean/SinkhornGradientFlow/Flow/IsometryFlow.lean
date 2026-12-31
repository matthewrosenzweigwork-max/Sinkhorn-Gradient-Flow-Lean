module
public import SinkhornGradientFlow.Flow.Isometry
public import SinkhornGradientFlow.Flow.Laws
public import SinkhornGradientFlow.Defs.Particles

/-! # Invariance under affine isometries: targets, stationary laws and flows

Continuation of `Flow/Isometry.lean`: an affine isometry preserves Gaussian moments, strong log-concavity, the total
variance, the divergence of the velocity and stationarity, and maps flows to flows and Euler steps to Euler steps. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {ε : Coeff} {q ν p : PTwo V} {m : ℝ} (T : V ≃ᵃⁱ[ℝ] W)

theorem contDiff_isometry {n : ℕ∞ω} : ContDiff ℝ n T := by
  rw [show (T : V → W) = fun x => T.linearIsometryEquiv x + T 0 from funext (isometry_apply T)]
  exact T.linearIsometryEquiv.contDiff.add contDiff_const

/-! ## Targets -/

theorem hasGaussianMoment_mapIso (h : HasGaussianMoment p.meas) : HasGaussianMoment (PTwo.mapIso T p).meas := by
  obtain ⟨a, ha, hi⟩ := h
  refine ⟨a / 2, by positivity, (integrable_mapIso_iff T p _).2 ?_⟩
  refine (hi.mul_const (Real.exp (a * ‖T 0‖ ^ 2))).mono'
    (by have := T.continuous; exact (by fun_prop : Continuous _).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : ‖T x‖ ≤ ‖x‖ + ‖T 0‖ := by
    rw [isometry_apply T x]
    exact (norm_add_le _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
  have h2 : ‖T x‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖T 0‖ ^ 2 := by
    nlinarith [norm_nonneg (T x), norm_nonneg x, norm_nonneg (T 0), sq_nonneg (‖x‖ - ‖T 0‖)]
  nlinarith

theorem hasGaussianMoment_mapIso_iff : HasGaussianMoment (PTwo.mapIso T p).meas ↔ HasGaussianMoment p.meas :=
  ⟨fun h => by simpa using hasGaussianMoment_mapIso T.symm h, hasGaussianMoment_mapIso T⟩

theorem hasPotential_mapIso {U : V → ℝ} (hU : Measurable U) (h : HasPotential p U) :
    HasPotential (PTwo.mapIso T p) (fun y => U (T.symm y)) := by
  have hm : Measurable fun y => -U (T.symm y) := (hU.comp T.symm.continuous.measurable).neg
  rw [HasPotential, PTwo.mapIso_meas, h, ← T.measurePreserving.map_eq, ← Measure.map_tilted _ T.continuous.measurable hm]
  congr 2
  funext x
  simp

theorem iteratedFDeriv_comp_isometry_symm {U : V → ℝ} (hU : ContDiff ℝ 2 U) (y v : W) :
    iteratedFDeriv ℝ 2 (fun y => U (T.symm y)) y ![v, v] =
      iteratedFDeriv ℝ 2 U (T.symm y) ![T.linearIsometryEquiv.symm v, T.linearIsometryEquiv.symm v] := by
  have e : (fun y => U (T.symm y)) = (fun x => U (x + T.symm 0)) ∘
      T.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap := funext fun y => by
    simp only [Function.comp_apply]
    exact congrArg U (isometry_apply T.symm y)
  have hc : ContDiff ℝ 2 fun x => U (x + T.symm 0) := hU.comp (contDiff_id.add contDiff_const)
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ hc y le_rfl, iteratedFDeriv_comp_add_right]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have e2 : T.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap y + T.symm 0 = T.symm y :=
    (isometry_apply T.symm y).symm
  rw [e2]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem hessianGE_comp_isometry_symm {U : V → ℝ} (hU : ContDiff ℝ 2 U) (h : HessianGE m U) :
    HessianGE m fun y => U (T.symm y) := fun y v => by
  rw [iteratedFDeriv_comp_isometry_symm T hU]
  simpa using h (T.symm y) (T.linearIsometryEquiv.symm v)

theorem hessianLE_comp_isometry_symm {U : V → ℝ} (hU : ContDiff ℝ 2 U) (h : HessianLE m U) :
    HessianLE m fun y => U (T.symm y) := fun y v => by
  rw [iteratedFDeriv_comp_isometry_symm T hU]
  simpa using h (T.symm y) (T.linearIsometryEquiv.symm v)

/-- **strong log-concavity is invariant under affine isometries** -/
theorem IsStronglyLogConcave.mapIso (h : IsStronglyLogConcave m p) : IsStronglyLogConcave m (PTwo.mapIso T p) := by
  obtain ⟨U, hU, hm, hp⟩ := h
  exact ⟨fun y => U (T.symm y), hU.comp (contDiff_isometry T.symm), hessianGE_comp_isometry_symm T hU hm,
    hasPotential_mapIso T hU.continuous.measurable hp⟩

theorem mapIso_mem_targetClass {k : ℕ∞} (hk : 2 ≤ k) {L : ℝ} (h : p ∈ targetClass k m L) :
    PTwo.mapIso T p ∈ targetClass k m L := by
  obtain ⟨U, hU, hm, hL, hp⟩ := h
  have hU2 : ContDiff ℝ 2 U := hU.of_le (show ((2 : ℕ∞) : ℕ∞ω) ≤ k from WithTop.coe_le_coe.2 hk)
  exact ⟨fun y => U (T.symm y), hU.comp (contDiff_isometry T.symm), hessianGE_comp_isometry_symm T hU2 hm,
    hessianLE_comp_isometry_symm T hU2 hL, hasPotential_mapIso T hU.continuous.measurable hp⟩

/-! ## Moments, divergence and stationarity -/

theorem integral_id_mapIso (q : PTwo V) : ∫ y, y ∂(PTwo.mapIso T q).meas = T (∫ x, x ∂q.meas) := by
  have hi : Integrable (fun x : V => x) q.meas := q.memLp_id.integrable (by norm_num)
  rw [integral_mapIso, isometry_apply T (∫ x, x ∂q.meas), integral_congr_ae (ae_of_all _ (isometry_apply T)),
    integral_add _ (integrable_const _), integral_const, probReal_univ, one_smul]
  · congr 1
    exact T.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hi
  · exact T.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hi

theorem totalVar_mapIso (q : PTwo V) : totalVar (PTwo.mapIso T q) = totalVar q := by
  rw [totalVar, integral_id_mapIso, integral_mapIso, totalVar]
  simp only [isometry_sub, LinearIsometryEquiv.norm_map]

theorem divergence_velocity_mapIso (ε : Coeff) (q : PTwo V) (hp : HasGaussianMoment p.meas) (x : V) :
    divergence (velocity ε (PTwo.mapIso T q) (PTwo.mapIso T p)) (T x) = divergence (velocity ε q p) x := by
  set L := T.linearIsometryEquiv.toContinuousLinearEquiv
  have e : velocity ε (PTwo.mapIso T q) (PTwo.mapIso T p) = fun y => L (velocity ε q p (T.symm y)) := funext fun y => by
    conv_lhs => rw [← T.apply_symm_apply y]
    exact velocity_mapIso T ε q hp _
  have hd : HasFDerivAt (velocity ε q p) (fderiv ℝ (velocity ε q p) x) (T.symm (T x)) := by
    rw [T.symm_apply_apply]
    exact ((analyticOnNhd_velocity ε q hp) x (mem_univ x)).differentiableAt.hasFDerivAt
  have hs : HasFDerivAt T.symm (L.symm : W →L[ℝ] V) (T x) := by
    have : (T.symm : W → V) = fun y => (L.symm : W →L[ℝ] V) y + T.symm 0 := funext (isometry_apply T.symm)
    rw [this]
    exact (L.symm : W →L[ℝ] V).hasFDerivAt.add_const _
  have h := ((L : V →L[ℝ] W).hasFDerivAt.comp (T x) (hd.comp (T x) hs)).fderiv
  rw [divergence, e]
  erw [h]
  rw [divergence, ← LinearMap.trace_conj' _ L.toLinearEquiv]
  rfl

/-- **stationarity is invariant under affine isometries** -/
theorem isStationary_mapIso_iff (hp : HasGaussianMoment p.meas) :
    IsStationary ε (PTwo.mapIso T q) (PTwo.mapIso T p) ↔ IsStationary ε q p := by
  rw [isStationary_iff ε hp, isStationary_iff ε (hasGaussianMoment_mapIso T hp), ae_mapIso_iff]
  simp only [velocity_mapIso T ε q hp, LinearIsometryEquiv.map_eq_zero_iff]

/-! ## Euler steps and flows -/

theorem step_mapIso (ε : Coeff) (p : PTwo V) (h : ℝ) (q : PTwo V) :
    step ε (PTwo.mapIso T p) h (PTwo.mapIso T q) = PTwo.mapIso T (step ε p h q) := by
  refine PTwo.ext_meas ?_
  have hm := measurable_velocity ε q p
  have hm' := measurable_velocity ε (PTwo.mapIso T q) (PTwo.mapIso T p)
  rw [PTwo.mapIso_meas, step_meas, step_meas, PTwo.mapIso_meas T q, Measure.map_map (by fun_prop) T.continuous.measurable,
    Measure.map_map T.continuous.measurable (by fun_prop)]
  refine Measure.map_congr ?_
  filter_upwards [ae_velocity_mapIso T ε q p] with x hx
  simp only [Function.comp_apply]
  rw [hx, isometry_apply T (x + h • velocity ε q p x), isometry_apply T x, map_add, map_smul]
  abel

theorem iterate_mapIso (ε : Coeff) (p : PTwo V) (h : ℕ → ℝ) (q₀ : PTwo V) (k : ℕ) :
    iterate ε (PTwo.mapIso T p) h (PTwo.mapIso T q₀) k = PTwo.mapIso T (iterate ε p h q₀ k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change step ε _ (h k) (iterate ε _ h _ k) = PTwo.mapIso T (step ε p (h k) (iterate ε p h q₀ k))
    rw [ih, step_mapIso]

section Curves
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- an affine isometry on square-integrable labels -/
def isoLp (P : Measure Ω) [IsProbabilityMeasure P] (X : Lp V 2 P) : Lp W 2 P :=
  T.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 P X + Lp.const 2 P (T 0)

theorem coeFn_isoLp (X : Lp V 2 P) : isoLp T P X =ᵐ[P] fun w => T (X w) := by
  filter_upwards [Lp.coeFn_add (T.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 P X)
    (Lp.const 2 P (T 0)), T.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL X,
    Lp.coeFn_const (μ := P) (p := 2) (c := T 0)] with w h1 h2 h3
  rw [isoLp, h1, Pi.add_apply, h2, h3, isometry_apply T (X w)]
  rfl

theorem lawOf_isoLp (X : Lp V 2 P) : lawOf (isoLp T P X) = PTwo.mapIso T (lawOf X) := by
  refine PTwo.ext_meas ?_
  rw [lawOf_meas, PTwo.mapIso_meas, lawOf_meas, Measure.map_congr (coeFn_isoLp T X),
    Measure.map_map T.continuous.measurable (Lp.stronglyMeasurable X).measurable]
  rfl

theorem IsCharacteristicCurve.mapIso {ε : ℝ → Coeff} {X : ℝ → Lp V 2 P} (h : IsCharacteristicCurve ε p X) :
    IsCharacteristicCurve ε (PTwo.mapIso T p) fun t => isoLp T P (X t) := by
  obtain ⟨D, hD, hX⟩ := h
  set L := T.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 P with hL
  refine ⟨fun t => L (D t), fun t ht => ?_, fun t ht => ⟨?_, ?_⟩⟩
  · filter_upwards [T.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL (D t), hD t ht,
      coeFn_isoLp T (X t), (measurePreserving_lawOf (X t)).quasiMeasurePreserving.ae (ae_velocity_mapIso T (ε t) (lawOf (X t)) p)]
      with w h1 h2 h3 h4
    rw [hL, h1, h2, h3, lawOf_isoLp, h4]
    rfl
  · exact ⟨L.integrable_comp (hX t ht).1.1, L.integrable_comp (hX t ht).1.2⟩
  · simp only [isoLp]
    rw [L.intervalIntegral_comp_comm (hX t ht).1, add_right_comm, ← map_add, ← (hX t ht).2]

end Curves

/-- **flows are mapped to flows by affine isometries** -/
theorem IsFlow.mapIso {ε : ℝ → Coeff} {q : ℝ → PTwo V} (h : IsFlow ε p q) :
    IsFlow ε (PTwo.mapIso T p) fun t => PTwo.mapIso T (q t) := by
  obtain ⟨Ω, i, P, i', X, hX, hq⟩ := h
  exact ⟨Ω, i, P, i', _, hX.mapIso T, fun t ht => (congrArg (PTwo.mapIso T) (hq t ht)).trans (lawOf_isoLp T (X t)).symm⟩

theorem isFlow_mapIso_iff {ε : ℝ → Coeff} {q : ℝ → PTwo V} :
    IsFlow ε (PTwo.mapIso T p) (fun t => PTwo.mapIso T (q t)) ↔ IsFlow ε p q :=
  ⟨fun h => by simpa using h.mapIso T.symm, fun h => h.mapIso T⟩

end SGF
