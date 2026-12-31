module
public import SinkhornGradientFlow.Cooling.BlockEntropy
public import SinkhornGradientFlow.Plans.Moments
public import SinkhornGradientFlow.Flow.Realize
public import SinkhornGradientFlow.Flow.Support

/-! # The plan that resamples the first variable in its cube (l. 10587–10606)

The triple `(X', (X, Y))` has the density `1_{J(X') = J(X)} / q(J = J(X))` with respect to `q ⊗ γ`, where `γ` is an optimal
quadratic plan. The entropy of the law of `(X', Y)` is then bounded by data processing. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.CoolText
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

section resample
variable {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]

/-- the density of the triple -/
def resampleDensity (q : Measure V) (J : V → ι) (z : V × V × V) : ℝ≥0∞ :=
  {z : V × V × V | J z.1 = J z.2.1}.indicator (fun z => (q (J ⁻¹' {J z.2.1}))⁻¹) z

theorem measurable_resampleDensity (q : Measure V) {J : V → ι} (hJ : Measurable J) : Measurable (resampleDensity q J) := by
  have h1 : Measurable fun z : V × V × V => J z.1 := hJ.comp measurable_fst
  have h2 : Measurable fun z : V × V × V => J z.2.1 := hJ.comp (measurable_fst.comp measurable_snd)
  have h3 : Measurable fun j : ι => (q (J ⁻¹' {j}))⁻¹ := measurable_of_countable _
  exact (h3.comp h2).indicator (measurableSet_eq_fun h1 h2)

theorem ae_ne_zero (q : Measure V) {J : V → ι} (hJ : Measurable J) : ∀ᵐ x ∂q, q (J ⁻¹' {J x}) ≠ 0 := by
  have : ∀ᵐ j ∂(q.map J), (q.map J) {j} ≠ 0 := by
    rw [ae_iff_of_countable]
    intro j hj; exact hj
  filter_upwards [ae_of_ae_map hJ.aemeasurable this] with x hx
  rwa [Measure.map_apply hJ (measurableSet_singleton _)] at hx

variable {q p : Measure V} [IsProbabilityMeasure q] [IsProbabilityMeasure p] {γ : Measure (V × V)}

theorem isCoupling_resample (hγ : IsCoupling γ q p) {J : V → ι} (hJ : Measurable J) :
    IsCoupling ((q.prod γ).withDensity (resampleDensity q J)) q γ := by
  have := hγ.isProbabilityMeasure
  have hD := measurable_resampleDensity q hJ
  refine isCoupling_withDensity_of_lintegral_eq (by simp) hD.aemeasurable (κ := 1) ?_ ?_
  · filter_upwards [ae_ne_zero q hJ] with x hx
    have h1 : ∀ y : V × V, resampleDensity q J (x, y) = (Prod.fst ⁻¹' (J ⁻¹' {J x})).indicator (fun _ => (q (J ⁻¹' {J x}))⁻¹) y := by
      intro y
      by_cases h : J x = J y.1
      · rw [resampleDensity, indicator_of_mem (by exact h), indicator_of_mem (by exact h.symm), h]
      · rw [resampleDensity, indicator_of_notMem (by exact h), indicator_of_notMem (by exact fun h' => h h'.symm)]
    have hm : MeasurableSet (J ⁻¹' {J x}) := hJ (measurableSet_singleton _)
    simp only [h1]
    rw [lintegral_indicator_const (measurable_fst hm), hγ.measurePreserving_fst.measure_preimage hm.nullMeasurableSet]
    exact ENNReal.inv_mul_cancel hx (measure_ne_top _ _)
  · filter_upwards [hγ.measurePreserving_fst.quasiMeasurePreserving.ae (ae_ne_zero q hJ)] with y hy
    have h1 : ∀ x : V, resampleDensity q J (x, y) = (J ⁻¹' {J y.1}).indicator (fun _ => (q (J ⁻¹' {J y.1}))⁻¹) x := by
      intro x
      by_cases h : J x = J y.1
      · rw [resampleDensity, indicator_of_mem (by exact h), indicator_of_mem (by exact h)]
      · rw [resampleDensity, indicator_of_notMem (by exact h), indicator_of_notMem (by exact h)]
    simp only [h1]
    rw [lintegral_indicator_const (hJ (measurableSet_singleton _))]
    exact ENNReal.inv_mul_cancel hy (measure_ne_top _ _)

theorem ae_index_eq (γ : Measure (V × V)) {J : V → ι} (hJ : Measurable J) :
    ∀ᵐ z ∂(q.prod γ).withDensity (resampleDensity q J), J z.1 = J z.2.1 := by
  rw [ae_withDensity_iff (measurable_resampleDensity q hJ)]
  refine ae_of_all _ fun z hz => ?_
  by_contra h
  exact hz (indicator_of_notMem (by exact h) _)

/-- the entropy of the triple is the entropy of the index -/
theorem klDiv_resample (hγ : IsCoupling γ q p) {J : V → ι} (hJ : Measurable J) (hs : Summable fun j => Real.negMulLog (q.real (J ⁻¹' {j}))) :
    InformationTheory.klDiv ((q.prod γ).withDensity (resampleDensity q J)) (q.prod γ) ≠ ⊤ ∧
      (InformationTheory.klDiv ((q.prod γ).withDensity (resampleDensity q J)) (q.prod γ)).toReal = ∑' j, Real.negMulLog (q.real (J ⁻¹' {j})) := by
  have := hγ.isProbabilityMeasure
  have hD := measurable_resampleDensity q hJ
  have hc := isCoupling_resample hγ hJ
  set Γ := (q.prod γ).withDensity (resampleDensity q J) with hΓ
  have : IsProbabilityMeasure Γ := hc.isProbabilityMeasure
  have hac : Γ ≪ q.prod γ := withDensity_absolutelyContinuous _ _
  -- the logarithm of the density
  set φ : ι → ℝ := fun j => -Real.log (q.real (J ⁻¹' {j})) with hφ
  have hllr : llr Γ (q.prod γ) =ᵐ[Γ] fun z => φ (J z.1) := by
    filter_upwards [hac.ae_le (Measure.rnDeriv_withDensity (q.prod γ) hD), ae_index_eq γ hJ] with z hz hz1
    rw [llr, hz, resampleDensity, indicator_of_mem (by exact hz1), ENNReal.toReal_inv, Real.log_inv, hz1]
    rfl
  have hφm : Measurable φ := measurable_of_countable _
  have hprob : IsProbabilityMeasure (q.map J) := (Measure.isProbabilityMeasure_map_iff hJ.aemeasurable).2 inferInstance
  have hq (j : ι) : (q.map J).real {j} = q.real (J ⁻¹' {j}) := map_measureReal_apply hJ (measurableSet_singleton j)
  have hφ0 (j : ι) : 0 ≤ φ j := neg_nonneg.2 (Real.log_nonpos measureReal_nonneg measureReal_le_one)
  have hnm (j : ι) : ((q.map J) {j}).toReal * ‖φ j‖ = Real.negMulLog (q.real (J ⁻¹' {j})) := by
    rw [← measureReal_def, hq, Real.norm_of_nonneg (hφ0 j), Real.negMulLog]; ring
  have hi : Integrable φ (q.map J) := by
    rw [← Measure.sum_smul_dirac (q.map J)]
    exact integrable_sum_dirac (fun j => measure_ne_top _ _) (hs.congr fun j => (hnm j).symm)
  have hi1 : Integrable (fun z : V × V × V => φ (J z.1)) Γ :=
    hc.integrable_comp_fst ((integrable_map_measure hφm.aestronglyMeasurable hJ.aemeasurable).1 hi)
  refine ⟨InformationTheory.klDiv_ne_top hac (hi1.congr hllr.symm), ?_⟩
  rw [InformationTheory.toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae hllr,
    hc.integral_comp_fst (f := fun x => φ (J x)) (hφm.comp hJ).aestronglyMeasurable,
    ← integral_map hJ.aemeasurable (f := φ) hφm.aestronglyMeasurable, integral_countable hi]
  refine tsum_congr fun j => ?_
  rw [← hnm j, Real.norm_of_nonneg (hφ0 j), measureReal_def, smul_eq_mul]
end resample

/-- two points of one cube -/
theorem norm_sub_le_of_cubeIndex_eq {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) {e : ℝ} (he : 0 < e) {x y : V}
    (h : cubeIndex b e x = cubeIndex b e y) : ‖x - y‖ ≤ e * √d := by
  rw [← b.repr.norm_map, EuclideanSpace.norm_eq]
  have h1 : ∑ i, ‖b.repr (x - y) i‖ ^ 2 ≤ d * e ^ 2 := by
    refine (Finset.sum_le_sum (g := fun _ => e ^ 2) fun i _ => ?_).trans_eq (by simp)
    have h2 : |b.repr x i / e - b.repr y i / e| < 1 := Int.abs_sub_lt_one_of_floor_eq_floor (congr_fun h i)
    rw [← sub_div, abs_div, abs_of_pos he, div_lt_one he] at h2
    rw [map_sub, PiLp.sub_apply, Real.norm_eq_abs]
    gcongr
  calc _ ≤ √(d * e ^ 2) := Real.sqrt_le_sqrt h1
    _ = e * √d := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq he.le, mul_comm]

/-- **l. 10587–10606** in the coordinates of an orthonormal basis -/
theorem exists_block_plan {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) {q p : PTwo V} {M : ℝ} (hM : ∫ x, ‖x‖ ^ 2 ∂q.meas ≤ M) {e : ℝ} (he : 0 < e) :
    ∃ π : Measure (V × V), IsCoupling π q.meas p.meas ∧
      ∫ z, ‖z.1 - z.2‖ ^ 2 / 2 ∂π - dist q p ^ 2 / 2 ≤ e * √(d * ∫ y, ‖y‖ ^ 2 ∂p.meas) ∧
      InformationTheory.klDiv π (q.meas.prod p.meas) ≠ ⊤ ∧ Summable (fun j => Real.negMulLog (q.meas.real (cubeIndex b e ⁻¹' {j}))) ∧
      (InformationTheory.klDiv π (q.meas.prod p.meas)).toReal ≤ ∑' j, Real.negMulLog (q.meas.real (cubeIndex b e ⁻¹' {j})) ∧
      ∑' j, Real.negMulLog (q.meas.real (cubeIndex b e ⁻¹' {j})) ≤ d * (4 + M) * (1 + Real.log (1 + 1 / e)) := by
  have hJ := measurable_cubeIndex b e
  obtain ⟨s1, s2⟩ := cube_entropy d b q.integrable_sq hM he
  obtain ⟨γ, _, X, Y, hγ, hX, hY, -, -, hXY⟩ := exists_isCoupling_norm_eq_dist q p
  have hdist : dist q p ^ 2 / 2 = ∫ z, ‖z.1 - z.2‖ ^ 2 / 2 ∂γ := by
    rw [← hXY, norm_sq_eq_integral, integral_div]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub X Y, hX, hY] with z h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hc := isCoupling_resample hγ hJ
  obtain ⟨k1, k2⟩ := klDiv_resample hγ hJ s1
  have hae := ae_index_eq (q := q.meas) γ hJ
  set Γ := (q.meas.prod γ).withDensity (resampleDensity q.meas (cubeIndex b e)) with hΓ
  have : IsProbabilityMeasure Γ := hc.isProbabilityMeasure
  have hm : Measurable fun z : V × V × V => (z.1, z.2.2) := by fun_prop
  have h2 : MeasurePreserving (fun z : V × V × V => z.2.2) Γ p.meas := hγ.measurePreserving_snd.comp hc.measurePreserving_snd
  have hπ : IsCoupling (Γ.map fun z => (z.1, z.2.2)) q.meas p.meas := by
    constructor
    · rw [Measure.fst, Measure.map_map measurable_fst hm]; exact hc.measurePreserving_fst.map_eq
    · rw [Measure.snd, Measure.map_map measurable_snd hm]; exact h2.map_eq
  have hmap : (q.meas.prod γ).map (fun z : V × V × V => (z.1, z.2.2)) = q.meas.prod p.meas :=
    ((MeasurePreserving.id q.meas).prod hγ.measurePreserving_snd).map_eq
  have hkl : InformationTheory.klDiv (Γ.map fun z => (z.1, z.2.2)) (q.meas.prod p.meas) ≤ InformationTheory.klDiv Γ (q.meas.prod γ) := by
    rw [← hmap]; exact InformationTheory.klDiv_map_le _ _ hm
  refine ⟨_, hπ, ?_, (hkl.trans_lt k1.lt_top).ne, s1, (ENNReal.toReal_mono k1 hkl).trans_eq k2, s2⟩
  rw [hdist, integral_sq_sub_of_isCoupling hπ, integral_sq_sub_of_isCoupling hγ]
  have i1 : Integrable (fun z : V × V × V => ⟪z.2.1, z.2.2⟫) Γ := hc.integrable_comp_snd (integrable_inner_of_isCoupling hγ)
  have i2 : Integrable (fun z : V × V × V => ⟪z.1, z.2.2⟫) Γ :=
    (integrable_map_measure (by fun_prop) hm.aemeasurable).1 (integrable_inner_of_isCoupling hπ)
  have e1 : ∫ z, ⟪z.1, z.2⟫ ∂γ = ∫ z, ⟪z.2.1, z.2.2⟫ ∂Γ := (hc.integral_comp_snd (f := fun z : V × V => ⟪z.1, z.2⟫) (by fun_prop)).symm
  have e2 : ∫ z, ⟪z.1, z.2⟫ ∂(Γ.map fun z => (z.1, z.2.2)) = ∫ z, ⟪z.1, z.2.2⟫ ∂Γ := integral_map hm.aemeasurable (by fun_prop)
  have hp1 : MemLp (fun y : V => ‖y‖) 2 p.meas := p.memLp_id.norm
  have i3 : Integrable (fun y : V => ‖y‖) p.meas := hp1.integrable one_le_two
  have i3' : Integrable (fun z : V × V × V => ‖z.2.2‖) Γ := h2.integrable_comp_of_integrable i3
  have e3 : ∫ z, ‖z.2.2‖ ∂Γ = ∫ y, ‖y‖ ∂p.meas := by
    rw [← h2.map_eq]; exact (integral_map h2.measurable.aemeasurable (by fun_prop)).symm
  have h3 : ∫ z, ⟪z.2.1, z.2.2⟫ ∂Γ - ∫ z, ⟪z.1, z.2.2⟫ ∂Γ ≤ e * √d * ∫ y, ‖y‖ ∂p.meas := by
    rw [← integral_sub i1 i2, ← e3, ← integral_const_mul]
    refine integral_mono_ae (i1.sub i2) (i3'.const_mul _) ?_
    filter_upwards [hae] with z hz
    rw [← inner_sub_left]
    refine (real_inner_le_norm _ _).trans ?_
    gcongr
    exact norm_sub_le_of_cubeIndex_eq b he hz.symm
  have h4 : ∫ y, ‖y‖ ∂p.meas ≤ √(∫ y, ‖y‖ ^ 2 ∂p.meas) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := variance_nonneg (fun y : V => ‖y‖) p.meas
    rw [variance_eq_sub hp1] at this
    simp only [Pi.pow_apply] at this
    linarith
  have h5 : e * √(d * ∫ y, ‖y‖ ^ 2 ∂p.meas) = e * √d * √(∫ y, ‖y‖ ^ 2 ∂p.meas) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg d), mul_assoc]
  rw [h5]
  have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ e * √d)
  rw [e1, e2]
  linarith

/-- **l. 10587–10606**: the plan which resamples the first variable in its cube of side `e`, and the entropy of the cube index. `J ⁻¹' {j}` is the cube of index `j` -/
theorem block_plan (d : ℕ) (M : ℝ) : ∃ C : ℝ, ∀ q p : PTwo (E d), ∫ x, ‖x‖ ^ 2 ∂q.meas ≤ M → ∀ e : ℝ, 0 < e →
    let J : E d → Fin d → ℤ := fun x i => ⌊x i / e⌋
    ∃ π : Measure (E d × E d), IsCoupling π q.meas p.meas ∧
      ∫ z, ‖z.1 - z.2‖ ^ 2 / 2 ∂π - dist q p ^ 2 / 2 ≤ e * √(d * ∫ y, ‖y‖ ^ 2 ∂p.meas) ∧
      InformationTheory.klDiv π (q.meas.prod p.meas) ≠ ⊤ ∧ Summable (fun j => Real.negMulLog (q.meas.real (J ⁻¹' {j}))) ∧
      (InformationTheory.klDiv π (q.meas.prod p.meas)).toReal ≤ ∑' j, Real.negMulLog (q.meas.real (J ⁻¹' {j})) ∧
      ∑' j, Real.negMulLog (q.meas.real (J ⁻¹' {j})) ≤ C * (1 + Real.log (1 + 1 / e)) :=
  ⟨d * (4 + M), fun _ _ hq _ he => exists_block_plan (EuclideanSpace.basisFun (Fin d) ℝ) hq he⟩

end SGF.CoolText
