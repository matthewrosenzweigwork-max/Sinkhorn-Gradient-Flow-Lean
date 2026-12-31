module
public import SinkhornGradientFlow.Independent.FastProdLaw
public import SinkhornGradientFlow.Independent.TargetJoint
public import SinkhornGradientFlow.Flow.LabelPlan
import SinkhornGradientFlow.Flow.Isometry

/-! # The velocity of a product of two blocks and a scalar coordinate, l. 18380

Laws of the form `μ₁ ⊗ μ₂ ⊗ μ₃` on the joint space, their Gaussian moments and the splitting of their velocity. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.EndText
variable {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]

/-- the last coordinate as a one-dimensional Euclidean space -/
def lastIso : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ Unit where
  toFun h := WithLp.toLp 2 fun _ => h
  invFun z := z ()
  left_inv _ := rfl
  right_inv z := by ext u; cases u; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' h := by
    have : ‖(WithLp.toLp 2 fun _ => h : EuclideanSpace ℝ Unit)‖ ^ 2 = ‖h‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_unique, Real.norm_eq_abs, sq_abs]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

theorem lastIso_apply (h : ℝ) : lastIso h = WithLp.toLp 2 fun _ => h := rfl

/-- the law `μ₁ ⊗ μ₂ ⊗ μ₃` on the joint space -/
def tripleLaw (μ₁ : Measure (EuclideanSpace ℝ ι₁)) (μ₂ : Measure (EuclideanSpace ℝ ι₂)) (μ₃ : Measure ℝ) : Measure (Joint ι₁ ι₂) :=
  ((μ₁.prod μ₂).prod μ₃).map fun w => joint w.1.1 w.1.2 w.2

theorem measurable_joint : Measurable fun w : (EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂) × ℝ => joint w.1.1 w.1.2 w.2 :=
  Target.preserving_Jm.measurable

theorem tripleLaw_eq (μ₁ : Measure (EuclideanSpace ℝ ι₁)) (μ₂ : Measure (EuclideanSpace ℝ ι₂)) (μ₃ : Measure ℝ)
    [SFinite μ₁] [SFinite μ₂] [SFinite μ₃] : tripleLaw μ₁ μ₂ μ₃ = prodLaw (prodLaw μ₁ μ₂) (μ₃.map lastIso) := by
  have h1 := Fast.measurable_joinE' (ι := ι₁) (κ := ι₂)
  have h2 := Fast.measurable_joinE' (ι := ι₁ ⊕ ι₂) (κ := Unit)
  have h3 : Measurable lastIso := lastIso.continuous.measurable
  rw [prodLaw, prodLaw, Measure.map_prod_map _ _ h1 h3, Measure.map_map h2 (h1.prodMap h3)]
  rfl

theorem lintegral_exp_prodLaw {ι κ : Type} [Fintype ι] [Fintype κ] (a : ℝ) (μ : Measure (EuclideanSpace ℝ ι)) (ν : Measure (EuclideanSpace ℝ κ))
    [SFinite μ] [SFinite ν] : ∫⁻ z, ENNReal.ofReal (Real.exp (a * ‖z‖ ^ 2)) ∂prodLaw μ ν =
      (∫⁻ x, ENNReal.ofReal (Real.exp (a * ‖x‖ ^ 2)) ∂μ) * ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂ν := by
  rw [prodLaw, lintegral_map (by fun_prop) Fast.measurable_joinE', ← lintegral_prod_mul (by fun_prop) (by fun_prop)]
  refine lintegral_congr fun w => ?_
  have h : ‖joinE w.1 w.2‖ ^ 2 = ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Fast.inner_joinE, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  rw [h, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

theorem _root_.SGF.GaussianMomentLE.prodLaw {ι κ : Type} [Fintype ι] [Fintype κ] {a C₁ C₂ : ℝ} {μ : Measure (EuclideanSpace ℝ ι)} {ν : Measure (EuclideanSpace ℝ κ)}
    [SFinite μ] [SFinite ν] (h0 : 0 ≤ C₁) (h₁ : GaussianMomentLE a C₁ μ) (h₂ : GaussianMomentLE a C₂ ν) : GaussianMomentLE a (C₁ * C₂) (prodLaw μ ν) := by
  rw [GaussianMomentLE, lintegral_exp_prodLaw, ENNReal.ofReal_mul h0]
  exact mul_le_mul' h₁ h₂

theorem _root_.SGF.GaussianMomentLE.hasGaussianMoment {V : Type} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V] {a C : ℝ} (ha : 0 < a) {μ : Measure V}
    (h : GaussianMomentLE a C μ) : HasGaussianMoment μ :=
  ⟨a, ha, (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun _ => (Real.exp_pos _).le)).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)⟩

theorem _root_.SGF.GaussianMomentLE.mono {V : Type} [NormedAddCommGroup V] [MeasurableSpace V] {a a' C C' : ℝ} (ha : a ≤ a') (hC : C' ≤ C) {μ : Measure V}
    (h : GaussianMomentLE a' C' μ) : GaussianMomentLE a C μ :=
  (lintegral_mono fun y => by gcongr).trans (h.trans (ENNReal.ofReal_le_ofReal hC))

theorem _root_.SGF.GaussianMomentLE.map_isometry {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [MeasurableSpace W] [BorelSpace W] {a C : ℝ} {μ : Measure V} (R : V ≃ₗᵢ[ℝ] W) (h : GaussianMomentLE a C μ) :
    GaussianMomentLE a C (μ.map R) := by
  rw [GaussianMomentLE, lintegral_map (by fun_prop) R.continuous.measurable]
  simp only [LinearIsometryEquiv.norm_map]
  exact h

/-- a probability measure with a Gaussian moment is an element of `P_2` -/
theorem exists_law_of_memLp {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {μ : Measure V} [IsProbabilityMeasure μ] (h : MemLp (fun x => x) 2 μ) : ∃ q : PTwo V, q.meas = μ :=
  ⟨lawOf (h.toLp _), by rw [lawOf_meas, Measure.map_congr h.coeFn_toLp, Measure.map_id']⟩

theorem memLp_two_of_prodLaw {ι κ : Type} [Fintype ι] [Fintype κ] {μ : Measure (EuclideanSpace ℝ ι)} {ν : Measure (EuclideanSpace ℝ κ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h₁ : MemLp (fun x => x) 2 μ) (h₂ : MemLp (fun x => x) 2 ν) : MemLp (fun x => x) 2 (prodLaw μ ν) := by
  rw [prodLaw]
  refine (memLp_map_measure_iff (f := fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ => joinE z.1 z.2) aestronglyMeasurable_id Fast.measurable_joinE'.aemeasurable).2 ?_
  refine (memLp_two_iff_integrable_sq_norm Fast.measurable_joinE'.aestronglyMeasurable).2 ?_
  have i1 : Integrable (fun w : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ => ‖w.1‖ ^ 2) (μ.prod ν) := h₁.integrable_norm_pow'.comp_fst ν
  have i2 : Integrable (fun w : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ => ‖w.2‖ ^ 2) (μ.prod ν) := h₂.integrable_norm_pow'.comp_snd μ
  refine (i1.add i2).congr (ae_of_all _ fun w => ?_)
  change ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = ‖joinE w.1 w.2‖ ^ 2
  rw [← real_inner_self_eq_norm_sq (joinE _ _), Fast.inner_joinE, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

instance {ι κ : Type} [Fintype ι] [Fintype κ] {μ : Measure (EuclideanSpace ℝ ι)} {ν : Measure (EuclideanSpace ℝ κ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : IsProbabilityMeasure (prodLaw μ ν) :=
  (Measure.isProbabilityMeasure_map_iff Fast.measurable_joinE'.aemeasurable).2 inferInstance

/-- **l. 18380**: the conditional mean at product laws splits into the three coordinates -/
theorem condMean_triple (ε : Coeff) {q p : PTwo (Joint ι₁ ι₂)} {q₁ p₁ : PTwo (EuclideanSpace ℝ ι₁)} {q₂ p₂ : PTwo (EuclideanSpace ℝ ι₂)}
    {q₃ p₃ : PTwo ℝ} (hq : q.meas = tripleLaw q₁.meas q₂.meas q₃.meas) (hp : p.meas = tripleLaw p₁.meas p₂.meas p₃.meas)
    (m : (HasGaussianMoment p₁.meas ∧ HasGaussianMoment p₂.meas ∧ HasGaussianMoment p₃.meas) ∨ (p₁ = q₁ ∧ p₂ = q₂ ∧ p₃ = q₃)) (x y h) :
    condMean ε q p (joint x y h) = joint (condMean ε q₁ p₁ x) (condMean ε q₂ p₂ y) (condMean ε q₃ p₃ h) := by
  have := (q₁ : ProbabilityMeasure (EuclideanSpace ℝ ι₁)).2
  have := (p₁ : ProbabilityMeasure (EuclideanSpace ℝ ι₁)).2
  have := (q₂ : ProbabilityMeasure (EuclideanSpace ℝ ι₂)).2
  have := (p₂ : ProbabilityMeasure (EuclideanSpace ℝ ι₂)).2
  have := (q₃ : ProbabilityMeasure ℝ).2
  have := (p₃ : ProbabilityMeasure ℝ).2
  have h3 : Measurable lastIso := lastIso.continuous.measurable
  have l2 : ∀ q : PTwo ℝ, MemLp (fun x => x) 2 (q.meas.map lastIso) := fun q => by
    refine (memLp_map_measure_iff (g := fun x => x) aestronglyMeasurable_id h3.aemeasurable).2 ?_
    exact q.memLp_id.mono h3.aestronglyMeasurable (ae_of_all _ fun x => (lastIso.norm_map x).le)
  have := (Measure.isProbabilityMeasure_map_iff (μ := q₃.meas) h3.aemeasurable).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := p₃.meas) h3.aemeasurable).2 inferInstance
  obtain ⟨qa, hqa⟩ := exists_law_of_memLp (memLp_two_of_prodLaw q₁.memLp_id q₂.memLp_id)
  obtain ⟨pa, hpa⟩ := exists_law_of_memLp (memLp_two_of_prodLaw p₁.memLp_id p₂.memLp_id)
  obtain ⟨qb, hqb⟩ := exists_law_of_memLp (l2 q₃)
  obtain ⟨pb, hpb⟩ := exists_law_of_memLp (l2 p₃)
  have m12 : HasGaussianMoment p₁.meas ∨ p₁ = q₁ := m.imp (·.1) (·.1)
  have m22 : HasGaussianMoment p₂.meas ∨ p₂ = q₂ := m.imp (·.2.1) (·.2.1)
  have ma : HasGaussianMoment pa.meas ∨ pa = qa := by
    refine m.imp (fun h => ?_) (fun h => PTwo.ext_meas (by rw [hpa, hqa, h.1, h.2.1]))
    obtain ⟨⟨a, ha, i⟩, ⟨b, hb, j⟩, -⟩ := h
    have g : ∀ {V : Type} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V] {c : ℝ} {μ : Measure V}, Integrable (fun x => Real.exp (c * ‖x‖ ^ 2)) μ →
        GaussianMomentLE c (∫ x, Real.exp (c * ‖x‖ ^ 2) ∂μ) μ := fun i => by
      rw [GaussianMomentLE, ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    rw [hpa]
    exact (GaussianMomentLE.prodLaw (integral_nonneg fun _ => (Real.exp_pos _).le) ((g i).mono (min_le_left a b) le_rfl)
      ((g j).mono (min_le_right a b) le_rfl)).hasGaussianMoment (lt_min ha hb)
  have mb : HasGaussianMoment pb.meas ∨ pb = qb := by
    refine m.imp (fun h => ?_) (fun h => PTwo.ext_meas (by rw [hpb, hqb, h.2.2]))
    obtain ⟨-, -, a, ha, i⟩ := h
    refine ⟨a, ha, ?_⟩
    rw [hpb, integrable_map_measure (by fun_prop) h3.aemeasurable]
    simpa only [Function.comp_def, LinearIsometryEquiv.norm_map] using i
  have e1 := Fast.condMean_prod ε (q1 := qa) (ν1 := pa) (q2 := qb) (ν2 := pb) (hq.trans (by rw [tripleLaw_eq, hqa, hqb])) (hp.trans (by rw [tripleLaw_eq, hpa, hpb])) ma mb
    (joinE x y) (lastIso h)
  have e2 : condMean ε qb pb (lastIso h) = lastIso (condMean ε q₃ p₃ h) := by
    have e3 : qb = PTwo.mapIso lastIso.toAffineIsometryEquiv q₃ := PTwo.ext_meas (by rw [hqb, PTwo.mapIso_meas]; rfl)
    have e4 : pb = PTwo.mapIso lastIso.toAffineIsometryEquiv p₃ := PTwo.ext_meas (by rw [hpb, PTwo.mapIso_meas]; rfl)
    rw [e3, e4]
    exact condMean_mapIso lastIso.toAffineIsometryEquiv ε (m.imp (·.2.2) (·.2.2)) h
  rw [Fast.condMean_prod ε hqa hpa m12 m22, e2] at e1
  exact e1

theorem velocity_triple (ε : Coeff) {q p : PTwo (Joint ι₁ ι₂)} {q₁ p₁ : PTwo (EuclideanSpace ℝ ι₁)} {q₂ p₂ : PTwo (EuclideanSpace ℝ ι₂)}
    {q₃ p₃ : PTwo ℝ} (hq : q.meas = tripleLaw q₁.meas q₂.meas q₃.meas) (hp : p.meas = tripleLaw p₁.meas p₂.meas p₃.meas)
    (m₁ : HasGaussianMoment p₁.meas) (m₂ : HasGaussianMoment p₂.meas) (m₃ : HasGaussianMoment p₃.meas) (x y h) :
    velocity ε q p (joint x y h) = joint (velocity ε q₁ p₁ x) (velocity ε q₂ p₂ y) (velocity ε q₃ p₃ h) := by
  unfold velocity
  rw [condMean_triple ε hq hp (Or.inl ⟨m₁, m₂, m₃⟩), condMean_triple ε hq hq (Or.inr ⟨rfl, rfl, rfl⟩)]
  ext s
  rcases s with (s | s) | s <;> rfl

end SGF.EndText
