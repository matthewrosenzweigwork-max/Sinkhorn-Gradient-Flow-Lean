module

public import SinkhornGradientFlow.Independent.StartGauss
public import SinkhornGradientFlow.Independent.StartScalar
public import SinkhornGradientFlow.Independent.FastDual

/-! # Proof of Lemma C.10: the rows of the two plans at a law on the last axis (lines 16983 to 16990) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.StartText

lemma gk_le {ρ : ℝ} (h : ρ ^ 2 < 1) (u v : ℝ) : gk ρ u v ≤ (√(1 - ρ ^ 2))⁻¹ * Real.exp (u ^ 2 / 2) := by
  have p := one_sub_sq_pos h
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (inv_nonneg.2 (Real.sqrt_nonneg _))
  rw [div_le_div_iff₀ (mul_pos two_pos p) two_pos]
  nlinarith only [sq_nonneg (ρ * v - u)]

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
lemma measurable_lastPart : Measurable (lastPart : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ) := by
  unfold lastPart
  fun_prop

omit [Fintype ι] in
lemma continuous_withLast : Continuous fun z : EuclideanSpace ℝ ι × ℝ => withLast z.1 z.2 := by
  unfold withLast joinE
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun s => ?_)
  rcases s with s | s
  · exact (PiLp.continuous_apply 2 _ s).comp continuous_fst
  · exact continuous_snd

@[simp] lemma lastPart_withLast (y : EuclideanSpace ℝ ι) (h : ℝ) : lastPart (withLast y h) = h := rfl

@[simp] lemma firstPart_withLast (y : EuclideanSpace ℝ ι) (h : ℝ) : firstPart (withLast y h) = y := rfl

lemma inner_split (x y : EuclideanSpace ℝ (ι ⊕ Unit)) :
    ⟪x, y⟫ = ⟪firstPart x, firstPart y⟫ + lastPart x * lastPart y := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type, Finset.univ_unique,
    Finset.sum_singleton]
  rw [mul_comm (lastPart x)]
  rfl

lemma map_div_line {μ : Measure (EuclideanSpace ℝ (ι ⊕ Unit))} {b : ℝ} (b0 : 0 < b)
    (h : μ.map lastPart = gaussianReal 0 ⟨b ^ 2, sq_nonneg b⟩) :
    μ.map (fun y => lastPart y / b) = gaussianReal 0 1 := by
  have c : (fun y : EuclideanSpace ℝ (ι ⊕ Unit) => lastPart y / b) = (fun s => b⁻¹ * s) ∘ lastPart :=
    funext fun y => by rw [Function.comp_apply, div_eq_inv_mul]
  rw [c, ← Measure.map_map (measurable_const_mul _) measurable_lastPart, h]
  refine (gaussianReal_map_const_mul b⁻¹).trans ?_
  rw [mul_zero]
  refine congrArg _ ?_
  apply NNReal.coe_injective
  change b⁻¹ ^ 2 * b ^ 2 = 1
  rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 b0.ne')]

/-- a density with unit integrals in each variable gives a coupling -/
lemma isCoupling_withDensity_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} [SFinite μ] [SFinite ν] {D : X × Y → ℝ≥0∞} (mD : Measurable D)
    (h1 : ∀ x, ∫⁻ y, D (x, y) ∂ν = 1) (h2 : ∀ y, ∫⁻ x, D (x, y) ∂μ = 1) :
    IsCoupling ((μ.prod ν).withDensity D) μ ν := by
  constructor
  · refine Measure.ext_of_lintegral _ fun h mh => ?_
    have mh1 : Measurable fun z : X × Y => h z.1 := mh.comp measurable_fst
    have e : ∫⁻ x, h x ∂((μ.prod ν).withDensity D).map Prod.fst = ∫⁻ z, h z.1 ∂(μ.prod ν).withDensity D :=
      lintegral_map mh measurable_fst
    refine e.trans ?_
    rw [lintegral_withDensity_eq_lintegral_mul _ mD mh1, lintegral_prod _ (mD.mul mh1).aemeasurable]
    refine lintegral_congr fun x => ?_
    have m : Measurable fun y => D (x, y) := mD.comp measurable_prodMk_left
    change ∫⁻ y, D (x, y) * h x ∂ν = h x
    rw [lintegral_mul_const _ m, h1, one_mul]
  · refine Measure.ext_of_lintegral _ fun h mh => ?_
    have mh2 : Measurable fun z : X × Y => h z.2 := mh.comp measurable_snd
    have e : ∫⁻ y, h y ∂((μ.prod ν).withDensity D).map Prod.snd = ∫⁻ z, h z.2 ∂(μ.prod ν).withDensity D :=
      lintegral_map mh measurable_snd
    refine e.trans ?_
    rw [lintegral_withDensity_eq_lintegral_mul _ mD mh2, lintegral_prod_symm _ (mD.mul mh2).aemeasurable]
    refine lintegral_congr fun y => ?_
    have m : Measurable fun x => D (x, y) := mD.comp measurable_prodMk_right
    change ∫⁻ x, D (x, y) * h y ∂μ = h y
    rw [lintegral_mul_const _ m, h2, one_mul]

/-- a bounded function of `T` is orthogonal to a function whose conditional mean given `T` vanishes -/
lemma integral_comp_mul_eq_zero {α β : Type*} {mα : MeasurableSpace α} [MeasurableSpace β] {μ : Measure α}
    [IsFiniteMeasure μ] {T : α → β} (mT : Measurable T) {φ : β → ℝ} (mφ : Measurable φ) {C : ℝ}
    (bφ : ∀ y, ‖φ y‖ ≤ C) {F : α → ℝ} (iF : Integrable F μ)
    (zero : μ[F | MeasurableSpace.comap T inferInstance] =ᵐ[μ] 0) : ∫ z, φ (T z) * F z ∂μ = 0 := by
  have mle : MeasurableSpace.comap T inferInstance ≤ mα := mT.comap_le
  have sφ : StronglyMeasurable[MeasurableSpace.comap T inferInstance] (φ ∘ T) :=
    (mφ.comp (comap_measurable T)).stronglyMeasurable
  have iφF : Integrable ((φ ∘ T) * F) μ :=
    iF.bdd_mul (c := C) (mφ.comp mT).aestronglyMeasurable (.of_forall fun z => bφ _)
  have pull := condExp_mul_of_stronglyMeasurable_left sφ iφF iF
  have e := integral_condExp (μ := μ) (f := (φ ∘ T) * F) mle
  change ∫ z, ((φ ∘ T) * F) z ∂μ = 0
  rw [← e]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [pull, zero] with z h1 h2
  rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]

/-- **the rows of the plan** between a law on the last axis and a law with Gaussian last marginal -/
lemma condMean_axis {t a b : ℝ} (ht : 0 < t) (a0 : 0 < a) (b0 : 0 < b) {ε : Coeff} (hε : ε.1 = t⁻¹)
    (q ν : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))) (hq : q.meas.map lastPart = gaussianReal 0 ⟨a ^ 2, sq_nonneg a⟩)
    (hν : ν.meas.map lastPart = gaussianReal 0 ⟨b ^ 2, sq_nonneg b⟩) (axis : ∀ᵐ x ∂q.meas, firstPart x = 0)
    (x : EuclideanSpace ℝ (ι ⊕ Unit)) (hx : firstPart x = 0) :
    condMean ε q ν x = ∫ y, gk (corrF (t * a * b)) (lastPart x / a) (lastPart y / b) • y ∂ν.meas := by
  have : IsProbabilityMeasure q.meas := (q : ProbabilityMeasure (EuclideanSpace ℝ (ι ⊕ Unit))).2
  have : IsProbabilityMeasure ν.meas := (ν : ProbabilityMeasure (EuclideanSpace ℝ (ι ⊕ Unit))).2
  set c : ℝ := corrF (t * a * b) with hc
  have m := corrF_mem (t * a * b)
  have c1 : c ^ 2 < 1 := by
    have h1 := m.1
    have h2 := m.2
    rw [← hc] at h1 h2
    nlinarith only [h1, h2]
  have p := one_sub_sq_pos c1
  have eqc : c = t * a * b * (1 - c ^ 2) := by
    have h := corrF_eq (t * a * b)
    rw [← hc, div_eq_iff p.ne'] at h
    exact h
  set K : ℝ → ℝ := fun s => c ^ 2 * s ^ 2 / (2 * (1 - c ^ 2)) + Real.log (1 - c ^ 2) / 4 with hK
  set f : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ := fun z => t⁻¹ * K (lastPart z / a) with hf
  set g : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ := fun z => t⁻¹ * K (lastPart z / b) with hg
  have mK : Measurable K := by
    rw [hK]
    fun_prop
  have mf : Measurable f := (mK.comp (measurable_lastPart.div_const a)).const_mul _
  have mg : Measurable g := (mK.comp (measurable_lastPart.div_const b)).const_mul _
  set D : EuclideanSpace ℝ (ι ⊕ Unit) → EuclideanSpace ℝ (ι ⊕ Unit) → ℝ :=
    fun z y => gk c (lastPart z / a) (lastPart y / b) with hD
  have mD : Measurable fun z : EuclideanSpace ℝ (ι ⊕ Unit) × EuclideanSpace ℝ (ι ⊕ Unit) =>
      ENNReal.ofReal (D z.1 z.2) :=
    ((measurable_gk c).comp ((( measurable_lastPart.comp measurable_fst).div_const a).prodMk
      ((measurable_lastPart.comp measurable_snd).div_const b))).ennreal_ofReal
  -- the exponent
  have expo : ∀ z y : EuclideanSpace ℝ (ι ⊕ Unit), firstPart z = 0 →
      (⟪z, y⟫ - g y) / ε.1 = Real.log (D z y) + K (lastPart z / a) := by
    intro z y hz
    have lg : Real.log (D z y) = -(Real.log (1 - c ^ 2) / 2)
        + (2 * c * (lastPart z / a) * (lastPart y / b) - c ^ 2 * ((lastPart z / a) ^ 2 + (lastPart y / b) ^ 2))
          / (2 * (1 - c ^ 2)) := by
      rw [hD]
      change Real.log (gk c (lastPart z / a) (lastPart y / b)) = _
      unfold gk
      rw [Real.log_mul (inv_ne_zero (Real.sqrt_pos.2 p).ne') (Real.exp_ne_zero _), Real.log_exp, Real.log_inv,
        Real.log_sqrt p.le]
    rw [lg, inner_split, hz, inner_zero_left, zero_add, hε, div_inv_eq_mul]
    simp only [hg, hK]
    have key : (lastPart z * lastPart y) * t = c * (lastPart z / a) * (lastPart y / b) / (1 - c ^ 2) := by
      rw [eq_div_iff p.ne']
      have ea : lastPart z / a * a = lastPart z := div_mul_cancel₀ _ a0.ne'
      have eb : lastPart y / b * b = lastPart y := div_mul_cancel₀ _ b0.ne'
      set U := lastPart z / a
      set V := lastPart y / b
      rw [← ea, ← eb]
      linear_combination (-U * V) * eqc
    have gt : t⁻¹ * (c ^ 2 * (lastPart y / b) ^ 2 / (2 * (1 - c ^ 2)) + Real.log (1 - c ^ 2) / 4) * t
        = c ^ 2 * (lastPart y / b) ^ 2 / (2 * (1 - c ^ 2)) + Real.log (1 - c ^ 2) / 4 := by
      rw [mul_comm, mul_inv_cancel_left₀ ht.ne']
    have e2 : (1 - c ^ 2)⁻¹ = 2 * (2 - c ^ 2 * 2)⁻¹ := by
      rw [show 2 - c ^ 2 * 2 = 2 * (1 - c ^ 2) by ring, mul_inv, mul_inv_cancel_left₀ two_ne_zero]
    rw [sub_mul, key, gt]
    ring_nf
    rw [e2]
    ring
  have dens : ∀ᵐ z ∂(q.meas.prod ν.meas),
      ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - f z.1 - g z.2) / ε.1)) = ENNReal.ofReal (D z.1 z.2) := by
    have h := (Measure.quasiMeasurePreserving_fst (μ := q.meas) (ν := ν.meas)).ae axis
    filter_upwards [h] with z hz
    have e : (⟪z.1, z.2⟫ - f z.1 - g z.2) / ε.1 = Real.log (D z.1 z.2) := by
      have e1 := expo z.1 z.2 hz
      have e2 : f z.1 / ε.1 = K (lastPart z.1 / a) := by
        rw [hε, div_inv_eq_mul]
        simp only [hf]
        rw [mul_comm, mul_inv_cancel_left₀ ht.ne']
      have e3 : (⟪z.1, z.2⟫ - f z.1 - g z.2) / ε.1 = (⟪z.1, z.2⟫ - g z.2) / ε.1 - f z.1 / ε.1 := by ring
      rw [e3, e1, e2, add_sub_cancel_right]
    rw [e, Real.exp_log (show 0 < D z.1 z.2 from gk_pos c1 _ _)]
  -- the marginals
  have inner1 : ∀ z : EuclideanSpace ℝ (ι ⊕ Unit), ∫⁻ y, ENNReal.ofReal (D z y) ∂ν.meas = 1 := by
    intro z
    have m1 : Measurable fun v => ENNReal.ofReal (gk c (lastPart z / a) v) :=
      (continuous_gk c _).measurable.ennreal_ofReal
    have e := lintegral_map (μ := ν.meas) m1 (measurable_lastPart.div_const b)
    rw [map_div_line b0 hν, lintegral_gk c1] at e
    exact e.symm
  have inner2 : ∀ y : EuclideanSpace ℝ (ι ⊕ Unit), ∫⁻ z, ENNReal.ofReal (D z y) ∂q.meas = 1 := by
    intro y
    have m1 : Measurable fun v => ENNReal.ofReal (gk c (lastPart y / b) v) :=
      (continuous_gk c _).measurable.ennreal_ofReal
    have e := lintegral_map (μ := q.meas) m1 (measurable_lastPart.div_const a)
    rw [map_div_line a0 hq, lintegral_gk c1] at e
    refine Eq.trans (lintegral_congr fun z => ?_) e.symm
    change ENNReal.ofReal (gk c (lastPart z / a) (lastPart y / b)) = _
    rw [gk_symm]
  have dual : IsDualPair ε q ν f g := by
    refine ⟨mf, mg, ?_⟩
    rw [withDensity_congr_ae dens]
    exact isCoupling_withDensity_prod (D := fun z => ENNReal.ofReal (D z.1 z.2)) mD inner1 inner2
  -- the row
  rw [dual.condMean_eq]
  unfold rowLaw
  have e : (fun y => (⟪x, y⟫ - g y) / ε.1) = fun y => Real.log (D x y) + K (lastPart x / a) :=
    funext fun y => expo x y hx
  rw [e, integral_tilted]
  have ev : ∀ y, Real.exp (Real.log (D x y) + K (lastPart x / a)) = D x y * Real.exp (K (lastPart x / a)) := fun y => by
    rw [Real.exp_add, Real.exp_log (show 0 < D x y from gk_pos c1 _ _)]
  have mass : ∫ y, D x y ∂ν.meas = 1 := by
    have mD1 : Measurable fun y => D x y :=
      (continuous_gk c _).measurable.comp (measurable_lastPart.div_const b)
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun y => (gk_pos c1 _ _).le) mD1.aestronglyMeasurable,
      inner1, ENNReal.toReal_one]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [ev]
  rw [integral_mul_const, mass, one_mul, mul_div_assoc, div_self (Real.exp_ne_zero _), mul_one]

/-- the integrals of the last coordinate against a row -/
lemma integral_gk_lastPart {μ : Measure (EuclideanSpace ℝ (ι ⊕ Unit))} {b c : ℝ} (b0 : 0 < b) (c1 : c ^ 2 < 1)
    (h : μ.map lastPart = gaussianReal 0 ⟨b ^ 2, sq_nonneg b⟩) (u : ℝ) :
    ∫ y, gk c u (lastPart y / b) * lastPart y ∂μ = b * (c * u) := by
  have m : AEStronglyMeasurable (fun v => gk c u v * (b * v)) (gaussianReal 0 1) :=
    ((continuous_gk c u).mul (continuous_const.mul continuous_id)).aestronglyMeasurable
  have e := integral_map (μ := μ) (measurable_lastPart.div_const b).aemeasurable (f := fun v => gk c u v * (b * v))
    (by rw [map_div_line b0 h]; exact m)
  rw [map_div_line b0 h] at e
  have l : ∫ y, gk c u (lastPart y / b) * lastPart y ∂μ
      = ∫ y, gk c u (lastPart y / b) * (b * (lastPart y / b)) ∂μ := by
    refine integral_congr_ae (.of_forall fun y => ?_)
    change _ = gk c u (lastPart y / b) * (b * (lastPart y / b))
    rw [mul_div_cancel₀ _ b0.ne']
  rw [l, ← e]
  have q := integral_gk_smul c1 u (fun v => b * v)
  simp only [smul_eq_mul] at q
  rw [q, integral_const_mul, integral_id_gaussianReal]

/-- **l. 16983–16990**: the rows of the two plans at the law of `(0, wU)`, for a target with last marginal `N(0,B²)` and
conditional mean zero: the cross mean is `(0, BcU)` and the self mean `(0, wdU)` -/
theorem scalar_rows {B θ₀ c₀ K₀ t : ℝ} (hB : 0 < B) (ht : 0 < t) {p : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))}
    {r : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ} (hp : IsStartTarget B θ₀ c₀ K₀ t p r) {ε : Coeff} (hε : ε.1 = t⁻¹) {w : ℝ}
    (hw : 0 < w) {q : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))}
    (hq : q.meas = (gaussianReal 0 1).map fun u => withLast 0 (w * u)) (u : ℝ) :
    condMean ε q p (withLast 0 (w * u)) = withLast 0 (B * corrF (t * w * B) * u) ∧
      condMean ε q q (withLast 0 (w * u)) = withLast 0 (w * corrF (t * w ^ 2) * u) := by
  have : IsProbabilityMeasure p.meas := (p : ProbabilityMeasure (EuclideanSpace ℝ (ι ⊕ Unit))).2
  have : IsProbabilityMeasure q.meas := (q : ProbabilityMeasure (EuclideanSpace ℝ (ι ⊕ Unit))).2
  have mw : Measurable fun u : ℝ => withLast (0 : EuclideanSpace ℝ ι) (w * u) :=
    (continuous_withLast.comp (continuous_const.prodMk (continuous_const.mul continuous_id))).measurable
  have qline : q.meas.map lastPart = gaussianReal 0 ⟨w ^ 2, sq_nonneg w⟩ := by
    rw [hq, Measure.map_map measurable_lastPart mw]
    change (gaussianReal 0 1).map (fun u => w * u) = _
    refine (gaussianReal_map_const_mul w).trans ?_
    rw [mul_zero, mul_one]
    rfl
  have axis : ∀ᵐ x ∂q.meas, firstPart x = 0 := by
    have m1 : MeasurableSet {x : EuclideanSpace ℝ (ι ⊕ Unit) | firstPart x = 0} := by
      refine (measurableSet_singleton (0 : EuclideanSpace ℝ ι)).preimage ?_
      unfold firstPart
      fun_prop
    rw [hq, ae_map_iff mw.aemeasurable m1]
    exact .of_forall fun u => firstPart_withLast _ _
  have pline : p.meas.map lastPart = gaussianReal 0 ⟨B ^ 2, sq_nonneg B⟩ := hp.last_marginal
  have uw : lastPart (withLast (0 : EuclideanSpace ℝ ι) (w * u)) / w = u := by
    rw [lastPart_withLast, mul_div_cancel_left₀ _ hw.ne']
  have sq1 : ∀ x : ℝ, corrF x ^ 2 < 1 := fun x => by
    have h := corrF_mem x
    nlinarith only [h.1, h.2]
  -- the integrals against a row
  have row : ∀ (ν : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))) (b c : ℝ), 0 < b → c ^ 2 < 1 →
      ν.meas.map lastPart = gaussianReal 0 ⟨b ^ 2, sq_nonneg b⟩ →
      (∀ i : ι, ∫ y, gk c u (lastPart y / b) * y (.inl i) ∂ν.meas = 0) →
      ∫ y, gk c u (lastPart y / b) • y ∂ν.meas = withLast 0 (b * c * u) := by
    intro ν b c b0 c1 line zero
    have : IsProbabilityMeasure ν.meas := (ν : ProbabilityMeasure (EuclideanSpace ℝ (ι ⊕ Unit))).2
    have int : Integrable (fun y => gk c u (lastPart y / b) • y) ν.meas := by
      refine (ν.memLp_id.integrable one_le_two).bdd_smul ((√(1 - c ^ 2))⁻¹ * Real.exp (u ^ 2 / 2))
        ((continuous_gk c u).measurable.comp (measurable_lastPart.div_const b)).aestronglyMeasurable
        (.of_forall fun y => ?_)
      rw [Function.comp_apply, Real.norm_of_nonneg (gk_pos c1 _ _).le]
      exact gk_le c1 _ _
    refine PiLp.ext fun s => ?_
    have e : (∫ y, gk c u (lastPart y / b) • y ∂ν.meas) s = ∫ y, gk c u (lastPart y / b) * y s ∂ν.meas := by
      have h := (EuclideanSpace.proj (𝕜 := ℝ) s).integral_comp_comm int
      simp only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul] at h
      exact h.symm
    rw [e]
    rcases s with i | i
    · exact (zero i).trans rfl
    · have l : ∫ y, gk c u (lastPart y / b) * y (.inr i) ∂ν.meas
          = ∫ y, gk c u (lastPart y / b) * lastPart y ∂ν.meas := by
        cases i
        rfl
      rw [l, integral_gk_lastPart b0 c1 line u, mul_assoc]
      rfl
  refine ⟨?_, ?_⟩
  · rw [condMean_axis ht hw hB hε q p qline pline axis _ (firstPart_withLast _ _), uw]
    refine row p B _ hB (sq1 _) pline fun i => ?_
    set c : ℝ := corrF (t * w * B) with hc
    classical
    set e : EuclideanSpace ℝ ι := WithLp.toLp 2 (Pi.single i 1) with he
    have coord : ∀ z : EuclideanSpace ℝ (ι ⊕ Unit), ⟪firstPart z, e⟫ = z (.inl i) := fun z => by
      rw [he, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same, one_mul]
        rfl
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj, zero_mul]
      · exact fun h => absurd (Finset.mem_univ i) h
    have iF : Integrable (fun z => ⟪firstPart z, e⟫) p.meas := by
      have a : Integrable (fun z : EuclideanSpace ℝ (ι ⊕ Unit) => z (.inl i)) p.meas :=
        (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl i)).integrable_comp (p.memLp_id.integrable one_le_two)
      exact a.congr (.of_forall fun z => (coord z).symm)
    have tot := integral_comp_mul_eq_zero (μ := p.meas) (T := lastPart) measurable_lastPart
      (φ := fun h => gk c u (h / B)) ((continuous_gk c u).measurable.comp (measurable_id.div_const B))
      (C := (√(1 - c ^ 2))⁻¹ * Real.exp (u ^ 2 / 2))
      (fun y => by
        rw [Real.norm_of_nonneg (gk_pos (sq1 _) _ _).le]
        exact gk_le (sq1 _) _ _)
      iF (hp.cond_mean e)
    refine (integral_congr_ae (.of_forall fun z => ?_)).trans tot
    change _ = gk c u (lastPart z / B) * ⟪firstPart z, e⟫
    rw [coord]
  · rw [condMean_axis ht hw hw hε q q qline qline axis _ (firstPart_withLast _ _), uw]
    have e2 : t * w * w = t * w ^ 2 := by ring
    rw [e2]
    refine row q w _ hw (sq1 _) qline fun i => ?_
    refine integral_eq_zero_of_ae ?_
    filter_upwards [axis] with y hy
    have z : y (.inl i) = 0 := congrArg (fun v : EuclideanSpace ℝ ι => v i) hy
    rw [z, mul_zero, Pi.zero_apply]

end SGF.StartText
