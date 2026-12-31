module

public import SinkhornGradientFlow.DefsB.Rest4
public import SinkhornGradientFlow.Plans.BasePoint

/-! # Lemma `ng:lem:fast` (lines 16834 and 16883): the dual potentials under an isometry and on product laws -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.Fast

/-! ### an isometry -/

section isometry

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (R : V ≃ₗᵢ[ℝ] V)

/-- `B_{R q, R ν}(R x) = R B_{q,ν}(x)` -/
theorem condMean_isometry (ε : Coeff) {q ν q' ν' : PTwo V} (hq : q'.meas = q.meas.map R)
    (hν : ν'.meas = ν.meas.map R) (x : V) : condMean ε q' ν' (R x) = R (condMean ε q ν x) := by
  have : IsProbabilityMeasure q.meas := (q : ProbabilityMeasure V).2
  have : IsProbabilityMeasure ν.meas := (ν : ProbabilityMeasure V).2
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q ν
  have mR : Measurable R := R.continuous.measurable
  have mS : Measurable R.symm := R.symm.continuous.measurable
  set f' := fun z => f (R.symm z) with hf'
  set g' := fun z => g (R.symm z) with hg'
  have mf : Measurable f' := h.measurable_left.comp mS
  have mg : Measurable g' := h.measurable_right.comp mS
  have h' : IsDualPair ε q' ν' f' g' := by
    refine ⟨mf, mg, ?_⟩
    set k : V × V → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - f' z.1 - g' z.2) / ε.1)) with hk
    have mk : Measurable k := by
      simp only [hk]
      exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        ((((continuous_inner.measurable).sub (mf.comp measurable_fst)).sub (mg.comp measurable_snd)).div_const _))
    have mm : Measurable (Prod.map R R) := mR.prodMap mR
    have prod : q'.meas.prod ν'.meas = (q.meas.prod ν.meas).map (Prod.map R R) := by
      rw [hq, hν, Measure.map_prod_map _ _ mR mR]
    have comp : (fun z => k (Prod.map R R z))
        = fun z => ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - f z.1 - g z.2) / ε.1)) := by
      funext z
      simp only [hk, hf', hg', Prod.map_fst, Prod.map_snd, LinearIsometryEquiv.inner_map_map,
        LinearIsometryEquiv.symm_apply_apply]
    have e : (q'.meas.prod ν'.meas).withDensity k = ((q.meas.prod ν.meas).withDensity fun z =>
        ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - f z.1 - g z.2) / ε.1))).map (Prod.map R R) := by
      rw [prod, ← comp]
      refine Measure.ext fun s hs => ?_
      rw [Measure.map_apply mm hs, withDensity_apply _ hs, withDensity_apply _ (mm hs),
        setLIntegral_map hs mk mm]
    refine ⟨?_, ?_⟩
    · rw [e, Measure.fst, Measure.map_map measurable_fst mm,
        show Prod.fst ∘ Prod.map R R = R ∘ Prod.fst from rfl, ← Measure.map_map mR measurable_fst,
        ← Measure.fst, h.isCoupling.fst_eq, hq]
    · rw [e, Measure.snd, Measure.map_map measurable_snd mm,
        show Prod.snd ∘ Prod.map R R = R ∘ Prod.snd from rfl, ← Measure.map_map mR measurable_snd,
        ← Measure.snd, h.isCoupling.snd_eq, hν]
  rw [h'.condMean_eq, h.condMean_eq]
  unfold rowLaw
  rw [integral_tilted, integral_tilted]
  have Z : ∫ y, Real.exp ((⟪R x, y⟫ - g' y) / ε.1) ∂ν'.meas = ∫ y, Real.exp ((⟪x, y⟫ - g y) / ε.1) ∂ν.meas := by
    rw [hν, integral_map mR.aemeasurable (by fun_prop)]
    simp only [hg', LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.symm_apply_apply]
  rw [Z]
  have m : Measurable fun y => (Real.exp ((⟪R x, y⟫ - g' y) / ε.1)
      / ∫ y, Real.exp ((⟪x, y⟫ - g y) / ε.1) ∂ν.meas) • y := by fun_prop
  rw [hν, integral_map mR.aemeasurable m.aestronglyMeasurable]
  simp only [hg', LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.symm_apply_apply, ← map_smul]
  exact R.toLinearIsometry.integral_comp_comm _

/-- `V_{R q, R p}(R x) = R V_{q,p}(x)` -/
theorem velocity_isometry (ε : Coeff) {q p q' p' : PTwo V} (hq : q'.meas = q.meas.map R)
    (hp : p'.meas = p.meas.map R) (x : V) : velocity ε q' p' (R x) = R (velocity ε q p x) := by
  unfold velocity
  rw [condMean_isometry R ε hq hp, condMean_isometry R ε hq hq, map_sub]

end isometry

/-! ### product laws -/

section product

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def fstE (z : EuclideanSpace ℝ (ι ⊕ κ)) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => z (.inl i)

def sndE (z : EuclideanSpace ℝ (ι ⊕ κ)) : EuclideanSpace ℝ κ := WithLp.toLp 2 fun i => z (.inr i)

@[simp] lemma fstE_joinE (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) : fstE (joinE x y) = x := rfl

@[simp] lemma sndE_joinE (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) : sndE (joinE x y) = y := rfl

lemma inner_joinE (x x' : EuclideanSpace ℝ ι) (y y' : EuclideanSpace ℝ κ) :
    ⟪joinE x y, joinE x' y'⟫ = ⟪x, x'⟫ + ⟪y, y'⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_sum_type]
  rfl

lemma continuous_fstE : Continuous (fstE : EuclideanSpace ℝ (ι ⊕ κ) → _) := by unfold fstE; fun_prop

lemma continuous_sndE : Continuous (sndE : EuclideanSpace ℝ (ι ⊕ κ) → _) := by unfold sndE; fun_prop

lemma measurable_joinE' : Measurable fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ => joinE z.1 z.2 := by
  have : Continuous fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ => joinE z.1 z.2 := by
    unfold joinE
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    rcases i with i | i
    · exact (PiLp.continuous_apply 2 _ i).comp continuous_fst
    · exact (PiLp.continuous_apply 2 _ i).comp continuous_snd
  exact this.measurable

/-- **dual potentials add on product laws** -/
theorem isDualPair_prod (ε : Coeff) {q1 ν1 : PTwo (EuclideanSpace ℝ ι)} {q2 ν2 : PTwo (EuclideanSpace ℝ κ)}
    {q ν : PTwo (EuclideanSpace ℝ (ι ⊕ κ))} (hq : q.meas = prodLaw q1.meas q2.meas)
    (hν : ν.meas = prodLaw ν1.meas ν2.meas) {f1 g1 : EuclideanSpace ℝ ι → ℝ} {f2 g2 : EuclideanSpace ℝ κ → ℝ}
    (h1 : IsDualPair ε q1 ν1 f1 g1) (h2 : IsDualPair ε q2 ν2 f2 g2) :
    IsDualPair ε q ν (fun z => f1 (fstE z) + f2 (sndE z)) (fun z => g1 (fstE z) + g2 (sndE z)) := by
  have : IsProbabilityMeasure q1.meas := (q1 : ProbabilityMeasure (EuclideanSpace ℝ ι)).2
  have : IsProbabilityMeasure ν1.meas := (ν1 : ProbabilityMeasure (EuclideanSpace ℝ ι)).2
  have : IsProbabilityMeasure q2.meas := (q2 : ProbabilityMeasure (EuclideanSpace ℝ κ)).2
  have : IsProbabilityMeasure ν2.meas := (ν2 : ProbabilityMeasure (EuclideanSpace ℝ κ)).2
  have mf : Measurable fun z : EuclideanSpace ℝ (ι ⊕ κ) => f1 (fstE z) + f2 (sndE z) :=
    (h1.measurable_left.comp continuous_fstE.measurable).add (h2.measurable_left.comp continuous_sndE.measurable)
  have mg : Measurable fun z : EuclideanSpace ℝ (ι ⊕ κ) => g1 (fstE z) + g2 (sndE z) :=
    (h1.measurable_right.comp continuous_fstE.measurable).add (h2.measurable_right.comp continuous_sndE.measurable)
  refine ⟨mf, mg, ?_⟩
  set k1 : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - f1 z.1 - g1 z.2) / ε.1)) with hk1
  set k2 : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - f2 z.1 - g2 z.2) / ε.1)) with hk2
  set k : EuclideanSpace ℝ (ι ⊕ κ) × EuclideanSpace ℝ (ι ⊕ κ) → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - (f1 (fstE z.1) + f2 (sndE z.1))
      - (g1 (fstE z.2) + g2 (sndE z.2))) / ε.1)) with hk
  have mk1 : Measurable k1 := by
    simp only [hk1]
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (((continuous_inner.measurable.sub (h1.measurable_left.comp measurable_fst)).sub
        (h1.measurable_right.comp measurable_snd)).div_const _))
  have mk2 : Measurable k2 := by
    simp only [hk2]
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (((continuous_inner.measurable.sub (h2.measurable_left.comp measurable_fst)).sub
        (h2.measurable_right.comp measurable_snd)).div_const _))
  have mk : Measurable k := by
    simp only [hk]
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (((continuous_inner.measurable.sub (mf.comp measurable_fst)).sub (mg.comp measurable_snd)).div_const _))
  -- the shuffle of the four variables
  set Φ : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × (EuclideanSpace ℝ κ × EuclideanSpace ℝ κ)
      → EuclideanSpace ℝ (ι ⊕ κ) × EuclideanSpace ℝ (ι ⊕ κ) :=
    fun w => (joinE w.1.1 w.2.1, joinE w.1.2 w.2.2) with hΦ
  have mΦ : Measurable Φ := (measurable_joinE'.comp
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).prodMk
    (measurable_joinE'.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
  have prod : q.meas.prod ν.meas = ((q1.meas.prod ν1.meas).prod (q2.meas.prod ν2.meas)).map Φ := by
    rw [hq, hν]
    unfold prodLaw
    rw [Measure.map_prod_map _ _ measurable_joinE' measurable_joinE']
    have s := measurePreserving_prodProdProdComm q1.meas ν1.meas q2.meas ν2.meas
    rw [← s.map_eq, Measure.map_map (measurable_joinE'.prodMap measurable_joinE') s.measurable]
    congr 1
  have comp : (fun w => k (Φ w)) = fun w => k1 w.1 * k2 w.2 := by
    funext w
    simp only [hk, hk1, hk2, hΦ, fstE_joinE, sndE_joinE, inner_joinE]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  have e : (q.meas.prod ν.meas).withDensity k
      = (((q1.meas.prod ν1.meas).withDensity k1).prod ((q2.meas.prod ν2.meas).withDensity k2)).map Φ := by
    rw [prod_withDensity mk1 mk2, ← comp, prod]
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply mΦ hs, withDensity_apply _ hs, withDensity_apply _ (mΦ hs), setLIntegral_map hs mk mΦ]
  have c1 := h1.isCoupling
  have c2 := h2.isCoupling
  change IsCoupling ((q1.meas.prod ν1.meas).withDensity k1) q1.meas ν1.meas at c1
  change IsCoupling ((q2.meas.prod ν2.meas).withDensity k2) q2.meas ν2.meas at c2
  set π1 := (q1.meas.prod ν1.meas).withDensity k1 with hπ1
  set π2 := (q2.meas.prod ν2.meas).withDensity k2 with hπ2
  have p1 : IsProbabilityMeasure π1 := ⟨by rw [← Measure.fst_univ, c1.fst_eq, measure_univ]⟩
  have p2 : IsProbabilityMeasure π2 := ⟨by rw [← Measure.fst_univ, c2.fst_eq, measure_univ]⟩
  change IsCoupling ((q.meas.prod ν.meas).withDensity k) q.meas ν.meas
  refine ⟨?_, ?_⟩
  · rw [e, Measure.fst, Measure.map_map measurable_fst mΦ, hq]
    unfold prodLaw
    rw [← c1.fst_eq, ← c2.fst_eq, Measure.fst, Measure.fst, Measure.map_prod_map _ _ measurable_fst measurable_fst,
      Measure.map_map measurable_joinE' (measurable_fst.prodMap measurable_fst)]
    rfl
  · rw [e, Measure.snd, Measure.map_map measurable_snd mΦ, hν]
    unfold prodLaw
    rw [← c1.snd_eq, ← c2.snd_eq, Measure.snd, Measure.snd, Measure.map_prod_map _ _ measurable_snd measurable_snd,
      Measure.map_map measurable_joinE' (measurable_snd.prodMap measurable_snd)]
    rfl

/-- the mean of the product of two tilted rows -/
lemma integral_row_prod {ν1 : Measure (EuclideanSpace ℝ ι)} {ν2 : Measure (EuclideanSpace ℝ κ)}
    [IsProbabilityMeasure ν1] [IsProbabilityMeasure ν2] {φ1 : EuclideanSpace ℝ ι → ℝ}
    {φ2 : EuclideanSpace ℝ κ → ℝ} (m1 : Measurable φ1) (m2 : Measurable φ2)
    (i1 : Integrable (fun y => Real.exp (φ1 y)) ν1) (i2 : Integrable (fun y => Real.exp (φ2 y)) ν2)
    (j1 : Integrable (fun y => ‖y‖ * Real.exp (φ1 y)) ν1) (j2 : Integrable (fun y => ‖y‖ * Real.exp (φ2 y)) ν2) :
    ∫ y, y ∂((prodLaw ν1 ν2).tilted fun y => φ1 (fstE y) + φ2 (sndE y))
      = joinE (∫ y, y ∂(ν1.tilted φ1)) (∫ y, y ∂(ν2.tilted φ2)) := by
  set Z1 := ∫ y, Real.exp (φ1 y) ∂ν1 with hZ1
  set Z2 := ∫ y, Real.exp (φ2 y) ∂ν2 with hZ2
  have Z1p : 0 < Z1 := integral_exp_pos i1
  have Z2p : 0 < Z2 := integral_exp_pos i2
  have mφ : Measurable fun y : EuclideanSpace ℝ (ι ⊕ κ) => φ1 (fstE y) + φ2 (sndE y) :=
    (m1.comp continuous_fstE.measurable).add (m2.comp continuous_sndE.measurable)
  have mJ := measurable_joinE' (ι := ι) (κ := κ)
  have Z : ∫ y, Real.exp (φ1 (fstE y) + φ2 (sndE y)) ∂(prodLaw ν1 ν2) = Z1 * Z2 := by
    unfold prodLaw
    rw [integral_map mJ.aemeasurable (show AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (ι ⊕ κ) => Real.exp (φ1 (fstE y) + φ2 (sndE y))) _ from mφ.exp.aestronglyMeasurable)]
    simp only [fstE_joinE, sndE_joinE, Real.exp_add]
    exact integral_prod_mul (fun y => Real.exp (φ1 y)) fun y => Real.exp (φ2 y)
  -- integrability of the two vector integrands
  have v1 : Integrable (fun y => Real.exp (φ1 y) • y) ν1 := by
    refine j1.mono' (m1.exp.smul measurable_id).aestronglyMeasurable (.of_forall fun y => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
  have v2 : Integrable (fun y => Real.exp (φ2 y) • y) ν2 := by
    refine j2.mono' (m2.exp.smul measurable_id).aestronglyMeasurable (.of_forall fun y => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
  have big : Integrable (fun y => (Real.exp (φ1 (fstE y) + φ2 (sndE y)) / (Z1 * Z2)) • y) (prodLaw ν1 ν2) := by
    unfold prodLaw
    refine (integrable_map_measure (show AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (ι ⊕ κ) => (Real.exp (φ1 (fstE y) + φ2 (sndE y)) / (Z1 * Z2)) • y) _ from
        ((mφ.exp.div_const _).smul measurable_id).aestronglyMeasurable) mJ.aemeasurable).2 ?_
    have a : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ =>
        (‖z.1‖ * Real.exp (φ1 z.1)) * Real.exp (φ2 z.2)) (ν1.prod ν2) := j1.mul_prod i2
    have b : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ =>
        Real.exp (φ1 z.1) * (‖z.2‖ * Real.exp (φ2 z.2))) (ν1.prod ν2) := i1.mul_prod j2
    refine ((a.add b).div_const (Z1 * Z2)).mono'
      (((mφ.exp.div_const _).smul measurable_id).comp mJ).aestronglyMeasurable (.of_forall fun z => ?_)
    simp only [Function.comp_apply, fstE_joinE, sndE_joinE, Pi.add_apply]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (mul_pos Z1p Z2p).le), div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (mul_pos Z1p Z2p).le
    have n : ‖joinE z.1 z.2‖ ≤ ‖z.1‖ + ‖z.2‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [← real_inner_self_eq_norm_sq, inner_joinE, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      nlinarith [mul_nonneg (norm_nonneg z.1) (norm_nonneg z.2)]
    rw [Real.exp_add]
    have := mul_le_mul_of_nonneg_left n (mul_pos (Real.exp_pos (φ1 z.1)) (Real.exp_pos (φ2 z.2))).le
    refine this.trans_eq ?_
    ring
  rw [integral_tilted, Z]
  have t1 : ∫ y, y ∂(ν1.tilted φ1) = Z1⁻¹ • ∫ y, Real.exp (φ1 y) • y ∂ν1 := by
    rw [integral_tilted, ← integral_smul]
    exact integral_congr_ae (.of_forall fun y => by simp only [smul_smul, ← hZ1, div_eq_inv_mul])
  have t2 : ∫ y, y ∂(ν2.tilted φ2) = Z2⁻¹ • ∫ y, Real.exp (φ2 y) • y ∂ν2 := by
    rw [integral_tilted, ← integral_smul]
    exact integral_congr_ae (.of_forall fun y => by simp only [smul_smul, ← hZ2, div_eq_inv_mul])
  refine PiLp.ext fun s => ?_
  have coord := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ⊕ κ => ℝ) s).integral_comp_comm big
  simp only [PiLp.proj_apply] at coord
  rw [← coord]
  unfold prodLaw
  rw [integral_map mJ.aemeasurable]
  swap
  · exact ((PiLp.continuous_apply 2 _ s).measurable.comp
      ((mφ.exp.div_const _).smul measurable_id)).aestronglyMeasurable
  rcases s with i | i
  · have c := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) i).integral_comp_comm v1
    simp only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul] at c
    change _ = (∫ y, y ∂(ν1.tilted φ1)) i
    rw [t1, PiLp.smul_apply, smul_eq_mul, ← c]
    have split : ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ,
        (Real.exp (φ1 z.1) * z.1 i) * Real.exp (φ2 z.2) ∂(ν1.prod ν2) = (∫ y, Real.exp (φ1 y) * y i ∂ν1) * Z2 :=
      integral_prod_mul (fun y => Real.exp (φ1 y) * y i) fun y => Real.exp (φ2 y)
    calc _ = ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ,
          (Z1 * Z2)⁻¹ * ((Real.exp (φ1 z.1) * z.1 i) * Real.exp (φ2 z.2)) ∂(ν1.prod ν2) := by
          refine integral_congr_ae (.of_forall fun z => ?_)
          change (Real.exp (φ1 z.1 + φ2 z.2) / (Z1 * Z2)) * z.1 i = _
          rw [Real.exp_add]; ring
      _ = _ := by rw [integral_const_mul, split]; field_simp
  · have c := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : κ => ℝ) i).integral_comp_comm v2
    simp only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul] at c
    change _ = (∫ y, y ∂(ν2.tilted φ2)) i
    rw [t2, PiLp.smul_apply, smul_eq_mul, ← c]
    have split : ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ,
        Real.exp (φ1 z.1) * (Real.exp (φ2 z.2) * z.2 i) ∂(ν1.prod ν2) = Z1 * ∫ y, Real.exp (φ2 y) * y i ∂ν2 :=
      integral_prod_mul (fun y => Real.exp (φ1 y)) fun y => Real.exp (φ2 y) * y i
    calc _ = ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ,
          (Z1 * Z2)⁻¹ * (Real.exp (φ1 z.1) * (Real.exp (φ2 z.2) * z.2 i)) ∂(ν1.prod ν2) := by
          refine integral_congr_ae (.of_forall fun z => ?_)
          change (Real.exp (φ1 z.1 + φ2 z.2) / (Z1 * Z2)) * z.2 i = _
          rw [Real.exp_add]; ring
      _ = _ := by rw [integral_const_mul, split]; field_simp

/-- **`B` on product laws is the pair of the `B`'s** -/
theorem condMean_prod (ε : Coeff) {q1 ν1 : PTwo (EuclideanSpace ℝ ι)} {q2 ν2 : PTwo (EuclideanSpace ℝ κ)}
    {q ν : PTwo (EuclideanSpace ℝ (ι ⊕ κ))} (hq : q.meas = prodLaw q1.meas q2.meas)
    (hν : ν.meas = prodLaw ν1.meas ν2.meas) (m1 : HasGaussianMoment ν1.meas ∨ ν1 = q1)
    (m2 : HasGaussianMoment ν2.meas ∨ ν2 = q2) (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    condMean ε q ν (joinE x y) = joinE (condMean ε q1 ν1 x) (condMean ε q2 ν2 y) := by
  have : IsProbabilityMeasure ν1.meas := (ν1 : ProbabilityMeasure (EuclideanSpace ℝ ι)).2
  have : IsProbabilityMeasure ν2.meas := (ν2 : ProbabilityMeasure (EuclideanSpace ℝ κ)).2
  obtain ⟨f1, g1, h1⟩ := exists_isDualPair ε q1 ν1
  obtain ⟨f2, g2, h2⟩ := exists_isDualPair ε q2 ν2
  have h := isDualPair_prod ε hq hν h1 h2
  rw [h.condMean_eq, h1.condMean_eq, h2.condMean_eq]
  unfold rowLaw
  have e : (fun z => (⟪joinE x y, z⟫ - (g1 (fstE z) + g2 (sndE z))) / ε.1)
      = fun z => (⟪x, fstE z⟫ - g1 (fstE z)) / ε.1 + (⟪y, sndE z⟫ - g2 (sndE z)) / ε.1 := by
    funext z
    have : ⟪joinE x y, z⟫ = ⟪x, fstE z⟫ + ⟪y, sndE z⟫ := by
      rw [← inner_joinE]
      congr 1
      exact PiLp.ext fun s => by rcases s with s | s <;> rfl
    rw [this]; ring
  rw [e, hν]
  have r1 := h1.rowFinite m1 x
  have r2 := h2.rowFinite m2 y
  have mm1 : Measurable fun z => (⟪x, z⟫ - g1 z) / ε.1 :=
    ((by fun_prop : Measurable fun z : EuclideanSpace ℝ ι => ⟪x, z⟫).sub h1.measurable_right).div_const _
  have mm2 : Measurable fun z => (⟪y, z⟫ - g2 z) / ε.1 :=
    ((by fun_prop : Measurable fun z : EuclideanSpace ℝ κ => ⟪y, z⟫).sub h2.measurable_right).div_const _
  have key := integral_row_prod (ν1 := ν1.meas) (ν2 := ν2.meas) (φ1 := fun z => (⟪x, z⟫ - g1 z) / ε.1)
    (φ2 := fun z => (⟪y, z⟫ - g2 z) / ε.1) mm1 mm2 r1.1 r2.1 r1.2 r2.2
  exact key

end product

end SGF.Fast
