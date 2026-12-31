module

public import SinkhornGradientFlow.Independent.StartComparison
public import SinkhornGradientFlow.Independent.StartSpeed
public import SinkhornGradientFlow.Flow.Characteristic
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import TauCeti.MeasureTheory.Integral.Bochner.Lp

/-! # The approximate trajectory on the space of labels and its comparison with the flow (lines 17481 to 17500) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Classical

noncomputable section

namespace SGF.StartText

variable {ι : Type} [Fintype ι]

lemma measurable_of_edist_meas {α β : Type*} [MeasurableSpace α] [PseudoEMetricSpace β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] {f : α → β} (h : ∀ g, Measurable fun s => edist (f s) g) : Measurable f := by
  refine measurable_of_isOpen fun U hU => ?_
  set I := {p : β × ℝ≥0∞ | Metric.eball p.1 p.2 ⊆ U} with hI
  obtain ⟨S, Sc, hS⟩ := TopologicalSpace.isOpen_iUnion_countable (fun p : I => Metric.eball p.1.1 p.1.2)
    fun p => Metric.isOpen_eball
  have e : U = ⋃ p ∈ S, Metric.eball p.1.1 p.1.2 := by
    rw [hS]
    refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun p => p.2)
    obtain ⟨r, r0, hr⟩ := EMetric.isOpen_iff.1 hU x hx
    exact mem_iUnion.2 ⟨⟨(x, r), hr⟩, Metric.mem_eball_self r0⟩
  rw [e, preimage_iUnion₂]
  exact MeasurableSet.biUnion Sc fun p _ => h p.1.1 measurableSet_Iio

/-- a jointly measurable family gives a measurable curve in `L²(γ)` -/
lemma measurable_toLp_family {F : ℝ → ℝ → EuclideanSpace ℝ (ι ⊕ Unit)} (mF : Measurable (Function.uncurry F)) :
    StronglyMeasurable fun s => if h : MemLp (F s) 2 (gaussianReal 0 1) then h.toLp (F s) else 0 := by
  haveI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  letI : MeasurableSpace (Lp (EuclideanSpace ℝ (ι ⊕ Unit)) 2 (gaussianReal 0 1)) := borel _
  haveI : BorelSpace (Lp (EuclideanSpace ℝ (ι ⊕ Unit)) 2 (gaussianReal 0 1)) := ⟨rfl⟩
  refine Measurable.stronglyMeasurable ?_
  have mFs : ∀ s, Measurable (F s) := fun s => mF.comp (measurable_const.prodMk measurable_id)
  have mn : ∀ G : ℝ → ℝ → EuclideanSpace ℝ (ι ⊕ Unit), Measurable (Function.uncurry G) →
      Measurable fun s => eLpNorm (G s) 2 (gaussianReal 0 1) := fun G mG => by
    have mGs : ∀ s, Measurable (G s) := fun s => mG.comp (measurable_const.prodMk measurable_id)
    have e : (fun s => eLpNorm (G s) 2 (gaussianReal 0 1))
        = fun s => (∫⁻ x, ‖G s x‖ₑ ^ (2 : ℝ) ∂gaussianReal 0 1) ^ (1 / (2 : ℝ)) := funext fun s => by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (mGs s).aestronglyMeasurable,
        ENNReal.toReal_ofNat]
    rw [e]
    have m2 : Measurable fun z : ℝ × ℝ => ‖G z.1 z.2‖ₑ ^ (2 : ℝ) := (mG.eNorm).pow_const _
    exact (m2.lintegral_prod_right' (ν := gaussianReal 0 1)).pow_const _
  have S : MeasurableSet {s | MemLp (F s) 2 (gaussianReal 0 1)} := by
    have e : {s | MemLp (F s) 2 (gaussianReal 0 1)} = {s | eLpNorm (F s) 2 (gaussianReal 0 1) < ∞} := by
      ext s
      exact ⟨fun h => h.eLpNorm_lt_top, fun h => (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 h⟩
    rw [e]
    exact mn F mF measurableSet_Iio
  refine measurable_of_edist_meas fun g => ?_
  have e : (fun s => edist (if h : MemLp (F s) 2 (gaussianReal 0 1) then h.toLp (F s) else 0) g)
      = fun s => if MemLp (F s) 2 (gaussianReal 0 1) then
          eLpNorm (fun x => F s x - g x) 2 (gaussianReal 0 1) else edist 0 g := funext fun s => by
    by_cases h : MemLp (F s) 2 (gaussianReal 0 1)
    · rw [dite_eq_left h, ite_eq_left h, Lp.edist_def]
      exact eLpNorm_congr_ae (h.coeFn_toLp.sub (EventuallyEq.refl _ _))
    · rw [dite_eq_right h, ite_eq_right h]
  rw [e]
  refine Measurable.ite S (mn (fun s x => F s x - g x) ?_) measurable_const
  exact mF.sub ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)

/-- `y ↦ (y, 0)` -/
def inlL : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (ι ⊕ Unit) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => withLast y 0
      map_add' := fun x y => by
        ext (i | i) <;> simp [withLast, joinE]
      map_smul' := fun c y => by
        ext (i | i) <;> simp [withLast, joinE] }

lemma withLast_eq (y : EuclideanSpace ℝ ι) (h : ℝ) : withLast y h = inlL y + h • withLast (0 : EuclideanSpace ℝ ι) 1 := by
  change withLast y h = withLast y 0 + h • withLast (0 : EuclideanSpace ℝ ι) 1
  ext (i | i) <;> simp [withLast, joinE]

/-- the approximate trajectory as a curve on the space of labels, and the comparison with the flow -/
theorem exists_lift {B M : ℝ} {ε : Coeff} {p : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))} (hp : IsStronglyLogConcave 0.91 p)
    {w : ℝ → ℝ} (dw : ∀ τ, HasDerivAt w (deriv w τ) τ) (cdw : Continuous (deriv w)) (wb : ∀ τ, |w τ| ≤ B)
    {T τu : ℝ} {vh vh₁ : ℝ → ℝ → EuclideanSpace ℝ ι} {R : ℝ → ℝ} (path : IsApproxPath ε p w T vh vh₁ R)
    (R0 : ∀ s, 0 ≤ R s) (vb : ∀ τ ≤ T, ∀ u, ‖vh τ u‖ ≤ M)
    (iR : IntegrableOn (fun s => Real.exp ((0.91 : ℝ)⁻¹ * (T - s)) * R s) (Iic T))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → ℝ}
    (hU : MeasurePreserving U P (gaussianReal 0 1)) (τuT : τu ≤ T)
    {X : ℝ → Lp (EuclideanSpace ℝ (ι ⊕ Unit)) 2 P} (hX : IsScaledCurve ε p X τu T) :
    ∃ Y : ℝ → Lp (EuclideanSpace ℝ (ι ⊕ Unit)) 2 P,
      (∀ s ≤ T, Y s =ᵐ[P] fun ω => withLast (vh s (U ω)) (w s * U ω)) ∧
      ∀ τ ∈ Icc τu T, ‖X τ - Y τ‖ ≤ Real.exp ((0.91 : ℝ)⁻¹ * (τ - τu)) * ‖X τu - Y τu‖ +
        ∫ s in τu..τ, Real.exp ((0.91 : ℝ)⁻¹ * (τ - s)) * R s := by
  set Φ := fun s x => withLast (vh s x) (w s * x) with hΦ
  set Φ1 := fun s x => withLast (vh₁ s x) (deriv w s * x) with hΦ1
  have cw : Continuous w := continuous_iff_continuousAt.2 fun x => (dw x).continuousAt
  have mΦ : Measurable (Function.uncurry Φ) :=
    (continuous_withLast.measurable.comp
      (path.meas.prodMk ((cw.measurable.comp measurable_fst).mul measurable_snd)) :)
  have mΦ1 : Measurable (Function.uncurry Φ1) :=
    (continuous_withLast.measurable.comp
      (path.meas₁.prodMk ((cdw.measurable.comp measurable_fst).mul measurable_snd)) :)
  have mΦs : ∀ s, Measurable (Φ s) := fun s => mΦ.comp (measurable_const.prodMk measurable_id)
  have mΦ1s : ∀ s, Measurable (Φ1 s) := fun s => mΦ1.comp (measurable_const.prodMk measurable_id)
  have M0 : 0 ≤ M := (norm_nonneg _).trans (vb T le_rfl 0)
  have B0 : 0 ≤ B := (abs_nonneg _).trans (wb 0)
  set g := fun x : ℝ => M + B * ‖x‖ with hg
  have mg : MemLp g 2 (gaussianReal 0 1) :=
    (memLp_const M).add ((memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).norm.const_mul B)
  have nΦ : ∀ s ≤ T, ∀ x, ‖Φ s x‖ ≤ g x := fun s sT x => by
    have n : ‖Φ s x‖ ≤ ‖vh s x‖ + |w s * x| := by
      refine (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (abs_nonneg _))).1 ?_
      rw [hΦ, norm_parts_sq, firstPart_withLast, lastPart_withLast, ← sq_abs (w s * x)]
      have := mul_nonneg (norm_nonneg (vh s x)) (abs_nonneg (w s * x))
      linear_combination 2 * this
    refine n.trans (add_le_add (vb s sT x) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (wb s) (abs_nonneg _)
  have memΦ : ∀ s ≤ T, MemLp (Φ s) 2 (gaussianReal 0 1) := fun s sT =>
    mg.mono' (mΦs s).aestronglyMeasurable (.of_forall (nΦ s sT))
  set y := fun s => if h : MemLp (Φ s) 2 (gaussianReal 0 1) then h.toLp (Φ s) else 0 with hy
  set y1 := fun s => if h : MemLp (Φ1 s) 2 (gaussianReal 0 1) then h.toLp (Φ1 s) else 0 with hy1
  have ay : ∀ s ≤ T, y s =ᵐ[gaussianReal 0 1] Φ s := fun s sT => by
    simp only [hy]
    rw [dite_eq_left (memΦ s sT)]
    exact MemLp.coeFn_toLp _
  have ny : ∀ s ≤ T, ‖y s‖ ≤ (eLpNorm g 2 (gaussianReal 0 1)).toReal := fun s sT => by
    rw [Lp.norm_def]
    refine ENNReal.toReal_mono mg.eLpNorm_lt_top.ne ?_
    rw [eLpNorm_congr_ae (ay s sT)]
    refine eLpNorm_mono_ae (mΦs s).aestronglyMeasurable (.of_forall fun x => ?_)
    exact (nΦ s sT x).trans (le_abs_self _)
  -- the residual on the space of the line
  set Cp := √(∫ z, ‖z‖ ^ 2 ∂p.meas) with hCp
  set K := Cp + (eLpNorm g 2 (gaussianReal 0 1)).toReal with hK
  have nd : ∀ s ≤ T, ‖drift ε p (y s)‖ ≤ K := fun s sT => by
    have e : ∫ z, ‖z‖ ^ 2 ∂(lawOf (y s)).meas = ‖y s‖ ^ 2 := by
      have c2 : Continuous fun z : EuclideanSpace ℝ (ι ⊕ Unit) => ‖z‖ ^ 2 := continuous_norm.pow 2
      rw [lawOf_meas, integral_map (Lp.aestronglyMeasurable _).aemeasurable c2.aestronglyMeasurable,
        ← real_inner_self_eq_norm_sq (y s), L2.inner_def]
      exact integral_congr_ae (.of_forall fun x => (real_inner_self_eq_norm_sq _).symm)
    have h2 := norm_condMeanLp_le ε (lawOf (y s)) (y s)
    rw [e, Real.sqrt_sq (norm_nonneg _)] at h2
    refine (norm_sub_le _ _).trans (add_le_add (norm_condMeanLp_le ε p (y s)) (h2.trans (ny s sT)))
  have res : ∀ᵐ s : ℝ, s ≤ T → MemLp (Φ1 s) 2 (gaussianReal 0 1) ∧ ‖y1 s - ε.1 • drift ε p (y s)‖ ≤ R s := by
    filter_upwards [path.residual] with s hs sT
    have law : (lawOf (y s)).meas = (gaussianReal 0 1).map (Φ s) := by
      rw [lawOf_meas]
      exact Measure.map_congr (ay s sT)
    have h := hs sT (lawOf (y s)) law
    set F := fun x => Φ1 s x - ε.1 • (drift ε p (y s)) x with hF
    have eF : (fun u => withLast (vh₁ s u) (deriv w s * u) -
        ε.1 • velocity ε (lawOf (y s)) p (withLast (vh s u) (w s * u))) =ᵐ[gaussianReal 0 1] F := by
      filter_upwards [coeFn_drift ε p (y s), ay s sT] with x h1 h2
      simp only [hF]
      rw [h1, h2]
    rw [eLpNorm_congr_ae eF] at h
    have mF : MemLp F 2 (gaussianReal 0 1) :=
      (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (h.trans_lt ENNReal.ofReal_lt_top)
    have m1 : MemLp (Φ1 s) 2 (gaussianReal 0 1) := by
      have e : Φ1 s = F + ε.1 • ⇑(drift ε p (y s)) := by
        funext x
        simp only [hF, Pi.add_apply, Pi.smul_apply, sub_add_cancel]
      rw [e]
      exact mF.add ((Lp.memLp _).const_smul ε.1)
    refine ⟨m1, ?_⟩
    have e : y1 s - ε.1 • drift ε p (y s) =ᵐ[gaussianReal 0 1] F := by
      have e1 : y1 s =ᵐ[gaussianReal 0 1] Φ1 s := by
        simp only [hy1]
        rw [dite_eq_left m1]
        exact MemLp.coeFn_toLp _
      filter_upwards [Lp.coeFn_sub (y1 s) (ε.1 • drift ε p (y s)), Lp.coeFn_smul ε.1 (drift ε p (y s)), e1]
        with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3]
    rw [Lp.norm_def, eLpNorm_congr_ae e]
    exact ENNReal.toReal_le_of_le_ofReal (R0 s) h
  -- integrability
  have iRc : IntegrableOn R (Icc τu T) := by
    have h := IntegrableOn.continuousOn_mul (g := fun s => Real.exp (-((0.91 : ℝ)⁻¹ * (T - s))))
      (g' := fun s => Real.exp ((0.91 : ℝ)⁻¹ * (T - s)) * R s) (K := Icc τu T)
      (by fun_prop) (iR.mono_set Icc_subset_Iic_self) isCompact_Icc
    refine h.congr_fun (fun s _ => ?_) measurableSet_Icc
    dsimp only
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have my1 : StronglyMeasurable y1 := measurable_toLp_family mΦ1
  have iy1 : IntegrableOn y1 (Icc τu T) := by
    have ib : IntegrableOn (fun s => R s + ε.1 * K) (Icc τu T) :=
      iRc.add (integrableOn_const (by simp))
    refine ib.mono' my1.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Icc).2 (res.mono fun s hs m => ?_)
    have h := (hs m.2).2
    have n : ‖ε.1 • drift ε p (y s)‖ ≤ ε.1 * K := by
      rw [norm_smul, Real.norm_of_nonneg ε.2.le]
      exact mul_le_mul_of_nonneg_left (nd s m.2) ε.2.le
    have := norm_le_norm_add_norm_sub' (y1 s) (ε.1 • drift ε p (y s))
    linarith
  -- the primitive
  have prim : ∀ s ∈ Icc τu T, y s = y τu + ∫ r in τu..s, y1 r := by
    intro s hs
    have sub : Ioc τu s ⊆ Icc τu T := fun r hr => ⟨hr.1.le, hr.2.trans hs.2⟩
    have heq : ∀ᵐ r ∂volume.restrict (Ioc τu s), ⇑(y1 r) =ᵐ[gaussianReal 0 1] Φ1 r := by
      refine (ae_restrict_iff' measurableSet_Ioc).2 (res.mono fun r hr m => ?_)
      have m1 := (hr (m.2.trans hs.2)).1
      simp only [hy1]
      rw [dite_eq_left m1]
      exact MemLp.coeFn_toLp _
    have i : Integrable y1 (volume.restrict (Ioc τu s)) := iy1.mono_set sub
    have h := MeasureTheory.Integrable.coeFn_integral_Lp i (P := gaussianReal 0 1) (X := Φ1)
      mΦ1.aestronglyMeasurable heq
    rw [intervalIntegral.integral_of_le hs.1]
    refine Lp.ext ?_
    filter_upwards [h, Lp.coeFn_add (y τu) (∫ r in Ioc τu s, y1 r), ay s hs.2, ay τu τuT] with x h1 h2 h3 h4
    rw [h2, Pi.add_apply, h1, h3, h4, ← intervalIntegral.integral_of_le hs.1]
    have iv : IntervalIntegrable (fun r => vh₁ r x) volume τu s := (path.primitive τu s x hs.1 hs.2).1
    have iw : IntervalIntegrable (fun r => deriv w r * x) volume τu s :=
      (cdw.mul continuous_const).intervalIntegrable _ _
    have i1 : IntervalIntegrable (fun r => inlL (vh₁ r x)) volume τu s :=
      ⟨(inlL (ι := ι)).integrable_comp iv.1, (inlL (ι := ι)).integrable_comp iv.2⟩
    have i2 : IntervalIntegrable (fun r => (deriv w r * x) • withLast (0 : EuclideanSpace ℝ ι) 1) volume τu s :=
      ⟨iw.1.smul_const _, iw.2.smul_const _⟩
    have eint : ∫ r in τu..s, Φ1 r x = withLast (∫ r in τu..s, vh₁ r x) (∫ r in τu..s, deriv w r * x) := by
      simp only [hΦ1]
      simp_rw [withLast_eq (vh₁ _ x)]
      rw [intervalIntegral.integral_add i1 i2, inlL.intervalIntegral_comp_comm iv,
        intervalIntegral.integral_smul_const, ← withLast_eq]
    have ew : ∫ r in τu..s, deriv w r * x = w s * x - w τu * x := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => dw r)
        (cdw.intervalIntegrable _ _), sub_mul]
    rw [eint, ew]
    simp only [hΦ]
    rw [(path.primitive τu s x hs.1 hs.2).2]
    ext (i | i) <;> simp [withLast, joinE]
  -- on the space of labels
  set V := Lp.compMeasurePreservingₗᵢ ℝ (E := EuclideanSpace ℝ (ι ⊕ Unit)) (p := 2) U hU with hV
  set Y := fun s => V (y s) with hY
  set Y1 := fun s => V (y1 s) with hY1
  have aV : ∀ f : Lp (EuclideanSpace ℝ (ι ⊕ Unit)) 2 (gaussianReal 0 1), V f =ᵐ[P] fun ω => f (U ω) :=
    fun f => Lp.coeFn_compMeasurePreserving f hU
  have aY : ∀ s ≤ T, Y s =ᵐ[P] fun ω => Φ s (U ω) := fun s sT =>
    (aV (y s)).trans (hU.quasiMeasurePreserving.ae_eq_comp (ay s sT))
  have dY : ∀ s, drift ε p (Y s) = V (drift ε p (y s)) := by
    intro s
    have law : lawOf (Y s) = lawOf (y s) := by
      refine PTwo.ext_meas ?_
      rw [lawOf_meas, lawOf_meas, Measure.map_congr (aV (y s))]
      have h := Measure.map_map (μ := P) (g := ⇑(y s)) (f := U) (Lp.stronglyMeasurable _).measurable hU.measurable
      refine h.symm.trans ?_
      rw [hU.map_eq]
    refine Lp.ext ?_
    filter_upwards [coeFn_drift ε p (Y s), aV (y s), aV (drift ε p (y s)),
      hU.quasiMeasurePreserving.ae_eq_comp (coeFn_drift ε p (y s))] with ω h1 h2 h3 h4
    rw [h1, h3, law, h2]
    exact h4.symm
  have iY1 : IntervalIntegrable Y1 volume τu T := by
    have h : IntervalIntegrable y1 volume τu T := (intervalIntegrable_iff_integrableOn_Icc_of_le τuT).2 iy1
    exact ⟨V.toContinuousLinearMap.integrable_comp h.1, V.toContinuousLinearMap.integrable_comp h.2⟩
  have pY : ∀ τ ∈ Icc τu T, Y τ = Y τu + ∫ s in τu..τ, Y1 s := by
    intro τ hτ
    have h : IntervalIntegrable y1 volume τu τ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).2 (iy1.mono_set (Icc_subset_Icc le_rfl hτ.2))
    have c := V.toContinuousLinearMap.intervalIntegral_comp_comm h
    change V (y τ) = V (y τu) + ∫ s in τu..τ, V.toContinuousLinearMap (y1 s)
    rw [c, prim τ hτ, map_add]
    rfl
  have rY : ∀ᵐ s : ℝ, s ∈ Icc τu T → ‖Y1 s - ε.1 • drift ε p (Y s)‖ ≤ R s := by
    refine res.mono fun s hs m => ?_
    have e : Y1 s - ε.1 • drift ε p (Y s) = V (y1 s - ε.1 • drift ε p (y s)) := by
      rw [dY, map_sub, map_smul]
    rw [e, V.norm_map]
    exact (hs m.2).2
  refine ⟨Y, aY, ?_⟩
  exact approx_comparison (by norm_num) hp hX iY1 pY ((intervalIntegrable_iff_integrableOn_Icc_of_le τuT).2 iRc) rY

end SGF.StartText
