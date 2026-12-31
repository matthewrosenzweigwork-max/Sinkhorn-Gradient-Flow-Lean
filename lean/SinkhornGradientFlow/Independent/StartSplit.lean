module

public import SinkhornGradientFlow.Independent.StartRows
public import SinkhornGradientFlow.Independent.ArrayDensity

/-! # Densities with respect to `N(0, I_D) ⊗ N(0, B²)` and their conditional expectations (lines 17006 to 17023) -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.CodeArr
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.StartText

variable {ι : Type} [Fintype ι]

/-- `(y, h) ↦ (y, h)` as one vector -/
def Lm (w : EuclideanSpace ℝ ι × ℝ) : EuclideanSpace ℝ (ι ⊕ Unit) := withLast w.1 w.2

lemma preserving_Lm : MeasurePreserving (Lm : EuclideanSpace ℝ ι × ℝ → EuclideanSpace ℝ (ι ⊕ Unit)) := by
  have a : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ ι → ι → ℝ) := PiLp.volume_preserving_ofLp ι
  have c : MeasurePreserving (MeasurableEquiv.funUnique Unit ℝ).symm :=
    (volume_preserving_funUnique Unit ℝ).symm _
  have d := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : ι ⊕ Unit => ℝ)
  have f := PiLp.volume_preserving_toLp (ι ⊕ Unit)
  have g := (f.comp d).comp (a.prod c)
  have e : (Lm : EuclideanSpace ℝ ι × ℝ → EuclideanSpace ℝ (ι ⊕ Unit))
      = (WithLp.toLp 2 ∘ (MeasurableEquiv.sumPiEquivProdPi fun _ : ι ⊕ Unit => ℝ).symm) ∘
        Prod.map (WithLp.ofLp : EuclideanSpace ℝ ι → ι → ℝ) (MeasurableEquiv.funUnique Unit ℝ).symm := by
    funext w
    refine PiLp.ext fun s => ?_
    rcases s with s | u <;> rfl
  rw [e]
  exact g

lemma measurable_Lm : Measurable (Lm : EuclideanSpace ℝ ι × ℝ → EuclideanSpace ℝ (ι ⊕ Unit)) :=
  preserving_Lm.measurable

lemma Lm_split (z : EuclideanSpace ℝ (ι ⊕ Unit)) : Lm (firstPart z, lastPart z) = z := by
  refine PiLp.ext fun s => ?_
  rcases s with s | u <;> rfl

lemma measurable_firstPart : Measurable (firstPart : EuclideanSpace ℝ (ι ⊕ Unit) → EuclideanSpace ℝ ι) := by
  unfold firstPart
  fun_prop

/-- the reference measure `γ_D ⊗ N(0, B²)` on the product -/
def ref (ι : Type) [Fintype ι] (B : ℝ) : Measure (EuclideanSpace ℝ ι × ℝ) :=
  (stdGaussian (EuclideanSpace ℝ ι)).prod (lineGaussian B)

instance (B : ℝ) : IsProbabilityMeasure (lineGaussian B) := instIsProbabilityMeasureGaussianReal _ _

instance (B : ℝ) : IsProbabilityMeasure (ref ι B) := by
  unfold ref
  infer_instance

/-- a ratio `ρ` against `splitDensity`, as a measure on the product -/
def dens (B : ℝ) (ρ : EuclideanSpace ℝ ι × ℝ → ℝ) : Measure (EuclideanSpace ℝ ι × ℝ) :=
  (ref ι B).withDensity fun w => ENNReal.ofReal (ρ w)

lemma var_ne' {B : ℝ} (B0 : 0 < B) : (⟨B ^ 2, sq_nonneg B⟩ : ℝ≥0) ≠ 0 := fun h => by
  have := congrArg NNReal.toReal h
  change B ^ 2 = 0 at this
  exact (pow_ne_zero 2 B0.ne') this

/-- the law with density `r · splitDensity` is the image of `dens B (r ∘ Lm)` -/
lemma withDensity_split {B : ℝ} (B0 : 0 < B) {r : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ} (mr : Measurable r)
    (r0 : ∀ z, 0 ≤ r z) :
    volume.withDensity (fun z => ENNReal.ofReal (r z * splitDensity B z)) = (dens B (r ∘ Lm)).map Lm := by
  set q : EuclideanSpace ℝ ι × ℝ → ℝ≥0∞ := fun w =>
    ENNReal.ofReal (gaussDensity w.1) * gaussianPDF 0 ⟨B ^ 2, sq_nonneg B⟩ w.2 with hq
  have mg : Measurable fun x : EuclideanSpace ℝ ι => ENNReal.ofReal (gaussDensity x) :=
    (contDiff_gaussDensity (ι := ι)).continuous.measurable.ennreal_ofReal
  have mq : Measurable q := (mg.comp measurable_fst).mul ((measurable_gaussianPDF _ _).comp measurable_snd)
  have r1 : ref ι B = volume.withDensity q := by
    have v0 := var_ne' B0
    unfold ref lineGaussian
    rw [hq]
    generalize (⟨B ^ 2, sq_nonneg B⟩ : ℝ≥0) = v at v0 ⊢
    rw [stdGaussian_eq_gaussDensity, gaussianReal_of_var_ne_zero _ v0]
    exact prod_withDensity mg (measurable_gaussianPDF _ _)
  have m1 : Measurable fun w : EuclideanSpace ℝ ι × ℝ => ENNReal.ofReal ((r ∘ Lm) w) :=
    (mr.comp measurable_Lm).ennreal_ofReal
  rw [dens, r1, ← withDensity_mul _ mq m1]
  refine Measure.ext_of_lintegral _ fun g mg' => ?_
  have md : Measurable fun z => ENNReal.ofReal (r z * splitDensity B z) := by
    have s : Measurable fun z : EuclideanSpace ℝ (ι ⊕ Unit) => splitDensity B z := by
      unfold splitDensity
      exact ((contDiff_gaussDensity (ι := ι)).continuous.measurable.comp measurable_firstPart).mul
        ((measurable_gaussianPDFReal _ _).comp measurable_lastPart)
    exact (mr.mul s).ennreal_ofReal
  have mgL : Measurable fun w => g (Lm w) := mg'.comp measurable_Lm
  rw [lintegral_withDensity_eq_lintegral_mul _ md mg', lintegral_map mg' measurable_Lm,
    lintegral_withDensity_eq_lintegral_mul _ (mq.mul m1) mgL,
    ← preserving_Lm.lintegral_comp (md.mul mg')]
  refine lintegral_congr fun w => ?_
  simp only [Pi.mul_apply, Function.comp_apply]
  congr 1
  change ENNReal.ofReal (r (Lm w) * (gaussDensity w.1 * gaussianPDFReal 0 ⟨B ^ 2, sq_nonneg B⟩ w.2))
    = ENNReal.ofReal (gaussDensity w.1) * ENNReal.ofReal (gaussianPDFReal 0 ⟨B ^ 2, sq_nonneg B⟩ w.2)
      * ENNReal.ofReal (r (Lm w))
  rw [ENNReal.ofReal_mul (r0 _), ENNReal.ofReal_mul (gaussDensity_pos _).le, mul_comm]

lemma integrable_dens {B C : ℝ} {ρ : EuclideanSpace ℝ ι × ℝ → ℝ} (mρ : Measurable ρ) (ρ0 : ∀ w, 0 ≤ ρ w)
    (ρC : ∀ w, ρ w ≤ C) {F : EuclideanSpace ℝ ι × ℝ → ℝ} (iF : Integrable F (ref ι B)) :
    Integrable (fun w => ρ w * F w) (ref ι B) ∧ Integrable F (dens B ρ) := by
  have a : Integrable (fun w => ρ w * F w) (ref ι B) := by
    refine iF.bdd_mul (c := C) mρ.aestronglyMeasurable (.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (ρ0 w)]
    exact ρC w
  refine ⟨a, ?_⟩
  unfold dens
  rw [integrable_withDensity_iff mρ.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine a.congr (.of_forall fun w => ?_)
  change ρ w * F w = F w * (ENNReal.ofReal (ρ w)).toReal
  rw [ENNReal.toReal_ofReal (ρ0 w), mul_comm]

lemma integral_dens {B : ℝ} {ρ : EuclideanSpace ℝ ι × ℝ → ℝ} (mρ : Measurable ρ) (ρ0 : ∀ w, 0 ≤ ρ w)
    (F : EuclideanSpace ℝ ι × ℝ → ℝ) : ∫ w, F w ∂dens B ρ = ∫ w, ρ w * F w ∂ref ι B := by
  unfold dens
  rw [integral_withDensity_eq_integral_toReal_smul mρ.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun w => ?_)
  change (ENNReal.ofReal (ρ w)).toReal • F w = ρ w * F w
  rw [ENNReal.toReal_ofReal (ρ0 w), smul_eq_mul]

/-- **Fubini over a set of the last coordinate** -/
lemma setIntegral_dens {B C : ℝ} {ρ : EuclideanSpace ℝ ι × ℝ → ℝ} (mρ : Measurable ρ) (ρ0 : ∀ w, 0 ≤ ρ w)
    (ρC : ∀ w, ρ w ≤ C) {F : EuclideanSpace ℝ ι × ℝ → ℝ} (iF : Integrable F (ref ι B)) {S : Set ℝ}
    (mS : MeasurableSet S) :
    ∫ w in Prod.snd ⁻¹' S, F w ∂dens B ρ
      = ∫ h in S, (∫ y, ρ (y, h) * F (y, h) ∂stdGaussian (EuclideanSpace ℝ ι)) ∂lineGaussian B := by
  have m : MeasurableSet (Prod.snd ⁻¹' S : Set (EuclideanSpace ℝ ι × ℝ)) := measurable_snd mS
  rw [← integral_indicator m, integral_dens mρ ρ0, ← integral_indicator mS]
  have a := (integrable_dens mρ ρ0 ρC iF).1
  have i : Integrable (fun w => ρ w * (Prod.snd ⁻¹' S).indicator F w) (ref ι B) :=
    (a.indicator m).congr (.of_forall fun w => by
      dsimp only
      by_cases hw : w ∈ Prod.snd ⁻¹' S
      · rw [indicator_of_mem hw, indicator_of_mem hw]
      · rw [indicator_of_notMem hw, indicator_of_notMem hw, mul_zero])
  unfold ref at i ⊢
  rw [integral_prod_symm _ i]
  refine integral_congr_ae (.of_forall fun h => ?_)
  change (∫ y, ρ (y, h) * (Prod.snd ⁻¹' S).indicator F (y, h) ∂stdGaussian (EuclideanSpace ℝ ι))
    = S.indicator (fun h => ∫ y, ρ (y, h) * F (y, h) ∂stdGaussian (EuclideanSpace ℝ ι)) h
  by_cases hs : h ∈ S
  · rw [indicator_of_mem hs]
    refine integral_congr_ae (.of_forall fun y => ?_)
    change ρ (y, h) * (Prod.snd ⁻¹' S).indicator F (y, h) = ρ (y, h) * F (y, h)
    rw [indicator_of_mem (show (y, h) ∈ Prod.snd ⁻¹' S from hs)]
  · rw [indicator_of_notMem hs]
    refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
    change ρ (y, h) * (Prod.snd ⁻¹' S).indicator F (y, h) = 0
    rw [indicator_of_notMem (show (y, h) ∉ Prod.snd ⁻¹' S from hs), mul_zero]

/-- the integral of the image over a set of the last coordinate -/
lemma setIntegral_image {B : ℝ} {ρ : EuclideanSpace ℝ ι × ℝ → ℝ} {f : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ}
    (mf : AEStronglyMeasurable f ((dens B ρ).map Lm)) {S : Set ℝ} (mS : MeasurableSet S) :
    ∫ z in lastPart ⁻¹' S, f z ∂(dens B ρ).map Lm = ∫ w in Prod.snd ⁻¹' S, f (Lm w) ∂dens B ρ := by
  rw [setIntegral_map (measurable_lastPart mS) mf measurable_Lm.aemeasurable]
  rfl

/-- the marginal in the last coordinate is `N(0,B²)` if and only if the ratio has mass one on almost every fibre -/
lemma map_lastPart_image {B : ℝ} {ρ : EuclideanSpace ℝ ι × ℝ → ℝ} (mρ : Measurable ρ) :
    ((dens B ρ).map Lm).map lastPart = (lineGaussian B).withDensity fun h =>
      ∫⁻ y, ENNReal.ofReal (ρ (y, h)) ∂stdGaussian (EuclideanSpace ℝ ι) := by
  have m1 : Measurable fun w => ENNReal.ofReal (ρ w) := mρ.ennreal_ofReal
  have m2 : Measurable fun h => ∫⁻ y, ENNReal.ofReal (ρ (y, h)) ∂stdGaussian (EuclideanSpace ℝ ι) :=
    m1.lintegral_prod_left'
  rw [Measure.map_map measurable_lastPart measurable_Lm]
  change (dens B ρ).map Prod.snd = _
  refine Measure.ext_of_lintegral _ fun g mg => ?_
  have m3 : Measurable fun w : EuclideanSpace ℝ ι × ℝ => g w.2 := mg.comp measurable_snd
  unfold dens
  rw [lintegral_map mg measurable_snd, lintegral_withDensity_eq_lintegral_mul _ m1 m3,
    lintegral_withDensity_eq_lintegral_mul _ m2 mg]
  unfold ref
  rw [lintegral_prod_symm _ (m1.mul m3).aemeasurable]
  refine lintegral_congr fun h => ?_
  have m4 : Measurable fun y => ENNReal.ofReal (ρ (y, h)) := m1.comp measurable_prodMk_right
  change ∫⁻ y, ENNReal.ofReal (ρ (y, h)) * g h ∂stdGaussian (EuclideanSpace ℝ ι) = _
  rw [lintegral_mul_const _ m4]
  rfl

/-- **the conditional expectation given the last coordinate** of a density with mass one on the fibres -/
lemma condExp_image {B C : ℝ} {ρ : EuclideanSpace ℝ ι × ℝ → ℝ} (mρ : Measurable ρ) (ρ0 : ∀ w, 0 ≤ ρ w)
    (ρC : ∀ w, ρ w ≤ C) (mass : ∀ᵐ h ∂lineGaussian B, ∫ y, ρ (y, h) ∂stdGaussian (EuclideanSpace ℝ ι) = 1)
    [IsFiniteMeasure ((dens B ρ).map Lm)] {f : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ} (mf : Measurable f)
    (iF : Integrable (fun w => f (Lm w)) (ref ι B)) {g : ℝ → ℝ} (mg : Measurable g)
    (ig : Integrable (fun w : EuclideanSpace ℝ ι × ℝ => g w.2) (ref ι B))
    (eq : ∀ᵐ h ∂lineGaussian B, ∫ y, ρ (y, h) * f (Lm (y, h)) ∂stdGaussian (EuclideanSpace ℝ ι) = g h) :
    ((dens B ρ).map Lm)[f | MeasurableSpace.comap lastPart inferInstance] =ᵐ[(dens B ρ).map Lm]
      fun z => g (lastPart z) := by
  have mle := (measurable_lastPart (ι := ι)).comap_le
  have mgz : Measurable fun z : EuclideanSpace ℝ (ι ⊕ Unit) => g (lastPart z) := mg.comp measurable_lastPart
  have int : ∀ k : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ, Measurable k →
      Integrable (fun w => k (Lm w)) (ref ι B) → Integrable k ((dens B ρ).map Lm) := fun k mk ik => by
    rw [integrable_map_measure mk.aestronglyMeasurable measurable_Lm.aemeasurable]
    exact (integrable_dens mρ ρ0 ρC ik).2
  have i1 := int f mf iF
  have i2 := int _ mgz ig
  refine (ae_eq_condExp_of_forall_setIntegral_eq mle i1 (fun s _ _ => i2.integrableOn) (fun s hs _ => ?_) ?_).symm
  · obtain ⟨S, mS, rfl⟩ := hs
    rw [setIntegral_image mgz.aestronglyMeasurable mS, setIntegral_image mf.aestronglyMeasurable mS]
    change ∫ w in Prod.snd ⁻¹' S, g w.2 ∂dens B ρ = ∫ w in Prod.snd ⁻¹' S, f (Lm w) ∂dens B ρ
    rw [setIntegral_dens mρ ρ0 ρC ig mS, setIntegral_dens mρ ρ0 ρC iF mS]
    refine setIntegral_congr_ae mS ?_
    filter_upwards [mass, eq] with h h1 h2 _
    rw [h2]
    change ∫ y, ρ (y, h) * g h ∂stdGaussian (EuclideanSpace ℝ ι) = g h
    rw [integral_mul_const, h1, one_mul]
  · have a : Measurable[MeasurableSpace.comap (lastPart : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ) inferInstance]
        fun z : EuclideanSpace ℝ (ι ⊕ Unit) => g (lastPart z) := mg.comp (comap_measurable lastPart)
    exact a.stronglyMeasurable.aestronglyMeasurable

/-- the identity which defines the conditional expectation, read on the fibres -/
lemma ae_fibre_of_condExp {B C : ℝ} {ρ : EuclideanSpace ℝ ι × ℝ → ℝ} (mρ : Measurable ρ) (ρ0 : ∀ w, 0 ≤ ρ w)
    (ρC : ∀ w, ρ w ≤ C) [IsFiniteMeasure ((dens B ρ).map Lm)] {f : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ}
    (mf : Measurable f) (iF : Integrable (fun w => f (Lm w)) (ref ι B)) {c : ℝ}
    (mass : ∀ᵐ h ∂lineGaussian B, ∫ y, ρ (y, h) ∂stdGaussian (EuclideanSpace ℝ ι) = 1)
    (eq : ((dens B ρ).map Lm)[f | MeasurableSpace.comap lastPart inferInstance] =ᵐ[(dens B ρ).map Lm]
      fun _ => c) :
    ∀ᵐ h ∂lineGaussian B, ∫ y, ρ (y, h) * f (Lm (y, h)) ∂stdGaussian (EuclideanSpace ℝ ι) = c := by
  have mle := (measurable_lastPart (ι := ι)).comap_le
  have i1 : Integrable f ((dens B ρ).map Lm) := by
    rw [integrable_map_measure mf.aestronglyMeasurable measurable_Lm.aemeasurable]
    exact (integrable_dens mρ ρ0 ρC iF).2
  have a := (integrable_dens mρ ρ0 ρC iF).1
  have iI : Integrable (fun h => ∫ y, ρ (y, h) * f (Lm (y, h)) ∂stdGaussian (EuclideanSpace ℝ ι))
      (lineGaussian B) := a.integral_prod_right
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ (fun _ => c) iI (integrable_const c) fun S mS _ => ?_
  have s1 := setIntegral_condExp mle i1 (s := lastPart ⁻¹' S) ⟨S, mS, rfl⟩
  have s2 : ∫ z in lastPart ⁻¹' S, ((dens B ρ).map Lm)[f | MeasurableSpace.comap lastPart inferInstance] z
      ∂(dens B ρ).map Lm = ∫ _ in lastPart ⁻¹' S, c ∂(dens B ρ).map Lm :=
    integral_congr_ae (ae_restrict_of_ae eq)
  have s3 := s2.symm.trans s1
  rw [setIntegral_image aestronglyMeasurable_const mS, setIntegral_image mf.aestronglyMeasurable mS] at s3
  rw [setIntegral_dens mρ ρ0 ρC iF mS] at s3
  rw [← s3, setIntegral_dens mρ ρ0 ρC (integrable_const c) mS]
  refine setIntegral_congr_ae mS ?_
  filter_upwards [mass] with h h1 _
  rw [integral_mul_const, h1, one_mul]

end SGF.StartText
