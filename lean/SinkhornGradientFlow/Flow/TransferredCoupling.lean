module
public import SinkhornGradientFlow.DefsB.Rest2
import SinkhornGradientFlow.Plans.DualPair
import SinkhornGradientFlow.Flow.Realize

/-! # The transferred coupling

Manuscript, lines 2455–2475, in the proof of (Acont): two optimal quadratic couplings carry the entropic plan of `q, ν` to a coupling of `q', ν'` whose
relative entropy is not larger. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace unitInterval BoundedContinuousFunction
noncomputable section
namespace SGF.CoverText
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- the relative entropy of a law with a density that is a function of `S` -/
theorem klDiv_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {l : Measure α} [IsFiniteMeasure l] {S : α → β} (hS : Measurable S)
    {D : β → ℝ≥0∞} (hD : Measurable D) [IsFiniteMeasure (l.withDensity (D ∘ S))] [IsFiniteMeasure ((l.map S).withDensity D)] :
    InformationTheory.klDiv (l.withDensity (D ∘ S)) l = InformationTheory.klDiv ((l.map S).withDensity D) (l.map S) := by
  rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac (withDensity_absolutelyContinuous _ _),
    InformationTheory.klDiv_eq_lintegral_klFun_of_ac (withDensity_absolutelyContinuous _ _)]
  have a : ∫⁻ x, ENNReal.ofReal (InformationTheory.klFun ((l.withDensity (D ∘ S)).rnDeriv l x).toReal) ∂l =
      ∫⁻ x, ENNReal.ofReal (InformationTheory.klFun (D (S x)).toReal) ∂l :=
    lintegral_congr_ae ((Measure.rnDeriv_withDensity l (hD.comp hS)).mono fun x hx => by simp only [hx, Function.comp_apply])
  have b : ∫⁻ y, ENNReal.ofReal (InformationTheory.klFun (((l.map S).withDensity D).rnDeriv (l.map S) y).toReal) ∂(l.map S) =
      ∫⁻ y, ENNReal.ofReal (InformationTheory.klFun (D y).toReal) ∂(l.map S) :=
    lintegral_congr_ae ((Measure.rnDeriv_withDensity (l.map S) hD).mono fun x hx => by simp only [hx])
  have m : Measurable fun y => ENNReal.ofReal (InformationTheory.klFun (D y).toReal) := (InformationTheory.measurable_klFun.comp hD.ennreal_toReal).ennreal_ofReal
  rw [a, b, lintegral_map m hS]

section marginals
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {K : α × β → ℝ≥0∞}

theorem setLIntegral_fst (hK : Measurable K) {A : Set α} (hA : MeasurableSet A) :
    ((μ.prod ν).withDensity K).map Prod.fst A = ∫⁻ x in A, ∫⁻ y, K (x, y) ∂ν ∂μ := by
  rw [Measure.map_apply measurable_fst hA, withDensity_apply _ (measurable_fst hA), ← prod_univ, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ hK.aemeasurable]

theorem setLIntegral_snd (hK : Measurable K) {A : Set β} (hA : MeasurableSet A) :
    ((μ.prod ν).withDensity K).map Prod.snd A = ∫⁻ y in A, ∫⁻ x, K (x, y) ∂μ ∂ν := by
  rw [Measure.map_apply measurable_snd hA, withDensity_apply _ (measurable_snd hA), ← univ_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod_symm' _ hK]

/-- the first marginal of `K (μ ⊗ ν)` is `μ` exactly if the integrals of `K` over the second variable are one -/
theorem map_fst_eq_iff (hK : Measurable K) : ((μ.prod ν).withDensity K).map Prod.fst = μ ↔ ∀ᵐ x ∂μ, ∫⁻ y, K (x, y) ∂ν = 1 := by
  refine ⟨fun h => ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hK.lintegral_prod_right' measurable_const fun A hA _ => ?_, fun h => ?_⟩
  · rw [← setLIntegral_fst hK hA, h, setLIntegral_const, one_mul]
  · ext A hA
    rw [setLIntegral_fst hK hA, lintegral_congr_ae (ae_restrict_of_ae h), setLIntegral_const, one_mul]

theorem map_snd_eq_iff (hK : Measurable K) : ((μ.prod ν).withDensity K).map Prod.snd = ν ↔ ∀ᵐ y ∂ν, ∫⁻ x, K (x, y) ∂μ = 1 := by
  refine ⟨fun h => ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hK.lintegral_prod_left' measurable_const fun A hA _ => ?_, fun h => ?_⟩
  · rw [← setLIntegral_snd hK hA, h, setLIntegral_const, one_mul]
  · ext A hA
    rw [setLIntegral_snd hK hA, lintegral_congr_ae (ae_restrict_of_ae h), setLIntegral_const, one_mul]

end marginals

/-- **l. 2455-2475**: the transferred coupling in the proof of (Acont) -/
theorem transferred_coupling (ε : Coeff) (q ν q' ν' : PTwo V) : ∃ π : Measure ((V × V) × (V × V)),
    π.map (fun z => (z.1.1, z.2.1)) = optimalPlan ε q ν ∧
    IsCoupling (π.map fun z => (z.1.2, z.2.2)) q'.meas ν'.meas ∧
    ∫ z, ‖z.1.1 - z.1.2‖ ^ 2 ∂π = dist q q' ^ 2 ∧ ∫ z, ‖z.2.1 - z.2.2‖ ^ 2 ∂π = dist ν ν' ^ 2 ∧
    InformationTheory.klDiv (π.map fun z => (z.1.2, z.2.2)) (q'.meas.prod ν'.meas) ≤
      InformationTheory.klDiv (optimalPlan ε q ν) (q.meas.prod ν.meas) := by
  obtain ⟨g₁, c₁, e₁⟩ := (dist_sq_isLeast q q').1
  obtain ⟨g₂, c₂, e₂⟩ := (dist_sq_isLeast ν ν').1
  have i₁ := c₁.isProbabilityMeasure
  have i₂ := c₂.isProbabilityMeasure
  obtain ⟨f, g, hd⟩ := exists_isDualPair ε q ν
  set D : V × V → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - f z.1 - g z.2) / ε.1)) with hD
  have mD : Measurable D := hd.measurable_density.ennreal_ofReal
  have eP : optimalPlan ε q ν = (q.meas.prod ν.meas).withDensity D := hd.optimalPlan_eq
  have cP : IsCoupling ((q.meas.prod ν.meas).withDensity D) q.meas ν.meas := hd.isCoupling
  have iP := cP.isProbabilityMeasure
  set S : (V × V) × (V × V) → V × V := fun z => (z.1.1, z.2.1) with hS
  set T : (V × V) × (V × V) → V × V := fun z => (z.1.2, z.2.2) with hT
  have mS : Measurable S := by fun_prop
  have mT : Measurable T := by fun_prop
  have eS : (g₁.prod g₂).map S = q.meas.prod ν.meas := by
    rw [← c₁.fst_eq, ← c₂.fst_eq]; exact (Measure.map_prod_map g₁ g₂ measurable_fst measurable_fst).symm
  have eT : (g₁.prod g₂).map T = q'.meas.prod ν'.meas := by
    rw [← c₁.snd_eq, ← c₂.snd_eq]; exact (Measure.map_prod_map g₁ g₂ measurable_snd measurable_snd).symm
  set π := (g₁.prod g₂).withDensity (D ∘ S) with hπ
  have pS : π.map S = (q.meas.prod ν.meas).withDensity D := by
    ext A hA
    rw [Measure.map_apply mS hA, hπ, withDensity_apply _ (mS hA), withDensity_apply _ hA, ← eS, setLIntegral_map hA mD mS]
    rfl
  -- both optimal couplings are preserved, since the conditional means of the density are one
  have m1 := (map_fst_eq_iff mD).1 cP.fst_eq
  have m2 := (map_snd_eq_iff mD).1 cP.snd_eq
  have p1 : π.map Prod.fst = g₁ := by
    refine (map_fst_eq_iff (mD.comp mS)).2 ?_
    rw [← c₁.fst_eq] at m1
    refine (ae_of_ae_map measurable_fst.aemeasurable m1).mono fun x hx => ?_
    rw [← hx, ← c₂.fst_eq]
    exact (lintegral_map (f := fun y => D (x.1, y)) (mD.comp measurable_prodMk_left) measurable_fst).symm
  have p2 : π.map Prod.snd = g₂ := by
    refine (map_snd_eq_iff (mD.comp mS)).2 ?_
    rw [← c₂.fst_eq] at m2
    refine (ae_of_ae_map measurable_fst.aemeasurable m2).mono fun y hy => ?_
    rw [← hy, ← c₁.fst_eq]
    exact (lintegral_map (f := fun x => D (x, y.1)) (mD.comp measurable_prodMk_right) measurable_fst).symm
  -- the quadratic costs
  have cost : ∀ (G : Measure (V × V)) (d : ℝ), 0 ≤ d → ENNReal.ofReal (d ^ 2) = ∫⁻ z, ‖z.1 - z.2‖ₑ ^ 2 ∂G → ∫ z, ‖z.1 - z.2‖ ^ 2 ∂G = d ^ 2 := by
    intro G d hd0 h
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => by positivity) (by fun_prop), ← ENNReal.toReal_ofReal (sq_nonneg d), h]
    exact congrArg _ (lintegral_congr fun z => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm])
  have iπ : IsProbabilityMeasure π := ⟨by rw [← preimage_univ (f := S), ← Measure.map_apply mS .univ, pS, measure_univ]⟩
  refine ⟨π, pS.trans eP.symm, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [Measure.fst, Measure.map_map measurable_fst mT, ← c₁.snd_eq, ← p1, Measure.snd, Measure.map_map measurable_snd measurable_fst]; rfl
  · rw [Measure.snd, Measure.map_map measurable_snd mT, ← c₂.snd_eq, ← p2, Measure.snd, Measure.map_map measurable_snd measurable_snd]; rfl
  · rw [← cost g₁ _ dist_nonneg e₁, ← p1, integral_map measurable_fst.aemeasurable (by fun_prop)]
  · rw [← cost g₂ _ dist_nonneg e₂, ← p2, integral_map measurable_snd.aemeasurable (by fun_prop)]
  · have k := InformationTheory.klDiv_map_le π (g₁.prod g₂) mT
    rw [eT] at k
    refine k.trans_eq ?_
    have : IsFiniteMeasure (((g₁.prod g₂).map S).withDensity D) := by rw [eS]; infer_instance
    rw [hπ, klDiv_withDensity_comp mS mD, eS, eP]

end SGF.CoverText
