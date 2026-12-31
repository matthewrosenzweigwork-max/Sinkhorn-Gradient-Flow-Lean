module
public import SinkhornGradientFlow.Plans.ConditionalMeanSpec
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! # N127, l. 5279–5285 and 5381–5382: plans of the displaced marginals, lifted to the labels, and their conditional means -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
set_option linter.unusedSectionVars false
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ε : Coeff} {p : PTwo V} {H J : V → V}

theorem measurableEmbedding_displacement (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, |δ| < δ₀ → MeasurableEmbedding fun x => x + δ • H x := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hHc hH (by simp)
  refine ⟨1 / (K + 1), by positivity, fun δ hδ => ?_⟩
  have hc := hH.continuous
  refine Continuous.measurableEmbedding (by fun_prop) fun x y hxy => ?_
  have h1 : x - y = δ • (H y - H x) := by
    have : x + δ • H x = y + δ • H y := hxy
    rw [smul_sub, sub_eq_sub_iff_add_eq_add, this, add_comm]
  have h2 : ‖x - y‖ ≤ |δ| * (K * ‖x - y‖) := by
    conv_lhs => rw [h1, norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [norm_sub_rev x y]; exact hK.norm_sub_le y x
  rw [lt_div_iff₀ (by positivity)] at hδ
  by_contra hne
  have h3 : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  nlinarith [abs_nonneg δ]

/-- relative entropy does not change under a measurable embedding -/
theorem klDiv_map_embedding {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Nonempty α] {f : α → β} (hf : MeasurableEmbedding f)
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    InformationTheory.klDiv (μ.map f) (ν.map f) = InformationTheory.klDiv μ ν := by
  refine le_antisymm (InformationTheory.klDiv_map_le _ _ hf.measurable) ?_
  obtain ⟨g, hg, hgf⟩ := hf.exists_measurable_extend measurable_id fun _ => inferInstance
  have e : ∀ ρ : Measure α, (ρ.map f).map g = ρ := fun ρ => by rw [Measure.map_map hg hf.measurable, hgf, Measure.map_id]
  calc InformationTheory.klDiv μ ν = InformationTheory.klDiv ((μ.map f).map g) ((ν.map f).map g) := by rw [e, e]
    _ ≤ _ := InformationTheory.klDiv_map_le _ _ hg

theorem exists_lift {φ ψ : V → V} (hφ : MeasurableEmbedding φ) (hψ : MeasurableEmbedding ψ) {q ν : PTwo V} (hq : q.meas = p.meas.map φ)
    (hν : ν.meas = p.meas.map ψ) :
    MeasurableEmbedding (fun z : V × V => (φ z.1, ψ z.2)) ∧
      (∀ ϖ : Measure (V × V), IsCoupling ϖ p.meas p.meas ↔ IsCoupling (ϖ.map fun z => (φ z.1, ψ z.2)) q.meas ν.meas) ∧
      ∀ γ : Measure (V × V), IsCoupling γ q.meas ν.meas → ∃ ϖ : Measure (V × V), (ϖ.map fun z => (φ z.1, ψ z.2)) = γ := by
  have hΦ : MeasurableEmbedding (fun z : V × V => (φ z.1, ψ z.2)) := hφ.prodMap hψ
  have e1 : ∀ ϖ : Measure (V × V), (ϖ.map fun z => (φ z.1, ψ z.2)).map Prod.fst = (ϖ.map Prod.fst).map φ := fun ϖ => by
    rw [Measure.map_map measurable_fst hΦ.measurable, Measure.map_map hφ.measurable measurable_fst]; rfl
  have e2 : ∀ ϖ : Measure (V × V), (ϖ.map fun z => (φ z.1, ψ z.2)).map Prod.snd = (ϖ.map Prod.snd).map ψ := fun ϖ => by
    rw [Measure.map_map measurable_snd hΦ.measurable, Measure.map_map hψ.measurable measurable_snd]; rfl
  have inj : ∀ {f : V → V}, MeasurableEmbedding f → ∀ {a b : Measure V}, a.map f = b.map f → a = b := fun hf a b h => by
    rw [← hf.comap_map a, h, hf.comap_map]
  refine ⟨hΦ, fun ϖ => ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩, fun γ hγ => ⟨γ.comap fun z => (φ z.1, ψ z.2), ?_⟩⟩
  · rw [Measure.fst, e1, hq]; exact congrArg (Measure.map φ) h.fst_eq
  · rw [Measure.snd, e2, hν]; exact congrArg (Measure.map ψ) h.snd_eq
  · refine inj hφ ?_
    rw [← hq, ← h.fst_eq]; exact (e1 ϖ).symm
  · refine inj hψ ?_
    rw [← hν, ← h.snd_eq]; exact (e2 ϖ).symm
  · rw [hΦ.map_comap]
    refine Measure.restrict_eq_self_of_ae_mem ?_
    have a1 : ∀ᵐ z ∂γ, z.1 ∈ range φ := by
      have h1 : ∀ᵐ x ∂γ.map Prod.fst, x ∈ range φ := by
        have : γ.map Prod.fst = q.meas := hγ.fst_eq
        rw [this, hq]; exact (ae_map_iff hφ.measurable.aemeasurable hφ.measurableSet_range).2 (ae_of_all _ fun x => mem_range_self x)
      exact ae_of_ae_map measurable_fst.aemeasurable h1
    have a2 : ∀ᵐ z ∂γ, z.2 ∈ range ψ := by
      have h1 : ∀ᵐ x ∂γ.map Prod.snd, x ∈ range ψ := by
        have : γ.map Prod.snd = ν.meas := hγ.snd_eq
        rw [this, hν]; exact (ae_map_iff hψ.measurable.aemeasurable hψ.measurableSet_range).2 (ae_of_all _ fun x => mem_range_self x)
      exact ae_of_ae_map measurable_snd.aemeasurable h1
    filter_upwards [a1, a2] with z ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨(x, y), Prod.ext hx hy⟩

/-- **the object `T_δ` of (conditional-derivative)**, l. 5279–5285 and 5381–5382. For small `δ` every coupling of the displaced marginals
is lifted to the labels in exactly one way, with the same relative entropy with respect to the product; and the conditional mean of
`Y + δJ(Y)` under the lifted optimal plan given `X` is `B_{q_δ,ν_δ}(X + δH(X))` -/
theorem displaced_condMean (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, |δ| < δ₀ → ∀ q ν : PTwo V, q.meas = p.meas.map (fun x => x + δ • H x) →
      ν.meas = p.meas.map (fun y => y + δ • J y) →
      (∀ ϖ : Measure (V × V), IsCoupling ϖ p.meas p.meas →
        IsCoupling (ϖ.map fun z => (z.1 + δ • H z.1, z.2 + δ • J z.2)) q.meas ν.meas ∧
        InformationTheory.klDiv (ϖ.map fun z => (z.1 + δ • H z.1, z.2 + δ • J z.2)) (q.meas.prod ν.meas) = InformationTheory.klDiv ϖ (p.meas.prod p.meas)) ∧
      (∀ γ : Measure (V × V), IsCoupling γ q.meas ν.meas →
        ∃! ϖ : Measure (V × V), IsCoupling ϖ p.meas p.meas ∧ (ϖ.map fun z => (z.1 + δ • H z.1, z.2 + δ • J z.2)) = γ) ∧
      ∀ ϖ : Measure (V × V), IsCoupling ϖ p.meas p.meas → (ϖ.map fun z => (z.1 + δ • H z.1, z.2 + δ • J z.2)) = optimalPlan ε q ν →
        ϖ[fun z => z.2 + δ • J z.2 | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[ϖ] fun z => condMean ε q ν (z.1 + δ • H z.1) := by
  obtain ⟨δ₁, h1, D₁⟩ := measurableEmbedding_displacement hH hHc
  obtain ⟨δ₂, h2, D₂⟩ := measurableEmbedding_displacement hJ hJc
  refine ⟨min δ₁ δ₂, lt_min h1 h2, fun δ hδ q ν hq hν => ?_⟩
  have hφ := D₁ δ (hδ.trans_le (min_le_left _ _))
  have hψ := D₂ δ (hδ.trans_le (min_le_right _ _))
  obtain ⟨hΦ, hc, hl⟩ := exists_lift hφ hψ hq hν
  refine ⟨fun ϖ hϖ => ⟨(hc ϖ).1 hϖ, ?_⟩, fun γ hγ => ?_, fun ϖ hϖ hm => ?_⟩
  · have := hϖ.isProbabilityMeasure
    have e : q.meas.prod ν.meas = (p.meas.prod p.meas).map fun z => (z.1 + δ • H z.1, z.2 + δ • J z.2) := by
      rw [hq, hν]; exact Measure.map_prod_map _ _ hφ.measurable hψ.measurable
    rw [e]; exact klDiv_map_embedding hΦ _ _
  · obtain ⟨ϖ, h⟩ := hl γ hγ
    refine ⟨ϖ, ⟨(hc ϖ).2 (h ▸ hγ), h⟩, fun ϖ' h' => ?_⟩
    rw [← hΦ.comap_map ϖ', h'.2, ← h, hΦ.comap_map]
  · have := hϖ.isProbabilityMeasure
    set Φ : V × V → V × V := fun z => (z.1 + δ • H z.1, z.2 + δ • J z.2) with hΦd
    have hB := measurable_condMean ε q ν
    have hs : Integrable (Prod.snd : V × V → V) (optimalPlan ε q ν) := by
      have h3 := ν.integrable_id
      have h4 : (optimalPlan ε q ν).map Prod.snd = ν.meas := (isCoupling_optimalPlan ε q ν).snd_eq
      rw [← h4] at h3
      exact h3.comp_measurable measurable_snd
    have hf : Integrable (fun z : V × V => condMean ε q ν z.1) (optimalPlan ε q ν) := by
      have h3 := integrable_condMean ε q ν
      have h4 : (optimalPlan ε q ν).map Prod.fst = q.meas := (isCoupling_optimalPlan ε q ν).fst_eq
      rw [← h4] at h3
      exact h3.comp_measurable measurable_fst
    have hle : MeasurableSpace.comap (Prod.fst : V × V → V) inferInstance ≤ (inferInstance : MeasurableSpace (V × V)) := measurable_fst.comap_le
    have hs' : Integrable (fun z => z.2 + δ • J z.2) ϖ := by
      rw [← hm] at hs; exact (hΦ.integrable_map_iff (f := Φ)).1 hs
    have hf' : Integrable (fun z => condMean ε q ν (z.1 + δ • H z.1)) ϖ := by
      rw [← hm] at hf; exact (hΦ.integrable_map_iff (f := Φ)).1 hf
    refine (ae_eq_condExp_of_forall_setIntegral_eq hle hs' (fun s _ _ => hf'.integrableOn) ?_ ?_).symm
    · rintro _ ⟨A, hA, rfl⟩ -
      have hA' : MeasurableSet ((fun x => x + δ • H x) '' A) := hφ.measurableSet_image.2 hA
      have e : (Prod.fst ⁻¹' A : Set (V × V)) = Φ ⁻¹' (Prod.fst ⁻¹' ((fun x => x + δ • H x) '' A)) := by
        ext z; simp only [mem_preimage, hΦd, hφ.injective.mem_set_image]
      have hc' : MeasurableSet[MeasurableSpace.comap Prod.fst inferInstance] (Prod.fst ⁻¹' ((fun x => x + δ • H x) '' A) : Set (V × V)) := ⟨_, hA', rfl⟩
      have h5 := setIntegral_condExp hle hs hc'
      rw [setIntegral_congr_ae (g := fun z => condMean ε q ν z.1) (hle _ hc') ((condExp_snd_optimalPlan ε q ν).mono fun z hz _ => hz), ← hm,
        hΦ.setIntegral_map, hΦ.setIntegral_map] at h5
      rw [e]; exact h5
    · exact ((hB.comp hφ.measurable).comp (comap_measurable _)).aestronglyMeasurable

end SGF
