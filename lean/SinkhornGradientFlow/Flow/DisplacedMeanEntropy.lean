module
public import SinkhornGradientFlow.Flow.DisplacedCurvature
import SinkhornGradientFlow.Nested.LabelPlans
import SinkhornGradientFlow.Nested.DisplacedPlan
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-! # The conditional means of a trial plan and of a displaced optimal plan

Manuscript, lines 5395–5406: the entropy of the trial plan `(1 + δ r) π` relative to the optimal plan of the displaced marginals, lifted to the labels,
bounds the distance of the conditional means of `Y + δ J(Y)` given `X`, with the constant `4/m`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

omit [BorelSpace V] in
/-- a kernel read through a map, over the image measure -/
theorem map_compProd_comap {μ : Measure V} [IsFiniteMeasure μ] {η : Kernel V V} [IsFiniteKernel η] {φ : V → V} (hφ : Measurable φ) :
    (μ ⊗ₘ η.comap φ hφ).map (Prod.map φ id) = μ.map φ ⊗ₘ η := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hm : Measurable (Prod.map φ (id : V → V)) := hφ.prodMap measurable_id
  rw [lintegral_map hF hm, Measure.lintegral_compProd (f := fun a => F (Prod.map φ id a)) (hF.comp hm), Measure.lintegral_compProd hF, lintegral_map hF.lintegral_kernel_prod_right' hφ]
  rfl

/-- **l. 5395–5406**, the first inequality of the display: `r` is bounded with vanishing conditional means, `(1+δr)π` is the trial plan, and `π' δ` is the
optimal plan of the displaced marginals lifted to the labels -/
theorem conditional_mean_entropy {ε : Coeff} {p : PTwo V} {m L : ℝ} (hm : 0 < m) (hmL : m < L) (hp : p ∈ targetClass ⊤ m L) {H J : V → V}
    (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J) {f g : V → ℝ} (hfg : IsDualPair ε p p f g)
    {r : V × V → ℝ} (hr : Measurable r) {R : ℝ} (hR : ∀ z, |r z| ≤ R) (hr1 : ∀ᵐ x ∂p.meas, ∫ y, r (x, y) ∂(rowLaw ε p g x) = 0)
    (hr2 : ∀ᵐ y ∂p.meas, ∫ x, r (x, y) ∂(rowLaw ε p f y) = 0) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, |δ| < δ₀ → ∀ q ν : PTwo V, q.meas = p.meas.map (fun x => x + δ • H x) → ν.meas = p.meas.map (fun y => y + δ • J y) →
      ∀ ϖ : Measure (V × V), IsCoupling ϖ p.meas p.meas → (ϖ.map fun z => (z.1 + δ • H z.1, z.2 + δ • J z.2)) = optimalPlan ε q ν →
        ∫⁻ x, ENNReal.ofReal (‖(∫ y, (1 + δ * r (x, y)) • (y + δ • J y) ∂(rowLaw ε p g x)) - condMean ε q ν (x + δ • H x)‖ ^ 2) ∂p.meas ≤
          ENNReal.ofReal (4 / m) * klDiv ((optimalPlan ε p p).withDensity fun z => ENNReal.ofReal (1 + δ * r z)) ϖ := by
  have _ := hmL
  have _ := hr2
  obtain ⟨U, hU⟩ := exists_isPotential hm hp
  obtain ⟨δ₁, hδ₁, hrow⟩ := displaced_rows hm hU hJ hJc
  obtain ⟨δ₂, hδ₂, hemb⟩ := measurableEmbedding_displacement hH hHc
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR 0)
  refine ⟨min δ₁ (min δ₂ (1 / (R + 1))), lt_min hδ₁ (lt_min hδ₂ (by positivity)), fun δ hδ q ν hq hν ϖ hϖ hmap => ?_⟩
  have hd1 : |δ| < δ₁ := hδ.trans_le (min_le_left _ _)
  have hd2 : |δ| < δ₂ := hδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hd3 : |δ| * (R + 1) < 1 := by
    have : |δ| < 1 / (R + 1) := hδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rwa [lt_div_iff₀ (by positivity)] at this
  have hrδ : ∀ z, |δ * r z| ≤ 1 := fun z => by
    rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left (hR z) (abs_nonneg δ), abs_nonneg δ]
  have hpos : ∀ z, 0 ≤ 1 + δ * r z := fun z => by linarith [(abs_le.1 (hrδ z)).1]
  -- the maps
  set φ : V → V := fun x => x + δ • H x with hφ
  set ψ : V → V := fun y => y + δ • J y with hψ
  have mφ : Measurable φ := by have := hH.continuous; fun_prop
  have mψ : Measurable ψ := by have := hJ.continuous; fun_prop
  have eφ : MeasurableEmbedding φ := hemb δ hd2
  -- the kernels of the trial plan
  have hslc := hU.isStronglyLogConcave
  set κ : Kernel V V := rowKernel ε p hfg.measurable_right with hκ
  have pκ : ∀ x, IsProbabilityMeasure (κ x) := fun x => hfg.isProbabilityMeasure_rowLaw_cross hslc hm x
  set w : V → V → ℝ≥0∞ := fun x y => ENNReal.ofReal (1 + δ * r (x, y)) with hw
  have mw : Measurable (Function.uncurry w) := by
    have : Function.uncurry w = fun z : V × V => ENNReal.ofReal (1 + δ * r z) := rfl
    rw [this]; fun_prop
  have : IsFiniteKernel (κ.withDensity w) := Kernel.isFiniteKernel_withDensity_of_bounded κ (B := 2) (by simp) fun x y => by
    rw [hw, ← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (hrδ (x, y))).2])
  have hμ : ((optimalPlan ε p p).withDensity fun z => ENNReal.ofReal (1 + δ * r z)) = p.meas ⊗ₘ κ.withDensity w := by
    rw [hfg.optimalPlan_eq_compProd, Measure.compProd_withDensity mw]
  -- the lifted plan, with the second variable displaced
  obtain ⟨f', g', h'⟩ := exists_isDualPair ε q ν
  set η : Kernel V V := rowKernel ε ν h'.measurable_right with hη
  have : IsProbabilityMeasure ϖ := hϖ.isProbabilityMeasure
  have mψ' : Measurable (Prod.map (id : V → V) ψ) := measurable_id.prodMap mψ
  have hlift : ϖ.map (Prod.map id ψ) = p.meas ⊗ₘ η.comap φ mφ := by
    have eE : MeasurableEmbedding (Prod.map φ (id : V → V)) := eφ.prodMap MeasurableEmbedding.id
    have h1 : (ϖ.map (Prod.map id ψ)).map (Prod.map φ id) = (p.meas ⊗ₘ η.comap φ mφ).map (Prod.map φ id) := by
      rw [map_compProd_comap mφ, ← hq, ← h'.optimalPlan_eq_compProd, ← hmap, Measure.map_map eE.measurable mψ']
      rfl
    rw [← eE.comap_map (ϖ.map (Prod.map id ψ)), h1, eE.comap_map]
  -- the entropy inequality
  have hent : ∫⁻ x, klDiv (((κ.withDensity w).map ψ) x) (η.comap φ mφ x) ∂p.meas ≤
      klDiv ((optimalPlan ε p p).withDensity fun z => ENNReal.ofReal (1 + δ * r z)) ϖ := by
    rw [← klDiv_compProd_right, Measure.compProd_map mψ, ← hμ, ← hlift]
    have : IsFiniteMeasure ((optimalPlan ε p p).withDensity fun z => ENNReal.ofReal (1 + δ * r z)) := by rw [hμ]; infer_instance
    exact klDiv_map_le _ _ mψ'
  refine le_trans ?_ (mul_le_mul_right hent _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hr1] with x hx
  -- the pointwise inequality
  have mrx : Measurable fun y => r (x, y) := hr.comp measurable_prodMk_left
  have mwx : Measurable (w x) := by fun_prop
  have irx : Integrable (fun y => r (x, y)) (κ x) := (integrable_const R).mono' mrx.aestronglyMeasurable (ae_of_all _ fun y => hR _)
  have h1 : (κ.withDensity w) x = (κ x).withDensity (w x) := Kernel.withDensity_apply κ mw x
  have h2 : ((κ.withDensity w).map ψ) x = ((κ x).withDensity (w x)).map ψ := by rw [Kernel.map_apply _ mψ, h1]
  have hx' : ∫ y, r (x, y) ∂(κ x) = 0 := hx
  have i1 : Integrable (fun y => 1 + δ * r (x, y)) (κ x) := (integrable_const 1).add (irx.const_mul δ)
  have p1 : IsProbabilityMeasure ((κ x).withDensity (w x)) := ⟨by
    rw [withDensity_apply _ .univ, setLIntegral_univ]
    refine (ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun y => hpos (x, y))).symm.trans ?_
    rw [integral_add (integrable_const 1) (irx.const_mul δ), integral_const_mul, hx']
    simp⟩
  have p2 : IsProbabilityMeasure (((κ x).withDensity (w x)).map ψ) := ⟨by rw [Measure.map_apply mψ .univ, preimage_univ, measure_univ]⟩
  obtain ⟨W, hW, hW2⟩ := hrow δ hd1 ν hν ε q f' g' h' (φ x)
  have h3 : η.comap φ mφ x = volume.tilted fun y => -W y := by rw [Kernel.comap_apply, ← hW2]; rfl
  have h4 := half_mul_norm_mean_sub_sq_le_klDiv hW (half_pos hm) (((κ x).withDensity (w x)).map ψ)
  have h5 : ∫ y, y ∂(((κ x).withDensity (w x)).map ψ) = ∫ y, (1 + δ * r (x, y)) • (y + δ • J y) ∂(rowLaw ε p g x) := by
    rw [integral_map mψ.aemeasurable (by fun_prop), integral_withDensity_eq_integral_toReal_smul mwx (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hw]
    rw [ENNReal.toReal_ofReal (hpos (x, y))]
  rw [h2, h3]
  rw [h5, ← hW2, ← h'.condMean_eq, hW2] at h4
  refine le_trans (le_of_eq ?_) (mul_le_mul_right h4 _)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp; ring
end SGF.Lin
