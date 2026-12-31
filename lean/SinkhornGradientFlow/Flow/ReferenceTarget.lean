module
public import SinkhornGradientFlow.Flow.JointReference
public import SinkhornGradientFlow.Independent.EndSetup
import SinkhornGradientFlow.Independent.FastTarget
import SinkhornGradientFlow.Flow.EndNodes

/-! # The product reference target `p_t⁰` of the final assembly, l. 18380

The joint target and `p_{1,t} ⊗ p_{2,t} ⊗ N(0,B²)` have a common Gaussian moment and equal low moments. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.EndText

theorem isGaussian_lineGaussian (B : ℝ) : IsGaussian (lineGaussian B) := isGaussian_gaussianReal 0 _

section density
variable {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] {r₁ : EuclideanSpace ℝ ι₁ → ℝ} {r₂ : EuclideanSpace ℝ ι₂ → ℝ} {B : ℝ}
  {μ₁ : Measure (EuclideanSpace ℝ ι₁)} {μ₂ : Measure (EuclideanSpace ℝ ι₂)}

theorem measurable_base (m1 : Measurable r₁) (m2 : Measurable r₂) : Measurable (Target.base r₁ r₂ B) :=
  ((m1.comp (Target.L1 (σ₁ := ι₁) (σ₂ := ι₂)).continuous.measurable).mul
    (m2.comp (Target.L2 (σ₁ := ι₁) (σ₂ := ι₂)).continuous.measurable)).mul
      ((measurable_gaussianPDFReal _ _).comp (Target.L3 (σ₁ := ι₁) (σ₂ := ι₂)).continuous.measurable)

theorem hasDensity_tripleLaw (B0 : 0 < B) (m1 : Measurable r₁) (m2 : Measurable r₂) (p1 : ∀ x, 0 < r₁ x) (p2 : ∀ y, 0 < r₂ y)
    (h1 : HasDensity μ₁ r₁) (h2 : HasDensity μ₂ r₂) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    HasDensity (tripleLaw μ₁ μ₂ (lineGaussian B)) (Target.base r₁ r₂ B) := by
  have h := Target.density_map B0 m1 m2 p1 p2 h1 h2 (fun _ => 1) measurable_const fun _ => zero_le_one
  simp only [ENNReal.ofReal_one, withDensity_const, one_smul, one_mul] at h
  exact h

end density

variable {J e e' : ℕ} [NeZero J]

/-- the reference target with its Gaussian moment, and the equality of the low moments -/
theorem Setup.exists_reference (D : Setup J e e') : ∃ a C₁ : ℝ, 0 < a ∧ ∀ t ∈ Ioo 0 D.t₁,
    HasGaussianMoment (D.p₁ t).meas ∧ HasGaussianMoment (D.p₂ t).meas ∧
    ∃ p₀ : PTwo (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')), p₀.meas = tripleLaw (D.p₁ t).meas (D.p₂ t).meas (lineGaussian D.B) ∧
      GaussianMomentLE a C₁ p₀.meas ∧ GaussianMomentLE a C₁ (D.p t).meas ∧
      (∀ α, Finsupp.degree α ≤ 48 → rawMoment (D.p t).meas α = rawMoment p₀.meas α) ∧
      ∀ α : ((Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e')) →₀ ℕ, Finsupp.degree α ≤ 47 → ∀ f : ℝ → ℝ, Measurable f → (∃ K, ∀ h, |f h| ≤ K) →
        ∫ z, monomialAt α (blocks z) * f (lastCoord z) ∂(D.p t).meas = ∫ z, monomialAt α (blocks z) * f (lastCoord z) ∂p₀.meas := by
  obtain ⟨a₁, A₁, ha₁, H₁⟩ := Fast.target_moments D.block₁
  obtain ⟨a₂, A₂, ha₂, H₂⟩ := Fast.target_moments D.block₂
  have := isGaussian_lineGaussian D.B
  obtain ⟨a₃, ha₃, i₃⟩ := IsGaussian.exists_integrable_exp_sq (lineGaussian D.B)
  set a := min a₁ (min a₂ a₃) with ha
  set A₃ := ∫ y, Real.exp (a₃ * ‖y‖ ^ 2) ∂lineGaussian D.B
  set M := max 1 (D.Ck' 0)
  have ha0 : 0 < a := lt_min ha₁ (lt_min ha₂ ha₃)
  have g3 : GaussianMomentLE a₃ A₃ (lineGaussian D.B) := by
    rw [GaussianMomentLE, ofReal_integral_eq_lintegral_ofReal i₃ (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  have hA₃ : 0 ≤ A₃ := integral_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨a, M * (|A₁| * |A₂| * A₃), ha0, fun t ht => ?_⟩
  have pr₁ := (D.p₁ t : ProbabilityMeasure (Blk J e)).2
  have pr₂ := (D.p₂ t : ProbabilityMeasure (Blk J e')).2
  have g1 : GaussianMomentLE a₁ A₁ (D.p₁ t).meas := by
    rw [GaussianMomentLE, ← ofReal_integral_eq_lintegral_ofReal (H₁ t ht).1 (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (H₁ t ht).2.1
  have g2 : GaussianMomentLE a₂ A₂ (D.p₂ t).meas := by
    rw [GaussianMomentLE, ← ofReal_integral_eq_lintegral_ofReal (H₂ t ht).1 (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (H₂ t ht).2.1
  have pL : IsProbabilityMeasure ((lineGaussian D.B).map lastIso) :=
    (Measure.isProbabilityMeasure_map_iff lastIso.continuous.measurable.aemeasurable).2 inferInstance
  have g0 : GaussianMomentLE a (|A₁| * |A₂| * A₃) (tripleLaw (D.p₁ t).meas (D.p₂ t).meas (lineGaussian D.B)) := by
    rw [tripleLaw_eq]
    exact ((g1.mono (min_le_left _ _) (le_abs_self _)).prodLaw (abs_nonneg _) (g2.mono ((min_le_right _ _).trans (min_le_left _ _)) (le_abs_self _))).prodLaw
      (by positivity) ((g3.mono ((min_le_right _ _).trans (min_le_right _ _)) le_rfl).map_isometry lastIso)
  have pT : IsProbabilityMeasure (tripleLaw (D.p₁ t).meas (D.p₂ t).meas (lineGaussian D.B)) := by rw [tripleLaw_eq]; infer_instance
  have hmem : MemLp (fun x => x) 2 (tripleLaw (D.p₁ t).meas (D.p₂ t).meas (lineGaussian D.B)) := by
    rw [tripleLaw_eq]
    refine memLp_two_of_prodLaw (memLp_two_of_prodLaw (D.p₁ t).memLp_id (D.p₂ t).memLp_id) ?_
    refine (memLp_map_measure_iff (g := fun x => x) aestronglyMeasurable_id lastIso.continuous.measurable.aemeasurable).2 ?_
    exact (IsGaussian.memLp_two_id (μ := lineGaussian D.B)).mono lastIso.continuous.aestronglyMeasurable (ae_of_all _ fun x => (lastIso.norm_map x).le)
  obtain ⟨p₀, hp₀⟩ := exists_law_of_memLp hmem
  have hT := D.target t ht
  have m1 : Measurable (D.r₁ t) := (continuousOn_univ.1 (D.block₁.analytic t ht).continuousOn).measurable
  have m2 : Measurable (D.r₂ t) := (continuousOn_univ.1 (D.block₂.analytic t ht).continuousOn).measurable
  have hb0 : ∀ z, 0 < Target.base (D.r₁ t) (D.r₂ t) D.B z := fun z =>
    mul_pos (mul_pos (D.block₁.pos t ht _) (D.block₂.pos t ht _)) (gaussianPDFReal_pos _ _ _ (Target.var_ne D.pair.pos))
  have hd : HasDensity p₀.meas (Target.base (D.r₁ t) (D.r₂ t) D.B) := by
    rw [hp₀]
    exact hasDensity_tripleLaw D.pair.pos m1 m2 (D.block₁.pos t ht) (D.block₂.pos t ht) (D.block₁.density t ht) (D.block₂.density t ht)
  have hbm : Measurable (Target.base (D.r₁ t) (D.r₂ t) D.B) := measurable_base m1 m2
  have hint : ∀ F : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') → ℝ, ∫ z, F z ∂p₀.meas = ∫ z, F z * Target.base (D.r₁ t) (D.r₂ t) D.B z := fun F => by
    rw [show p₀.meas = _ from hd, integral_withDensity_eq_integral_toReal_smul hbm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [ENNReal.toReal_ofReal (hb0 z).le, smul_eq_mul]
    ring
  refine ⟨g1.hasGaussianMoment ha₁, g2.hasGaussianMoment ha₂, p₀, hp₀, ?_, ?_, fun α hα => ?_, fun α hα f hf hK => ?_⟩
  · rw [hp₀]; exact g0.mono le_rfl (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
  · have hle : (D.p t).meas ≤ ENNReal.ofReal M • p₀.meas := by
      have e2 : ENNReal.ofReal M • p₀.meas = volume.withDensity fun z => ENNReal.ofReal M * ENNReal.ofReal (Target.base (D.r₁ t) (D.r₂ t) D.B z) := by
        rw [show p₀.meas = _ from hd, ← withDensity_smul _ hbm.ennreal_ofReal]; rfl
      rw [e2, show (D.p t).meas = _ from hT.density]
      refine withDensity_mono (ae_of_all _ fun z => ?_)
      change ENNReal.ofReal (D.r t z) ≤ ENNReal.ofReal M * ENNReal.ofReal (Target.base (D.r₁ t) (D.r₂ t) D.B z)
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h := hT.ratio_deriv 0 z
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
      exact (div_le_iff₀ (hb0 z)).1 ((le_abs_self _).trans (h.trans (le_max_right _ _)))
    refine (lintegral_mono' hle le_rfl).trans ?_
    rw [lintegral_smul_measure, smul_eq_mul, ENNReal.ofReal_mul (by positivity), hp₀]
    exact mul_le_mul_right g0 _
  · have h := hT.other α (hα.trans (by norm_num)) fun i j hij => ?_
    · rw [rawMoment, rawMoment, hint]; exact sub_eq_zero.1 h
    · have : Finsupp.degree α = 49 := by
        rw [hij, specialIndex]
        simp only [map_add, Finsupp.degree_single]
      omega
  · rw [D.low t ht α hα f hf hK, hint]; rfl

end SGF.EndText
