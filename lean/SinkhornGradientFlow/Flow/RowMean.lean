module
public import SinkhornGradientFlow.Flow.ExpPlan
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-! # Averages over the rows of a coupling with density `e^s`

For a coupling `e^s (l₁ ⊗ l₂)` and `W ∈ L²(l₂)`, the average of `W` over the rows is a contraction into `L²(l₁)`
(conditional Jensen inequality) and depends continuously on the density in `L¹`. This is the argument for the
continuity (rowL2) of the manuscript (line 2792) on the space of labels. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {l₁ : Measure Ω₁} {l₂ : Measure Ω₂}
  [IsProbabilityMeasure l₁] [IsProbabilityMeasure l₂] {s s' : Ω₁ × Ω₂ → ℝ} {W W' : Ω₂ → V}

/-- the average of `W` over the row of the density `e^s` at the label `u` -/
def rowMean (l₂ : Measure Ω₂) (s : Ω₁ × Ω₂ → ℝ) (W : Ω₂ → V) (u : Ω₁) : V :=
  ∫ v, Real.exp (s (u, v)) • W v ∂l₂

theorem measurable_rowMean (hs : Measurable s) (hW : Measurable W) : Measurable (rowMean l₂ s W) := by
  have h : Measurable fun z : Ω₁ × Ω₂ => Real.exp (s z) • W z.2 := by fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

/-- Jensen's inequality for a vector-valued mean with respect to any probability measure -/
theorem enorm_integral_sq_le {Ω : Type*} [MeasurableSpace Ω] (r : Measure Ω) [IsProbabilityMeasure r] {F : Ω → V}
    (hF : AEStronglyMeasurable F r) : ‖∫ v, F v ∂r‖ₑ ^ 2 ≤ ∫⁻ v, ‖F v‖ₑ ^ 2 ∂r := by
  rw [← TauCeti.eLpNorm_two_sq_eq_lintegral hF]
  gcongr
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [← eLpNorm_one_eq_lintegral_eNorm hF]
  exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)

/-- the inner product of two square-integrable fields is integrable -/
theorem integrable_inner_of_memLp_two {Ω : Type*} [MeasurableSpace Ω] {r : Measure Ω} {F G : Ω → V}
    (hF : MemLp F 2 r) (hG : MemLp G 2 r) : Integrable (fun w => ⟪F w, G w⟫) r := by
  refine ((hF.norm.integrable_mul hG.norm)).mono' (hF.aestronglyMeasurable.inner hG.aestronglyMeasurable)
    (ae_of_all _ fun w => ?_)
  exact norm_inner_le_norm _ _

section coupling
variable (hs : Measurable s) (h : IsCoupling (expPlan l₁ l₂ s) l₁ l₂)
include hs h

/-- the rows of the density are probability laws -/
theorem ae_isProbabilityMeasure_row : ∀ᵐ u ∂l₁,
    IsProbabilityMeasure (l₂.withDensity fun v => ENNReal.ofReal (Real.exp (s (u, v)))) := by
  filter_upwards [ae_lintegral_row_eq_one (by fun_prop) h] with u hu
  exact ⟨by rw [withDensity_apply _ .univ, Measure.restrict_univ, hu]⟩

theorem lintegral_enorm_rowMean_sq_le (hW : Measurable W) :
    ∫⁻ u, ‖rowMean l₂ s W u‖ₑ ^ 2 ∂l₁ ≤ ∫⁻ v, ‖W v‖ₑ ^ 2 ∂l₂ := by
  rw [← h.lintegral_comp_snd (f := fun v => ‖W v‖ₑ ^ 2) (by fun_prop), lintegral_expPlan hs (by fun_prop)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_isProbabilityMeasure_row hs h] with u hu
  have hm : Measurable fun v => Real.exp (s (u, v)) := by fun_prop
  have h1 := enorm_integral_sq_le (l₂.withDensity fun v => ENNReal.ofReal (Real.exp (s (u, v))))
    (F := W) hW.aestronglyMeasurable
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun z => ENNReal.ofReal_lt_top),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)] at h1
  simpa [rowMean, (Real.exp_pos _).le] using h1

theorem eLpNorm_rowMean_le (hW : Measurable W) : eLpNorm (rowMean l₂ s W) 2 l₁ ≤ eLpNorm W 2 l₂ := by
  have h1 := lintegral_enorm_rowMean_sq_le hs h hW
  rw [← TauCeti.eLpNorm_two_sq_eq_lintegral (measurable_rowMean hs hW).aestronglyMeasurable,
    ← TauCeti.eLpNorm_two_sq_eq_lintegral hW.aestronglyMeasurable] at h1
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h1

theorem memLp_rowMean (hW : Measurable W) (hW2 : MemLp W 2 l₂) : MemLp (rowMean l₂ s W) 2 l₁ :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ((eLpNorm_rowMean_le hs h hW).trans_lt hW2.eLpNorm_lt_top)

/-- almost every row integrates an integrable function of the second label -/
theorem ae_integrable_row (hW : Measurable W) (hW1 : Integrable W l₂) :
    ∀ᵐ u ∂l₁, Integrable (fun v => Real.exp (s (u, v)) • W v) l₂ := by
  have h1 := (integrable_expPlan_iff hs).1 (h.integrable_comp_snd hW1.norm)
  filter_upwards [h1.prod_right_ae] with u hu
  have hm : Measurable fun v => Real.exp (s (u, v)) • W v := by fun_prop
  refine hu.mono' hm.aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]

/-- testing the coupling against a field of the first label -/
theorem integral_inner_expPlan {H : Ω₁ → V} (hH2 : MemLp H 2 l₁) (hW : Measurable W)
    (hW2 : MemLp W 2 l₂) : Integrable (fun z : Ω₁ × Ω₂ => ⟪H z.1, W z.2⟫) (expPlan l₁ l₂ s) ∧
    ∫ z, ⟪H z.1, W z.2⟫ ∂(expPlan l₁ l₂ s) = ∫ u, ⟪H u, rowMean l₂ s W u⟫ ∂l₁ := by
  have hi : Integrable (fun z : Ω₁ × Ω₂ => ⟪H z.1, W z.2⟫) (expPlan l₁ l₂ s) :=
    integrable_inner_of_memLp_two (hH2.comp_measurePreserving h.measurePreserving_fst)
      (hW2.comp_measurePreserving h.measurePreserving_snd)
  refine ⟨hi, ?_⟩
  rw [integral_expPlan hs, integral_prod _ ((integrable_expPlan_iff hs).1 hi)]
  refine integral_congr_ae ?_
  filter_upwards [ae_integrable_row hs h hW (hW2.integrable (by norm_num))] with u hu
  rw [rowMean, ← integral_inner hu]
  exact integral_congr_ae (ae_of_all _ fun v => by simp only [inner_smul_right])

end coupling

section compare
variable (hs : Measurable s) (h : IsCoupling (expPlan l₁ l₂ s) l₁ l₂) (hs' : Measurable s')
  (h' : IsCoupling (expPlan l₁ l₂ s') l₁ l₂)
include hs h hs' h'

/-- for a bounded field the averages over the rows depend on the density in `L¹` -/
theorem lintegral_enorm_rowMean_sub_sq_le (hW : Measurable W) {R : ℝ} (hR : ∀ v, ‖W v‖ ≤ R) :
    ∫⁻ u, ‖rowMean l₂ s W u - rowMean l₂ s' W u‖ₑ ^ 2 ∂l₁ ≤
      ENNReal.ofReal (2 * R ^ 2 * ∫ z, |Real.exp (s z) - Real.exp (s' z)| ∂(l₁.prod l₂)) := by
  have e1 := integrable_exp_of_isCoupling hs h
  have e2 := integrable_exp_of_isCoupling hs' h'
  have hd : Integrable (fun z => |Real.exp (s z) - Real.exp (s' z)|) (l₁.prod l₂) := (e1.sub e2).abs
  have hWi : Integrable W l₂ := Integrable.of_bound hW.aestronglyMeasurable R (ae_of_all _ hR)
  have hR0 : 0 ≤ R := by
    obtain ⟨v⟩ := nonempty_of_isProbabilityMeasure l₂
    exact (norm_nonneg _).trans (hR v)
  rw [← integral_const_mul, integral_prod _ (hd.const_mul _),
    ofReal_integral_eq_lintegral_ofReal (hd.const_mul _).integral_prod_left
      (ae_of_all _ fun u => integral_nonneg fun v => by positivity)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_integrable_row hs h hW hWi, ae_integrable_row hs' h' hW hWi, ae_row_expPlan hs h,
    ae_row_expPlan hs' h', hd.prod_right_ae] with u i1 i2 r1 r2 i3
  set T := ∫ v, |Real.exp (s (u, v)) - Real.exp (s' (u, v))| ∂l₂
  have hT0 : 0 ≤ T := integral_nonneg fun v => abs_nonneg _
  have hT2 : T ≤ 2 := by
    refine (integral_mono i3 (r1.1.add r2.1) fun v => ?_).trans_eq
      ((integral_add r1.1 r2.1).trans (by rw [r1.2, r2.2]; norm_num))
    have a := Real.exp_pos (s (u, v))
    have b := Real.exp_pos (s' (u, v))
    simp only [Pi.add_apply]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hb : ‖rowMean l₂ s W u - rowMean l₂ s' W u‖ ≤ R * T := by
    rw [rowMean, rowMean, ← integral_sub i1 i2, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (i3.const_mul R) (ae_of_all _ fun v => ?_)
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm R]
    gcongr
    exact hR v
  rw [integral_const_mul, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ‖rowMean l₂ s W u - rowMean l₂ s' W u‖ ^ 2 ≤ (R * T) ^ 2 := by gcongr
    _ = R ^ 2 * (T * T) := by ring
    _ ≤ R ^ 2 * (2 * T) := by gcongr
    _ = _ := by ring

end compare
end SGF
