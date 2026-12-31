module
public import SinkhornGradientFlow.Flow.LabelPlan
public import SinkhornGradientFlow.DefsB.Rest4
import SinkhornGradientFlow.Flow.FourthMoment

/-! # The size of the positions of the iteration on small events

Manuscript, l. 18628–18658, (ng:eq:ng-tail): the position is the sum of a multiple of the initial error and of a variable whose fourth
moments are bounded uniformly in the number of steps. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.EndText
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- the second moment on an event from the fourth moment -/
theorem eLpNorm_indicator_two_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → V}
    (hW : AEStronglyMeasurable W P) {c : ℝ} (hc : 0 ≤ c) (h : eLpNorm W 4 P ≤ ENNReal.ofReal c) {F : Set Ω} (hF : MeasurableSet F) :
    eLpNorm (F.indicator W) 2 P ≤ ENNReal.ofReal (c * P.real F ^ (1 / 4 : ℝ)) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hF.nullMeasurableSet]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (show (2 : ℝ≥0∞) ≤ 4 by norm_num) hW.restrict).trans ?_
  rw [Measure.restrict_apply_univ, ENNReal.ofReal_mul hc, ← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by norm_num), ofReal_measureReal,
    show 1 / (2 : ℝ≥0∞).toReal - 1 / (4 : ℝ≥0∞).toReal = 1 / 4 by simp; norm_num]
  exact mul_le_mul_left ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans h) _

/-- the decomposition of the positions -/
theorem exists_iterate_split {a₀ : ℝ} (ha : 0 < a₀) (C₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 < t → t ≤ 1 → ∀ ε : Coeff,
      ε.1 = t⁻¹ → ∀ p' : PTwo V, GaussianMomentLE a₀ C₀ p'.meas → ∀ h : ℕ → ℝ, (∀ j, 0 ≤ h j ∧ h j ≤ 1) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Lp V 2 P) (X₀ : Lp V 2 P)
        (σ : ℝ), 0 ≤ σ → σ ≤ 1 → (lawOf X₀).meas = (stdGaussian V).map (fun z => σ • z) →
        (∀ k, X (k + 1) =ᵐ[P] fun w => X k w + h k • velocity ε (lawOf (X k)) p' (X k w)) →
        ∀ k, ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ ∃ W : Ω → V, AEStronglyMeasurable W P ∧ (X k =ᵐ[P] c • ⇑(X 0 - X₀) + W) ∧
          eLpNorm W 4 P ≤ ENNReal.ofReal (C * t ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨C₁, hC₁⟩ := conditional_mean_four (V := V) ha C₀
  have hG : MemLp (id : V → V) 4 (stdGaussian V) := IsGaussian.memLp_id _ 4 (by norm_num)
  set CG := (eLpNorm (id : V → V) 4 (stdGaussian V)).toReal
  have hCG : 0 ≤ CG := ENNReal.toReal_nonneg
  refine ⟨max C₁ CG, le_max_of_le_right hCG, fun t ht ht1 ε hε p' hp' h hh Ω _ P _ X X₀ σ hσ hσ1 hX₀ hX k => ?_⟩
  have h5 : 1 ≤ t ^ (-(1 / 2) : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1 (by norm_num)
  induction k with
  | zero =>
    refine ⟨1, zero_le_one, le_rfl, X₀, Lp.aestronglyMeasurable _, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_sub (X 0) X₀] with w h1
      simp only [Pi.add_apply, h1, Pi.sub_apply, one_smul, sub_add_cancel]
    · have hm := measurePreserving_lawOf X₀
      have h1 : eLpNorm X₀ 4 P = eLpNorm id 4 (lawOf X₀).meas := (eLpNorm_comp_measurePreserving aestronglyMeasurable_id hm)
      have h2 : eLpNorm (id : V → V) 4 ((stdGaussian V).map fun z => σ • z) = eLpNorm (σ • (id : V → V)) 4 (stdGaussian V) :=
        eLpNorm_map_measure aestronglyMeasurable_id (by fun_prop)
      rw [h1, hX₀, h2, eLpNorm_const_smul, ← ENNReal.ofReal_toReal hG.eLpNorm_ne_top, Real.eNorm_of_nonneg hσ, ← ENNReal.ofReal_mul hσ]
      refine ENNReal.ofReal_le_ofReal ?_
      calc σ * CG ≤ 1 * CG := by gcongr
        _ ≤ max C₁ CG * 1 := by rw [one_mul, mul_one]; exact le_max_right _ _
        _ ≤ _ := by gcongr
  | succ k ih =>
    obtain ⟨c, hc0, hc1, W, mW, eW, hW⟩ := ih
    obtain ⟨h0, h1⟩ := hh k
    have hm := measurePreserving_lawOf (X k)
    set U : V → V := fun x => x + velocity ε (lawOf (X k)) p' x with hU
    have mU : Measurable U := measurable_id.add ((measurable_condMean _ _ _).sub (measurable_condMean _ _ _))
    have h2 : eLpNorm (U ∘ X k) 4 P ≤ ENNReal.ofReal (max C₁ CG * t ^ (-(1 / 2) : ℝ)) := by
      rw [eLpNorm_comp_measurePreserving mU.aestronglyMeasurable hm]
      refine (hC₁ t ht ht1 ε hε p' hp' _).trans (ENNReal.ofReal_le_ofReal ?_)
      gcongr; exact le_max_left _ _
    have m2 : AEStronglyMeasurable (U ∘ X k) P := mU.aestronglyMeasurable.comp_measurePreserving hm
    refine ⟨(1 - h k) * c, mul_nonneg (by linarith) hc0, (mul_le_mul (by linarith : 1 - h k ≤ 1) hc1 hc0 zero_le_one).trans_eq (one_mul 1), (1 - h k) • W + h k • (U ∘ X k),
      (mW.const_smul _).add (m2.const_smul _), ?_, ?_⟩
    · filter_upwards [hX k, eW] with w e1 e2
      have e3 : X k w + h k • velocity ε (lawOf (X k)) p' (X k w) = (1 - h k) • X k w + h k • U (X k w) := by simp only [hU]; module
      rw [e1, e3]
      simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply] at e2 ⊢
      conv_lhs => enter [1, 2]; rw [e2]
      module
    · refine (eLpNorm_add_le (by norm_num)).trans ?_
      rw [eLpNorm_const_smul, eLpNorm_const_smul, Real.eNorm_of_nonneg h0, Real.eNorm_of_nonneg (show 0 ≤ 1 - h k by linarith)]
      refine (add_le_add (mul_le_mul_right hW _) (mul_le_mul_right h2 _)).trans ?_
      rw [← add_mul, ← ENNReal.ofReal_add (by linarith) h0, sub_add_cancel, ENNReal.ofReal_one, one_mul]

/-- **l. 18628–18658, (ng:eq:ng-tail)**: the `L²` size of the positions on any event, uniformly over the iteration.
`X⁰ ∼ N(0,σ²I)` with `σ ≤ 1` and `‖X₀ - X⁰‖₂ ≤ δ₀`; the constant depends on the space, `a₀` and `C₀` only -/
theorem iterate_tail {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {a₀ : ℝ} (ha : 0 < a₀) (C₀ : ℝ) : ∃ C : ℝ, ∀ t, 0 < t → t ≤ 1 → ∀ ε : Coeff,
      ε.1 = t⁻¹ → ∀ p' : PTwo V, GaussianMomentLE a₀ C₀ p'.meas → ∀ h : ℕ → ℝ, (∀ j, 0 ≤ h j ∧ h j ≤ 1) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Lp V 2 P) (X₀ : Lp V 2 P)
        (σ δ₀ : ℝ), 0 ≤ σ → σ ≤ 1 → (lawOf X₀).meas = (stdGaussian V).map (fun z => σ • z) → ‖X 0 - X₀‖ ≤ δ₀ →
        (∀ k, X (k + 1) =ᵐ[P] fun w => X k w + h k • velocity ε (lawOf (X k)) p' (X k w)) →
        ∀ k, ‖X k‖ ≤ δ₀ + C * t ^ (-(1 / 2) : ℝ) ∧ ∀ F : Set Ω, MeasurableSet F →
          eLpNorm (F.indicator (X k)) 2 P ≤
            ENNReal.ofReal (δ₀ + C * t ^ (-(1 / 2) : ℝ) * P.real F ^ (1 / 4 : ℝ)) := by
  obtain ⟨C, hC, H⟩ := exists_iterate_split (V := V) ha C₀
  refine ⟨C, fun t ht ht1 ε hε p' hp' h hh Ω _ P _ X X₀ σ δ₀ hσ hσ1 hX₀ hδ hX k => ?_⟩
  obtain ⟨c, hc0, hc1, W, mW, eW, hW⟩ := H t ht ht1 ε hε p' hp' h hh Ω P X X₀ σ hσ hσ1 hX₀ hX k
  have hδ0 : 0 ≤ δ₀ := (norm_nonneg _).trans hδ
  have key : ∀ F : Set Ω, MeasurableSet F → eLpNorm (F.indicator (X k)) 2 P ≤
      ENNReal.ofReal (δ₀ + C * t ^ (-(1 / 2) : ℝ) * P.real F ^ (1 / 4 : ℝ)) := fun F hF => by
    have h1 : F.indicator (X k) =ᵐ[P] F.indicator (c • ⇑(X 0 - X₀)) + F.indicator W := by
      filter_upwards [eW] with w e1
      rw [← Set.indicator_add']
      by_cases hw : w ∈ F
      · rw [indicator_of_mem hw, indicator_of_mem hw, e1]
      · rw [indicator_of_notMem hw, indicator_of_notMem hw]
    rw [eLpNorm_congr_ae h1]
    refine (eLpNorm_add_le (by norm_num)).trans ?_
    rw [ENNReal.ofReal_add hδ0 (by positivity)]
    refine add_le_add ?_ (eLpNorm_indicator_two_le mW (by positivity) hW hF)
    refine (eLpNorm_indicator_le _ hF.nullMeasurableSet).trans ?_
    rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hc0]
    refine (mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 hc1)).trans ?_
    rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), ← Lp.norm_def]
    exact ENNReal.ofReal_le_ofReal hδ
  refine ⟨?_, key⟩
  have h2 := key univ MeasurableSet.univ
  rw [indicator_univ, probReal_univ, Real.one_rpow, mul_one] at h2
  rw [Lp.norm_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h2

end SGF.EndText
