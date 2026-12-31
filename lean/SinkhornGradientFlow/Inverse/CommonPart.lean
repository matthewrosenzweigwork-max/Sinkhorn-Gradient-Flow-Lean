module
public import SinkhornGradientFlow.Foundation.WassersteinDistance

/-! # Transport cost of two laws with a common part, for Lemma 4.3

If `q = κ + α` and `p = κ + β`, keep `κ` fixed and couple `α` and `β` independently. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem dist_sq_le_of_common {q p : PTwo V} {κ α β : Measure V} (hq : q.meas = κ + α) (hp : p.meas = κ + β) :
    ENNReal.ofReal (dist q p ^ 2) ≤ 2 * (∫⁻ x, ‖x‖ₑ ^ 2 ∂α + ∫⁻ x, ‖x‖ₑ ^ 2 ∂β) := by
  have hκ : IsFiniteMeasure κ := ⟨by
    have : κ univ ≤ q.meas univ := by rw [hq]; exact Measure.le_add_right le_rfl univ
    exact this.trans_lt (measure_lt_top _ _)⟩
  have hα : IsFiniteMeasure α := ⟨by
    have : α univ ≤ q.meas univ := by rw [hq]; exact Measure.le_add_left le_rfl univ
    exact this.trans_lt (measure_lt_top _ _)⟩
  have hβ : IsFiniteMeasure β := ⟨by
    have : β univ ≤ p.meas univ := by rw [hp]; exact Measure.le_add_left le_rfl univ
    exact this.trans_lt (measure_lt_top _ _)⟩
  have hαβ : α univ = β univ := by
    have h1 : κ univ + α univ = κ univ + β univ := by
      rw [← add_apply, ← add_apply, ← hq, ← hp, measure_univ, measure_univ]
    exact (ENNReal.add_right_inj (measure_ne_top κ univ)).1 h1
  set t := α univ with ht
  have htt : t ≠ ⊤ := measure_ne_top α univ
  have hs : ∀ ρ : Measure V, ρ univ = t → t⁻¹ • t • ρ = ρ := by
    intro ρ hρ
    rcases eq_or_ne t 0 with h0 | h0
    · rw [h0] at hρ
      rw [Measure.measure_univ_eq_zero.1 hρ, smul_zero, smul_zero]
    · rw [smul_smul, ENNReal.inv_mul_cancel h0 htt, one_smul]
  set Q : Measure (V × V) := κ.map (fun x => (x, x)) + t⁻¹ • α.prod β with hQ
  have hdiag : Measurable fun x : V => (x, x) := by fun_prop
  have hc : IsCoupling Q q.meas p.meas := by
    constructor
    · rw [hQ, Measure.fst, Measure.map_add _ _ measurable_fst, Measure.map_map measurable_fst hdiag,
        Measure.map_smul, Measure.map_fst_prod, ← hαβ, hs α rfl, hq]
      · congr 1
        exact Measure.map_id
      · exact measurable_fst.aemeasurable
    · rw [hQ, Measure.snd, Measure.map_add _ _ measurable_snd, Measure.map_map measurable_snd hdiag,
        Measure.map_smul, Measure.map_snd_prod, hs β hαβ.symm, hp]
      · congr 1
        exact Measure.map_id
      · exact measurable_snd.aemeasurable
  refine ((dist_sq_isLeast q p).2 Q hc).trans ?_
  have hf : Measurable fun z : V × V => ‖z.1 - z.2‖ₑ ^ 2 := by
    have : Measurable fun z : V × V => z.1 - z.2 := by fun_prop
    exact this.eNorm.pow_const 2
  rw [hQ, lintegral_add_measure, lintegral_map hf hdiag, lintegral_smul_measure, smul_eq_mul]
  have hb : ∀ z : V × V, ‖z.1 - z.2‖ₑ ^ 2 ≤ 2 * ‖z.1‖ₑ ^ 2 + 2 * ‖z.2‖ₑ ^ 2 := fun z => by
    simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_ofNat 2]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [norm_sub_le z.1 z.2, norm_nonneg (z.1 - z.2), sq_nonneg (‖z.1‖ - ‖z.2‖)]
  have hint : ∫⁻ z, ‖z.1 - z.2‖ₑ ^ 2 ∂α.prod β ≤ t * (2 * (∫⁻ x, ‖x‖ₑ ^ 2 ∂α + ∫⁻ x, ‖x‖ₑ ^ 2 ∂β)) := by
    refine (lintegral_mono hb).trans_eq ?_
    rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
      lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop)]
    simp only [lintegral_const]
    rw [lintegral_mul_const _ (by fun_prop), ← hαβ, ← ht]
    ring
  calc _ ≤ 0 + t⁻¹ * (t * (2 * (∫⁻ x, ‖x‖ₑ ^ 2 ∂α + ∫⁻ x, ‖x‖ₑ ^ 2 ∂β))) := by
        gcongr
        simp
    _ ≤ 1 * (2 * (∫⁻ x, ‖x‖ₑ ^ 2 ∂α + ∫⁻ x, ‖x‖ₑ ^ 2 ∂β)) := by
        rw [zero_add, ← mul_assoc]
        gcongr
        exact ENNReal.inv_mul_le_one t
    _ = _ := one_mul _

end SGF
