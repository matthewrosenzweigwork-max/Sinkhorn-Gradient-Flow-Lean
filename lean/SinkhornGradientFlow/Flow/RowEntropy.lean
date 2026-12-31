module
public import SinkhornGradientFlow.Flow.HeatDensity
public import SinkhornGradientFlow.Strict.RowPotential
import SinkhornGradientFlow.GaussianTarget.CrossEntropy
import SinkhornGradientFlow.Flow.RowCov
import SinkhornGradientFlow.Nested.Factor
import SinkhornGradientFlow.Plans.OptimalPlanSpec

/-! # (sh:cond), l. 9700–9729: the cross plan and the rows of the self plan of the target

For every `q` and `p` with a Gaussian moment, `ε KL(π_{q,p} | q(dx) R_x(dy)) ≤ S_ε(q, p)`, where `R_x` are the rows of the self plan of `p`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q p : PTwo V} {g : V → ℝ}

section
variable (h : IsDualPair ε p p g g)
include h

theorem IsDualPair.isMarkovKernel_rowKernel_self : IsMarkovKernel (rowKernel ε p h.measurable_left) :=
  ⟨fun x => by rw [rowKernel_apply]; exact h.isProbabilityMeasure_rowLaw (.inr rfl) x⟩

/-- the potential of the self plan is integrable against every law with a second moment -/
theorem IsDualPair.integrable_rowPotential (q : PTwo V) : Integrable (rowPotential ε p g) q.meas := by
  obtain ⟨C, hC⟩ := h.log_partition_bounds (.inr rfl)
  have i2 : Integrable (fun x : V => ‖x‖ ^ 2) q.meas := q.memLp_id.integrable_norm_pow two_ne_zero
  have i1 : Integrable (fun x : V => ‖x‖) q.meas := (q.memLp_id.integrable (by norm_num)).norm
  have hC0 : 0 ≤ C := by have := hC 0; simp at this; linarith
  refine Integrable.const_mul ?_ _
  refine Integrable.mono' (g := fun x => C * (1 + ‖x‖ ^ 2) + C * (1 + ‖x‖)) ((((integrable_const _).add i2).const_mul C).add (((integrable_const _).add i1).const_mul C))
    (measurable_rowMass ε p h.measurable_left).log.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have h1 : 0 ≤ C * (1 + ‖x‖) := by positivity
  have h2 : 0 ≤ C * (1 + ‖x‖ ^ 2) := by positivity
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [(hC x).1], by linarith [(hC x).2]⟩

/-- `∫ G dq ≤ ∫ f_q dq` -/
theorem IsDualPair.integral_rowPotential_le (q : PTwo V) : ∫ x, rowPotential ε p g x ∂q.meas ≤ payoff ε q q / 2 := by
  have hε := ε.2
  obtain ⟨f, hf⟩ := exists_isDualPair_self ε q
  obtain ⟨h1, h2⟩ := hf.integrable_and_integral_exp_le_one h
  have jG := h.integrable_rowPotential q
  have jf := hf.integrable.1
  rw [integral_prod _ h1] at h2
  have h3 (x : V) : 1 + (rowPotential ε p g x - f x) / ε.1 ≤ ∫ y, Real.exp ((⟪x, y⟫ - f x - g y) / ε.1) ∂p.meas := by
    have e : ∀ y, Real.exp ((⟪x, y⟫ - f x - g y) / ε.1) = Real.exp (-f x / ε.1) * Real.exp ((⟪x, y⟫ - g y) / ε.1) := fun y => by
      rw [← Real.exp_add]; congr 1; ring
    simp only [e]
    rw [integral_const_mul, ← exp_rowPotential (h.rowFinite (.inr rfl) x).1, ← Real.exp_add]
    refine le_trans (le_of_eq ?_) (Real.add_one_le_exp (-f x / ε.1 + rowPotential ε p g x / ε.1))
    ring
  have j1 : Integrable (fun x => (rowPotential ε p g x - f x) / ε.1) q.meas := (jG.sub jf).div_const _
  have h4 := (integral_mono ((integrable_const (1 : ℝ)).add j1) h1.integral_prod_left h3).trans h2
  simp only [Pi.add_apply] at h4
  rw [integral_add (integrable_const _) j1, integral_div, integral_sub jG jf] at h4
  simp only [integral_const, probReal_univ, one_smul] at h4
  have h6 : (∫ x, rowPotential ε p g x ∂q.meas - ∫ x, f x ∂q.meas) / ε.1 ≤ 0 := by linarith
  have h7 := (div_le_iff₀ hε).1 h6
  rw [(payoff_spec ε q q).1 f f hf]
  linarith

theorem IsDualPair.compProd_rowKernel_eq (q : PTwo V) : q.meas ⊗ₘ rowKernel ε p h.measurable_left =
    (q.meas.prod p.meas).withDensity fun z => ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - g z.2 - rowPotential ε p g z.1) / ε.1)) := by
  have hε := ε.2
  have := h.isMarkovKernel_rowKernel_self
  have mg := h.measurable_left
  have mG := measurable_rowPotential ε p mg
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [Measure.lintegral_compProd hF, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF, lintegral_prod _ (by fun_prop)]
  refine lintegral_congr fun x => ?_
  have hx := (h.rowFinite (.inr rfl) x).1
  rw [rowKernel_apply, rowLaw, lintegral_tilted]
  refine lintegral_congr fun y => ?_
  simp only [Pi.mul_apply]
  rw [← exp_rowPotential hx, ← Real.exp_sub]
  congr 3; ring

/-- **(sh:cond)** -/
theorem IsDualPair.klDiv_optimalPlan_rows_le (q : PTwo V) :
    klDiv (optimalPlan ε q p) (q.meas ⊗ₘ rowKernel ε p h.measurable_left) ≠ ⊤ ∧
      ε.1 * (klDiv (optimalPlan ε q p) (q.meas ⊗ₘ rowKernel ε p h.measurable_left)).toReal ≤ sinkhornDiv ε q p := by
  have hε := ε.2
  have := h.isMarkovKernel_rowKernel_self
  have mg := h.measurable_left
  have mG := measurable_rowPotential ε p mg
  obtain ⟨a, b, hab⟩ := exists_isDualPair ε q p
  have ma := hab.measurable_left
  have mb := hab.measurable_right
  have hc := isCoupling_optimalPlan ε q p
  have hf := klDiv_optimalPlan_ne_top ε q p
  have jG := h.integrable_rowPotential q
  have i0 : Integrable (fun z : V × V => ⟪z.1, z.2⟫) (optimalPlan ε q p) :=
    integrable_inner_of_memLp_two (q.memLp_id.comp_measurePreserving hc.measurePreserving_fst) (p.memLp_id.comp_measurePreserving hc.measurePreserving_snd)
  have i1 : Integrable (fun z : V × V => g z.2) (optimalPlan ε q p) := hc.integrable_comp_snd h.integrable.1
  have i2 : Integrable (fun z : V × V => rowPotential ε p g z.1) (optimalPlan ε q p) := hc.integrable_comp_fst jG
  have i3 : Integrable (fun z : V × V => a z.1) (optimalPlan ε q p) := hc.integrable_comp_fst hab.integrable.1
  have i4 : Integrable (fun z : V × V => b z.2) (optimalPlan ε q p) := hc.integrable_comp_snd hab.integrable.2
  have i5 : Integrable (fun z : V × V => ⟪z.1, z.2⟫ - g z.2) (optimalPlan ε q p) := i0.sub i1
  have i6 : Integrable (fun z : V × V => ⟪z.1, z.2⟫ - a z.1) (optimalPlan ε q p) := i0.sub i3
  have k1 := klDiv_withDensity_exp (π := optimalPlan ε q p) (R := q.meas.prod p.meas) (S := q.meas ⊗ₘ rowKernel ε p h.measurable_left)
    (φ := fun z => (⟪z.1, z.2⟫ - g z.2 - rowPotential ε p g z.1) / ε.1) (by fun_prop) (h.compProd_rowKernel_eq q) ((i5.sub i2).div_const _)
  have k2 := (klDiv_eq_integral_of_withDensity_exp (μ := optimalPlan ε q p) (R := q.meas.prod p.meas)
    (k := fun z => (⟪z.1, z.2⟫ - a z.1 - b z.2) / ε.1) (by fun_prop) hab.optimalPlan_eq hf).2
  refine ⟨fun h0 => hf (k1.1.1 h0), ?_⟩
  rw [k1.2 hf, k2, integral_div, integral_div, integral_sub i5 i2, integral_sub i0 i1, integral_sub i6 i4, integral_sub i0 i3,
    hc.integral_comp_snd (f := g) h.integrable.1.1, hc.integral_comp_fst (f := rowPotential ε p g) jG.1,
    hc.integral_comp_fst (f := a) hab.integrable.1.1, hc.integral_comp_snd (f := b) hab.integrable.2.1, sinkhornDiv_eq_payoff,
    (payoff_spec ε q p).1 a b hab]
  have k3 := h.integral_rowPotential_le q
  have k4 := (payoff_spec ε p p).1 g g h
  rw [← sub_div, mul_div_cancel₀ _ hε.ne']
  linarith

end
end SGF
