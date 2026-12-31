module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Plans.DualPair
public import SinkhornGradientFlow.Plans.Step
import SinkhornGradientFlow.GaussianTarget.RowDensity

/-! # The entropic plan between two centred Gaussian laws on the line

Manuscript, l. 8535–8553 (`sc:gauss-iteration`): the plan between `N(0,s²)` and `N(0,b²)` is Gaussian with covariance `c`, where `c² + εc = s²b²`, and
both conditional means are linear. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF

section general
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- a density whose rows and columns have mass one couples the two laws -/
theorem isCoupling_withDensity_of_rows {F : X × Y → ℝ≥0∞} (hF : Measurable F) (h1 : ∀ x, ∫⁻ y, F (x, y) ∂ν = 1) (h2 : ∀ y, ∫⁻ x, F (x, y) ∂μ = 1) :
    IsCoupling ((μ.prod ν).withDensity F) μ ν := by
  refine ⟨?_, ?_⟩
  · ext A hA
    rw [Measure.fst_apply hA, withDensity_apply _ (measurable_fst hA), ← Set.prod_univ, ← Measure.prod_restrict, Measure.restrict_univ,
      lintegral_prod _ hF.aemeasurable]
    simp [h1]
  · ext A hA
    rw [Measure.snd_apply hA, withDensity_apply _ (measurable_snd hA), ← Set.univ_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      lintegral_prod_symm _ hF.aemeasurable]
    simp [h2]

end general

namespace GaussPair
variable {ε : Coeff} {s b c : ℝ}

/-- the potential on the side of variance `s²` -/
def pot (ε : Coeff) (s b c x : ℝ) : ℝ := c / s ^ 2 * x ^ 2 / 2 + ε.1 / 4 * Real.log (1 - (c / (s * b)) ^ 2)

theorem measurable_pot : Measurable (pot ε s b c) := by unfold pot; fun_prop

variable (hs : 0 < s) (hb : 0 < b) (hc : 0 < c) (h : c ^ 2 + ε.1 * c = s ^ 2 * b ^ 2)
include hs hb hc h

theorem one_sub_eq : 1 - (c / (s * b)) ^ 2 = ε.1 * c / (s ^ 2 * b ^ 2) := by
  field_simp; linarith

/-- the row through `x` is `N(c x/s², εc/s²)` -/
theorem row_eq (x : ℝ) : ((gaussianReal 0 (b ^ 2).toNNReal).withDensity fun y => ENNReal.ofReal (Real.exp ((⟪x, y⟫ - pot ε s b c x - pot ε b s c y) / ε.1))) =
    gaussianReal (c / s ^ 2 * x) (ε.1 * c / s ^ 2).toNNReal := by
  have hε := ε.2
  have e1 := one_sub_eq hs hb hc h
  have h1 : (c / (s * b)) ^ 2 < 1 := by have : 0 < ε.1 * c / (s ^ 2 * b ^ 2) := by positivity
                                        linarith
  have h2 := gaussianReal_eq_withDensity_lineExponent (b := b ^ 2) (by positivity) h1 (b / s * x)
  have e2 : c / (s * b) * (b / s * x) = c / s ^ 2 * x := by field_simp
  have e3 : b ^ 2 * (1 - (c / (s * b)) ^ 2) = ε.1 * c / s ^ 2 := by rw [e1]; field_simp
  rw [e2, e3] at h2
  rw [h2]
  refine congrArg _ (funext fun y => ?_)
  congr 2
  rw [lineExponent, pot, pot, show 2 * b ^ 2 * (1 - (c / (s * b)) ^ 2) = 2 * (ε.1 * c / s ^ 2) by rw [← e3]; ring, mul_comm b s]
  simp only [RCLike.inner_apply, conj_trivial]
  field_simp
  ring

theorem isDualPair {q p : PTwo ℝ} (hq : q.meas = gaussianReal 0 (s ^ 2).toNNReal) (hp : p.meas = gaussianReal 0 (b ^ 2).toNNReal) :
    IsDualPair ε q p (pot ε s b c) (pot ε b s c) := by
  have m1 : Measurable (pot ε s b c) := measurable_pot
  have m2 : Measurable (pot ε b s c) := measurable_pot
  have key : ∀ {s b : ℝ}, 0 < s → 0 < b → c ^ 2 + ε.1 * c = s ^ 2 * b ^ 2 → ∀ x : ℝ,
      ∫⁻ y, ENNReal.ofReal (Real.exp ((⟪x, y⟫ - pot ε s b c x - pot ε b s c y) / ε.1)) ∂gaussianReal 0 (b ^ 2).toNNReal = 1 := fun hs hb h x => by
    have := congrArg (fun μ : Measure ℝ => μ univ) (row_eq hs hb hc h x)
    simpa using this
  refine ⟨m1, m2, isCoupling_withDensity_of_rows (by fun_prop) (fun x => ?_) fun y => ?_⟩
  · rw [hp]; exact key hs hb h x
  · rw [hq]
    refine Eq.trans (lintegral_congr fun x => ?_) (key hb hs (by linarith) y)
    simp only
    rw [real_inner_comm, sub_right_comm]

/-- the everywhere defined conditional law -/
theorem rowLaw_eq {p : PTwo ℝ} (hp : p.meas = gaussianReal 0 (b ^ 2).toNNReal) (x : ℝ) :
    rowLaw ε p (pot ε b s c) x = gaussianReal (c / s ^ 2 * x) (ε.1 * c / s ^ 2).toNNReal := by
  rw [← row_eq hs hb hc h x, rowLaw, hp, Measure.tilted]
  have m2 : Measurable (pot ε b s c) := measurable_pot
  set ν := gaussianReal 0 (b ^ 2).toNNReal
  have h1 : ∫⁻ y, ENNReal.ofReal (Real.exp ((⟪x, y⟫ - pot ε s b c x - pot ε b s c y) / ε.1)) ∂ν = 1 := by
    have := congrArg (fun μ : Measure ℝ => μ univ) (row_eq hs hb hc h x)
    simpa using this
  have h2 : ∫ y, Real.exp ((⟪x, y⟫ - pot ε s b c x - pot ε b s c y) / ε.1) ∂ν = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (Real.exp_pos _).le) (by fun_prop), h1, ENNReal.toReal_one]
  have h3 : ∀ y, Real.exp ((⟪x, y⟫ - pot ε b s c y) / ε.1) = Real.exp (pot ε s b c x / ε.1) * Real.exp ((⟪x, y⟫ - pot ε s b c x - pot ε b s c y) / ε.1) := fun y => by
    rw [← Real.exp_add]; congr 1; ring
  have h4 : ∫ y, Real.exp ((⟪x, y⟫ - pot ε b s c y) / ε.1) ∂ν = Real.exp (pot ε s b c x / ε.1) := by
    simp_rw [h3]; rw [integral_const_mul, h2, mul_one]
  refine congrArg _ (funext fun y => ?_)
  rw [h4, h3, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

theorem condMean_eq {q p : PTwo ℝ} (hq : q.meas = gaussianReal 0 (s ^ 2).toNNReal) (hp : p.meas = gaussianReal 0 (b ^ 2).toNNReal) (x : ℝ) :
    condMean ε q p x = c / s ^ 2 * x := by
  rw [(isDualPair hs hb hc h hq hp).condMean_eq, rowLaw_eq hs hb hc h hp, integral_id_gaussianReal]

/-- the plan as the image of a product of two Gaussian laws -/
theorem optimalPlan_eq {q p : PTwo ℝ} (hq : q.meas = gaussianReal 0 (s ^ 2).toNNReal) (hp : p.meas = gaussianReal 0 (b ^ 2).toNNReal) :
    optimalPlan ε q p = (q.meas.prod (gaussianReal 0 (ε.1 * c / s ^ 2).toNNReal)).map fun z => (z.1, c / s ^ 2 * z.1 + z.2) := by
  have m1 : Measurable (pot ε s b c) := measurable_pot
  have m2 : Measurable (pot ε b s c) := measurable_pot
  rw [(isDualPair hs hb hc h hq hp).optimalPlan_eq]
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF (by fun_prop), lintegral_prod _ (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF,
    lintegral_prod _ (by fun_prop)]
  refine lintegral_congr fun x => ?_
  have h1 : gaussianReal (c / s ^ 2 * x) (ε.1 * c / s ^ 2).toNNReal = (gaussianReal 0 (ε.1 * c / s ^ 2).toNNReal).map fun y => c / s ^ 2 * x + y := by
    rw [gaussianReal_map_const_add, zero_add]
  have h2 : ∫⁻ y, F (x, c / s ^ 2 * x + y) ∂gaussianReal 0 (ε.1 * c / s ^ 2).toNNReal = ∫⁻ y, F (x, y) ∂gaussianReal (c / s ^ 2 * x) (ε.1 * c / s ^ 2).toNNReal := by
    rw [h1, lintegral_map (by fun_prop) (by fun_prop)]
  rw [h2, ← row_eq hs hb hc h x, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop), hp]
  rfl

theorem isGaussian_optimalPlan {q p : PTwo ℝ} (hq : q.meas = gaussianReal 0 (s ^ 2).toNNReal) (hp : p.meas = gaussianReal 0 (b ^ 2).toNNReal) :
    IsGaussian (optimalPlan ε q p) := by
  have g1 : IsGaussian q.meas := hq ▸ inferInstance
  let T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.fst ℝ _ _).prod ((c / s ^ 2) • ContinuousLinearMap.fst ℝ _ _ + ContinuousLinearMap.snd ℝ _ _)
  rw [optimalPlan_eq hs hb hc h hq hp]
  exact (inferInstance : IsGaussian ((q.meas.prod (gaussianReal 0 (ε.1 * c / s ^ 2).toNNReal)).map T))

theorem integral_mul_eq {q p : PTwo ℝ} (hq : q.meas = gaussianReal 0 (s ^ 2).toNNReal) (hp : p.meas = gaussianReal 0 (b ^ 2).toNNReal) :
    ∫ z, z.1 * z.2 ∂optimalPlan ε q p = c := by
  set N := gaussianReal 0 (ε.1 * c / s ^ 2).toNNReal
  rw [optimalPlan_eq hs hb hc h hq hp, integral_map (by fun_prop) (by fun_prop)]
  have i1 : Integrable (fun x : ℝ => x ^ 2) q.meas := by simpa using q.integrable_sq
  have i2 : Integrable (fun x : ℝ => x) q.meas := q.integrable_id
  have i3 : Integrable (fun x : ℝ => x) N := (IsGaussian.integrable_id (μ := N))
  have e1 : ∀ z : ℝ × ℝ, z.1 * (c / s ^ 2 * z.1 + z.2) = c / s ^ 2 * z.1 ^ 2 + z.1 * z.2 := fun z => by ring
  simp_rw [e1]
  rw [integral_add ((i1.comp_fst N).const_mul _) (i2.mul_prod i3), integral_const_mul, integral_fun_fst (fun x : ℝ => x ^ 2), integral_prod_mul (fun x : ℝ => x) fun x : ℝ => x]
  have e2 : ∫ x, x ^ 2 ∂q.meas = s ^ 2 := by
    have h1 := variance_id_gaussianReal (μ := 0) (v := (s ^ 2).toNNReal)
    rw [variance_eq_integral aemeasurable_id] at h1
    simp only [id, integral_id_gaussianReal, sub_zero] at h1
    rw [hq, h1, Real.coe_toNNReal _ (by positivity)]
  have e3 : ∫ x, x ∂q.meas = 0 := by rw [hq, integral_id_gaussianReal]
  rw [e2, e3]
  simp; field_simp

end GaussPair
end SGF
