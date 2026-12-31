module
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.DefsB.Rest3
import SinkhornGradientFlow.Scales.Potential
import SinkhornGradientFlow.Plans.Moments
import SinkhornGradientFlow.Stationary.LineWeight
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The variance of a centred target on the line with `1/2 ≤ U'' ≤ 2` (l. 8418–8427) -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.StepText

/-- integrals over a tilted law and Lebesgue integrals -/
theorem integrable_tilted_line {U : ℝ → ℝ} {p : PTwo ℝ} (hp : HasPotential p U) {f : ℝ → ℝ} (hf : Integrable f p.meas) :
    Integrable (fun y => f y * Real.exp (-U y)) := by
  rw [show p.meas = _ from hp, integrable_tilted_iff hp.integrable_exp_neg_line] at hf
  simpa [mul_comm] using hf

theorem integral_tilted_line {U : ℝ → ℝ} {p : PTwo ℝ} (hp : HasPotential p U) (f : ℝ → ℝ) :
    ∫ y, f y ∂p.meas = (∫ y, Real.exp (-U y))⁻¹ * ∫ y, f y * Real.exp (-U y) := by
  rw [show p.meas = _ from hp, integral_tilted, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [smul_eq_mul]
  ring

/-- integration by parts: `E[Y U'(Y)] = 1` -/
theorem integral_mul_deriv_potential {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsRankTarget U p) (hi : Integrable (fun y => y * deriv U y) p.meas) :
    ∫ y, y * deriv U y ∂p.meas = 1 := by
  have h0 := h.potential.integrable_exp_neg_line
  have i1 := integrable_tilted_line h.potential hi
  have i2 := integrable_tilted_line h.potential p.integrable_id
  have d : ∀ y, HasDerivAt (fun y => y * Real.exp (-U y)) (1 * Real.exp (-U y) + y * (Real.exp (-U y) * -deriv U y)) y := fun y =>
    (hasDerivAt_id' y).fun_mul (h.hasDerivAt y).neg.exp
  have e : (fun y => 1 * Real.exp (-U y) + y * (Real.exp (-U y) * -deriv U y)) = fun y => Real.exp (-U y) - y * deriv U y * Real.exp (-U y) := by
    funext y; ring
  have k := integral_eq_zero_of_hasDerivAt_of_integrable d (by rw [e]; exact h0.sub i1) i2
  rw [e, integral_sub h0 i1] at k
  rw [integral_tilted_line h.potential, ← sub_eq_zero.1 k, inv_mul_cancel₀ (integral_exp_pos h0).ne']

/-- **l. 8418–8427**: the variance of the target -/
theorem target_variance {U : ℝ → ℝ} (hU : ContDiff ℝ 2 U) (h1 : HessianGE (1 / 2) U) (h2 : HessianLE 2 U) {p : PTwo ℝ} (hp : HasPotential p U)
    (hc : ∫ y, y ∂p.meas = 0) :
    let W : ℝ := (∫ z, (z.1 - z.2) * (deriv U z.1 - deriv U z.2) ∂(p.meas.prod p.meas)) / 2
    totalVar p / 2 ≤ W ∧ W ≤ 2 * totalVar p ∧ W = ∫ y, y * deriv U y ∂p.meas ∧ W = 1 ∧ 1 / 2 ≤ totalVar p ∧ totalVar p ≤ 2 := by
  intro W
  have h : IsRankTarget U p := ⟨hU, h1, h2, hp, hc⟩
  have mY := p.memLp_id
  have mD : MemLp (deriv U) 2 p.meas := by
    refine ((memLp_const (|deriv U 0|)).add (mY.norm.const_mul 2)).mono' h.continuous_deriv.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    have h3 := h.abs_deriv_sub_le 0 y
    rw [sub_zero] at h3
    simp only [Pi.add_apply, Real.norm_eq_abs]
    calc |deriv U y| = |deriv U 0 + (deriv U y - deriv U 0)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  have iYD : Integrable (fun y => y * deriv U y) p.meas := mY.integrable_mul mD
  have iY := p.integrable_id
  have iD := mD.integrable one_le_two
  have hv : totalVar p = ∫ y, y ^ 2 ∂p.meas := by simp [totalVar, hc]
  have j1 : Integrable (fun z : ℝ × ℝ => z.1 * deriv U z.1) (p.meas.prod p.meas) := iYD.comp_fst p.meas
  have j2 : Integrable (fun z : ℝ × ℝ => z.2 * deriv U z.2) (p.meas.prod p.meas) := iYD.comp_snd p.meas
  have j3 : Integrable (fun z : ℝ × ℝ => z.1 * deriv U z.2) (p.meas.prod p.meas) := iY.mul_prod iD
  have j4 : Integrable (fun z : ℝ × ℝ => deriv U z.1 * z.2) (p.meas.prod p.meas) := iD.mul_prod iY
  have q1 : Integrable (fun z : ℝ × ℝ => z.1 ^ 2) (p.meas.prod p.meas) := mY.integrable_sq.comp_fst p.meas
  have q2 : Integrable (fun z : ℝ × ℝ => z.2 ^ 2) (p.meas.prod p.meas) := mY.integrable_sq.comp_snd p.meas
  have q3 : Integrable (fun z : ℝ × ℝ => z.1 * z.2) (p.meas.prod p.meas) := iY.mul_prod iY
  have W1 : W = ∫ y, y * deriv U y ∂p.meas := by
    have e : (fun z : ℝ × ℝ => (z.1 - z.2) * (deriv U z.1 - deriv U z.2)) = fun z => z.1 * deriv U z.1 + z.2 * deriv U z.2 - (z.1 * deriv U z.2 + deriv U z.1 * z.2) := by
      funext z; ring
    have j12 : Integrable (fun z : ℝ × ℝ => z.1 * deriv U z.1 + z.2 * deriv U z.2) (p.meas.prod p.meas) := j1.add j2
    have j34 : Integrable (fun z : ℝ × ℝ => z.1 * deriv U z.2 + deriv U z.1 * z.2) (p.meas.prod p.meas) := j3.add j4
    have w : ∫ z : ℝ × ℝ, (z.1 - z.2) * (deriv U z.1 - deriv U z.2) ∂(p.meas.prod p.meas) = 2 * ∫ y, y * deriv U y ∂p.meas := by
      rw [e, integral_sub j12 j34, integral_add j1 j2, integral_add j3 j4, integral_prod_mul (fun y : ℝ => y) (deriv U), integral_prod_mul (deriv U) fun y : ℝ => y, hc,
        integral_fun_fst (fun y : ℝ => y * deriv U y), integral_fun_snd fun y : ℝ => y * deriv U y]
      simp; ring
    change (∫ z : ℝ × ℝ, (z.1 - z.2) * (deriv U z.1 - deriv U z.2) ∂(p.meas.prod p.meas)) / 2 = _
    rw [w]; ring
  have V1 : ∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 ∂(p.meas.prod p.meas) = 2 * totalVar p := by
    have e : (fun z : ℝ × ℝ => (z.1 - z.2) ^ 2) = fun z => z.1 ^ 2 + z.2 ^ 2 - 2 * (z.1 * z.2) := by funext z; ring
    have q12 : Integrable (fun z : ℝ × ℝ => z.1 ^ 2 + z.2 ^ 2) (p.meas.prod p.meas) := q1.add q2
    rw [e, integral_sub q12 (q3.const_mul 2), integral_add q1 q2, integral_const_mul, integral_prod_mul (fun y : ℝ => y) fun y : ℝ => y, hc,
      integral_fun_fst (fun y : ℝ => y ^ 2), integral_fun_snd fun y : ℝ => y ^ 2, hv]
    simp; ring
  have iS : Integrable (fun z : ℝ × ℝ => (z.1 - z.2) ^ 2) (p.meas.prod p.meas) :=
    ((q1.add q2).sub (q3.const_mul 2)).congr (ae_of_all _ fun z => by simp only [Pi.add_apply, Pi.sub_apply]; ring)
  have iW : Integrable (fun z : ℝ × ℝ => (z.1 - z.2) * (deriv U z.1 - deriv U z.2)) (p.meas.prod p.meas) :=
    ((j1.add j2).sub (j3.add j4)).congr (ae_of_all _ fun z => by simp only [Pi.add_apply, Pi.sub_apply]; ring)
  have pt : ∀ x y : ℝ, (x - y) ^ 2 / 2 ≤ (x - y) * (deriv U x - deriv U y) ∧ (x - y) * (deriv U x - deriv U y) ≤ 2 * (x - y) ^ 2 := fun x y => by
    rcases le_total x y with hxy | hxy
    · obtain ⟨a, b⟩ := h.deriv_sub hxy
      constructor <;> nlinarith
    · obtain ⟨a, b⟩ := h.deriv_sub hxy
      constructor <;> nlinarith
  have B1 := integral_mono (iS.div_const 2) iW fun z => (pt z.1 z.2).1
  have B2 := integral_mono iW (iS.const_mul 2) fun z => (pt z.1 z.2).2
  rw [integral_div, V1] at B1
  rw [integral_const_mul, V1] at B2
  have b1 : totalVar p / 2 ≤ W := by
    change _ ≤ (∫ z : ℝ × ℝ, (z.1 - z.2) * (deriv U z.1 - deriv U z.2) ∂(p.meas.prod p.meas)) / 2
    linarith
  have b2 : W ≤ 2 * totalVar p := by
    change (∫ z : ℝ × ℝ, (z.1 - z.2) * (deriv U z.1 - deriv U z.2) ∂(p.meas.prod p.meas)) / 2 ≤ _
    linarith
  have W2 : W = 1 := W1.trans (integral_mul_deriv_potential h iYD)
  exact ⟨b1, b2, W1, W2, by linarith, by linarith⟩

end SGF.StepText
