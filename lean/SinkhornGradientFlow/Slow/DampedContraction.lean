module

public import SinkhornGradientFlow.Slow.Defs
public import SinkhornGradientFlow.Slow.ProfileFlow
import SinkhornGradientFlow.Slow.DampedTaylor
import SinkhornGradientFlow.Slow.DampedField
import SinkhornGradientFlow.Slow.DecaySource
import SinkhornGradientFlow.Slow.LinearDecay
import SinkhornGradientFlow.Slow.RhoCurve
import SinkhornGradientFlow.Slow.GramSolve
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Proposition C.11: the flow of the damped field contracts a small ball about `F` (l. 18286–18311) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat BoundedContinuousFunction

noncomputable section

namespace SGF.SlowText.Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

/-- a time after which `C (1+u) e^{-κu}` is at most `1/4` -/
theorem exists_contraction_time {κ : ℝ} (hκ : 0 < κ) (C : ℝ) : ∃ S : ℝ, 1 < S ∧ C * (1 + S) * Real.exp (-κ * S) ≤ 1 / 4 := by
  have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 κ hκ
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 κ hκ
  have h := (h0.add h1).const_mul C
  rw [add_zero, mul_zero] at h
  obtain ⟨S, hS, h1S⟩ := ((h.eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num)).and (eventually_gt_atTop 1)).exists
  refine ⟨S, h1S, le_trans (le_of_eq ?_) hS⟩
  rw [Real.rpow_zero, Real.rpow_one]; ring

variable {s : D.Selection} {k R : ℝ} (hG : GramLow s k R)

include hG in
/-- Taylor's formula for the damped field near `F`, for a radius that may be large -/
theorem exists_taylor (R0 : 0 ≤ R) (R1 : R ≤ 1 / 2) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : D.Space) (H : Λ.Ω → ℝ) (r : ℝ), Measurable H → (∀ᵐ w ∂Λ.P, |H w - Λ.F w| ≤ R) → 0 ≤ r → (∀ᵐ w ∂Λ.P, |H w - Λ.F w| ≤ r) →
    ∀ᵐ w ∂Λ.P, |Λ.g s H w - Λ.Dg s (fun w => H w - Λ.F w) w| ≤ C * r ^ 2 := by
  obtain ⟨-, C, C0, h⟩ := big_g_taylor s hG
  refine ⟨C, C0, fun Λ H r mH hH r0 hr => ?_⟩
  have m0 : 0 ≤ min r 1 := le_min r0 zero_le_one
  have mF : AEStronglyMeasurable Λ.F Λ.P := Λ.aestronglyMeasurable_site (nodeF D.h D.S D.S')
  have d : ∀ᵐ w ∂Λ.P, |H w - Λ.F w| ≤ min r 1 := by
    filter_upwards [hr, hH] with w a b
    exact le_min a (b.trans (R1.trans (by norm_num)))
  refine (h ⟨Λ, H, Λ.F, min r 1, mH.aestronglyMeasurable, mF, m0, min_le_right _ _, hH, ae_of_all _ fun w => by rw [sub_self, abs_zero]; exact R0, d, rfl⟩).mono fun w hw => hw.trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ m0 (min_le_left _ _) 2) C0

/-- the source in the equation of a profile solution relative to the linearized equation -/
theorem source_bound {C E : ℝ} (Er : E ≤ R) (hE : 0 ≤ E)
    (hC : ∀ (Λ : D.Space) (H : Λ.Ω → ℝ) (r : ℝ), Measurable H → (∀ᵐ w ∂Λ.P, |H w - Λ.F w| ≤ R) → 0 ≤ r → (∀ᵐ w ∂Λ.P, |H w - Λ.F w| ≤ r) →
      ∀ᵐ w ∂Λ.P, |Λ.g s H w - Λ.Dg s (fun w => H w - Λ.F w) w| ≤ C * r ^ 2)
    (Λ : D.Space) {H₀ : Λ.Ω → ℝ} (mH : Measurable H₀) {f W : D.Prof} (hf : ‖f - D.profF‖ ≤ E)
    (hW : ∀ p, W p = fieldPoly s (Λ.dAt (Λ.along H₀ f)) (Λ.theta s (Λ.along H₀ f)) p.1 (f p)) :
    ∀ᵐ w ∂Λ.P, |Λ.along H₀ W w + D.kappa * Λ.along H₀ (f - D.profF) w + siteA s (Λ.meanL mH (f - D.profF)) (Λ.siteM w)| ≤ C * E ^ 2 := by
  have eF : ∀ᵐ w ∂Λ.P, Λ.along H₀ f w - Λ.F w = Λ.along H₀ (f - D.profF) w := by
    filter_upwards [Λ.siteM_ae] with w hw
    have h1 : Λ.F w = nodeF D.h D.S D.S' (Λ.siteM w) := by rw [← hw]; rfl
    rw [h1]; rfl
  have near : ∀ᵐ w ∂Λ.P, |Λ.along H₀ f w - Λ.F w| ≤ E := eF.mono fun w hw => by
    rw [hw]; exact ((f - D.profF).norm_coe_le_norm (Λ.siteM w, H₀ w)).trans hf
  have em : Λ.mean (fun w => Λ.along H₀ f w - Λ.F w) = Λ.meanL mH (f - D.profF) := Λ.mean_congr eF
  have i : Integrable (fun w => Λ.along H₀ f w - Λ.F w) Λ.P := (Λ.integrable_along mH (f - D.profF)).congr (eF.mono fun w hw => hw.symm)
  filter_upwards [hC Λ (Λ.along H₀ f) E (Λ.measurable_along mH f) (near.mono fun w hw => hw.trans Er) hE near, eF, Λ.siteM_ae] with w h1 h2 h3
  rw [Λ.g_poly, Λ.Dg_eq i, em, h3, h2] at h1
  have h4 : Λ.along H₀ W w = fieldPoly s (Λ.dAt (Λ.along H₀ f)) (Λ.theta s (Λ.along H₀ f)) (Λ.siteM w) (Λ.along H₀ f w) := hW _
  rw [h4]
  refine le_trans (le_of_eq (congrArg abs ?_)) h1
  ring

theorem continuous_siteA_pi (s : D.Selection) : Continuous fun y => siteA s y := LinearMap.continuous_of_finiteDimensional (siteA s)

/-- the contraction for a profile solution -/
theorem profile_contraction {C₁ C E r S : ℝ} (Er : E ≤ R) (hE : 0 ≤ E) (hS : 0 ≤ S) (C0 : 0 ≤ C)
    (hC₁ : ∀ (T B ε : ℝ) (h q : ℝ → (Fin D.S.n × Fin D.S'.n) → ℝ) (j : Fin D.S.n × Fin D.S'.n) (x p : ℝ → ℝ), 0 ≤ T → 0 ≤ ε →
      (∀ u ∈ Icc 0 T, HasDerivWithinAt h (-D.kappa • h u - siteA s (h u) + q u) (Icc 0 T) u) → (∀ u ∈ Icc 0 T, ‖q u‖ ≤ ε) → ‖h 0‖ ≤ B →
      (∀ u ∈ Icc 0 T, HasDerivWithinAt x (-D.kappa * x u - siteA s (h u) j + p u) (Icc 0 T) u) → (∀ u ∈ Icc 0 T, |p u| ≤ ε) → |x 0| ≤ B →
        |x T| ≤ C₁ * (1 + T) * Real.exp (-D.kappa * T) * B + C₁ * (1 + T) ^ 2 * ε)
    (hC : ∀ (Λ : D.Space) (H : Λ.Ω → ℝ) (r : ℝ), Measurable H → (∀ᵐ w ∂Λ.P, |H w - Λ.F w| ≤ R) → 0 ≤ r → (∀ᵐ w ∂Λ.P, |H w - Λ.F w| ≤ r) →
      ∀ᵐ w ∂Λ.P, |Λ.g s H w - Λ.Dg s (fun w => H w - Λ.F w) w| ≤ C * r ^ 2)
    (Λ : D.Space) {H₀ : Λ.Ω → ℝ} (mH : Measurable H₀) {f W : ℝ → D.Prof} (cW : Continuous W) (df : ∀ u, HasDerivAt f (W u) u) (h0 : ‖f 0 - D.profF‖ ≤ r)
    (hf : ∀ u ∈ Icc 0 S, ‖f u - D.profF‖ ≤ E)
    (hW : ∀ u ∈ Icc 0 S, ∀ p, W u p = fieldPoly s (Λ.dAt (Λ.along H₀ (f u))) (Λ.theta s (Λ.along H₀ (f u))) p.1 (f u p)) :
    ∀ᵐ w ∂Λ.P, |Λ.along H₀ (f S - D.profF) w| ≤ C₁ * (1 + S) * Real.exp (-D.kappa * S) * r + C₁ * (1 + S) ^ 2 * (C * E ^ 2) := by
  set L := Λ.meanL mH with hL
  have cf : Continuous f := continuous_iff_continuousAt.2 fun u => (df u).continuousAt
  have ev : ∀ (q : ℝ → D.Prof), Continuous q → ∀ w, Continuous fun u => Λ.along H₀ (q u) w := fun q hq w => (BoundedContinuousFunction.evalCLM ℝ (Λ.siteM w, H₀ w)).continuous.comp hq
  have cx : Continuous fun u => f u - D.profF := cf.sub continuous_const
  -- the source at one label for all times
  set p : Λ.Ω → ℝ → ℝ := fun w u => Λ.along H₀ (W u) w + D.kappa * Λ.along H₀ (f u - D.profF) w + siteA s (L (f u - D.profF)) (Λ.siteM w) with hp
  have cp : ∀ w, Continuous (p w) := fun w => ((ev W cW w).add ((ev _ cx w).const_mul _)).add ((continuous_apply (Λ.siteM w)).comp ((continuous_siteA_pi s).comp (L.continuous.comp cx)))
  have bp : ∀ u ∈ Icc 0 S, ∀ᵐ w ∂Λ.P, |p w u| ≤ C * E ^ 2 := fun u hu => source_bound Er hE hC Λ mH (hf u hu) (hW u hu)
  have bpa : ∀ᵐ w ∂Λ.P, ∀ u ∈ Icc 0 S, |p w u| ≤ C * E ^ 2 := by
    have h1 : ∀ᵐ w ∂Λ.P, ∀ q : ℚ, |p w (projIcc 0 S hS q)| ≤ C * E ^ 2 := ae_all_iff.2 fun q => bp _ (projIcc 0 S hS (q : ℝ)).2
    filter_upwards [h1] with w hw u hu
    have h2 : ∀ v : ℝ, |p w (projIcc 0 S hS v)| ≤ C * E ^ 2 := fun v =>
      isClosed_property Rat.denseRange_cast (isClosed_le ((cp w).comp (continuous_subtype_val.comp continuous_projIcc)).abs continuous_const) hw v
    have h3 := h2 u
    rwa [projIcc_of_mem hS hu] at h3
  -- the means
  set q : ℝ → (Fin D.S.n × Fin D.S'.n) → ℝ := fun u => L (W u) + D.kappa • L (f u - D.profF) + siteA s (L (f u - D.profF)) with hq
  have eq : ∀ u, q u = Λ.mean fun w => p w u := fun u => by
    have i1 := Λ.integrable_along mH (W u)
    have i2 := (Λ.integrable_along mH (f u - D.profF)).const_mul D.kappa
    have i3 : Integrable (fun w => siteA s (L (f u - D.profF)) (Λ.siteM w)) Λ.P :=
      Integrable.of_bound ((measurable_of_countable (siteA s (L (f u - D.profF)))).comp Λ.measurable_siteM).aestronglyMeasurable ‖siteA s (L (f u - D.profF))‖ (ae_of_all _ fun w => norm_le_pi_norm _ _)
    have i12 : Integrable (fun w => Λ.along H₀ (W u) w + D.kappa * Λ.along H₀ (f u - D.profF) w) Λ.P := i1.add i2
    simp only [hp, hq]
    rw [Λ.mean_add i12 i3, Λ.mean_add i1 i2, Λ.mean_mul, Λ.mean_site, hL, Λ.meanL_apply, Λ.meanL_apply]
  have bq : ∀ u ∈ Icc 0 S, ‖q u‖ ≤ C * E ^ 2 := fun u hu => by rw [eq]; exact Λ.mean_norm_le (bp u hu)
  have dx : ∀ u, HasDerivAt (fun u => f u - D.profF) (W u) u := fun u => (df u).sub_const _
  have dh : ∀ u ∈ Icc 0 S, HasDerivWithinAt (fun u => L (f u - D.profF)) (-D.kappa • L (f u - D.profF) - siteA s (L (f u - D.profF)) + q u) (Icc 0 S) u := fun u _ => by
    refine (L.hasFDerivAt.comp_hasDerivAt u (dx u)).hasDerivWithinAt.congr_deriv ?_
    simp only [hq]
    module
  have b0 : ‖L (f 0 - D.profF)‖ ≤ r := (Λ.mean_norm_le (ae_of_all _ fun w => (f 0 - D.profF).norm_coe_le_norm (Λ.siteM w, H₀ w))).trans h0
  filter_upwards [bpa] with w hw
  have dw : ∀ u ∈ Icc 0 S, HasDerivWithinAt (fun u => Λ.along H₀ (f u - D.profF) w) (-D.kappa * Λ.along H₀ (f u - D.profF) w - siteA s (L (f u - D.profF)) (Λ.siteM w) + p w u) (Icc 0 S) u := fun u _ => by
    refine ((BoundedContinuousFunction.evalCLM ℝ (Λ.siteM w, H₀ w)).hasFDerivAt.comp_hasDerivAt u (dx u)).hasDerivWithinAt.congr_deriv ?_
    have e : (BoundedContinuousFunction.evalCLM ℝ (Λ.siteM w, H₀ w)) (W u) = Λ.along H₀ (W u) w := rfl
    rw [e]
    simp only [hp]
    ring
  exact hC₁ S r (C * E ^ 2) (fun u => L (f u - D.profF)) q (Λ.siteM w) (fun u => Λ.along H₀ (f u - D.profF) w) (p w) hS (by positivity) dh bq b0 dw hw
    (((f 0 - D.profF).norm_coe_le_norm (Λ.siteM w, H₀ w)).trans h0)

end SGF.SlowText.Data
