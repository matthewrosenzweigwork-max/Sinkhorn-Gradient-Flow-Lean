module
public import SinkhornGradientFlow.Flow.RowCurvature
public import SinkhornGradientFlow.Flow.RowEntropy
import SinkhornGradientFlow.Flow.LipschitzNorm
import SinkhornGradientFlow.Flow.HessianLipschitz
import SinkhornGradientFlow.Flow.RowCov
import SinkhornGradientFlow.Functional.Gaussian
import SinkhornGradientFlow.Plans.OptimalPlanSpec

/-! # (sh:smooth), l. 9692–9820: the distance after the Gaussian convolution

If `S_ε(q, p) ≤ 2 ε² I(p)`, `m ≤ D²U ≤ L` and `m ε ≤ 1` then `W₂(H_ε q, H_ε p) ≤ C(L/m) ε √I(p)`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff Gradient
noncomputable section
namespace SGF
variable {d : ℕ} {ε : Coeff} {q p : PTwo (E d)} {U g : E d → ℝ} {m L k Λ : ℝ}

/-- `log a_p` differs from `-W_0 + |y|²/(2ε)` by a constant -/
theorem crossLog_self_eq (y : E d) : crossLog ε p g U y = ‖y‖ ^ 2 * (2 * ε.1)⁻¹ - rowPot ε p g U 0 y - Real.log (∫ x, Real.exp (-U x)) := by
  have hε := ε.2
  simp only [crossLog, potLog, rowPot, inner_zero_left]
  field_simp; ring

section
variable (hm : 0 < m) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (hp : HasPotential p U) (h : IsDualPair ε p p g g)
include hm hU h1 hp h

/-- **the third part of (sh:curv)**: `∇ log a_p` is Lipschitz with constant `Λ + 1/ε` -/
theorem lipschitz_gradient_crossLog (hk : 0 ≤ k) (hΛ : 0 ≤ Λ) (hc : HessianGE k (rowPot ε p g U 0) ∧ HessianLE Λ (rowPot ε p g U 0)) :
    LipschitzWith (Λ + ε.1⁻¹).toNNReal (∇ (crossLog ε p g U)) := by
  have hε := ε.2
  have h2 := contDiff_rowPot hm hU h1 hp h 0
  have h3 : LipschitzWith Λ.toNNReal (∇ (rowPot ε p g U 0)) := lipschitzWith_gradient h2 hΛ fun y v => by
    rw [abs_of_nonneg ((by positivity : 0 ≤ k * ‖v‖ ^ 2).trans (hc.1 y v))]; exact hc.2 y v
  have h4 (y : E d) : ∇ (crossLog ε p g U) y = ε.1⁻¹ • y - ∇ (rowPot ε p g U 0) y := by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt, funext (crossLog_self_eq (ε := ε) (p := p) (U := U) (g := g))]
    have a1 : HasFDerivAt (fun y : E d => ‖y‖ ^ 2) (2 • innerSL ℝ y) y := (hasStrictFDerivAt_norm_sq y).hasFDerivAt
    have a2 := (h2.differentiable (by norm_num) y).hasGradientAt.hasFDerivAt
    refine (((a1.mul_const (2 * ε.1)⁻¹).sub a2).sub_const _).congr_fderiv ?_
    ext v
    simp
    field_simp
  have h5 : LipschitzWith (ε.1⁻¹).toNNReal fun y : E d => ε.1⁻¹ • y := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), Real.coe_toNNReal _ (by positivity), dist_eq_norm]
  rw [add_comm, Real.toNNReal_add (by positivity) hΛ]
  have h6 : ∇ (crossLog ε p g U) = fun y => ε.1⁻¹ • y - ∇ (rowPot ε p g U 0) y := funext h4
  rw [h6]
  exact h5.sub h3

/-- the rows of the self plan as measures relative to the Gaussians: `dR_x/dG_{x,ε} = e^{log a_p(y) - c(x)}` -/
theorem compProd_rowKernel_heatRow (q : PTwo (E d)) : q.meas ⊗ₘ rowKernel ε p h.measurable_left =
    (q.meas ⊗ₘ heatRow d ε.1).withDensity fun z => ENNReal.ofReal
      (Real.exp (crossLog ε p g U z.2 - ((rowPotential ε p g z.1 - ‖z.1‖ ^ 2 / 2) / ε.1 - d / 2 * Real.log (2 * Real.pi * ε.1)))) := by
  have hε := ε.2
  have mg := h.measurable_left
  have hv := volume_ac_target hm hU h1 hp h
  have mG := measurable_rowPotential ε p mg
  have mr : Measurable (rightPot ε p g) := (h.contDiff_rightPot hv).continuous.measurable
  have mU : Measurable U := hU.continuous.measurable
  have ml : Measurable (potLog U) := by unfold potLog; fun_prop
  have mc : Measurable (crossLog ε p g U) := by unfold crossLog; fun_prop
  have h2 : ∀ᵐ z ∂q.meas.prod p.meas, g z.2 = rightPot ε p g z.2 := Measure.quasiMeasurePreserving_snd.ae (h.ae_eq_rightPot)
  have h3 : (fun z : E d × E d => ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - g z.2 - rowPotential ε p g z.1) / ε.1))) =ᵐ[q.meas.prod p.meas]
      fun z => ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - rightPot ε p g z.2 - rowPotential ε p g z.1) / ε.1)) := h2.mono fun z hz => by dsimp only; rw [hz]
  rw [h.compProd_rowKernel_eq q, withDensity_congr_ae h3, hp.meas_eq_potLog (target_moments hm hU h1).1,
    prod_withDensity_right (by fun_prop), ← withDensity_mul _ (by fun_prop) (by fun_prop),
    compProd_heatRow_withDensity hε _ (k := fun z => crossLog ε p g U z.2 -
      ((rowPotential ε p g z.1 - ‖z.1‖ ^ 2 / 2) / ε.1 - d / 2 * Real.log (2 * Real.pi * ε.1))) (by fun_prop)]
  congr 1; funext z
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  rw [crossLog, norm_sub_sq_real, real_inner_comm z.1 z.2]
  field_simp; ring

/-- the rows satisfy the transport inequality with constant `2/k` -/
theorem rowKernel_transport (hk : 0 < k) (hc : ∀ x, HessianGE k (rowPot ε p g U x)) (x : E d) (ν : Measure (E d)) (hν : IsProbabilityMeasure ν) :
    wassersteinEDist 2 ν (rowKernel ε p h.measurable_left x) ^ 2 ≤ ENNReal.ofReal (2 / k) * klDiv ν (rowKernel ε p h.measurable_left x) := by
  rw [rowKernel_apply, rowLaw_self_eq hm hU h1 hp h x]
  have := Port.wassersteinEDist_sq_le_klDiv_gibbsMeasure hk (HessianGE.strongConvexOn (contDiff_rowPot hm hU h1 hp h x) (hc x)) ν
  rwa [Port.gibbsMeasure_def] at this

end
end SGF
