module
public import SinkhornGradientFlow.Interval.ExpIntegral
public import SinkhornGradientFlow.Interval.HeatPotential
public import SinkhornGradientFlow.Interval.MeshFlowLimit
import Mathlib.Tactic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # The bridge kernel of `𝒱`

(sc:kernel), manuscript lines 11025-11094, for the weight `B = e^{y²/2 - W}`: in the form
`K(x,y) B(y) = g_1(x) ∫_y^∞ (r - x - b_1(x)) e^{xr - W(r)} dr`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace SGF

/-- `(r - B_{s,p}(x)) e^{xr - W(r)}`, with `B_{s,p}(x) = x + b_1(x)` -/
def tailDensity (W : ℝ → ℝ) (x r : ℝ) : ℝ := (r - (x + weightB W 1 x)) * (Real.exp (x * r) * Real.exp (-W r))

/-- `∫_y^∞ (r - B_{s,p}(x)) e^{xr - W(r)} dr` -/
def tailInt (W : ℝ → ℝ) (x y : ℝ) : ℝ := ∫ r in Ioi y, tailDensity W x r

namespace IsHeatWeight
variable {W : ℝ → ℝ} {m C : ℝ} (h : IsHeatWeight W m C)
include h

theorem continuous_tailDensity (x : ℝ) : Continuous (tailDensity W x) := by
  have := h.continuous_W
  unfold tailDensity; fun_prop

theorem integrable_tailDensity_mul (x : ℝ) {φ : ℝ → ℝ} (hφ : Measurable φ) {M : ℝ} (hM : ∀ r, |φ r| ≤ M) :
    Integrable (fun r => φ r * tailDensity W x r) ∧ ∫ r, φ r * tailDensity W x r =
      expInt (lineMeasure W) φ 1 x - (x + weightB W 1 x) * expInt (lineMeasure W) φ 0 x := by
  have i1 := h.allExp.integrable hφ.aestronglyMeasurable hM 1 x
  have i0 := h.allExp.integrable hφ.aestronglyMeasurable hM 0 x
  rw [integrable_lineMeasure h.continuous_W] at i1 i0
  have e : (fun r => φ r * tailDensity W x r) = fun r => r ^ 1 * φ r * Real.exp (x * r) * Real.exp (-W r) -
      (x + weightB W 1 x) * (r ^ 0 * φ r * Real.exp (x * r) * Real.exp (-W r)) := by
    funext r; simp only [tailDensity]; ring
  rw [e]
  refine ⟨i1.sub (i0.const_mul _), ?_⟩
  rw [integral_sub i1 (i0.const_mul _), integral_const_mul, expInt, expInt, integral_lineMeasure h.continuous_W,
    integral_lineMeasure h.continuous_W]

theorem integrable_tailDensity (x : ℝ) : Integrable (tailDensity W x) := by
  have := (h.integrable_tailDensity_mul x (φ := fun _ => 1) measurable_const (M := 1) (by simp)).1
  simpa only [one_mul] using this

theorem hasDerivAt_tailInt (x y : ℝ) : HasDerivAt (tailInt W x) (-tailDensity W x y) y := by
  have hi := h.integrable_tailDensity x
  have e : tailInt W x = fun y => tailInt W x 0 - ∫ r in (0 : ℝ)..y, tailDensity W x r := by
    funext y
    have := intervalIntegral.integral_Ioi_sub_Ioi' (hi.integrableOn (s := Ioi 0)) (hi.integrableOn (s := Ioi y))
    rw [tailInt, tailInt]; linarith
  rw [e]
  exact (((h.continuous_tailDensity x).integral_hasStrictDerivAt 0 y).hasDerivAt).const_sub _

theorem tendsto_tailInt (x : ℝ) : Tendsto (tailInt W x) atTop (𝓝 0) := by
  have hi := h.integrable_tailDensity x
  have h1 := intervalIntegral_tendsto_integral_Ioi 0 (hi.integrableOn (s := Ioi 0)) tendsto_id
  have e : tailInt W x = fun y => tailInt W x 0 - ∫ r in (0 : ℝ)..y, tailDensity W x r := by
    funext y
    have := intervalIntegral.integral_Ioi_sub_Ioi' (hi.integrableOn (s := Ioi 0)) (hi.integrableOn (s := Ioi y))
    rw [tailInt, tailInt]; linarith
  rw [e]
  have := h1.const_sub (tailInt W x 0)
  simpa only [tailInt, sub_self, id] using this

theorem poly_of_bounded {φ : ℝ → ℝ} (hc : Continuous φ) {M : ℝ} (hM : ∀ r, |φ r| ≤ M) : PolyGrowth φ :=
  ⟨hc, M, 0, fun y => by simpa using hM y⟩

/-- `f_1(x) = g_1(x) ∫ ψ(r) (r - B_{s,p}(x)) e^{xr - W(r)} dr` -/
theorem testF_one {ψ η : ℝ → ℝ} {M : ℝ} (hψ : IsTestFn ψ η M) (x : ℝ) :
    testF W ψ η 1 x = heatKernel 1 x * ∫ r, ψ r * tailDensity W x r := by
  have hm : Measurable ψ := hψ.poly.1.measurable
  have h1 := h.hasDerivAt_w hψ le_rfl x
  have h2 : HasDerivAt (gaussAvg (fun y => ψ y * heatWeight W y) 1) (-x * heatKernel 1 x * expInt (lineMeasure W) ψ 0 x +
      heatKernel 1 x * expInt (lineMeasure W) ψ 1 x) x := by
    rw [show gaussAvg (fun y => ψ y * heatWeight W y) 1 = _ from funext (h.gaussAvg_one_eq hψ.poly)]
    exact (hasDerivAt_heatKernel_one x).fun_mul (h.hasDerivAt_expInt ψ hm hψ.le 0 x)
  rw [h.testF_eq hψ le_rfl, h1.unique h2, h.gaussAvg_one_eq hψ.poly, (h.integrable_tailDensity_mul x hm hψ.le).2]
  ring

/-- integration by parts against a test function -/
theorem integral_test_mul_tailDensity {ψ η : ℝ → ℝ} {M : ℝ} (hψ : IsTestFn ψ η M) {R : ℝ} (hR : ∀ r ≤ R, ψ r = 0)
    (hη : HasCompactSupport η) (x : ℝ) : ∫ r, ψ r * tailDensity W x r = ∫ y, η y * tailInt W x y := by
  have hT : Continuous (tailInt W x) := continuous_iff_continuousAt.2 fun y => (h.hasDerivAt_tailInt x y).continuousAt
  have i1 := (h.integrable_tailDensity_mul x hψ.poly.1.measurable hψ.le).1
  have h1 := integral_mul_deriv_eq_deriv_mul (u := ψ) (u' := η) (v := tailInt W x) (v' := fun y => -tailDensity W x y)
    (a' := 0) (b' := 0) (fun y _ => hψ.hasDerivAt y) (fun y _ => h.hasDerivAt_tailInt x y)
    (i1.neg.congr (.of_forall fun r => by simp)) ((hψ.continuous.mul hT).integrable_of_hasCompactSupport hη.mul_right)
    (tendsto_const_nhds.congr' ((eventually_le_atBot R).mono fun r hr => by simp [hR r hr])) (by
      refine squeeze_zero_norm (a := fun y => M * |tailInt W x y|) (fun y => ?_) ?_
      · simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]; gcongr; exact hψ.le y
      · simpa using (h.tendsto_tailInt x).abs.const_mul M)
  simp only [mul_neg, integral_neg, sub_self, zero_sub, neg_inj] at h1
  exact h1

end IsHeatWeight

/-- primitives of continuous functions with compact support are test functions -/
theorem exists_isTestFn {g : ℝ → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) :
    ∃ (ψ : ℝ → ℝ) (M R : ℝ), IsTestFn ψ g M ∧ ∀ r ≤ R, ψ r = 0 := by
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall 0
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hg
  have hi : Integrable g := hg.integrable_of_hasCompactSupport hs
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hI0 : 0 ≤ ∫ r, |g r| := integral_nonneg fun _ => abs_nonneg _
  refine ⟨fun r => ∫ t in (-R - 1)..r, g t, (∫ r, |g r|) + B, -R - 1, ⟨fun y => (hg.integral_hasStrictDerivAt _ y).hasDerivAt, hg,
    fun y => ?_, fun y => ?_⟩, fun r hr => ?_⟩
  · refine le_trans ?_ (le_add_of_nonneg_right hB0)
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm_uIoc).trans ?_
    simp only [Real.norm_eq_abs]
    exact setIntegral_le_integral hi.abs (.of_forall fun _ => abs_nonneg _)
  · have := hB y; rw [Real.norm_eq_abs] at this; linarith
  · refine (intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => ?_).trans (by simp)
    rw [uIcc_of_ge hr] at ht
    by_contra hcon
    have h1 := hR (subset_tsupport g hcon)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at h1
    linarith [ht.2, h1.1]

namespace IsHeatWeight
variable {W : ℝ → ℝ} {m C : ℝ} (h : IsHeatWeight W m C)
include h

theorem integral_bridgeKernel_mul {g ψ : ℝ → ℝ} {M : ℝ} (hψ : IsTestFn ψ g M) (hs : HasCompactSupport g) (x : ℝ) :
    ∫ y, bridgeKernel (weightV W) x y * (heatWeight W y * g y) = testF W ψ g 1 x := by
  obtain ⟨K, -, hK⟩ := exists_isBridgePotential h.convex.pos h.C_nonneg
  have hD := hK W h
  have hB := h.continuous_weight
  have hgc := hψ.continuous
  have hcg : Continuous fun y => heatWeight W y * g y := hB.mul hgc
  have hig : Integrable fun y => heatWeight W y * g y := hcg.integrable_of_hasCompactSupport hs.mul_left
  have e0 : testF W ψ g 0 = fun y => heatWeight W y * g y := funext fun y => h.testF_zero y
  have h1 := h.tendsto_meshFlow hψ (by rw [e0]; exact hig) x
  refine tendsto_nhds_unique ?_ h1
  simp only [e0]
  have hw (n j : ℕ) := (hD.isMeshPotential (isMesh_midTime n)).isMeshWeight (δ := 1 / ((n + 1 : ℕ) : ℝ)) (by positivity) j
  have hk1 (y : ℝ) : heatKernel 1 (x - y) ≤ (√(2 * Real.pi * 1))⁻¹ := by
    unfold heatKernel
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    rw [neg_div]; have : 0 ≤ (x - y) ^ 2 / (2 * 1) := by positivity
    linarith
  refine tendsto_integral_of_dominated_convergence (fun y => (√(2 * Real.pi * 1))⁻¹ * Real.exp K * |heatWeight W y * g y|)
    (fun n => ?_) (hig.abs.const_mul _) (fun n => .of_forall fun y => ?_) (.of_forall fun y => ?_)
  · have hc := (meshKernel_spec (isMesh_midTime n) (hw n) (n + 1)).2.1
    have : Continuous fun y => meshKernel (midTime n) (midpointWeight W n) (n + 1) x y :=
      hc.comp (g := fun p : ℝ × ℝ => meshKernel (midTime n) (midpointWeight W n) (n + 1) p.1 p.2) (f := fun y => (x, y)) (by fun_prop)
    exact (this.mul hcg).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [show meshKernel (midTime n) (midpointWeight W n) (n + 1) x y = _ from meshKernel_eq_bridge (isMesh_midTime n) (hw n) n x y, abs_mul,
      abs_of_nonneg (show 0 ≤ heatKernel 1 (x - y) by unfold heatKernel; positivity)]
    refine mul_le_mul (hk1 y) ?_ (abs_nonneg _) (by positivity)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := Real.exp K) (.of_forall fun v => ?_)).trans (by simp)
    refine (abs_prod_weight_le (hw n) _ _).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]; congr 1; field_simp
  · exact (tendsto_meshKernel hD isMesh_midTime inCells_midTime x y).mul_const _

/-- **(sc:kernel) for the weight `e^{y²/2 - W}`** -/
theorem bridgeKernel_mul_weight (x y : ℝ) : bridgeKernel (weightV W) x y * heatWeight W y = heatKernel 1 x * tailInt W x y := by
  obtain ⟨K, -, hK⟩ := exists_isBridgePotential h.convex.pos h.C_nonneg
  have hT : Continuous (tailInt W x) := continuous_iff_continuousAt.2 fun y => (h.hasDerivAt_tailInt x y).continuousAt
  have hKc : Continuous fun y => bridgeKernel (weightV W) x y :=
    (hK W h).continuous_bridgeKernel.comp (f := fun y => (x, y)) (by fun_prop)
  have c1 : Continuous fun y => bridgeKernel (weightV W) x y * heatWeight W y := hKc.mul h.continuous_weight
  have c2 : Continuous fun y => heatKernel 1 x * tailInt W x y := hT.const_mul _
  have h1 : ∀ᵐ y, bridgeKernel (weightV W) x y * heatWeight W y = heatKernel 1 x * tailInt W x y := by
    refine ae_eq_of_integral_contDiff_smul_eq c1.locallyIntegrable c2.locallyIntegrable fun g hg hs => ?_
    obtain ⟨ψ, M, R, hψ, hR⟩ := exists_isTestFn hg.continuous hs
    have h2 := h.integral_bridgeKernel_mul hψ hs x
    rw [h.testF_one hψ, h.integral_test_mul_tailDensity hψ hR hs, ← integral_const_mul] at h2
    refine Eq.trans (integral_congr_ae (.of_forall fun y => ?_)) (h2.trans (integral_congr_ae (.of_forall fun y => ?_)))
    · simp only [smul_eq_mul]; ring
    · simp only [smul_eq_mul]; ring
  exact congrFun ((c1.ae_eq_iff_eq volume c2).1 h1) y

end IsHeatWeight
end SGF
