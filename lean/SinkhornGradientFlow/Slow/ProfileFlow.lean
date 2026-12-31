module

public import SinkhornGradientFlow.Slow.Defs
public import SinkhornGradientFlow.Slow.DampedCalc
public import SinkhornGradientFlow.Slow.FieldPoly
public import SinkhornGradientFlow.Slow.FieldFlow
public import SinkhornGradientFlow.Slow.SiteSystem
import SinkhornGradientFlow.Slow.DampedTaylor
public import SinkhornGradientFlow.Slow.DecaySource
import SinkhornGradientFlow.Slow.ZeroMean
import TauCeti.Dynamics.Flow.OfLipschitz

/-! # Proposition C.11: solutions of the damped equation near `F` and their means (l. 18286–18299) -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat BoundedContinuousFunction

noncomputable section

namespace SGF.SlowText.Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

/-! ### Two profiles -/

theorem continuous_nodeF (D : Data J e e') : Continuous fun p : (Fin D.S.n × Fin D.S'.n) × ℝ => nodeF D.h D.S D.S' p.1 :=
  (continuous_of_discreteTopology (f := nodeF D.h D.S D.S')).comp continuous_fst

theorem abs_nodeF_le (D : Data J e e') (j : Fin D.S.n × Fin D.S'.n) : |nodeF D.h D.S D.S' j| ≤ ∑ ij, |nodeF D.h D.S D.S' ij| :=
  Finset.single_le_sum (f := fun ij => |nodeF D.h D.S D.S' ij|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)

variable (D) in
/-- the profile `F` -/
def profF : D.Prof := BoundedContinuousFunction.ofNormedAddCommGroup (fun p => nodeF D.h D.S D.S' p.1) (D.continuous_nodeF) _ fun p => D.abs_nodeF_le p.1

theorem profF_apply (p : (Fin D.S.n × Fin D.S'.n) × ℝ) : D.profF p = nodeF D.h D.S D.S' p.1 := rfl

variable (D) in
/-- the initial profile, projected to the ball of radius `r` -/
theorem exists_profile_start {r : ℝ} (hr : 0 ≤ r) : ∃ f : D.Prof, (∀ p, |p.2 - nodeF D.h D.S D.S' p.1| ≤ r → f p = p.2) ∧ ‖f - D.profF‖ ≤ r := by
  have b : ∀ p : (Fin D.S.n × Fin D.S'.n) × ℝ, ‖D.clipF r p.1 p.2‖ ≤ r + ∑ ij, |nodeF D.h D.S D.S' ij| := fun p => by
    calc |D.clipF r p.1 p.2| = |(D.clipF r p.1 p.2 - nodeF D.h D.S D.S' p.1) + nodeF D.h D.S D.S' p.1| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (clipF_near hr _ _) (D.abs_nodeF_le _))
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun p => D.clipF r p.1 p.2) (D.continuous_clipF r) _ b, fun p hp => clipF_eq hp, ?_⟩
  exact (BoundedContinuousFunction.norm_le hr).2 fun p => clipF_near hr p.1 p.2

/-! ### The means along a profile -/

theorem Space.mean_add (Λ : D.Space) {x y : Λ.Ω → ℝ} (hx : Integrable x Λ.P) (hy : Integrable y Λ.P) : Λ.mean (fun w => x w + y w) = Λ.mean x + Λ.mean y := by
  funext j
  unfold Space.mean
  rw [integral_add hx.integrableOn hy.integrableOn, mul_add]
  rfl

theorem Space.mean_mul (Λ : D.Space) (c : ℝ) (x : Λ.Ω → ℝ) : Λ.mean (fun w => c * x w) = c • Λ.mean x := by
  funext j
  unfold Space.mean
  rw [integral_const_mul, Pi.smul_apply, smul_eq_mul]
  ring

theorem Space.mean_congr (Λ : D.Space) {x y : Λ.Ω → ℝ} (h : ∀ᵐ w ∂Λ.P, x w = y w) : Λ.mean x = Λ.mean y := by
  funext j
  unfold Space.mean
  rw [integral_congr_ae (ae_restrict_of_ae h)]

theorem Space.mean_site (Λ : D.Space) (y : Fin D.S.n × Fin D.S'.n → ℝ) : Λ.mean (fun w => y (Λ.siteM w)) = y := by
  funext j
  have w0 := D.wt_pos j
  unfold Space.mean
  have h : ∫ w in {w | (Λ.lab w).1 = j}, y (Λ.siteM w) ∂Λ.P = ∫ _ in {w | (Λ.lab w).1 = j}, y j ∂Λ.P := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae Λ.siteM_ae, ae_restrict_mem₀ (Λ.nullMeasurableSet_site j)] with w h1 h2
    have h2 : (Λ.lab w).1 = j := h2
    rw [← h1, h2]
  rw [h, setIntegral_const, Λ.measure_site, smul_eq_mul, inv_mul_cancel_left₀ w0.ne']

theorem Space.integrable_along (Λ : D.Space) {H₀ : Λ.Ω → ℝ} (h : Measurable H₀) (f : D.Prof) : Integrable (Λ.along H₀ f) Λ.P :=
  Integrable.of_bound (Λ.measurable_along h f).aestronglyMeasurable ‖f‖ (ae_of_all _ fun w => f.norm_coe_le_norm _)

/-- the means as a continuous linear map of the profile -/
def Space.meanL (Λ : D.Space) {H₀ : Λ.Ω → ℝ} (h : Measurable H₀) : D.Prof →L[ℝ] (Fin D.S.n × Fin D.S'.n → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => Λ.mean (Λ.along H₀ f)
      map_add' := fun f g => Λ.mean_add (Λ.integrable_along h f) (Λ.integrable_along h g)
      map_smul' := fun c f => Λ.mean_mul c (Λ.along H₀ f) } 1 fun f => by
    rw [one_mul]; exact Λ.mean_norm_le (ae_of_all _ fun w => f.norm_coe_le_norm _)

theorem Space.meanL_apply (Λ : D.Space) {H₀ : Λ.Ω → ℝ} (h : Measurable H₀) (f : D.Prof) : Λ.meanL h f = Λ.mean (Λ.along H₀ f) := rfl

/-! ### The solution -/

theorem Space.exists_label (Λ : D.Space) (j : Fin D.S.n × Fin D.S'.n) : ∃ w, (Λ.lab w).1 = j := by
  by_contra h
  push Not at h
  have h1 := Λ.measure_site j
  rw [show {w | (Λ.lab w).1 = j} = ∅ from eq_empty_of_forall_notMem h, measureReal_empty] at h1
  exact (D.wt_pos j).ne h1

variable {s : D.Selection} {cs : ℝ} (hcs : IsGramBound s cs) {k R : ℝ} (hG : GramLow s k R) (R0 : 0 ≤ R) (R1 : R ≤ 1 / 2)

include R0 hcs in
theorem profVal_F (Λ : D.Space) (H₀ : Λ.Ω → ℝ) (p) : Λ.profVal s R H₀ D.profF p = 0 := by
  have c : ∀ j, D.clipF R j (nodeF D.h D.S D.S' j) = nodeF D.h D.S D.S' j := fun j => clipF_eq (by rw [sub_self, abs_zero]; exact R0)
  have h : ∀ᵐ w ∂Λ.P, D.clipF R (Λ.siteM w) (Λ.along H₀ D.profF w) = Λ.F w := by
    filter_upwards [Λ.siteM_ae] with w hw
    have h1 : Λ.F w = nodeF D.h D.S D.S' (Λ.siteM w) := by rw [← hw]; rfl
    rw [h1, Space.along, profF_apply, c]
  obtain ⟨w, hw⟩ := Λ.exists_label p.1
  have h2 := g_F s hcs Λ w
  rw [Λ.g_poly, hw, show Λ.F w = nodeF D.h D.S D.S' p.1 by rw [← hw]; rfl] at h2
  rw [Space.profVal, Λ.dAt_congr h, Λ.theta_congr s h, profF_apply, c]
  exact h2

include hcs hG R0 R1

/-- **l. 18286–18299**: the flow of the damped field on the profiles -/
theorem exists_profile_flow : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (Λ : D.Space) (H₀ : Λ.Ω → ℝ), Measurable H₀ → ∀ r, 0 ≤ r → ∃ f W : ℝ → D.Prof,
    Continuous W ∧ (∀ u, HasDerivAt f (W u) u) ∧ (∀ p, |p.2 - nodeF D.h D.S D.S' p.1| ≤ r → f 0 p = p.2) ∧ (∀ u, ‖f u - D.profF‖ ≤ Real.exp (C₀ * |u|) * r) ∧
    ∀ u, Real.exp (C₀ * |u|) * r ≤ R → ∀ p, W u p = fieldPoly s (Λ.dAt (Λ.along H₀ (f u))) (Λ.theta s (Λ.along H₀ (f u))) p.1 (f u p) := by
  obtain ⟨C₀, hC⟩ := exists_profile_field hG R0 R1
  refine ⟨C₀, C₀.2, fun Λ H₀ mH r hr => ?_⟩
  obtain ⟨V, hV, eV⟩ := hC Λ H₀ mH
  obtain ⟨f₀, h0, h1⟩ := D.exists_profile_start hr
  have V0 : V D.profF = 0 := BoundedContinuousFunction.ext fun p => (eV _ _).trans (profVal_F hcs R0 Λ H₀ p)
  have st : ∀ u, flowOfLipschitz V hV u D.profF = D.profF := (forall_flowOfLipschitz_eq_self_iff hV _).2 V0
  have d : ∀ u, HasDerivAt (fun u => flowOfLipschitz V hV u f₀) (V (flowOfLipschitz V hV u f₀)) u := fun u => hasDerivAt_flowOfLipschitz hV f₀ u
  have near : ∀ u, ‖flowOfLipschitz V hV u f₀ - D.profF‖ ≤ Real.exp (C₀ * |u|) * r := fun u => by
    have h2 := (lipschitzWith_flowOfLipschitz hV u).dist_le_mul f₀ D.profF
    rw [st, dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.exp_nonneg _)] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _))
  refine ⟨fun u => flowOfLipschitz V hV u f₀, fun u => V (flowOfLipschitz V hV u f₀), hV.continuous.comp (continuous_iff_continuousAt.2 fun u => (d u).continuousAt), d, fun p hp => ?_, near, fun u hu p => ?_⟩
  · have e := (flowOfLipschitz V hV).map_zero_apply f₀
    simp only [e]; exact h0 p hp
  · have c : ∀ p : (Fin D.S.n × Fin D.S'.n) × ℝ, D.clipF R p.1 (flowOfLipschitz V hV u f₀ p) = flowOfLipschitz V hV u f₀ p := fun p =>
      clipF_eq (((flowOfLipschitz V hV u f₀ - D.profF).norm_coe_le_norm p).trans ((near u).trans hu))
    have c2 : (fun w => D.clipF R (Λ.siteM w) (Λ.along H₀ (flowOfLipschitz V hV u f₀) w)) = Λ.along H₀ (flowOfLipschitz V hV u f₀) := funext fun w => c (Λ.siteM w, H₀ w)
    simp only
    rw [eV, Space.profVal, c2, c]

end SGF.SlowText.Data
