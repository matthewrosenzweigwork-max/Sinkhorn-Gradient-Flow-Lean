module

public import SinkhornGradientFlow.Slow.Defs
public import SinkhornGradientFlow.Slow.DampedCalc
public import SinkhornGradientFlow.Slow.FieldPoly
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import SinkhornGradientFlow.Slow.DampedTaylor
import SinkhornGradientFlow.Slow.DampedField
import SinkhornGradientFlow.Slow.DecaySource
import SinkhornGradientFlow.Slow.CurveMoments
import TauCeti.Dynamics.Flow.OfLipschitz

/-! # Proposition C.11: the flow of the damped field as a flow of continuous functions (l. 18286–18299)

The solution at a label is a continuous function of the site pair and of the initial position. The field on such functions
is Lipschitz after the values are projected to the ball about `F`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat BoundedContinuousFunction

noncomputable section

namespace SGF.SlowText.Data

/-- a bounded family of continuous functions that is Lipschitz in the supremum norm -/
theorem exists_bounded_field {X : Type*} [TopologicalSpace X] {A : (X →ᵇ ℝ) → X → ℝ} {C : ℝ} (hC : 0 ≤ C) (hc : ∀ f, Continuous (A f)) (hb : ∀ f p, |A f p| ≤ C)
    (hl : ∀ f f' p, |A f p - A f' p| ≤ C * ‖f - f'‖) : ∃ V : (X →ᵇ ℝ) → X →ᵇ ℝ, LipschitzWith C.toNNReal V ∧ ∀ f p, V f p = A f p := by
  refine ⟨fun f => BoundedContinuousFunction.ofNormedAddCommGroup (A f) (hc f) C (hb f), LipschitzWith.of_dist_le_mul fun f f' => ?_, fun f p => rfl⟩
  rw [Real.coe_toNNReal _ hC, dist_eq_norm, dist_eq_norm]
  exact (BoundedContinuousFunction.norm_le (mul_nonneg hC (norm_nonneg _))).2 fun p => hl f f' p

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

variable (D) in
/-- bounded continuous functions of the site pair and of the initial position -/
abbrev Prof : Type := ((Fin D.S.n × Fin D.S'.n) × ℝ) →ᵇ ℝ

/-- a measurable version of the site pair -/
def Space.siteM (Λ : D.Space) (w : Λ.Ω) : Fin D.S.n × Fin D.S'.n := (Λ.law.aemeasurable.mk Λ.lab w).1

theorem Space.measurable_siteM (Λ : D.Space) : Measurable Λ.siteM := measurable_fst.comp Λ.law.aemeasurable.measurable_mk

theorem Space.siteM_ae (Λ : D.Space) : ∀ᵐ w ∂Λ.P, (Λ.lab w).1 = Λ.siteM w := by
  filter_upwards [Λ.law.aemeasurable.ae_eq_mk] with w hw
  rw [Space.siteM, ← hw]

/-- the position given by a profile and an initial position -/
def Space.along (Λ : D.Space) (H₀ : Λ.Ω → ℝ) (f : D.Prof) (w : Λ.Ω) : ℝ := f (Λ.siteM w, H₀ w)

theorem Space.measurable_along (Λ : D.Space) {H₀ : Λ.Ω → ℝ} (h : Measurable H₀) (f : D.Prof) : Measurable (Λ.along H₀ f) :=
  f.continuous.measurable.comp (Λ.measurable_siteM.prodMk h)

/-! ### Coefficients along positions that agree almost everywhere -/

variable (s : D.Selection)

theorem Space.dAt_congr (Λ : D.Space) {H H' : Λ.Ω → ℝ} (h : ∀ᵐ w ∂Λ.P, H w = H' w) : Λ.dAt H = Λ.dAt H' := by
  funext α
  rw [Space.dAt, Space.dAt]
  refine congrArg₂ _ (integral_congr_ae ?_) rfl
  filter_upwards [h] with w hw
  rw [Space.pos, Space.pos, hw]

theorem Space.theta_congr (Λ : D.Space) {H H' : Λ.Ω → ℝ} (h : ∀ᵐ w ∂Λ.P, H w = H' w) : Λ.theta s H = Λ.theta s H' := by
  have hc : ∀ᵐ w ∂Λ.P, ∀ α, Λ.col H α w = Λ.col H' α w := h.mono fun w hw α => by rw [Space.col, Space.col, Space.pos, Space.pos, hw]
  have hg : Λ.gram s H = Λ.gram s H' := by
    funext γ γ'
    exact integral_congr_ae (hc.mono fun w hw => by simp only [hw])
  have hU : ∀ᵐ w ∂Λ.P, Λ.U H w = Λ.U H' w := hc.mono fun w hw => by rw [Space.U, Space.U, Λ.dAt_congr h]; simp only [hw]
  have ha : Λ.colAdj s H (Λ.U H) = Λ.colAdj s H' (Λ.U H') := by
    funext γ
    refine integral_congr_ae ?_
    filter_upwards [hc, hU] with w h1 h2
    simp only [h1, h2]
  have hm : Λ.m s H = Λ.m s H' := funext fun γ => congrFun (Λ.dAt_congr h) γ
  rw [Space.theta, Space.theta, hg, ha, hm]

/-! ### Uniform bounds of the coefficients -/

variable {s} {k R : ℝ} (hG : GramLow s k R) (R0 : 0 ≤ R) (R1 : R ≤ 1 / 2)
include hG R1

theorem exists_coeff_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ (Λ : D.Space) (H H' : Λ.Ω → ℝ) (r : ℝ), Measurable H → Measurable H' → 0 ≤ r →
    (∀ᵐ w ∂Λ.P, |H w - Λ.F w| ≤ R) → (∀ᵐ w ∂Λ.P, |H' w - Λ.F w| ≤ R) → (∀ᵐ w ∂Λ.P, |H w - H' w| ≤ r) →
      (∀ α ∈ orders J e e' 49 49, |Λ.dAt H α| ≤ B ∧ |Λ.dAt H' α| ≤ B ∧ |Λ.dAt H α - Λ.dAt H' α| ≤ B * r) ∧
      ∀ γ, |Λ.theta s H γ| ≤ B ∧ |Λ.theta s H' γ| ≤ B ∧ |Λ.theta s H γ - Λ.theta s H' γ| ≤ B * r := by
  have t1 := fun α : Ix J e e' => (big_dAt' (D := D) (R := R) (Q := fun _ _ => True) α).2
  have t2 := fun α : Ix J e e' => (big_dAt_diff (D := D) (R := R) (Q := fun _ _ => True) α).2
  have t3 := fun γ : s.idxR => (big_theta' (Q := fun _ _ => True) hG γ).2
  have t4 := fun γ : s.idxR => (big_theta_diff (Q := fun _ _ => True) hG γ).2
  choose C₁ C10 h1 using t1
  choose C₂ C20 h2 using t2
  choose C₃ C30 h3 using t3
  choose C₄ C40 h4 using t4
  set B := ∑ α ∈ orders J e e' 49 49, (C₁ α + C₂ α) + ∑ γ, (C₃ γ + C₄ γ) with hB
  have p1 : 0 ≤ ∑ α ∈ orders J e e' 49 49, (C₁ α + C₂ α) := Finset.sum_nonneg fun α _ => add_nonneg (C10 α) (C20 α)
  have p2 : 0 ≤ ∑ γ, (C₃ γ + C₄ γ) := Finset.sum_nonneg fun γ _ => add_nonneg (C30 γ) (C40 γ)
  have b1 : ∀ α ∈ orders J e e' 49 49, C₁ α + C₂ α ≤ B := fun α hα =>
    (Finset.single_le_sum (f := fun α => C₁ α + C₂ α) (fun α _ => add_nonneg (C10 α) (C20 α)) hα).trans (le_add_of_nonneg_right p2)
  have b2 : ∀ γ, C₃ γ + C₄ γ ≤ B := fun γ =>
    (Finset.single_le_sum (f := fun γ => C₃ γ + C₄ γ) (fun γ _ => add_nonneg (C30 γ) (C40 γ)) (Finset.mem_univ γ)).trans (le_add_of_nonneg_left p1)
  refine ⟨B, add_nonneg p1 p2, fun Λ H H' r mH mH' hr hH hH' hd => ?_⟩
  -- the pairs `(H, H')` and `(H', H)`
  have d : ∀ᵐ w ∂Λ.P, |H w - H' w| ≤ min r 1 := by
    filter_upwards [hd, hH, hH'] with w a b c
    refine le_min a ?_
    calc |H w - H' w| = |(H w - Λ.F w) - (H' w - Λ.F w)| := by rw [sub_sub_sub_cancel_right]
      _ ≤ _ := (abs_sub _ _).trans (by linarith)
  have m0 : 0 ≤ min r 1 := le_min hr zero_le_one
  let c : Pos D R fun _ _ => True := ⟨Λ, H, H', min r 1, mH.aestronglyMeasurable, mH'.aestronglyMeasurable, m0, min_le_right _ _, hH, hH', d, trivial⟩
  let c' : Pos D R fun _ _ => True := ⟨Λ, H', H, min r 1, mH'.aestronglyMeasurable, mH.aestronglyMeasurable, m0, min_le_right _ _, hH', hH, d.mono fun w hw => by rwa [abs_sub_comm], trivial⟩
  have get : ∀ {q : Prop}, (∀ᵐ _ ∂Λ.P, q) → q := fun h => h.exists.choose_spec
  refine ⟨fun α hα => ⟨?_, ?_, ?_⟩, fun γ => ⟨?_, ?_, ?_⟩⟩
  · have := get (h1 α c'); rw [pow_zero, mul_one] at this; exact this.trans (by linarith [b1 α hα, C20 α])
  · have := get (h1 α c); rw [pow_zero, mul_one] at this; exact this.trans (by linarith [b1 α hα, C20 α])
  · have := get (h2 α c); rw [pow_one] at this; exact this.trans (mul_le_mul (by linarith [b1 α hα, C10 α]) (min_le_left _ _) m0 (add_nonneg p1 p2))
  · have := get (h3 γ c'); rw [pow_zero, mul_one] at this; exact this.trans (by linarith [b2 γ, C40 γ])
  · have := get (h3 γ c); rw [pow_zero, mul_one] at this; exact this.trans (by linarith [b2 γ, C40 γ])
  · have := get (h4 γ c); rw [pow_one] at this; exact this.trans (mul_le_mul (by linarith [b2 γ, C30 γ]) (min_le_left _ _) m0 (add_nonneg p1 p2))

include R0

omit hG R1 in
theorem Space.clip_near (Λ : D.Space) (x : Λ.Ω → ℝ) : ∀ᵐ w ∂Λ.P, |D.clipF R (Λ.siteM w) (x w) - Λ.F w| ≤ R := by
  filter_upwards [Λ.siteM_ae] with w hw
  have h1 : Λ.F w = nodeF D.h D.S D.S' (Λ.siteM w) := by rw [← hw]; rfl
  rw [h1]; exact clipF_near R0 _ _

/-- the values of the field on the profiles -/
def Space.profVal (Λ : D.Space) (s : D.Selection) (R : ℝ) (H₀ : Λ.Ω → ℝ) (f : D.Prof) (p : (Fin D.S.n × Fin D.S'.n) × ℝ) : ℝ :=
  fieldPoly s (Λ.dAt fun w => D.clipF R (Λ.siteM w) (Λ.along H₀ f w)) (Λ.theta s fun w => D.clipF R (Λ.siteM w) (Λ.along H₀ f w)) p.1 (D.clipF R p.1 (f p))

theorem exists_profVal_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : D.Space) (H₀ : Λ.Ω → ℝ), Measurable H₀ → ∀ (f f' : D.Prof) (p : (Fin D.S.n × Fin D.S'.n) × ℝ),
    |Λ.profVal s R H₀ f p| ≤ C ∧ |Λ.profVal s R H₀ f p - Λ.profVal s R H₀ f' p| ≤ C * ‖f - f'‖ := by
  obtain ⟨B, B0, hB⟩ := exists_coeff_bound hG R1
  obtain ⟨C, C0, hC⟩ := exists_fieldPoly_lipschitz s R0 B0
  refine ⟨C, C0, fun Λ H₀ mH f f' p => ?_⟩
  have m : ∀ f : D.Prof, Measurable fun w => D.clipF R (Λ.siteM w) (Λ.along H₀ f w) := fun f =>
    (D.continuous_clipF R).measurable.comp (Λ.measurable_siteM.prodMk (Λ.measurable_along mH f))
  have n0 : 0 ≤ ‖f - f'‖ := norm_nonneg _
  have d : ∀ q, |f q - f' q| ≤ ‖f - f'‖ := fun q => (f - f').norm_coe_le_norm q
  generalize ‖f - f'‖ = r at n0 d ⊢
  have key := hB Λ _ _ r (m f) (m f') n0 (Λ.clip_near R0 _) (Λ.clip_near R0 _) (ae_of_all _ fun w => (clipF_lipschitz R _ _ _).trans (d (Λ.siteM w, H₀ w)))
  exact hC _ _ _ _ r key.1 key.2 n0 p.1 _ _ (clipF_near R0 p.1 (f p)) (clipF_near R0 p.1 (f' p)) ((clipF_lipschitz R _ _ _).trans (d p))

omit hG R1 R0 in
theorem Space.continuous_profVal (Λ : D.Space) (s : D.Selection) (R : ℝ) (H₀ : Λ.Ω → ℝ) (f : D.Prof) : Continuous (Λ.profVal s R H₀ f) :=
by
  have h : Continuous fun p : (Fin D.S.n × Fin D.S'.n) × ℝ => (p.1, D.clipF R p.1 (f p)) := continuous_fst.prodMk ((D.continuous_clipF R).comp (continuous_fst.prodMk f.continuous))
  exact Continuous.comp (g := fun q : (Fin D.S.n × Fin D.S'.n) × ℝ => fieldPoly s (Λ.dAt fun w => D.clipF R (Λ.siteM w) (Λ.along H₀ f w)) (Λ.theta s fun w => D.clipF R (Λ.siteM w) (Λ.along H₀ f w)) q.1 q.2)
    (continuous_fieldPoly s _ _) h

/-- the field on the profiles; its Lipschitz constant does not depend on the label space -/
theorem exists_profile_field : ∃ C₀ : ℝ≥0, ∀ (Λ : D.Space) (H₀ : Λ.Ω → ℝ), Measurable H₀ → ∃ V : D.Prof → D.Prof, LipschitzWith C₀ V ∧ ∀ f p, V f p = Λ.profVal s R H₀ f p := by
  obtain ⟨C, C0, hC⟩ := exists_profVal_bound hG R0 R1
  exact ⟨C.toNNReal, fun Λ H₀ mH => exists_bounded_field C0 (Λ.continuous_profVal s R H₀) (fun f p => (hC Λ H₀ mH f f p).1) fun f f' p => (hC Λ H₀ mH f f' p).2⟩

end SGF.SlowText.Data
