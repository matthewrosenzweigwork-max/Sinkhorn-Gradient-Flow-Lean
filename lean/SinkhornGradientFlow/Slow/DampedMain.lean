module

public import SinkhornGradientFlow.Slow.Defs
public import SinkhornGradientFlow.Slow.ProfileFlow
import SinkhornGradientFlow.Slow.DampedField
import SinkhornGradientFlow.Slow.DecaySource
import SinkhornGradientFlow.Slow.RhoCurve
import SinkhornGradientFlow.Slow.DampedContraction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Proposition C.11: contraction of a small ball about `F` in a fixed time (l. 18286–18311) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat BoundedContinuousFunction

noncomputable section

namespace SGF.SlowText.Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

open Classical in
/-- the solution at the labels; the exceptional null set keeps the initial value -/
def Space.solution (Λ : D.Space) (H₀ : Λ.Ω → ℝ) (r : ℝ) (f : ℝ → D.Prof) (u : ℝ) (w : Λ.Ω) : ℝ :=
  if |H₀ w - nodeF D.h D.S D.S' (Λ.siteM w)| ≤ r then Λ.along H₀ (f u) w else H₀ w

variable {Λ : D.Space} {H₀ : Λ.Ω → ℝ} {r : ℝ} {f W : ℝ → D.Prof}

theorem Space.solution_ae (Λ : D.Space) {H₀ : Λ.Ω → ℝ} {r : ℝ} (h : ∀ᵐ w ∂Λ.P, |H₀ w - Λ.F w| ≤ r) (f : ℝ → D.Prof) :
    ∀ᵐ w ∂Λ.P, (Λ.lab w).1 = Λ.siteM w ∧ ∀ u, Λ.solution H₀ r f u w = Λ.along H₀ (f u) w := by
  filter_upwards [h, Λ.siteM_ae] with w h1 h2
  have h3 : Λ.F w = nodeF D.h D.S D.S' (Λ.siteM w) := by rw [← h2]; rfl
  rw [h3] at h1
  exact ⟨h2, fun u => by rw [Space.solution, ite_eq_left h1]⟩

theorem Space.measurable_solution (Λ : D.Space) {H₀ : Λ.Ω → ℝ} (mH : Measurable H₀) (r : ℝ) (cf : Continuous f) : Measurable (Function.uncurry (Λ.solution H₀ r f)) := by
  have m1 : Measurable fun q : ℝ × Λ.Ω => |H₀ q.2 - nodeF D.h D.S D.S' (Λ.siteM q.2)| :=
    ((mH.sub ((measurable_of_countable (nodeF D.h D.S D.S')).comp Λ.measurable_siteM)).comp measurable_snd).abs
  have c : Continuous fun q : ℝ × ((Fin D.S.n × Fin D.S'.n) × ℝ) => f q.1 q.2 := continuous_eval.comp ((cf.comp continuous_fst).prodMk continuous_snd)
  have m2 : Measurable fun q : ℝ × Λ.Ω => Λ.along H₀ (f q.1) q.2 := c.measurable.comp (measurable_fst.prodMk ((Λ.measurable_siteM.prodMk mH).comp measurable_snd))
  exact Measurable.ite (measurableSet_le m1 measurable_const) m2 (mH.comp measurable_snd)

variable {s : D.Selection}

/-- a profile solution gives a solution at the labels -/
theorem Space.solution_isSol (Λ : D.Space) {H₀ : Λ.Ω → ℝ} (mH : Measurable H₀) {S E : ℝ} (h : ∀ᵐ w ∂Λ.P, |H₀ w - Λ.F w| ≤ r) (cW : Continuous W) (df : ∀ u, HasDerivAt f (W u) u)
    (hf : ∀ u ∈ Icc 0 S, ‖f u - D.profF‖ ≤ E)
    (hW : ∀ u ∈ Icc 0 S, ∀ p, W u p = fieldPoly s (Λ.dAt (Λ.along H₀ (f u))) (Λ.theta s (Λ.along H₀ (f u))) p.1 (f u p)) : Λ.IsSol (Λ.g s) S (Λ.solution H₀ r f) := by
  have cf : Continuous f := continuous_iff_continuousAt.2 fun u => (df u).continuousAt
  have ae := Λ.solution_ae h f
  refine ⟨Λ.measurable_solution mH r cf, ⟨E + ‖D.profF‖, fun u hu => ?_⟩, ?_⟩
  · filter_upwards [ae] with w hw
    rw [hw.2]
    calc |f u (Λ.siteM w, H₀ w)| ≤ ‖f u‖ := (f u).norm_coe_le_norm _
      _ = ‖(f u - D.profF) + D.profF‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hf u hu) le_rfl)
  · filter_upwards [ae] with w hw u hu
    have cw : Continuous fun v => Λ.along H₀ (W v) w := (BoundedContinuousFunction.evalCLM ℝ (Λ.siteM w, H₀ w)).continuous.comp cW
    have dw : ∀ v, HasDerivAt (fun v => Λ.along H₀ (f v) w) (Λ.along H₀ (W v) w) v := fun v => by
      have h := (BoundedContinuousFunction.evalCLM ℝ (Λ.siteM w, H₀ w)).hasFDerivAt.comp_hasDerivAt v (df v)
      exact h
    have e : ∀ v ∈ Icc 0 S, Λ.g s (Λ.solution H₀ r f v) w = Λ.along H₀ (W v) w := fun v hv => by
      have h1 : ∀ᵐ w ∂Λ.P, Λ.solution H₀ r f v w = Λ.along H₀ (f v) w := ae.mono fun w hw => hw.2 v
      rw [Λ.g_poly, Λ.dAt_congr h1, Λ.theta_congr s h1, hw.1, hw.2]
      exact (hW v hv (Λ.siteM w, H₀ w)).symm
    have eu : EqOn (fun v => Λ.along H₀ (W v) w) (fun v => Λ.g s (Λ.solution H₀ r f v) w) (uIcc 0 u) := fun v hv => by
      rw [uIcc_of_le hu.1] at hv
      exact (e v ⟨hv.1, hv.2.trans hu.2⟩).symm
    refine ⟨(cw.intervalIntegrable 0 u).congr (eu.mono uIoc_subset_uIcc), ?_⟩
    rw [← intervalIntegral.integral_congr eu, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => dw v) (cw.intervalIntegrable 0 u), hw.2, hw.2]
    ring

variable (s) {cs : ℝ} (hcs : IsGramBound s cs)

include hcs

/-- **l. 18286–18311**: the flow of `g` contracts a small ball about `F` by the factor `1/2` in a fixed time `S` -/
theorem damped_contraction {R₁ : ℝ} (hR₁ : 0 < R₁) : ∃ S r₀ : ℝ, 1 < S ∧ 0 < r₀ ∧ ∀ r ∈ Ioc 0 r₀, ∀ (Λ : D.Space)
    (H₀ : Λ.Ω → ℝ), Measurable H₀ → (∀ᵐ w ∂Λ.P, |H₀ w - Λ.F w| ≤ r) → ∃ Φ, Λ.IsSol (Λ.g s) S Φ ∧ Φ 0 = H₀ ∧
      (∀ u ∈ Icc 0 S, ∀ᵐ w ∂Λ.P, |Φ u w - Λ.F w| < R₁ / 2) ∧ ∀ᵐ w ∂Λ.P, |Φ S w - Λ.F w| ≤ r / 2 := by
  obtain ⟨R, R0, R1, hG⟩ := exists_gramLow s hcs
  obtain ⟨C₀, C00, h1⟩ := exists_profile_flow hcs hG R0.le R1
  obtain ⟨C₁, C10, h2⟩ := decay_source hcs
  obtain ⟨C₂, C20, h3⟩ := exists_taylor hG R0.le R1
  obtain ⟨S, S1, hS⟩ := exists_contraction_time D.kappa_pos C₁
  have S0 : 0 ≤ S := zero_le_one.trans S1.le
  obtain ⟨G, hGd⟩ : ∃ G : ℝ, G = Real.exp (C₀ * S) := ⟨_, rfl⟩
  have G0 : 0 < G := hGd ▸ Real.exp_pos _
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = C₁ * (1 + S) ^ 2 * (C₂ * G ^ 2) := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  have p1 : 0 < min R (R₁ / 4) / G := div_pos (lt_min R0 (by linarith)) G0
  have p2 : 0 < 1 / (4 * (Q + 1)) := by positivity
  refine ⟨S, min (min R (R₁ / 4) / G) (1 / (4 * (Q + 1))), S1, lt_min p1 p2, fun r hr Λ H₀ mH hH => ?_⟩
  have r0 := hr.1.le
  have a1 : G * r ≤ min R (R₁ / 4) := by
    have := hr.2.trans (min_le_left _ _)
    rw [le_div_iff₀ G0] at this
    linarith
  have a2 : Q * r ≤ 1 / 4 := by
    have h := hr.2.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  obtain ⟨f, W, cW, df, i0, near, hW⟩ := h1 Λ H₀ mH r r0
  have hE : ∀ u ∈ Icc 0 S, Real.exp (C₀ * |u|) * r ≤ G * r := fun u hu => by
    rw [abs_of_nonneg hu.1, hGd]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hu.2 C00)) r0
  have hf : ∀ u ∈ Icc 0 S, ‖f u - D.profF‖ ≤ G * r := fun u hu => (near u).trans (hE u hu)
  have hW' : ∀ u ∈ Icc 0 S, ∀ p, W u p = fieldPoly s (Λ.dAt (Λ.along H₀ (f u))) (Λ.theta s (Λ.along H₀ (f u))) p.1 (f u p) := fun u hu =>
    hW u ((hE u hu).trans (a1.trans (min_le_left _ _)))
  have ae := Λ.solution_ae hH f
  have eF : ∀ᵐ w ∂Λ.P, ∀ u, Λ.solution H₀ r f u w - Λ.F w = Λ.along H₀ (f u - D.profF) w := by
    filter_upwards [ae] with w hw u
    have h3 : Λ.F w = nodeF D.h D.S D.S' (Λ.siteM w) := by rw [← hw.1]; rfl
    rw [hw.2, h3]; rfl
  refine ⟨Λ.solution H₀ r f, Λ.solution_isSol mH hH cW df hf hW', ?_, fun u hu => ?_, ?_⟩
  · funext w
    unfold Space.solution
    split_ifs with h
    · exact i0 (Λ.siteM w, H₀ w) h
    · rfl
  · filter_upwards [eF] with w hw
    rw [hw]
    calc _ ≤ G * r := ((f u - D.profF).norm_coe_le_norm (Λ.siteM w, H₀ w)).trans (hf u hu)
      _ ≤ R₁ / 4 := a1.trans (min_le_right _ _)
      _ < _ := by linarith
  · have h0 : ‖f 0 - D.profF‖ ≤ r := (near 0).trans_eq (by rw [abs_zero, mul_zero, Real.exp_zero, one_mul])
    have fin := profile_contraction (a1.trans (min_le_left _ _)) (mul_nonneg G0.le r0) S0 C20 h2 h3 Λ mH cW df h0 hf hW'
    filter_upwards [eF, fin] with w hw h4
    rw [hw]
    refine h4.trans ?_
    calc _ = C₁ * (1 + S) * Real.exp (-D.kappa * S) * r + Q * r * r := by rw [hQ]; ring
      _ ≤ 1 / 4 * r + 1 / 4 * r := add_le_add (mul_le_mul_of_nonneg_right hS r0) (mul_le_mul_of_nonneg_right a2 r0)
      _ = _ := by ring

end SGF.SlowText.Data
