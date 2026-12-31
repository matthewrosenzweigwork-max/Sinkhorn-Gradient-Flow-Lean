module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Algebra.MvPolynomial.Eval

/-! # Calculus along curves that solve an integral equation (used for l. 17617–17627 and 17746–17760)

All derivatives are taken almost everywhere; the fundamental theorem is the one for absolutely continuous functions. -/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace SGF.SlowText

section curve

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- a function with smaller increments than an absolutely continuous one -/
theorem ac_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : ℝ → X} {g : ℝ → Y} {a b : ℝ} (hg : AbsolutelyContinuousOnInterval g a b)
    (h : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, dist (f x) (f y) ≤ dist (g x) (g y)) : AbsolutelyContinuousOnInterval f a b := by
  rw [absolutelyContinuousOnInterval_iff] at hg ⊢
  intro ε hε
  obtain ⟨δ, δ0, hδ⟩ := hg ε hε
  refine ⟨δ, δ0, fun I hI hs => lt_of_le_of_lt (Finset.sum_le_sum fun i hi => ?_) (hδ I hI hs)⟩
  exact h _ (hI.left i hi).left _ (hI.left i hi).right

theorem ac_integral {g : ℝ → E} {a b : ℝ} (hg : IntervalIntegrable g volume a b) : AbsolutelyContinuousOnInterval (fun u => ∫ v in a..u, g v) a b := by
  refine ac_of_dist_le (hg.norm.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc) fun x hx y hy => ?_
  have ix : IntervalIntegrable g volume a x := hg.mono_set (uIcc_subset_uIcc left_mem_uIcc hx)
  have iy : IntervalIntegrable g volume a y := hg.mono_set (uIcc_subset_uIcc left_mem_uIcc hy)
  rw [dist_eq_norm, dist_eq_norm, intervalIntegral.integral_interval_sub_left ix iy, intervalIntegral.integral_interval_sub_left ix.norm iy.norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

/-- the fundamental theorem, with the derivative given almost everywhere -/
theorem ftc_of_ac {F F' : ℝ → ℝ} {b c : ℝ} (hF : AbsolutelyContinuousOnInterval F b c) (h : ∀ᵐ u, u ∈ uIcc b c → HasDerivAt F (F' u) u) :
    IntervalIntegrable F' volume b c ∧ ∫ u in b..c, F' u = F c - F b := by
  have e : ∀ᵐ u, u ∈ uIoc b c → deriv F u = F' u := h.mono fun u hu hi => (hu (uIoc_subset_uIcc hi)).deriv
  refine ⟨hF.intervalIntegrable_deriv.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 e), ?_⟩
  rw [← hF.integral_deriv_eq_sub]
  exact (intervalIntegral.integral_congr_ae e).symm

/-- the interval integral has the integrand as derivative at almost every time -/
theorem hasDerivAt_of_eq_integral {X g : ℝ → E} {b c : ℝ} (hbc : b ≤ c) (hg : IntervalIntegrable g volume b c) (hX : ∀ u ∈ Icc b c, X u = X b + ∫ v in b..u, g v) :
    ∀ᵐ u, u ∈ uIcc b c → HasDerivAt X (g u) u := by
  have h₁ : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff, measure_singleton]
  have h₂ : ∀ᵐ x : ℝ, x ≠ c := by simp [ae_iff, measure_singleton]
  filter_upwards [hg.ae_hasDerivAt_integral, h₁, h₂] with u h n1 n2 hu
  have h3 := (h hu b left_mem_uIcc).const_add (X b)
  rw [uIcc_of_le hbc] at hu
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (lt_of_le_of_ne hu.1 (Ne.symm n1)) (lt_of_le_of_ne hu.2 n2)] with v hv
  exact hX v hv

theorem ac_comp {X g : ℝ → E} {b c : ℝ} (hbc : b ≤ c) (hg : IntervalIntegrable g volume b c) (hX : ∀ u ∈ Icc b c, X u = X b + ∫ v in b..u, g v) {f : E → ℝ} (hf : ContDiff ℝ 1 f) :
    AbsolutelyContinuousOnInterval (fun u => f (X u)) b c := by
  have a1 : AbsolutelyContinuousOnInterval X b c := by
    refine ac_of_dist_le (ac_integral hg) fun x hx y hy => ?_
    rw [uIcc_of_le hbc] at hx hy
    rw [hX x hx, hX y hy, dist_add_left]
  obtain ⟨R, hR⟩ := (isCompact_uIcc.image_of_continuousOn a1.continuousOn).isBounded.subset_closedBall (0 : E)
  obtain ⟨K, hK⟩ := (hf.contDiffOn (s := Metric.closedBall (0 : E) R)).exists_lipschitzOnWith (by decide) (convex_closedBall _ _) (isCompact_closedBall _ _)
  exact hK.comp_absolutelyContinuousOnInterval (fun u hu => hR (mem_image_of_mem X hu)) a1

/-- the chain rule along a curve -/
theorem curve_chain {X g : ℝ → E} {b c : ℝ} (hbc : b ≤ c) (hg : IntervalIntegrable g volume b c) (hX : ∀ u ∈ Icc b c, X u = X b + ∫ v in b..u, g v) {f : E → ℝ} (hf : ContDiff ℝ 1 f) :
    IntervalIntegrable (fun u => ⟪gradient f (X u), g u⟫) volume b c ∧ ∫ u in b..c, ⟪gradient f (X u), g u⟫ = f (X c) - f (X b) := by
  refine ftc_of_ac (F := fun u => f (X u)) (ac_comp hbc hg hX hf) ((hasDerivAt_of_eq_integral hbc hg hX).mono fun u hu hi => ?_)
  have h0 : HasFDerivAt f ((InnerProductSpace.toDual ℝ E) (gradient f (X u))) (X u) := ((hf.differentiable (by decide)) (X u)).hasGradientAt.hasFDerivAt
  have h1 := HasFDerivAt.comp_hasDerivAt u h0 (hu hi)
  exact h1.congr_deriv (InnerProductSpace.toDual_apply_apply ..)

/-- polynomials of absolutely continuous functions -/
theorem ac_eval {σ : Type*} {x : ℝ → σ → ℝ} {b c : ℝ} (hx : ∀ i, AbsolutelyContinuousOnInterval (fun u => x u i) b c) (P : MvPolynomial σ ℝ) :
    AbsolutelyContinuousOnInterval (fun u => MvPolynomial.eval (x u) P) b c := by
  have const : ∀ k : ℝ, AbsolutelyContinuousOnInterval (fun _ => k) b c := fun k => (LipschitzWith.const k).lipschitzOnWith.absolutelyContinuousOnInterval
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using const a
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (hx i)

/-- the chain rule for means over the labels -/
theorem mean_chain [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X V : ℝ → Ω → E} {b c R : ℝ} (hbc : b ≤ c) (mX : Measurable (Function.uncurry X))
    (mV : Measurable (Function.uncurry V)) (bX : ∀ u ∈ Icc b c, ∀ᵐ w ∂P, ‖X u w‖ ≤ R) (iV : Integrable (Function.uncurry V) ((volume.restrict (Ioc b c)).prod P))
    (eqn : ∀ᵐ w ∂P, IntervalIntegrable (fun u => V u w) volume b c ∧ ∀ u ∈ Icc b c, X u w = X b w + ∫ v in b..u, V v w) {f : E → ℝ} (hf : ContDiff ℝ 1 f) :
    IntervalIntegrable (fun u => ∫ w, ⟪gradient f (X u w), V u w⟫ ∂P) volume b c ∧
      ∫ w, f (X c w) ∂P - ∫ w, f (X b w) ∂P = ∫ u in b..c, (∫ w, ⟪gradient f (X u w), V u w⟫ ∂P) := by
  have cg : Continuous (gradient f) := by
    have : gradient f = fun x => (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x) := rfl
    rw [this]
    exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv (by decide))
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn cg.continuousOn
  obtain ⟨K', hK'⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hf.continuous.continuousOn
  have mG : Measurable fun z : ℝ × Ω => ⟪gradient f (X z.1 z.2), V z.1 z.2⟫ := (cg.measurable.comp mX).inner mV
  have bd : ∀ᵐ z ∂((volume.restrict (Ioc b c)).prod P), ‖X z.1 z.2‖ ≤ R := by
    refine (Measure.ae_prod_iff_ae_ae (p := fun z : ℝ × Ω => ‖X z.1 z.2‖ ≤ R) (measurableSet_le mX.norm measurable_const)).2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu using bX u ⟨hu.1.le, hu.2⟩
  have iG : Integrable (fun z : ℝ × Ω => ⟪gradient f (X z.1 z.2), V z.1 z.2⟫) ((volume.restrict (Ioc b c)).prod P) := by
    refine (iV.norm.const_mul K).mono' mG.aestronglyMeasurable (bd.mono fun z hz => ?_)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hK _ (by simpa using hz)) (norm_nonneg _))
  have if' : ∀ u ∈ Icc b c, Integrable (fun w => f (X u w)) P := fun u hu =>
    Integrable.of_bound (hf.continuous.measurable.comp (mX.comp measurable_prodMk_left)).aestronglyMeasurable K' ((bX u hu).mono fun w hw => hK' _ (by simpa using hw))
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hbc).2 iG.integral_prod_left, ?_⟩
  rw [← integral_sub (if' c ⟨hbc, le_rfl⟩) (if' b ⟨le_rfl, hbc⟩), intervalIntegral.integral_of_le hbc, integral_integral_swap iG]
  refine integral_congr_ae (eqn.mono fun w hw => ?_)
  have := (curve_chain (X := fun u => X u w) hbc hw.1 hw.2 hf).2
  rw [intervalIntegral.integral_of_le hbc] at this
  exact this.symm

end curve

end SGF.SlowText
