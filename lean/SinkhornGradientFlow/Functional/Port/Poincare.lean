/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
public import TauCeti.Probability.Concentration.Poincare.LogSobolev
public import SinkhornGradientFlow.Functional.Port.GibbsPotential
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Real
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Probability.Moments.Variance
import TauCeti.Probability.Concentration.Poincare.CompactSupport
import TauCeti.Probability.Moments.Convex

/-!
# The Poincaré inequality for strongly log-concave laws (port)

Provenance: TauCeti main, commit `cfcbe3fbcc2f79cbc65825f61a23f7f969c61212`, files
`TauCeti/Probability/Moments/Variance/MGF.lean`,
`TauCeti/MeasureTheory/Integral/PrekopaLeindler/UniformConvex.lean` and
`TauCeti/Probability/Concentration/Poincare/StrongConvex.lean`, which adapts LML
(https://github.com/anhhuyalex/LML, commit 17b73482f81dcb13d3aa15f20212dd7fcdfef6e2).
Changes: declarations moved to the namespace `SGF.Port`; imports adapted to the pinned v4.37.0.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped Topology

namespace SGF.Port
open SGF.Port

section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {t : ℝ}

/-- If `exp (t X)` and `exp (-t X)` are integrable, then the product of their expectations is at
least `1 + t² Var[X]`. -/
theorem one_add_sq_mul_variance_le_mgf_mul_mgf_neg
    (hpos : Integrable (fun ω ↦ Real.exp (t * X ω)) μ)
    (hneg : Integrable (fun ω ↦ Real.exp (-t * X ω)) μ) :
    1 + t ^ 2 * variance X μ ≤ mgf X μ t * mgf X μ (-t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have hXm : AEMeasurable X μ := by
    refine aemeasurable_of_integrable_exp_mul ht.symm ?_ hpos
    simp
  have hsq : Integrable (fun ω ↦ X ω ^ 2) μ := by
    simpa only [sq_abs] using integrable_pow_abs_of_integrable_exp_mul ht hpos hneg 2
  have hX : MemLp X 2 μ := (memLp_two_iff_integrable_sq hXm.aestronglyMeasurable).2 hsq
  -- Symmetrize the product of the two moment generating functions over independent copies.
  have h₁ : Integrable (fun z : Ω × Ω ↦ Real.exp (t * X z.1) * Real.exp (-t * X z.2))
      (μ.prod μ) := hpos.mul_prod hneg
  have h₂ : Integrable (fun z : Ω × Ω ↦ Real.exp (-t * X z.1) * Real.exp (t * X z.2))
      (μ.prod μ) := hneg.mul_prod hpos
  have hprod : mgf X μ t * mgf X μ (-t) =
      ∫ z, Real.cosh (t * (X z.1 - X z.2)) ∂μ.prod μ := by
    have hcosh (z : Ω × Ω) : Real.cosh (t * (X z.1 - X z.2)) =
        (Real.exp (t * X z.1) * Real.exp (-t * X z.2) +
          Real.exp (-t * X z.1) * Real.exp (t * X z.2)) / 2 := by
      rw [Real.cosh_eq, ← Real.exp_add, ← Real.exp_add]
      ring_nf
    simp_rw [hcosh]
    rw [integral_div, integral_add h₁ h₂,
      integral_prod_mul (fun ω ↦ Real.exp (t * X ω)) (fun ω ↦ Real.exp (-t * X ω)),
      integral_prod_mul (fun ω ↦ Real.exp (-t * X ω)) (fun ω ↦ Real.exp (t * X ω))]
    simp only [mgf]
    ring
  have hdiff : Integrable (fun z : Ω × Ω ↦ (X z.1 - X z.2) ^ 2) (μ.prod μ) := by
    simpa using hX.integrable_norm_sub_sq_prod
  have hvar : ∫ z, (X z.1 - X z.2) ^ 2 ∂μ.prod μ = 2 * variance X μ := by
    simpa [variance_eq_sub hX] using TauCeti.integral_norm_sub_sq_prod hX
  calc 1 + t ^ 2 * variance X μ
      = ∫ z, (1 + t ^ 2 / 2 * (X z.1 - X z.2) ^ 2) ∂μ.prod μ := by
        rw [integral_add (integrable_const _) (hdiff.const_mul _), integral_const_mul, hvar]
        simp
        ring
    _ ≤ ∫ z, Real.cosh (t * (X z.1 - X z.2)) ∂μ.prod μ := by
        refine integral_mono ((integrable_const _).add (hdiff.const_mul _)) ?_ fun z ↦ ?_
        · refine ((h₁.add h₂).div_const 2).congr (.of_forall fun z ↦ ?_)
          simp only [Pi.add_apply]
          rw [Real.cosh_eq, ← Real.exp_add, ← Real.exp_add]
          ring_nf
        · refine le_trans (le_of_eq ?_) (Real.one_add_sq_div_two_le_cosh _)
          ring
    _ = mgf X μ t * mgf X μ (-t) := hprod.symm

/-- If `E[exp (t X)] E[exp (-t X)] ≤ φ (t ^ 2)` for arbitrarily small `t > 0`, where `φ 0 = 1`, then
the variance of `X` is at most the right derivative of `φ` at zero. -/
theorem variance_le_of_mgf_mul_mgf_neg_le (hX : 0 ∈ interior (integrableExpSet X μ))
    {φ : ℝ → ℝ} {d : ℝ} (hφ₀ : φ 0 = 1) (hφ : HasDerivWithinAt φ d (Ioi 0) 0)
    (h : ∃ᶠ t in 𝓝[>] (0 : ℝ), mgf X μ t * mgf X μ (-t) ≤ φ (t ^ 2)) :
    variance X μ ≤ d := by
  have hsq : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_pow 2).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using pow_pos (mem_Ioi.1 ht) 2
  have hslope := ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hφ).comp hsq
  have hint : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ integrableExpSet X μ := mem_interior_iff_mem_nhds.1 hX
  have hint' : ∀ᶠ t in 𝓝 (0 : ℝ), -t ∈ integrableExpSet X μ :=
    (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually hint
  refine ge_of_tendsto_of_frequently hslope ?_
  refine (h.and_eventually (((hint.and hint').filter_mono nhdsWithin_le_nhds).and
    eventually_mem_nhdsWithin)).mono ?_
  rintro t ⟨ht, ⟨hpos, hneg⟩, ht₀⟩
  have ht₂ : 0 < t ^ 2 := pow_pos (mem_Ioi.1 ht₀) 2
  have hvar := one_add_sq_mul_variance_le_mgf_mul_mgf_neg hpos hneg
  rw [Function.comp_apply, slope_def_field, hφ₀, sub_zero, le_div_iff₀ ht₂]
  linarith

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- **Prékopa–Leindler for a uniformly convex potential.** Let `V` be uniformly convex with modulus
`φ` on a set `s` carrying the reference measure `ν`, and let `ν` have the Prékopa–Leindler property
at a weight `0 ≤ θ ≤ 1`. If
`(1 - θ) u x + θ v y ≤ w ((1 - θ) x + θ y) + (1 - θ) θ φ ‖x - y‖` for all `x` and `y` in `s`, then
`(∫ exp u) ^ (1 - θ) * (∫ exp v) ^ θ ≤ ∫ exp w` for the tilted measure with density proportional
to `exp (-V)`. Only `exp w` is assumed to be integrable, and `φ` may take any sign. -/
theorem UniformConvexOn.integral_exp_rpow_mul_integral_exp_rpow_le {ν : Measure E} {s : Set E}
    {φ : ℝ → ℝ} {V : E → ℝ} (hV : UniformConvexOn s φ V) {θ : ℝ} (hν : ν.HasPrekopaLeindler θ)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hs : ∀ᵐ x ∂ν, x ∈ s) {u v w : E → ℝ}
    (hw : Integrable (fun x ↦ Real.exp (w x)) (ν.tilted fun x ↦ -V x))
    (huvw : ∀ x ∈ s, ∀ y ∈ s,
      (1 - θ) * u x + θ * v y ≤ w ((1 - θ) • x + θ • y) + (1 - θ) * θ * φ ‖x - y‖) :
    (∫ x, Real.exp (u x) ∂ν.tilted fun x ↦ -V x) ^ (1 - θ) *
        (∫ x, Real.exp (v x) ∂ν.tilted fun x ↦ -V x) ^ θ ≤
      ∫ x, Real.exp (w x) ∂ν.tilted fun x ↦ -V x := by
  have hs' : ∀ᵐ x ∂ν.tilted fun x ↦ -V x, x ∈ s := (tilted_absolutelyContinuous ν _).ae_le hs
  -- At the endpoints the inequality is monotonicity of the integral.
  have hmono {u : E → ℝ} (hu : ∀ x ∈ s, u x ≤ w x) :
      ∫ x, Real.exp (u x) ∂ν.tilted (fun x ↦ -V x) ≤
        ∫ x, Real.exp (w x) ∂ν.tilted fun x ↦ -V x :=
    integral_mono_of_nonneg (.of_forall fun _ ↦ Real.exp_nonneg _) hw
      (hs'.mono fun x hx ↦ Real.exp_le_exp.2 (hu x hx))
  rcases hθ₀.eq_or_lt with rfl | hθ₀
  · simpa using hmono fun x hx ↦ by simpa using huvw x hx x hx
  rcases hθ₁.eq_or_lt with rfl | hθ₁
  · simpa using hmono fun x hx ↦ by simpa using huvw x hx x hx
  have hθ : 0 < 1 - θ := sub_pos.2 hθ₁
  by_cases hZ : Integrable (fun x ↦ Real.exp (-V x)) ν
  swap
  · simp [tilted_of_not_integrable hZ, Real.zero_rpow hθ₀.ne']
  -- Put the potential into the exponents and cut off outside `s`.
  let F (u : E → ℝ) : E → ℝ := s.indicator fun x ↦ Real.exp (u x - V x)
  have hF₀ (u : E → ℝ) (x : E) : 0 ≤ F u x := indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) x
  have hFae (u : E → ℝ) : F u =ᵐ[ν] fun x ↦ Real.exp (u x - V x) :=
    hs.mono fun x hx ↦ indicator_of_mem hx _
  have hZ₀ : 0 ≤ ∫ x, Real.exp (-V x) ∂ν := integral_nonneg fun _ ↦ Real.exp_nonneg _
  have hF (u : E → ℝ) : ∫ x, Real.exp (u x) ∂ν.tilted (fun x ↦ -V x) =
      (∫ x, F u x ∂ν) / ∫ x, Real.exp (-V x) ∂ν := by
    rw [integral_exp_tilted, integral_congr_ae (hFae u)]
    simp only [Pi.add_apply, neg_add_eq_sub]
  have hwF : Integrable (F w) ν := by
    refine (((integrable_tilted_iff hZ _).1 hw).congr (.of_forall fun x ↦ ?_)).congr (hFae w).symm
    simp only [smul_eq_mul, ← Real.exp_add, neg_add_eq_sub]
  have hPL := hν.integral hθ₀.le hθ₁.le hwF (hF₀ u) (hF₀ v) fun x y ↦ by
    by_cases hx : x ∈ s
    swap
    · simpa [F, hx, Real.zero_rpow hθ.ne'] using hF₀ w _
    by_cases hy : y ∈ s
    swap
    · simpa [F, hy, Real.zero_rpow hθ₀.ne'] using hF₀ w _
    have hm := hV.1 hx hy hθ.le hθ₀.le (sub_add_cancel 1 θ)
    have hc := hV.2 hx hy hθ.le hθ₀.le (sub_add_cancel 1 θ)
    have huv := huvw x hx y hy
    simp only [F, indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hm,
      ← Real.exp_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    simp only [smul_eq_mul] at hc
    linarith
  rw [hF, hF, hF, Real.div_rpow (integral_nonneg (hF₀ u)) hZ₀,
    Real.div_rpow (integral_nonneg (hF₀ v)) hZ₀, div_mul_div_comm,
    ← Real.rpow_add' hZ₀ (by simp), sub_add_cancel, Real.rpow_one]
  exact div_le_div_of_nonneg_right hPL hZ₀

end

section

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {κ : ℝ} {V : E → ℝ}

/-- For a differentiable `f` whose derivative is bounded by `L` and varies by less than `η` at
distance less than `δ`, and for small `t`, the increment `t (f x - f y)` is at most a term of order
`t²` in the derivative at the midpoint, up to `κ / 4 ‖x - y‖²`. -/
private theorem Differentiable.mul_sub_le_of_dist_fderiv_lt {f : E → ℝ} (hf : Differentiable ℝ f)
    {L η δ κ t : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t)
    (hL : ∀ x, ‖fderiv ℝ f x‖ ≤ L)
    (hδ : ∀ x y, dist x y < δ → dist (fderiv ℝ f x) (fderiv ℝ f y) < η)
    (htδ : 2 * (t * L) ≤ κ * δ) (x y : E) :
    t * (f x - f y) ≤
      t ^ 2 * ((‖fderiv ℝ f (midpoint ℝ x y)‖ + η) ^ 2 / κ)
        + κ / 4 * ‖x - y‖ ^ 2 := by
  set m := midpoint ℝ x y with hm
  have hxm : dist x m = ‖x - y‖ / 2 := by
    rw [hm, dist_left_midpoint, dist_eq_norm, Real.norm_two, inv_mul_eq_div]
  have hym : dist y m = ‖x - y‖ / 2 := by
    rw [hm, dist_right_midpoint, dist_eq_norm, Real.norm_two, inv_mul_eq_div]
  rcases lt_or_ge (‖x - y‖) (2 * δ) with hlt | hge
  · -- Nearby points: the derivative on the segment is within `η` of its value at the midpoint.
    have hb : ‖f x - f y‖ ≤ (‖fderiv ℝ f m‖ + η) * ‖x - y‖ := by
      refine (convex_ball m δ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun z _ ↦ hf z) (fun z hz ↦ ?_) (Metric.mem_ball.2 ?_) (Metric.mem_ball.2 ?_)
      · have h₁ := (hδ z m hz).le
        rw [dist_eq_norm] at h₁
        linarith [norm_le_norm_add_norm_sub' (fderiv ℝ f z) (fderiv ℝ f m)]
      · rw [hym]; linarith
      · rw [hxm]; linarith
    have hd := (le_abs_self _).trans hb
    refine (mul_le_mul_of_nonneg_left hd ht).trans ?_
    have hsq : 0 ≤ (κ / 2 * ‖x - y‖ - t * (‖fderiv ℝ f m‖ + η)) ^ 2 / κ := by positivity
    have heq : t ^ 2 * ((‖fderiv ℝ f m‖ + η) ^ 2 / κ) + κ / 4 * ‖x - y‖ ^ 2 -
        t * ((‖fderiv ℝ f m‖ + η) * ‖x - y‖) =
        (κ / 2 * ‖x - y‖ - t * (‖fderiv ℝ f m‖ + η)) ^ 2 / κ := by
      field_simp
      ring
    linarith
  · -- Distant points: the quadratic term dominates the Lipschitz bound.
    have hb : ‖f x - f y‖ ≤ L * ‖x - y‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun z _ ↦ hf z) (fun z _ ↦ hL z) (mem_univ _) (mem_univ _)
    have hd := (le_abs_self _).trans hb
    refine (mul_le_mul_of_nonneg_left hd ht).trans ?_
    have h₁ : t * L ≤ κ / 4 * ‖x - y‖ := by nlinarith
    have h₂ : t * (L * ‖x - y‖) ≤ κ / 4 * ‖x - y‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right h₁ (norm_nonneg (x - y))]
    have h₃ : 0 ≤ t ^ 2 * ((‖fderiv ℝ f m‖ + η) ^ 2 / κ) := by positivity
    linarith

namespace StrongConvexOn

section OpensMeasurableSpace

variable [MeasurableSpace E] [OpensMeasurableSpace E]

/-- The Poincaré inequality for a smooth function with compact support, with `‖∇f‖` enlarged by a
positive constant `η`. -/
private theorem variance_le_integral_norm_fderiv_add_sq {ν : Measure E}
    (hV : StrongConvexOn s κ V) (hκ : 0 < κ) (hν : ν.HasPrekopaLeindler (1 / 2))
    (hs : ∀ᵐ x ∂ν, x ∈ s) [IsProbabilityMeasure (ν.tilted fun x ↦ -V x)] {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) {η : ℝ} (hη : 0 < η) :
    variance f (ν.tilted fun x ↦ -V x) ≤
      κ⁻¹ * ∫ x, (‖fderiv ℝ f x‖ + η) ^ 2 ∂ν.tilted fun x ↦ -V x := by
  have hf' : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hf.continuous
  obtain ⟨L, hL⟩ := (hc.fderiv ℝ).exists_bound_of_continuous hf'
  obtain ⟨δ, hδ₀, hδ⟩ := Metric.uniformContinuous_iff.1
    ((hc.fderiv ℝ).uniformContinuous_of_continuous hf') η hη
  have hGc : Continuous fun x ↦ (‖fderiv ℝ f x‖ + η) ^ 2 / (2 * κ) := by fun_prop
  have hGB (x : E) : |(‖fderiv ℝ f x‖ + η) ^ 2 / (2 * κ)| ≤ (L + η) ^ 2 / (2 * κ) := by
    rw [abs_of_nonneg (by positivity)]
    gcongr
    exact hL x
  have hexpint {g : E → ℝ} (hg : Continuous g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) (t : ℝ) :
      Integrable (fun x ↦ Real.exp (t * g x)) (ν.tilted fun x ↦ -V x) :=
    integrable_exp_mul_of_mem_Icc hg.aemeasurable (.of_forall fun x ↦ abs_le.1 (hC x))
  have hset : integrableExpSet f (ν.tilted fun x ↦ -V x) = univ :=
    eq_univ_of_forall (hexpint hf.continuous hM)
  have hderiv := ((hasDerivWithinAt_mgf_zero
    (.of_bound hGc.aestronglyMeasurable _ (.of_forall hGB)) one_pos
    (hexpint hGc hGB 1)).mono Ioi_subset_Ici_self).fun_pow 2
  refine (variance_le_of_mgf_mul_mgf_neg_le (by simp [hset]) (by simp)
    hderiv (Eventually.frequently ?_)).trans_eq ?_
  · have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 2 * (t * L) < κ * δ := by
      refine nhdsWithin_le_nhds (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_)
      simpa using mul_pos hκ hδ₀
    filter_upwards [hev, self_mem_nhdsWithin] with t ht ht₀
    have hhalf : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
    have hPL := hV.integral_exp_rpow_mul_integral_exp_rpow_le hν (by norm_num) (by norm_num) hs
      (u := fun x ↦ t * f x) (v := fun x ↦ -t * f x) (hexpint hGc hGB (t ^ 2)) fun x _ y _ ↦ by
        have hxy := (hf.differentiable (by simp)).mul_sub_le_of_dist_fderiv_lt hκ
          (mem_Ioi.1 ht₀).le hL (fun x y ↦ @hδ x y) ht.le x y
        have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = midpoint ℝ x y := by
          rw [midpoint_eq_smul_add, smul_add, invOf_eq_inv, one_div]
        have heq (a : ℝ) : t ^ 2 * (a / (2 * κ)) = t ^ 2 * (a / κ) / 2 := by ring
        rw [hhalf, hmid, heq]
        linarith
    rw [hhalf, ← Real.mul_rpow (integral_nonneg fun _ ↦ Real.exp_nonneg _)
      (integral_nonneg fun _ ↦ Real.exp_nonneg _), ← Real.sqrt_eq_rpow] at hPL
    exact (Real.sqrt_le_left (integral_nonneg fun _ ↦ Real.exp_nonneg _)).1 hPL
  · simp only [mgf_zero, one_pow, mul_one, integral_div]
    field_simp
    push_cast
    ring

variable [FiniteDimensional ℝ E]

/-- **The Poincaré inequality for a strongly log-concave measure**, relative to a reference measure
`ν` with the Prékopa–Leindler property at weight `1 / 2`: if `ν` is carried by `s` and `V` is
`κ`-strongly convex on `s` with `κ > 0`, then the tilted measure with density proportional to
`exp (-V)` satisfies the Poincaré inequality with constant `κ⁻¹`. The function `exp (-V)` is not
assumed to be integrable: if it is not, the tilted measure is zero. -/
theorem poincareInequality_tilted {ν : Measure E} (hV : StrongConvexOn s κ V) (hκ : 0 < κ)
    (hν : ν.HasPrekopaLeindler (1 / 2)) (hs : ∀ᵐ x ∂ν, x ∈ s) :
    (ν.tilted fun x ↦ -V x).PoincareInequality κ⁻¹ := by
  rcases eq_zero_or_isProbabilityMeasure (ν.tilted fun x ↦ -V x) with h0 | hprob
  · rw [h0, Measure.PoincareInequality_def]
    simp
  rw [Measure.poincareInequality_iff_forall_hasCompactSupport]
  intro f hf hc
  have hf' : Continuous fun x ↦ ‖fderiv ℝ f x‖ := (hf.continuous_fderiv (by simp)).norm
  have hL : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 (ν.tilted fun x ↦ -V x) :=
    hf'.memLp_of_hasCompactSupport (hc.fderiv ℝ).norm
  -- Let the enlargement `η` of the gradient tend to zero.
  have hexp (η : ℝ) : ∫ x, (‖fderiv ℝ f x‖ + η) ^ 2 ∂ν.tilted (fun x ↦ -V x) =
      ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂ν.tilted (fun x ↦ -V x) +
        2 * η * ∫ x, ‖fderiv ℝ f x‖ ∂ν.tilted (fun x ↦ -V x) + η ^ 2 := by
    have hint := (hL.integrable one_le_two).const_mul (2 * η)
    have hsum : Integrable (fun x ↦ ‖fderiv ℝ f x‖ ^ 2 + 2 * η * ‖fderiv ℝ f x‖)
        (ν.tilted fun x ↦ -V x) := hL.integrable_sq.add hint
    calc ∫ x, (‖fderiv ℝ f x‖ + η) ^ 2 ∂ν.tilted (fun x ↦ -V x)
        = ∫ x, (‖fderiv ℝ f x‖ ^ 2 + 2 * η * ‖fderiv ℝ f x‖ + η ^ 2) ∂ν.tilted (fun x ↦ -V x) := by
          congr with x
          ring
      _ = _ := by
          rw [integral_add hsum (integrable_const _),
            integral_add hL.integrable_sq hint, integral_const_mul]
          simp
  have hlim : Tendsto (fun η : ℝ ↦ κ⁻¹ * ∫ x, (‖fderiv ℝ f x‖ + η) ^ 2 ∂ν.tilted fun x ↦ -V x)
      (𝓝[>] 0) (𝓝 (κ⁻¹ * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂ν.tilted fun x ↦ -V x)) := by
    simp_rw [hexp]
    exact (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
    using variance_le_integral_norm_fderiv_add_sq hV hκ hν hs hf hc hη

end OpensMeasurableSpace

/-- **The Poincaré inequality for a strongly convex potential on a convex set.** If `V` is
`κ`-strongly convex on `s` with `κ > 0`, then the probability measure on `s` with density
proportional to `exp (-V)` satisfies the Poincaré inequality with constant `κ⁻¹`. When `s` is null
this measure is zero. -/
theorem poincareInequality_tilted_restrict [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (hV : StrongConvexOn s κ V) (hκ : 0 < κ) (ρ : Measure E) [ρ.IsAddHaarMeasure] :
    ((ρ.restrict s).tilted fun x ↦ -V x).PoincareInequality κ⁻¹ := by
  -- A convex set differs from its interior by a null set.
  have hs : (interior s : Set E) =ᵐ[ρ] s :=
    interior_ae_eq_of_null_frontier (hV.1.addHaar_frontier ρ)
  rw [← Measure.restrict_congr_set hs]
  refine hV.poincareInequality_tilted hκ ?_ ?_
  · exact (Measure.hasPrekopaLeindler_of_isAddHaarMeasure ρ (by norm_num) (by norm_num)).restrict
      (by norm_num) (by norm_num) measurableSet_interior hV.1.interior
  · exact (ae_restrict_mem measurableSet_interior).mono fun x hx ↦ interior_subset hx

end StrongConvexOn

/-- **The Poincaré inequality for a strongly log-concave law.** The Gibbs law of a `κ`-strongly
convex potential with `κ > 0` satisfies the Poincaré inequality with constant `κ⁻¹`. -/
theorem StrongConvexOn.poincareInequality_gibbsMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {κ : ℝ} {V : E → ℝ}
    (hV : StrongConvexOn univ κ V) (hκ : 0 < κ) :
    (gibbsMeasure V).PoincareInequality κ⁻¹ := by
  simpa only [Measure.restrict_univ, gibbsMeasure_def] using
    hV.poincareInequality_tilted_restrict hκ volume

end

end SGF.Port
