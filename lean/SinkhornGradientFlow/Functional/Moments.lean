module
public import SinkhornGradientFlow.Defs.Basic
public import SinkhornGradientFlow.Functional.Port.GibbsPotential
import TauCeti.Analysis.Calculus.Taylor.Integral

/-!
# Gaussian moments of a strongly log-concave law (F6)

The convention after (class) in the manuscript: for `U` of class `C²` with `D²U ≥ m > 0`, the
normalised density `e^{-U}` exists and has a Gaussian moment. The lower Hessian bound is first
turned into strong convexity along segments.
-/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The Hessian bound `D²U ≥ m` implies `m`-strong convexity, for `m` of either sign. -/
theorem HessianGE.strongConvexOn {U : V → ℝ} {m : ℝ} (hU : ContDiff ℝ 2 U) (h : HessianGE m U) :
    StrongConvexOn univ m U := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  set v := y - x with hv
  set c := m * ‖v‖ ^ 2 with hc
  -- the restriction to the line through `x` and `y`
  have hline (t : ℝ) : iteratedDeriv 2 (fun s : ℝ => U (x + s • v)) t =
      iteratedFDeriv ℝ 2 U (x + t • v) fun _ => v :=
    ContDiffAt.iteratedDeriv_comp_add_smul (n := 2) hU.contDiffAt
  have hsm : ContDiff ℝ 2 fun s : ℝ => U (x + s • v) := hU.comp (by fun_prop)
  have hq (t : ℝ) : ‖x + t • v‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * ⟪x, v⟫ + t ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  have hconv : ConvexOn ℝ univ fun s : ℝ => U (x + s • v) - m / 2 * ‖x + s • v‖ ^ 2 := by
    have hsm' : ContDiff ℝ 2 fun s : ℝ => m / 2 * ‖x + s • v‖ ^ 2 := by simp_rw [hq]; fun_prop
    refine convexOn_of_deriv2_nonneg' convex_univ
      ((hsm.sub hsm').differentiable (by norm_num)).differentiableOn
      (((hsm.sub hsm').differentiable_deriv_two).differentiableOn) fun t _ => ?_
    have hsec : iteratedDeriv 2 (fun s : ℝ => m / 2 * ‖x + s • v‖ ^ 2) t = c := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have h1 : (deriv fun s : ℝ => m / 2 * ‖x + s • v‖ ^ 2) =
          fun s => m / 2 * (2 * ⟪x, v⟫ + 2 * s * ‖v‖ ^ 2) := by
        funext s
        have hd : HasDerivAt (fun s : ℝ => m / 2 * (‖x‖ ^ 2 + 2 * s * ⟪x, v⟫ + s ^ 2 * ‖v‖ ^ 2))
            (m / 2 * (2 * 1 * ⟪x, v⟫ + (2 * s ^ 1 * 1) * ‖v‖ ^ 2)) s :=
          (((((hasDerivAt_id' s).const_mul 2).mul_const _).const_add _).add
            (((hasDerivAt_id' s).pow 2).mul_const _)).const_mul _
        simp_rw [hq]
        rw [hd.deriv]; ring
      have hd : HasDerivAt (fun s : ℝ => m / 2 * (2 * ⟪x, v⟫ + 2 * s * ‖v‖ ^ 2))
          (m / 2 * (2 * 1 * ‖v‖ ^ 2)) t :=
        ((((hasDerivAt_id' t).const_mul 2).mul_const _).const_add _).const_mul _
      rw [h1, hd.deriv, hc]; ring
    have h2 := h (x + t • v) v
    have hfun : (fun _ : Fin 2 => v) = ![v, v] := by ext i; fin_cases i <;> rfl
    have : iteratedDeriv 2 (fun s : ℝ => U (x + s • v) - m / 2 * ‖x + s • v‖ ^ 2) t =
        iteratedDeriv 2 (fun s : ℝ => U (x + s • v)) t -
          iteratedDeriv 2 (fun s : ℝ => m / 2 * ‖x + s • v‖ ^ 2) t :=
      iteratedDeriv_fun_sub hsm.contDiffAt hsm'.contDiffAt
    rw [← iteratedDeriv_eq_iterate, this, hsec, hline, hfun]
    linarith
  have := hconv.2 (mem_univ 0) (mem_univ 1) ha hb hab
  have hpt : a • x + b • y = x + b • v := by
    rw [hv, eq_sub_of_add_eq hab]; module
  simpa [hpt, hv] using this

theorem target_moments {U : V → ℝ} {m : ℝ} (hm : 0 < m) (hU : ContDiff ℝ 2 U) (h : HessianGE m U) :
    Integrable (fun x => Real.exp (-U x)) volume ∧ IsProbabilityMeasure (volume.tilted fun x : V => -U x) ∧
      HasFiniteMoment 2 (volume.tilted fun x : V => -U x) ∧ HasGaussianMoment (volume.tilted fun x : V => -U x) := by
  have hV := HessianGE.strongConvexOn hU h
  have hi := Port.StrongConvexOn.integrable_exp_neg hV hm volume
  have hp : IsProbabilityMeasure (volume.tilted fun x : V => -U x) := isProbabilityMeasure_tilted hi
  refine ⟨hi, hp, ?_, m / 4, by positivity, ?_⟩
  · have := Port.StrongConvexOn.integrable_norm_pow_gibbsMeasure hV hm 2
    rw [Port.gibbsMeasure_def] at this
    exact hasFiniteMoment_iff_memLp_id.2
      ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 this)
  · have := Port.StrongConvexOn.integrable_exp_mul_sq_norm_gibbsMeasure hV (c := m / 4) (by linarith)
    rwa [Port.gibbsMeasure_def] at this

end SGF
