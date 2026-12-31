module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Flow.Paths
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import TauCeti.Analysis.ODE.VariationalEquation
public import TauCeti.Dynamics.Flow.Volume

/-! # The flow of a field cut off outside a ball

(jac) of the manuscript (lines 3087–3096) for a field cut off outside a ball. The cut-off field has a global flow; its
trajectories staying in the ball are the paths of the original field, and the determinant of its derivative is the
exponential of the integrated divergence. No growth bound of the original field is used. -/

public section
open MeasureTheory Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {v : ℝ → V → V} {T : ℝ}

/-- a compactly supported cut-off in space and a clamp in time make a `C¹` field globally Lipschitz -/
theorem exists_cutoff_field (hv : Continuous (Function.uncurry v)) (hd : ∀ t, Differentiable ℝ (v t))
    (hdc : Continuous fun z : ℝ × V => fderiv ℝ (v z.1) z.2) (hT : 0 ≤ T) (R : ℝ) :
    ∃ (w : ℝ → V → V) (K : ℝ≥0), Continuous (Function.uncurry w) ∧ (∀ t, LipschitzWith K (w t)) ∧
      (∀ t, Differentiable ℝ (w t)) ∧ (Continuous fun z : ℝ × V => fderiv ℝ (w z.1) z.2) ∧
      ∀ t ∈ Icc 0 T, ∀ x, ‖x‖ ≤ R → w t x = v t x ∧ fderiv ℝ (w t) x = fderiv ℝ (v t) x := by
  let χ : ContDiffBump (0 : V) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  let c : ℝ → ℝ := fun t => max 0 (min t T)
  have hc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hcm (t : ℝ) : c t ∈ Icc 0 T := ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hct {t : ℝ} (ht : t ∈ Icc 0 T) : c t = t := by simp only [c]; rw [min_eq_left ht.2, max_eq_right ht.1]
  have hχ : ContDiff ℝ 1 χ := χ.contDiff
  have hχd : Differentiable ℝ χ := hχ.differentiable one_ne_zero
  let w : ℝ → V → V := fun t x => χ x • v (c t) x
  have hw : Continuous (Function.uncurry w) :=
    (χ.continuous.comp continuous_snd).smul (hv.comp ((hc.comp continuous_fst).prodMk continuous_snd))
  have hwd (t : ℝ) : Differentiable ℝ (w t) := hχd.smul (hd (c t))
  have hfd (t : ℝ) (x : V) : fderiv ℝ (w t) x =
      χ x • fderiv ℝ (v (c t)) x + (fderiv ℝ χ x).smulRight (v (c t) x) := fderiv_fun_smul (hχd x) (hd (c t) x)
  have hwdc : Continuous fun z : ℝ × V => fderiv ℝ (w z.1) z.2 := by
    simp only [hfd]
    refine ((χ.continuous.comp continuous_snd).smul (hdc.comp ((hc.comp continuous_fst).prodMk continuous_snd))).add ?_
    have h1 : Continuous fun z : ℝ × V => fderiv ℝ χ z.2 := (hχ.continuous_fderiv one_ne_zero).comp continuous_snd
    have h2 : Continuous fun z : ℝ × V => v (c z.1) z.2 := hv.comp ((hc.comp continuous_fst).prodMk continuous_snd)
    exact ((StrongDual.smulRightL ℝ V V).continuous.comp h1).clm_apply h2
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
    (isCompact_closedBall (0 : V) (|R| + 2))).exists_bound_of_continuousOn hwdc.continuousOn
  have hw_clamp (t : ℝ) : w (c t) = w t := by
    funext x; simp only [w]; rw [hct (hcm t)]
  refine ⟨w, C.toNNReal, hw, fun t => ?_, hwd, hwdc, fun t ht x hx => ?_⟩
  · refine lipschitzWith_of_nnNorm_fderiv_le (hwd t) fun x => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    by_cases hx : x ∈ Metric.closedBall (0 : V) (|R| + 2)
    · rw [← hw_clamp t]
      exact (hC (c t, x) ⟨hcm t, hx⟩).trans (Real.le_coe_toNNReal C)
    · -- outside the support
      have h0 : χ =ᶠ[𝓝 x] fun _ => 0 := by
        have h1 : x ∉ tsupport χ := by rw [χ.tsupport_eq]; exact hx
        exact notMem_tsupport_iff_eventuallyEq.1 h1
      have h2 : w t =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [h0] with y hy; simp only [w]; rw [hy, zero_smul]
      rw [h2.fderiv_eq]
      simp
  · have hx' : x ∈ Metric.ball (0 : V) (|R| + 1) := by
      rw [mem_ball_zero_iff]; linarith [le_abs_self R]
    have h1 : w t =ᶠ[𝓝 x] v t := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx'] with y hy
      simp only [w]
      rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_smul, hct ht]
    exact ⟨h1.eq_of_nhds, h1.fderiv_eq⟩

/-- **the flow of the cut-off field** -/
theorem exists_cutoff_flow (hv : Continuous (Function.uncurry v)) (hd : ∀ t, Differentiable ℝ (v t))
    (hdc : Continuous fun z : ℝ × V => fderiv ℝ (v z.1) z.2) (hT : 0 ≤ T) (R : ℝ) :
    ∃ Φ : ℝ → V → V, Continuous (Function.uncurry Φ) ∧ (∀ x, Φ 0 x = x) ∧ Function.Injective (Φ T) ∧
      Differentiable ℝ (Φ T) ∧
      (∀ x, (∀ t ∈ Icc 0 T, ‖Φ t x‖ ≤ R) → IsPath v T (fun t => Φ t x) ∧
        (fderiv ℝ (Φ T) x).det = Real.exp (∫ t in (0 : ℝ)..T, divergence (v t) (Φ t x))) ∧
      ∀ y, IsPath v T y → (∀ t ∈ Icc 0 T, ‖y t‖ ≤ R) → ∀ t ∈ Icc 0 T, Φ t (y 0) = y t := by
  obtain ⟨w, K, hw, hwK, hwd, hwdc, hwv⟩ := exists_cutoff_field hv hd hdc hT R
  have hwc (x : V) : Continuous fun t => w t x := hw.comp (continuous_id.prodMk continuous_const)
  let Φ : ℝ → V → V := fun t x => ODE.nonautonomousSolution w hwc hwK 0 x t
  have hΦ : Continuous (Function.uncurry Φ) := (ODE.continuous_nonautonomousSolution w hwc hwK).comp
    (continuous_const.prodMk (continuous_snd.prodMk continuous_fst) : Continuous fun z : ℝ × V => ((0 : ℝ), z.2, z.1))
  have hΦ0 (x : V) : Φ 0 x = x := ODE.nonautonomousSolution_self w hwc hwK 0 x
  have hder (x : V) (t : ℝ) : HasDerivAt (fun t => Φ t x) (w t (Φ t x)) t :=
    ODE.hasDerivAt_nonautonomousSolution w hwc hwK 0 x t
  have hΦx (x : V) : Continuous fun t => Φ t x := hΦ.comp (continuous_id.prodMk continuous_const)
  refine ⟨Φ, hΦ, hΦ0, fun x y hxy => ?_, ODE.differentiable_nonautonomousSolution hwc hwK hwd hwdc 0 T,
    fun x hx => ⟨isPath_iff.2 ⟨hΦx x, fun t ht => ?_⟩, ?_⟩, fun y hy hyR t ht => ?_⟩
  · have h1 := ODE.nonautonomousSolution_trans w hwc hwK 0 T 0 x
    have h2 := ODE.nonautonomousSolution_trans w hwc hwK 0 T 0 y
    rw [ODE.nonautonomousSolution_self] at h1 h2
    rw [← h1, ← h2]
    exact congrArg (fun z => ODE.nonautonomousSolution w hwc hwK T z 0) hxy
  · have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ => hder x s)
      ((hw.comp (continuous_id.prodMk (hΦx x))).intervalIntegrable _ _)
    have h2 : ∫ s in (0 : ℝ)..t, v s (Φ s x) = ∫ s in (0 : ℝ)..t, w s (Φ s x) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht.1] at hs
      have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      exact (hwv s hs' _ (hx s hs')).1.symm
    simp only [h2, h1]
    abel
  · have h1 := ODE.det_fderiv_nonautonomousSolution hwc hwK hwd hwdc 0 x T
    refine h1.trans ?_
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hT] at hs
    simp only [divergence]
    rw [← (hwv s hs _ (hx s hs)).2]
  · refine (ODE.eqOn_nonautonomousSolution_of_hasDerivWithinAt w hwc hwK ordConnected_Icc
      (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩) (fun s hs => ?_) ht).symm
    rw [(hwv s hs _ (hyR s hs)).1]
    exact hy.hasDerivWithinAt hv hs

/-- uniqueness of paths -/
theorem IsPath.eqOn (hv : Continuous (Function.uncurry v)) (hd : ∀ t, Differentiable ℝ (v t))
    (hdc : Continuous fun z : ℝ × V => fderiv ℝ (v z.1) z.2) (hT : 0 ≤ T) {y z : ℝ → V} (hy : IsPath v T y)
    (hz : IsPath v T z) (h0 : y 0 = z 0) : EqOn y z (Icc 0 T) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn (isPath_iff.1 hy).1.continuousOn
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn (isPath_iff.1 hz).1.continuousOn
  obtain ⟨Φ, -, -, -, -, -, h⟩ := exists_cutoff_flow hv hd hdc hT (max C D)
  intro t ht
  rw [← h y hy (fun s hs => (hC s hs).trans (le_max_left _ _)) t ht, h0,
    h z hz (fun s hs => (hD s hs).trans (le_max_right _ _)) t ht]

end SGF
