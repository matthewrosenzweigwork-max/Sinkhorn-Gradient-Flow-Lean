module
public import SinkhornGradientFlow.Background.WaveHeat
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Plane waves and Gaussians at complex points

Support for the convergence on complex boxes (manuscript, Section 5.7, lines 7825 to 7868): the entire extension of a
superposition of plane waves, its bound on bounded sets, and uniqueness of entire extensions from the real points. -/

@[expose] public section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal
noncomputable section
namespace SGF
variable {d : ℕ}

/-- `ℂ^d` with the Euclidean norm -/
abbrev CE (d : ℕ) := EuclideanSpace ℂ (Fin d)

/-- a real point as a complex point -/
def toC (x : E d) : CE d := WithLp.toLp 2 fun i => (x i : ℂ)

@[simp] theorem toC_apply (x : E d) (i : Fin d) : toC x i = (x i : ℂ) := rfl

@[simp] theorem norm_toC (x : E d) : ‖toC x‖ = ‖x‖ := by simp [EuclideanSpace.norm_eq]

theorem toC_add_smul (x y : E d) (t : ℝ) : toC x + (t : ℂ) • toC y = toC (x + t • y) := by ext i; simp

theorem continuous_toC : Continuous (toC : E d → CE d) := by unfold toC; fun_prop

theorem inner_toC (x y : E d) : ⟪toC x, toC y⟫_ℂ = (⟪x, y⟫ : ℝ) := by
  simp [PiLp.inner_apply]

/-- a function on `ℂ^d` that is entire on complex lines with real base point and direction is determined by its values at
the real points -/
theorem eq_of_eq_toC_line {F G : CE d → ℂ} (hF : ∀ x y : E d, Differentiable ℂ fun t : ℂ => F (toC x + t • toC y))
    (hG : ∀ x y : E d, Differentiable ℂ fun t : ℂ => G (toC x + t • toC y)) (h : ∀ x : E d, F (toC x) = G (toC x)) :
    F = G := by
  funext z
  set x : E d := WithLp.toLp 2 fun i => (z i).re
  set y : E d := WithLp.toLp 2 fun i => (z i).im
  have hz : z = toC x + Complex.I • toC y := by
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, toC_apply, smul_eq_mul, x, y]
    rw [mul_comm]; exact (re_add_im (z i)).symm
  have h1 : AnalyticOnNhd ℂ (fun t : ℂ => F (toC x + t • toC y)) univ :=
    (hF x y).differentiableOn.analyticOnNhd isOpen_univ
  have h2 : AnalyticOnNhd ℂ (fun t : ℂ => G (toC x + t • toC y)) univ :=
    (hG x y).differentiableOn.analyticOnNhd isOpen_univ
  have h3 : ∃ᶠ t in 𝓝[≠] (0 : ℂ), F (toC x + t • toC y) = G (toC x + t • toC y) := by
    have h4 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simpa using ht
    refine h4.frequently (Eventually.of_forall fun t => ?_).frequently
    rw [toC_add_smul]; exact h _
  have h5 := h1.eq_of_frequently_eq h2 h3
  rw [hz]
  exact congrFun h5 Complex.I

/-- an entire function on `ℂ^d` is determined by its values at the real points -/
theorem eq_of_eq_toC {F G : CE d → ℂ} (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (h : ∀ x : E d, F (toC x) = G (toC x)) : F = G :=
  eq_of_eq_toC_line (fun x y => hF.comp (by fun_prop)) (fun x y => hG.comp (by fun_prop)) h

/-- convergence along moving points is locally uniform convergence -/
theorem tendstoLocallyUniformly_of_prod {ι X : Type*} [TopologicalSpace X] {L : Filter ι} {F : ι → X → ℂ} {f : X → ℂ}
    (hf : Continuous f) (h : ∀ x, Tendsto (fun q : ι × X => F q.1 q.2) (L ×ˢ 𝓝 x) (𝓝 (f x))) :
    TendstoLocallyUniformly F f L :=
  tendstoLocallyUniformly_iff_forall_tendsto.2 fun x =>
    (((hf.tendsto x).comp tendsto_snd).prodMk_nhds (h x)).mono_right (nhds_le_uniformity _)

/-- convergence along moving points passes to compositions with a continuous map -/
theorem tendsto_prod_comp {ι X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {L : Filter ι} {F : ι → X → ℂ}
    {l : Y → X} (hl : Continuous l) {t : Y} {c : ℂ} (h : Tendsto (fun q : ι × X => F q.1 q.2) (L ×ˢ 𝓝 (l t)) (𝓝 c)) :
    Tendsto (fun q : ι × Y => F q.1 (l q.2)) (L ×ˢ 𝓝 t) (𝓝 c) :=
  h.comp (tendsto_fst.prodMk ((hl.tendsto t).comp tendsto_snd))

/-- convergence along moving points is uniform on compact sets -/
theorem eventually_close_of_prod {ι X : Type*} [TopologicalSpace X] {L : Filter ι} {F : ι → X → ℂ} {f : X → ℂ}
    {K : Set X} (hK : IsCompact K) (hf : ContinuousOn f K)
    (h : ∀ x ∈ K, Tendsto (fun q : ι × X => F q.1 q.2) (L ×ˢ 𝓝 x) (𝓝 (f x))) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in L, ∀ x ∈ K, ‖F i x - f x‖ ≤ δ := by
  have h1 : TendstoLocallyUniformlyOn F f L K := tendstoLocallyUniformlyOn_iff_forall_tendsto.2 fun x hx =>
    (((hf x hx).tendsto.comp tendsto_snd).prodMk_nhds ((h x hx).mono_left
      (prod_mono le_rfl nhdsWithin_le_nhds))).mono_right (nhds_le_uniformity _)
  have h2 := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 h1
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h2 δ hδ] with i hi x hx
  rw [← dist_eq_norm, dist_comm]; exact (hi x hx).le

/-- the Gaussian at a complex point -/
def gaussC (z : CE d) : ℂ := cexp (-((∑ i, z i ^ 2) / 2))

theorem gaussC_toC (x : E d) : gaussC (toC x) = (gauss x : ℝ) := by
  rw [gaussC, gauss, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, toC_apply]
  push_cast; rfl

theorem differentiable_gaussC : Differentiable ℂ (gaussC : CE d → ℂ) := by unfold gaussC; fun_prop

theorem gaussC_ne_zero (z : CE d) : gaussC z ≠ 0 := exp_ne_zero _

theorem norm_gaussC_sub_le (z : CE d) (y : E d) :
    ‖gaussC (z - toC y)‖ ≤ Real.exp (‖z‖ ^ 2 / 2) * Real.exp (-(1 / 4 * ‖y‖ ^ 2)) := by
  rw [gaussC, norm_exp, ← Real.exp_add, Real.exp_le_exp, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have h : (-((∑ i, (z - toC y) i ^ 2) / 2)).re = ∑ i, -((((z i).re - y i) ^ 2 - (z i).im ^ 2) / 2) := by
    rw [neg_re, show (∑ i, (z - toC y) i ^ 2) / 2 = ∑ i, (z - toC y) i ^ 2 / ((2 : ℝ) : ℂ) by
      rw [Finset.sum_div]; norm_num, re_sum, Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_ofReal_re]
    simp [sq]
  rw [h, Finset.sum_div, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← normSq_eq_norm_sq, normSq_apply, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (2 * (z i).re - y i)]

section wave
variable {Ω : Type} [MeasurableSpace Ω] {M : Measure Ω} {S : Ω → E d} {C C' : Ω → ℂ}

/-- a superposition of plane waves at a complex point -/
def cwave (M : Measure Ω) (S : Ω → E d) (C : Ω → ℂ) (z : CE d) : ℂ := ∫ ω, cexp (I * ⟪toC (S ω), z⟫_ℂ) * C ω ∂M

theorem cwave_toC (x : E d) : cwave M S C (toC x) = wave M S C x := by simp only [cwave, wave, inner_toC]

theorem norm_cexp_inner_le (s : E d) (z : CE d) : ‖cexp (I * ⟪toC s, z⟫_ℂ)‖ ≤ Real.exp (‖z‖ * ‖s‖) := by
  rw [norm_exp, Real.exp_le_exp]
  refine (re_le_norm _).trans ?_
  rw [norm_mul, norm_I, one_mul, mul_comm, ← norm_toC s]
  exact norm_inner_le_norm _ _

theorem aestronglyMeasurable_cwave_integrand (hS : AEStronglyMeasurable S M) (hC : AEStronglyMeasurable C M) (z : CE d) :
    AEStronglyMeasurable (fun ω => cexp (I * ⟪toC (S ω), z⟫_ℂ) * C ω) M := by
  have he : Continuous fun s : E d => cexp (I * ⟪toC s, z⟫_ℂ) := by have := continuous_toC (d := d); fun_prop
  exact (he.comp_aestronglyMeasurable hS).mul hC

theorem integrable_cwave_integrand (hS : AEStronglyMeasurable S M) (hC : AEStronglyMeasurable C M) {R : ℝ}
    (h : Integrable (fun ω => Real.exp (R * ‖S ω‖) * ‖C ω‖) M) {z : CE d} (hz : ‖z‖ ≤ R) :
    Integrable (fun ω => cexp (I * ⟪toC (S ω), z⟫_ℂ) * C ω) M :=
  h.mono' (aestronglyMeasurable_cwave_integrand hS hC z) (ae_of_all _ fun ω => by
    rw [norm_mul]; gcongr; exact (norm_cexp_inner_le _ _).trans (by gcongr))

/-- the bound on bounded sets -/
theorem norm_cwave_le {R : ℝ} (h : Integrable (fun ω => Real.exp (R * ‖S ω‖) * ‖C ω‖) M) {z : CE d} (hz : ‖z‖ ≤ R) :
    ‖cwave M S C z‖ ≤ ∫ ω, Real.exp (R * ‖S ω‖) * ‖C ω‖ ∂M :=
  norm_integral_le_of_norm_le h (ae_of_all _ fun ω => by
    rw [norm_mul]; gcongr; exact (norm_cexp_inner_le _ _).trans (by gcongr))

theorem cwave_sub (hS : AEStronglyMeasurable S M) (hC : AEStronglyMeasurable C M) (hC' : AEStronglyMeasurable C' M)
    {R : ℝ} (h : Integrable (fun ω => Real.exp (R * ‖S ω‖) * ‖C ω‖) M)
    (h' : Integrable (fun ω => Real.exp (R * ‖S ω‖) * ‖C' ω‖) M) {z : CE d} (hz : ‖z‖ ≤ R) :
    cwave M S C z - cwave M S C' z = cwave M S (fun ω => C ω - C' ω) z := by
  rw [cwave, cwave, ← integral_sub (integrable_cwave_integrand hS hC h hz) (integrable_cwave_integrand hS hC' h' hz)]
  congr 1; funext ω; ring

/-- the superposition is entire -/
theorem differentiable_cwave (hS : AEStronglyMeasurable S M) (hC : AEStronglyMeasurable C M)
    (h : ∀ R : ℝ, Integrable (fun ω => Real.exp (R * ‖S ω‖) * ‖C ω‖) M) : Differentiable ℂ (cwave M S C) := fun z₀ => by
  let F' : CE d → Ω → CE d →L[ℂ] ℂ := fun z ω => (cexp (I * ⟪toC (S ω), z⟫_ℂ) * C ω) • (I • innerSL ℂ (toC (S ω)))
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ) (F := fun z ω => cexp (I * ⟪toC (S ω), z⟫_ℂ) * C ω)
    (F' := F') (bound := fun ω => Real.exp ((‖z₀‖ + 2) * ‖S ω‖) * ‖C ω‖) (Metric.ball_mem_nhds z₀ one_pos)
    (.of_forall fun z => aestronglyMeasurable_cwave_integrand hS hC z)
    (integrable_cwave_integrand hS hC (h _) le_rfl) ?_ (ae_of_all _ fun ω z hz => ?_) (h _)
    (ae_of_all _ fun ω z _ => ?_)).differentiableAt
  · refine (aestronglyMeasurable_cwave_integrand hS hC z₀).smul ?_
    have he : Continuous fun s : E d => I • innerSL ℂ (toC s) := by
      have := continuous_toC (d := d)
      exact ((innerSL ℂ (E := CE d)).continuous.comp this).const_smul I
    exact he.comp_aestronglyMeasurable hS
  · have hz' : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have h1 := norm_sub_norm_le z z₀
      have h2 := mem_ball_iff_norm.1 hz
      linarith
    simp only [F']
    rw [norm_smul, norm_smul, norm_mul, norm_I, one_mul, innerSL_apply_norm, norm_toC]
    have h1 := (norm_cexp_inner_le (S ω) z).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hz' (norm_nonneg (S ω))))
    have h2 : ‖S ω‖ ≤ Real.exp ‖S ω‖ := (by linarith : ‖S ω‖ ≤ ‖S ω‖ + 1).trans (Real.add_one_le_exp _)
    calc _ ≤ Real.exp ((‖z₀‖ + 1) * ‖S ω‖) * ‖C ω‖ * Real.exp ‖S ω‖ := by gcongr
      _ = _ := by rw [show (‖z₀‖ + 2) * ‖S ω‖ = (‖z₀‖ + 1) * ‖S ω‖ + ‖S ω‖ by ring, Real.exp_add]; ring
  · have h1 : HasFDerivAt (fun z : CE d => I * ⟪toC (S ω), z⟫_ℂ) (I • innerSL ℂ (toC (S ω))) z :=
      ((innerSL ℂ (toC (S ω))).hasFDerivAt (x := z)).const_mul I
    have h2 := h1.cexp.mul_const (C ω)
    refine h2.congr_fderiv ?_
    ext w
    simp only [F', smul_apply, smul_eq_mul]; ring

/-- the entire extension of the real part of a superposition of plane waves -/
def rcwave (M : Measure Ω) (S : Ω → E d) (C : Ω → ℂ) (z : CE d) : ℂ :=
  (cwave M S C z + cwave M (fun ω => -S ω) (fun ω => (starRingEnd ℂ) (C ω)) z) / 2

theorem rcwave_toC (x : E d) : rcwave M S C (toC x) = (rwave M S C x : ℝ) := by
  have h : cwave M (fun ω => -S ω) (fun ω => (starRingEnd ℂ) (C ω)) (toC x) = (starRingEnd ℂ) (wave M S C x) := by
    rw [cwave_toC, wave, wave, ← integral_conj]
    congr 1; funext ω
    rw [map_mul, ← exp_conj, map_mul, conj_I, conj_ofReal, inner_neg_left]
    push_cast; congr 2; ring
  rw [rcwave, h, cwave_toC, add_conj, rwave]
  push_cast; ring

theorem norm_rcwave_le {R : ℝ} (h : Integrable (fun ω => Real.exp (R * ‖S ω‖) * ‖C ω‖) M) {z : CE d} (hz : ‖z‖ ≤ R) :
    ‖rcwave M S C z‖ ≤ ∫ ω, Real.exp (R * ‖S ω‖) * ‖C ω‖ ∂M := by
  have h1 := norm_cwave_le h hz
  have h2 := norm_cwave_le (S := fun ω => -S ω) (C := fun ω => (starRingEnd ℂ) (C ω)) (M := M) (R := R)
    (by simpa only [norm_neg, RCLike.norm_conj] using h) hz
  simp only [norm_neg, RCLike.norm_conj] at h2
  rw [rcwave, norm_div, Complex.norm_two, div_le_iff₀ two_pos]
  linarith [norm_add_le (cwave M S C z) (cwave M (fun ω => -S ω) (fun ω => (starRingEnd ℂ) (C ω)) z)]

theorem differentiable_rcwave (hS : AEStronglyMeasurable S M) (hC : AEStronglyMeasurable C M)
    (h : ∀ R : ℝ, Integrable (fun ω => Real.exp (R * ‖S ω‖) * ‖C ω‖) M) : Differentiable ℂ (rcwave M S C) := by
  have h1 := differentiable_cwave (S := fun ω => -S ω) hS.neg (continuous_conj.comp_aestronglyMeasurable hC)
    fun R => by simpa only [Function.comp, norm_neg, RCLike.norm_conj] using h R
  have h2 := differentiable_cwave hS hC h
  unfold rcwave
  fun_prop
end wave
end SGF
