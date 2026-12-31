module
public import SinkhornGradientFlow.Strip.HeatC
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-! # The shift of the contour

Manuscript, l. 7776–7800. The text shifts the integral over a cube one coordinate at a time. Here the integral with a smooth cutoff `ζ` is
moved along `t ↦ x + i t θ`; its derivative only sees `∇ζ`, where the Gaussian kernel is exponentially small. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF.Strip
variable {d : ℕ}

/-- the inclusion of the real points as a linear map -/
def toCL : E d →L[ℝ] CE d where
  toFun := toC
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp
  cont := continuous_toC

@[simp] theorem toCL_apply (x : E d) : toCL x = toC x := rfl

theorem toC_neg (x : E d) : toC (-x) = -toC x := map_neg toCL x

theorem hasDerivAt_toC_line (c e : E d) (t : ℝ) : HasDerivAt (fun s : ℝ => toC (c + s • e)) (toC e) t := by
  have h1 : HasDerivAt (fun s : ℝ => c + s • e) e t := by simpa using ((hasDerivAt_id t).smul_const e).const_add c
  exact (toCL (d := d)).hasFDerivAt.comp_hasDerivAt t h1

theorem integrable_of_zero_off {k : E d → ℂ} {S : Set (E d)} (hS : IsCompact S) (hk : ContinuousOn k S) (h0 : ∀ w ∉ S, k w = 0) :
    Integrable k := by
  have h := (integrable_indicator_iff hS.measurableSet).2 (hk.integrableOn_compact (μ := volume) hS)
  rwa [indicator_eq_self.2 (fun w hw => by by_contra h; exact hw (h0 w h))] at h

/-- the kernel on the region where the cutoff is not constant -/
theorem norm_kernel_le {r : ℝ} (hr : 0 < r) {θ w : E d} (hθ : ‖θ‖ ≤ 1 / (8 * r)) (hw : 1 / (2 * r) ≤ ‖w‖) :
    ‖gaussC (pt 0 θ - toC w)‖ ≤ Real.exp (-(1 / (32 * r ^ 2))) * Real.exp (-(1 / 8 * ‖w‖ ^ 2)) := by
  rw [norm_gaussC, map_sub, map_sub, reC_pt, imC_pt, reC_toC, imC_toC, sub_zero, zero_sub, gauss_neg, gauss, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : ‖θ‖ ≤ ‖w‖ / 4 := hθ.trans (by rw [show 1 / (8 * r) = 1 / (2 * r) / 4 by field_simp; norm_num]; linarith)
  have h2 : 1 / (4 * r ^ 2) ≤ ‖w‖ ^ 2 := by
    calc 1 / (4 * r ^ 2) = (1 / (2 * r)) ^ 2 := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have h3 : ‖θ‖ ^ 2 ≤ ‖w‖ ^ 2 / 16 := by nlinarith [norm_nonneg θ, norm_nonneg w]
  have h4 : 1 / (32 * r ^ 2) = 1 / (4 * r ^ 2) / 8 := by field_simp; norm_num
  rw [h4]
  nlinarith

variable {F : CE d → ℂ} {W : Set (CE d)} {Q' : Set (E d)} {ϱ M : ℝ} {ζ : E d → ℝ}

/-- **moving the contour**: `∫ ζ(rw) g(iθ/r - w) F(x + rw) dw` and `∫ ζ(rw) g(w) F(x + iθ + rw) dw` differ by an exponentially small amount -/
theorem norm_shift_sub_le (hW : IsOpen W) (hF : DifferentiableOn ℂ F W) (hl : strip Q' ϱ ⊆ W) (hM : ∀ z ∈ strip Q' ϱ, ‖F z‖ ≤ M)
    (hζ : ContDiff ℝ ∞ ζ) (hζ1 : ∀ w, ‖w‖ < 1 / 2 → fderiv ℝ ζ w = 0) (hζ0 : ∀ w, 1 ≤ ‖w‖ → ζ w = 0) {Z : ℝ} (hZ : ∀ w, ‖fderiv ℝ ζ w‖ ≤ Z)
    (hϱ : ϱ ≤ 1 / 8) {x θ : E d} (hx : ∀ y : E d, ‖y‖ ≤ 1 → x + y ∈ Q') (hθ : ‖θ‖ ≤ ϱ) {r : ℝ} (hr : 0 < r) :
    ‖(∫ w, (ζ (r • w) : ℂ) * (gaussC (pt 0 (r⁻¹ • θ) - toC w) * F (pt x 0 + toC (r • w)))) -
      ∫ w, (ζ (r • w) : ℂ) * (gaussC (pt 0 0 - toC w) * F (pt x θ + toC (r • w)))‖ ≤
      Z * ϱ * M * (∫ w : E d, Real.exp (-(1 / 8 * ‖w‖ ^ 2))) * Real.exp (-(1 / (32 * r ^ 2))) := by
  set v := r⁻¹ • θ with hv
  have hrv : r • v = θ := by rw [hv, smul_inv_smul₀ hr.ne']
  have hvn : ‖v‖ ≤ 1 / (8 * r) := by
    rw [hv, norm_smul, norm_inv, Real.norm_of_nonneg hr.le]
    calc r⁻¹ * ‖θ‖ ≤ r⁻¹ * (1 / 8) := by gcongr; exact hθ.trans hϱ
      _ = _ := by field_simp
  let a : ℝ → E d → CE d := fun t w => pt 0 ((1 - t) • v) - toC w
  let b : ℝ → E d → CE d := fun t w => pt x (t • θ) + toC (r • w)
  have ctC := continuous_toC (d := d)
  have ca : Continuous fun q : ℝ × E d => a q.1 q.2 := by simp only [a, pt]; fun_prop
  have cb : Continuous fun q : ℝ × E d => b q.1 q.2 := by simp only [b, pt]; fun_prop
  set S : Set (E d) := Metric.closedBall 0 r⁻¹ with hSd
  have hS : IsCompact S := isCompact_closedBall _ _
  have hrw : ∀ w, w ∈ S ↔ ‖r • w‖ ≤ 1 := fun w => by
    rw [hSd, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le, ← one_div, le_div_iff₀ hr, mul_comm]
  have hb : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ w ∈ S, b t w ∈ strip Q' ϱ := fun t ht w hw => by
    simp only [b, pt_add_toC]
    refine ⟨?_, ?_⟩
    · rw [reC_pt]; exact hx _ ((hrw w).1 hw)
    · rw [imC_pt, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ht)).trans hθ
  have hζS : ∀ w ∉ S, ζ (r • w) = 0 := fun w hw => hζ0 _ (not_le.1 fun h => hw ((hrw w).2 h)).le
  have hFd : ∀ z ∈ strip Q' ϱ, HasFDerivAt F (fderiv ℂ F z) z := fun z hz => ((hF z (hl hz)).differentiableAt (hW.mem_nhds (hl hz))).hasFDerivAt
  have cF : ContinuousOn F W := hF.continuousOn
  have cF' : ContinuousOn (fderiv ℂ F) W := (hF.analyticOnNhd_of_finiteDimensional hW).fderiv.continuousOn
  have hg : ∀ z : CE d, HasFDerivAt gaussC (fderiv ℂ gaussC z) z := fun z => (differentiable_gaussC z).hasFDerivAt
  have cg : Continuous (gaussC : CE d → ℂ) := differentiable_gaussC.continuous
  have cg' : Continuous (fderiv ℂ (gaussC : CE d → ℂ)) := by
    have : AnalyticOnNhd ℂ (gaussC : CE d → ℂ) univ := differentiable_gaussC.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ
    exact continuousOn_univ.1 this.fderiv.continuousOn
  -- the integrand and its derivative along `θ/r`
  let q : ℝ → E d → ℂ := fun t w => gaussC (a t w) * F (b t w)
  let q' : ℝ → E d → ℂ := fun t w => fderiv ℂ gaussC (a t w) (-toC v) * F (b t w) + gaussC (a t w) * fderiv ℂ F (b t w) (toC θ)
  have hcq : ContinuousOn (fun p : ℝ × E d => q p.1 p.2) (Icc (-1) 1 ×ˢ S) :=
    (cg.comp ca).continuousOn.mul (cF.comp cb.continuousOn fun p hp => hl (hb _ hp.1 _ hp.2))
  have hcq' : ContinuousOn (fun p : ℝ × E d => q' p.1 p.2) (Icc (-1) 1 ×ˢ S) := by
    have h1 : ContinuousOn (fun p : ℝ × E d => F (b p.1 p.2)) (Icc (-1) 1 ×ˢ S) := cF.comp cb.continuousOn fun p hp => hl (hb _ hp.1 _ hp.2)
    have h2 : ContinuousOn (fun p : ℝ × E d => fderiv ℂ F (b p.1 p.2)) (Icc (-1) 1 ×ˢ S) := cF'.comp cb.continuousOn fun p hp => hl (hb _ hp.1 _ hp.2)
    have h3 : Continuous fun p : ℝ × E d => fderiv ℂ gaussC (a p.1 p.2) := cg'.comp ca
    have h4 : Continuous fun p : ℝ × E d => gaussC (a p.1 p.2) := cg.comp ca
    exact ((h3.clm_apply continuous_const).continuousOn.mul h1).add (h4.continuousOn.mul (h2.clm_apply continuousOn_const))
  have hslice : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ {k : ℝ × E d → ℂ}, ContinuousOn k (Icc (-1) 1 ×ˢ S) → ContinuousOn (fun w => k (t, w)) S := fun t ht k hk =>
    hk.comp (by fun_prop) fun w hw => ⟨ht, hw⟩
  have cζ : Continuous ζ := hζ.continuous
  have cζ' : Continuous (fderiv ℝ ζ) := hζ.continuous_fderiv (by simp)
  -- the two integrals are the values at `0` and `1`
  let A : ℝ → ℂ := fun t => ∫ w, (ζ (r • w) : ℂ) * q t w
  have hζS' : ∀ w ∉ S, fderiv ℝ ζ (r • w) = 0 := fun w hw => by
    have h1 : 1 < ‖r • w‖ := not_le.1 fun h => hw ((hrw w).2 h)
    have h2 : ζ =ᶠ[𝓝 (r • w)] fun _ => 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h1)] with y hy using hζ0 y hy.le
    rw [h2.fderiv_eq]; simp
  -- the derivative along the path
  have hparts : ∀ t ∈ Icc (-1 : ℝ) 1, ∫ w, (ζ (r • w) : ℂ) * (Complex.I * q' t w) =
      -(Complex.I * ∫ w, ((fderiv ℝ ζ (r • w) θ : ℝ) : ℂ) * q t w) := fun t ht => by
    have hq1 := hslice t ht hcq
    have hq2 := hslice t ht hcq'
    have h1 := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := (volume : Measure (E d))) (v := v)
      (B := ContinuousLinearMap.mul ℝ ℂ) (f := fun w => (ζ (r • w) : ℂ)) (f' := fun w => ((fderiv ℝ ζ (r • w) θ : ℝ) : ℂ)) (g := q t) (g' := q' t)
      (integrable_of_zero_off hS (ContinuousOn.mul (by fun_prop) hq1) fun w hw => by simp [hζS' w hw])
      (integrable_of_zero_off hS (ContinuousOn.mul (by fun_prop) hq2) fun w hw => by simp [hζS w hw])
      (integrable_of_zero_off hS (ContinuousOn.mul (by fun_prop) hq1) fun w hw => by simp [hζS w hw])
      (fun w _ => ?_) fun w hw => ?_
    · simp only [ContinuousLinearMap.mul_apply'] at h1
      have h2 : ∀ w, (ζ (r • w) : ℂ) * (Complex.I * q' t w) = Complex.I * ((ζ (r • w) : ℂ) * q' t w) := fun w => by ring
      simp_rw [h2]
      rw [integral_const_mul, h1, mul_neg]
    · have h2 : HasFDerivAt (fun w : E d => ζ (r • w)) ((fderiv ℝ ζ (r • w)).comp (r • ContinuousLinearMap.id ℝ (E d))) w :=
        ((hζ.differentiable (by simp)) (r • w)).hasFDerivAt.comp w ((hasFDerivAt_id w).const_smul r)
      have h3 := (Complex.ofRealCLM.hasFDerivAt.comp w h2).hasLineDerivAt v
      have e : ((fderiv ℝ ζ (r • w) θ : ℝ) : ℂ) = (Complex.ofRealCLM.comp ((fderiv ℝ ζ (r • w)).comp (r • ContinuousLinearMap.id ℝ (E d)))) v := by
        change _ = ((fderiv ℝ ζ (r • w) (r • v) : ℝ) : ℂ)
        rw [hrv]
      rw [e]; exact h3
    · have hwS : w ∈ S := by
        have : tsupport (fun w => (ζ (r • w) : ℂ)) ⊆ S := closure_minimal (fun w hw => by
          by_contra h; exact hw (by simp [hζS w h])) hS.isClosed
        exact this hw
      have h2 : HasDerivAt (fun s : ℝ => a t (w + s • v)) (-toC v) 0 := (hasDerivAt_toC_line w v 0).const_sub _
      have h3 : HasDerivAt (fun s : ℝ => b t (w + s • v)) (toC θ) 0 := by
        have h4 := (hasDerivAt_toC_line (r • w) θ 0).const_add (pt x (t • θ))
        have e : (fun s : ℝ => b t (w + s • v)) = fun s : ℝ => pt x (t • θ) + toC (r • w + s • θ) := funext fun s => by
          simp only [b]; rw [smul_add, smul_comm r s v, hrv]
        rw [e]; exact h4
      have h4 : HasDerivAt (fun s : ℝ => gaussC (a t (w + s • v))) (fderiv ℂ gaussC (a t w) (-toC v)) 0 := by
        have h5 : HasFDerivAt gaussC (fderiv ℂ gaussC (a t w)) (a t (w + (0 : ℝ) • v)) := by rw [zero_smul, add_zero]; exact hg _
        exact (h5.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) h2
      have h5 : HasDerivAt (fun s : ℝ => F (b t (w + s • v))) (fderiv ℂ F (b t w) (toC θ)) 0 := by
        have h7 : HasFDerivAt F (fderiv ℂ F (b t w)) (b t (w + (0 : ℝ) • v)) := by rw [zero_smul, add_zero]; exact hFd _ (hb t ht w hwS)
        exact (h7.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) h3
      have h6 := h4.mul h5
      simp only [zero_smul, add_zero] at h6
      exact h6
  have hderiv : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivAt A (∫ w, (ζ (r • w) : ℂ) * (Complex.I * q' t w)) t := fun t ht => by
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod hS).exists_bound_of_continuousOn hcq'
    obtain ⟨Cζ, hCζ⟩ : ∃ Cζ, ∀ w, |ζ w| ≤ Cζ := by
      have : HasCompactSupport ζ := HasCompactSupport.intro (isCompact_closedBall (0 : E d) 1) fun w hw => hζ0 w (by simpa using (not_le.1 (by simpa using hw)).le)
      exact this.exists_bound_of_continuous cζ
    have hU : Ioo (-1 : ℝ) 1 ∈ 𝓝 t := Ioo_mem_nhds (by linarith [ht.1]) ht.2
    have hsub : ∀ t ∈ Ioo (-1 : ℝ) 1, t ∈ Icc (-1 : ℝ) 1 := fun t h => Ioo_subset_Icc_self h
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t w => (ζ (r • w) : ℂ) * q t w) (F' := fun t w => (ζ (r • w) : ℂ) * (Complex.I * q' t w))
      (bound := S.indicator fun _ => Cζ * C) hU ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [hU] with t ht
      exact (integrable_of_zero_off hS (ContinuousOn.mul (by fun_prop) (hslice t (hsub t ht) hcq)) fun w hw => by simp [hζS w hw]).1
    · exact integrable_of_zero_off hS (ContinuousOn.mul (by fun_prop) (hslice t (hsub t (mem_of_mem_nhds hU)) hcq)) fun w hw => by simp [hζS w hw]
    · exact (integrable_of_zero_off hS (ContinuousOn.mul (by fun_prop) (continuousOn_const.mul (hslice t (hsub t (mem_of_mem_nhds hU)) hcq'))) fun w hw => by simp [hζS w hw]).1
    · refine ae_of_all _ fun w t ht => ?_
      by_cases hw : w ∈ S
      · rw [indicator_of_mem hw, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
        exact mul_le_mul (hCζ _) (hC (t, w) ⟨hsub t ht, hw⟩) (norm_nonneg _) ((abs_nonneg _).trans (hCζ 0))
      · rw [indicator_of_notMem hw, hζS w hw]; simp
    · exact (integrable_indicator_iff hS.measurableSet).2 (integrableOn_const hS.measure_lt_top.ne)
    · refine ae_of_all _ fun w t ht => ?_
      by_cases hw : w ∈ S
      · have h2 : HasDerivAt (fun t : ℝ => a t w) (-(Complex.I • toC v)) t := by
          have h3 := (hasDerivAt_toC_line v (-v) t)
          have h4 := ((h3.const_smul Complex.I).const_add (toC (0 : E d))).sub_const (toC w)
          have e : (fun t : ℝ => a t w) = fun t : ℝ => toC (0 : E d) + Complex.I • toC (v + t • -v) - toC w := funext fun t => by
            simp only [a, pt]; congr 4; rw [sub_smul, one_smul, smul_neg, sub_eq_add_neg]
          have e2 : -(Complex.I • toC v) = Complex.I • toC (-v) := by rw [toC_neg, smul_neg]
          rw [e, e2]; exact h4
        have h3 : HasDerivAt (fun t : ℝ => b t w) (Complex.I • toC θ) t := by
          have h4 := (((hasDerivAt_toC_line 0 θ t).const_smul Complex.I).const_add (toC x)).add_const (toC (r • w))
          have e : (fun t : ℝ => b t w) = fun t : ℝ => toC x + Complex.I • toC (0 + t • θ) + toC (r • w) := funext fun t => by
            simp only [b, pt, zero_add]
          rw [e]; exact h4
        have h4 := ((hg (a t w)).restrictScalars ℝ).comp_hasDerivAt t h2
        have h5 := ((hFd _ (hb t (hsub t ht) w hw)).restrictScalars ℝ).comp_hasDerivAt t h3
        have h6 := (h4.mul h5).const_mul (ζ (r • w) : ℂ)
        have e : Complex.I * q' t w = fderiv ℂ gaussC (a t w) (-(Complex.I • toC v)) * F (b t w) + gaussC (a t w) * fderiv ℂ F (b t w) (Complex.I • toC θ) := by
          simp only [q']
          rw [map_neg, map_neg, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
        rw [e]; exact h6
      · have : (fun t : ℝ => (ζ (r • w) : ℂ) * q t w) = fun _ => 0 := funext fun t => by rw [hζS w hw]; simp
        rw [this, hζS w hw]; simpa using hasDerivAt_const t (0 : ℂ)
  have hcont : ContinuousOn A (Icc 0 1) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod hS).exists_bound_of_continuousOn hcq
    obtain ⟨Cζ, hCζ⟩ : ∃ Cζ, ∀ w, |ζ w| ≤ Cζ := by
      have : HasCompactSupport ζ := HasCompactSupport.intro (isCompact_closedBall (0 : E d) 1) fun w hw => hζ0 w (by simpa using (not_le.1 (by simpa using hw)).le)
      exact this.exists_bound_of_continuous cζ
    have hsub : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Icc (-1 : ℝ) 1 := fun t h => ⟨by linarith [h.1], h.2⟩
    refine continuousOn_of_dominated (bound := S.indicator fun _ => Cζ * C) (fun t ht => ?_) (fun t ht => ae_of_all _ fun w => ?_) ?_ (ae_of_all _ fun w => ?_)
    · exact (integrable_of_zero_off hS (ContinuousOn.mul (by fun_prop) (hslice t (hsub t ht) hcq)) fun w hw => by simp [hζS w hw]).1
    · by_cases hw : w ∈ S
      · rw [indicator_of_mem hw, norm_mul, Complex.norm_real]
        exact mul_le_mul (hCζ _) (hC (t, w) ⟨hsub t ht, hw⟩) (norm_nonneg _) ((abs_nonneg _).trans (hCζ 0))
      · rw [indicator_of_notMem hw, hζS w hw]; simp
    · exact (integrable_indicator_iff hS.measurableSet).2 (integrableOn_const hS.measure_lt_top.ne)
    · by_cases hw : w ∈ S
      · exact continuousOn_const.mul (hcq.comp (f := fun t : ℝ => (t, w)) (by fun_prop) fun t ht => ⟨hsub t ht, hw⟩)
      · have : (fun t : ℝ => (ζ (r • w) : ℂ) * q t w) = fun _ => 0 := funext fun t => by rw [hζS w hw]; simp
        rw [this]; exact continuousOn_const
  -- the size of the derivative
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖∫ w, (ζ (r • w) : ℂ) * (Complex.I * q' t w)‖ ≤
      Z * ϱ * M * (∫ w : E d, Real.exp (-(1 / 8 * ‖w‖ ^ 2))) * Real.exp (-(1 / (32 * r ^ 2))) := fun t ht => by
    have ht' : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2.le⟩
    have hZ0 : 0 ≤ Z := (norm_nonneg _).trans (hZ 0)
    have hϱ0 : 0 ≤ ϱ := (norm_nonneg _).trans hθ
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (pt x θ) ⟨by simpa using hx 0 (by simp), by simpa using hθ⟩)
    rw [hparts t ht', norm_neg, norm_mul, Complex.norm_I, one_mul]
    have h1 : Z * ϱ * M * (∫ w : E d, Real.exp (-(1 / 8 * ‖w‖ ^ 2))) * Real.exp (-(1 / (32 * r ^ 2))) =
        ∫ w : E d, Z * ϱ * M * Real.exp (-(1 / (32 * r ^ 2))) * Real.exp (-(1 / 8 * ‖w‖ ^ 2)) := by rw [integral_const_mul]; ring
    rw [h1]
    refine norm_integral_le_of_norm_le ((integrable_exp_neg_mul_sq (by norm_num)).const_mul _) (ae_of_all _ fun w => ?_)
    by_cases hw : w ∈ S
    · by_cases hw2 : ‖r • w‖ < 1 / 2
      · rw [hζ1 _ hw2]; simp; positivity
      · have h2 : 1 / (2 * r) ≤ ‖w‖ := by
          rw [norm_smul, Real.norm_of_nonneg hr.le, not_lt] at hw2
          rw [div_le_iff₀ (by positivity)]; linarith
        have h3 : ‖(1 - t) • v‖ ≤ 1 / (8 * r) := by
          rw [norm_smul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩)).trans hvn
        have h4 := norm_kernel_le hr h3 h2
        have h5 : |fderiv ℝ ζ (r • w) θ| ≤ Z * ϱ := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hZ _) hθ (norm_nonneg _) hZ0)
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc _ ≤ Z * ϱ * ((Real.exp (-(1 / (32 * r ^ 2))) * Real.exp (-(1 / 8 * ‖w‖ ^ 2))) * M) := by
              gcongr
              exact hM _ (hb t ht' w hw)
          _ = _ := by ring
    · rw [hζS' w hw]; simp; positivity
  have h1 := norm_image_sub_le_of_norm_deriv_right_le_segment hcont (fun t ht => (hderiv t ht).hasDerivWithinAt) hbound 1 (by norm_num)
  rw [sub_zero, mul_one, norm_sub_rev] at h1
  simpa [A, q, a, b] using h1

end SGF.Strip
