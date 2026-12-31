module
public import SinkhornGradientFlow.Strip.HeatC
import SinkhornGradientFlow.Strip.Shift
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Gaussian smoothing on a strip

Manuscript, l. 7776–7805: for a bounded function with a holomorphic extension past a strip, the Gaussian averages converge to the extension,
uniformly on the smaller strip. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF.Strip
variable {d : ℕ}

/-- the cutoff of the contour -/
theorem exists_unit_bump (d : ℕ) : ∃ ζ : E d → ℝ, ContDiff ℝ ∞ ζ ∧ (∀ w, 0 ≤ ζ w ∧ ζ w ≤ 1) ∧ (∀ w, ‖w‖ ≤ 1 / 2 → ζ w = 1) ∧
    (∀ w, ‖w‖ < 1 / 2 → fderiv ℝ ζ w = 0) ∧ (∀ w, 1 ≤ ‖w‖ → ζ w = 0) ∧ ∃ Z, ∀ w, ‖fderiv ℝ ζ w‖ ≤ Z := by
  let φ : ContDiffBump (0 : E d) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have h1 : ∀ w : E d, ‖w‖ ≤ 1 / 2 → φ w = 1 := fun w hw => φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hw)
  refine ⟨φ, φ.contDiff, fun w => ⟨φ.nonneg, φ.le_one⟩, h1, fun w hw => ?_, fun w hw => φ.zero_of_le_dist (by rw [dist_zero_right]; exact hw), ?_⟩
  · have h2 : (φ : E d → ℝ) =ᶠ[𝓝 w] fun _ => 1 := by
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hw)] with y hy using h1 y hy.le
    rw [h2.fderiv_eq]; simp
  · exact (φ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous (φ.contDiff.continuous_fderiv (n := ∞) (by simp))

theorem tendsto_exp_neg_div_sq {c : ℝ} (hc : 0 < c) : Tendsto (fun r : ℝ => Real.exp (-(c / r ^ 2))) (𝓝[>] 0) (𝓝 0) := by
  refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
  have h1 : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun r : ℝ => r ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
      rw [zero_pow two_ne_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact pow_pos hr 2
  simp_rw [div_eq_mul_inv]
  exact (tendsto_inv_nhdsGT_zero.comp h1).const_mul_atTop hc

variable {F : CE d → ℂ} {W : Set (CE d)} {Q Q' : Set (E d)} {ϱ M : ℝ} {f : E d → ℝ}

theorem heatC_shift (f : E d → ℝ) {r : ℝ} (hr : 0 < r) (x θ : E d) :
    heatC (fun v => f (r • v)) ((r : ℂ)⁻¹ • pt x θ) = ∫ w, gaussC (pt 0 (r⁻¹ • θ) - toC w) * ((gaussConst (E d) * f (x + r • w) : ℝ) : ℂ) := by
  rw [heatC, ← integral_add_right_eq_self _ (r⁻¹ • x)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  beta_reduce
  have e1 : (r : ℂ)⁻¹ • pt x θ - toC (w + r⁻¹ • x) = pt 0 (r⁻¹ • θ) - toC w := by
    ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, pt_apply, toC_apply, PiLp.add_apply, PiLp.zero_apply, smul_eq_mul]
    push_cast; ring
  rw [e1, smul_add, smul_inv_smul₀ hr.ne', add_comm]

theorem tendsto_heatC_scaled (hW : IsOpen W) (hF : DifferentiableOn ℂ F W) (hQ' : IsCompact Q') (hQQ : ∀ x ∈ Q, ∀ y : E d, ‖y‖ ≤ 1 → x + y ∈ Q') (hl : strip Q' ϱ ⊆ W) (hϱ : ϱ ≤ 1 / 8)
    (hf : Continuous f) (hfM : ∀ x, |f x| ≤ M) (hfF : ∀ y ∈ Q', F (toC y) = f y) :
    ∀ e > 0, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ z ∈ strip Q ϱ, ‖heatC (fun v => f (r • v)) ((r : ℂ)⁻¹ • z) - F z‖ ≤ e := by
  intro e he
  obtain ⟨ζ, hζ, hζI, hζ1, hζd, hζ0, Z, hZ⟩ := exists_unit_bump d
  have cF : ContinuousOn F (strip Q' ϱ) := hF.continuousOn.mono hl
  obtain ⟨M', hM'⟩ := (isCompact_strip hQ' ϱ).exists_bound_of_continuousOn cF
  have hc := gaussConst_pos (V := E d)
  set c₀ := gaussConst (E d) with hc₀
  set K := ∫ w : E d, Real.exp (-(1 / 8 * ‖w‖ ^ 2)) with hK
  have hKi : Integrable fun w : E d => Real.exp (-(1 / 8 * ‖w‖ ^ 2)) := integrable_exp_neg_mul_sq (by norm_num)
  -- uniform continuity on the larger strip
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff_le.1 ((isCompact_strip hQ' ϱ).uniformContinuousOn_of_continuous cF) (e / 2) (by positivity)
  set δ' := min δ (1 / 2) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  have hlim : Tendsto (fun r : ℝ => c₀ * M * K * Real.exp (-(1 / 32 / r ^ 2)) + c₀ * (Z * ϱ * M' * K * Real.exp (-(1 / 32 / r ^ 2))) +
      2 * M' * c₀ * K * Real.exp (-(δ' ^ 2 / 4 / r ^ 2))) (𝓝[>] 0) (𝓝 0) := by
    have h1 := tendsto_exp_neg_div_sq (c := 1 / 32) (by norm_num)
    have h2 := tendsto_exp_neg_div_sq (c := δ' ^ 2 / 4) (by positivity)
    have h3 := ((h1.const_mul (c₀ * M * K)).add ((h1.const_mul (Z * ϱ * M' * K)).const_mul c₀)).add (h2.const_mul (2 * M' * c₀ * K))
    simpa using h3
  filter_upwards [hlim.eventually (gt_mem_nhds (half_pos he)), self_mem_nhdsWithin] with r hr2 (hr : 0 < r) z hz
  rw [← pt_eq z]
  set x := reC z with hx
  set θ := imC z with hθ
  have hxl : x ∈ Q := hz.1
  have hθϱ : ‖θ‖ ≤ ϱ := hz.2
  have hϱ0 : 0 ≤ ϱ := (norm_nonneg _).trans hθϱ
  have hzT : pt x θ ∈ strip Q' ϱ := by rw [pt_eq]; exact strip_mono (subset_of_nbhd hQQ) le_rfl hz
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hfM 0)
  have hM'0 : 0 ≤ M' := (norm_nonneg _).trans (hM' _ hzT)
  have hθr : ‖r⁻¹ • θ‖ ≤ 1 / (8 * r) := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le]
    calc r⁻¹ * ‖θ‖ ≤ r⁻¹ * (1 / 8) := by gcongr; exact hθϱ.trans hϱ
      _ = _ := by field_simp
  have cg : Continuous (gaussC : CE d → ℂ) := differentiable_gaussC.continuous
  have ct := continuous_toC (d := d)
  have cζ := hζ.continuous
  have hnr : ∀ w : E d, ‖r • w‖ = r * ‖w‖ := fun w => by rw [norm_smul, Real.norm_of_nonneg hr.le]
  have hfar : ∀ {s : ℝ} {w : E d}, s < ‖r • w‖ → s / r ≤ ‖w‖ := fun {s w} h => by rw [hnr] at h; rw [div_le_iff₀ hr]; linarith
  -- the three integrals
  set I₀ : ℂ := ∫ w, (ζ (r • w) : ℂ) * (gaussC (pt 0 (r⁻¹ • θ) - toC w) * F (pt x 0 + toC (r • w))) with hI₀
  set I₁ : ℂ := ∫ w, (ζ (r • w) : ℂ) * (gaussC (pt 0 0 - toC w) * F (pt x θ + toC (r • w))) with hI₁
  have hshift : ‖I₀ - I₁‖ ≤ Z * ϱ * M' * K * Real.exp (-(1 / 32 / r ^ 2)) := by
    have h := norm_shift_sub_le hW hF hl hM' hζ hζd hζ0 hZ hϱ (hQQ x hxl) hθϱ hr
    rwa [show 1 / (32 * r ^ 2) = 1 / 32 / r ^ 2 by rw [div_div]] at h
  -- the exterior part
  have hf' : Continuous fun w : E d => f (x + r • w) := by fun_prop
  have hi : Integrable fun w => gaussC (pt 0 (r⁻¹ • θ) - toC w) * ((c₀ * f (x + r • w) : ℝ) : ℂ) := integrable_heatC hf' (fun w => hfM _) _
  have hi₀ : Integrable fun w => (ζ (r • w) : ℂ) * (gaussC (pt 0 (r⁻¹ • θ) - toC w) * ((c₀ * f (x + r • w) : ℝ) : ℂ)) := by
    refine hi.norm.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun w => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hζI _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hζI _).2
  have h1 : ‖heatC (fun v => f (r • v)) ((r : ℂ)⁻¹ • pt x θ) - c₀ * I₀‖ ≤ c₀ * M * K * Real.exp (-(1 / 32 / r ^ 2)) := by
    have e1 : (c₀ : ℂ) * I₀ = ∫ w, (ζ (r • w) : ℂ) * (gaussC (pt 0 (r⁻¹ • θ) - toC w) * ((c₀ * f (x + r • w) : ℝ) : ℂ)) := by
      rw [hI₀, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      beta_reduce
      by_cases hw : ‖r • w‖ ≤ 1
      · rw [pt_zero, show toC x + toC (r • w) = toC (x + r • w) by ext i; simp, hfF _ (hQQ x hxl _ hw)]
        push_cast; ring
      · rw [hζ0 _ (not_le.1 hw).le]; simp
    rw [heatC_shift f hr, e1, ← integral_sub hi hi₀]
    have e2 : c₀ * M * K * Real.exp (-(1 / 32 / r ^ 2)) = ∫ w : E d, c₀ * M * Real.exp (-(1 / 32 / r ^ 2)) * Real.exp (-(1 / 8 * ‖w‖ ^ 2)) := by
      rw [integral_const_mul]; ring
    rw [e2]
    refine norm_integral_le_of_norm_le (hKi.const_mul _) (ae_of_all _ fun w => ?_)
    by_cases hw : ‖r • w‖ ≤ 1 / 2
    · rw [hζ1 _ hw]; simp; positivity
    · have h2 := norm_kernel_le hr hθr (w := w) (by have := hfar (not_le.1 hw); rwa [div_div] at this)
      rw [show 1 / (32 * r ^ 2) = 1 / 32 / r ^ 2 by rw [div_div]] at h2
      rw [show ∀ A : ℂ, A - (ζ (r • w) : ℂ) * A = ((1 - ζ (r • w) : ℝ) : ℂ) * A from fun A => by push_cast; ring, norm_mul, norm_mul, Complex.norm_real,
        Complex.norm_real, norm_mul, Real.norm_of_nonneg hc.le, Real.norm_of_nonneg (by linarith [(hζI (r • w)).2]), Real.norm_eq_abs]
      calc _ ≤ 1 * (Real.exp (-(1 / 32 / r ^ 2)) * Real.exp (-(1 / 8 * ‖w‖ ^ 2)) * (c₀ * M)) := by
            gcongr
            · linarith [(hζI (r • w)).1]
            · exact hfM _
        _ = _ := by ring
  -- the integral on the shifted contour
  have h2 : ‖(c₀ : ℂ) * I₁ - F (pt x θ)‖ ≤ e / 2 + 2 * M' * c₀ * K * Real.exp (-(δ' ^ 2 / 4 / r ^ 2)) := by
    have e0 : ∀ w : E d, gaussC (pt 0 0 - toC w) = (gauss (0 - w) : ℝ) := fun w => by
      rw [pt_zero, show toC (0 : E d) - toC w = toC (0 - w) by ext i; simp, gaussC_toC]
    have hG := integral_gaussConst_gauss (0 : E d)
    have hGi := (integrable_gauss_sub (0 : E d)).mul_const c₀
    have hi1 : Integrable fun w => (c₀ : ℂ) * ((ζ (r • w) : ℂ) * (gaussC (pt 0 0 - toC w) * F (pt x θ + toC (r • w)))) := by
      refine Integrable.const_mul ?_ _
      refine integrable_of_zero_off (isCompact_closedBall (0 : E d) r⁻¹) ?_ fun w hw => ?_
      · refine ContinuousOn.mul (by fun_prop) (ContinuousOn.mul (by fun_prop) (cF.comp (by fun_prop) fun w hw => ?_))
        rw [pt_add_toC]
        rw [mem_closedBall_zero_iff, ← one_div, le_div_iff₀ hr, mul_comm] at hw
        exact ⟨by rw [reC_pt]; exact hQQ x hxl _ (by rw [hnr]; exact hw), by rw [imC_pt]; exact hθϱ⟩
      · rw [mem_closedBall_zero_iff, not_le, ← one_div, div_lt_iff₀ hr, mul_comm, ← hnr] at hw
        rw [hζ0 _ hw.le]; simp
    have hi2 : Integrable fun w : E d => ((gauss (0 - w) * c₀ : ℝ) : ℂ) * F (pt x θ) := hGi.ofReal.mul_const _
    have e1 : (c₀ : ℂ) * I₁ - F (pt x θ) = ∫ w, ((gauss (0 - w) * c₀ : ℝ) : ℂ) * ((ζ (r • w) : ℂ) * F (pt x θ + toC (r • w)) - F (pt x θ)) := by
      have e2 : F (pt x θ) = ∫ w : E d, ((gauss (0 - w) * c₀ : ℝ) : ℂ) * F (pt x θ) := by
        rw [integral_mul_const, integral_complex_ofReal, hG]; simp
      conv_lhs => rw [e2]
      rw [hI₁, ← integral_const_mul, ← integral_sub hi1 hi2]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      beta_reduce; rw [e0]; push_cast; ring
    have e3 : e / 2 + 2 * M' * c₀ * K * Real.exp (-(δ' ^ 2 / 4 / r ^ 2)) =
        ∫ w : E d, (gauss (0 - w) * c₀ * (e / 2) + 2 * M' * c₀ * Real.exp (-(δ' ^ 2 / 4 / r ^ 2)) * Real.exp (-(1 / 8 * ‖w‖ ^ 2))) := by
      rw [integral_add (hGi.mul_const _) (hKi.const_mul _), integral_mul_const, integral_const_mul, hG]; ring
    rw [e1, e3]
    refine norm_integral_le_of_norm_le ((hGi.mul_const _).add (hKi.const_mul _)) (ae_of_all _ fun w => ?_)
    have hg0 := gauss_pos (0 - w)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    by_cases hw : ‖r • w‖ ≤ δ'
    · rw [hζ1 _ (hw.trans (min_le_right _ _)), Complex.ofReal_one, one_mul]
      have h3 : ‖F (pt x θ + toC (r • w)) - F (pt x θ)‖ ≤ e / 2 := by
        rw [← dist_eq_norm]
        refine hδu _ ?_ _ hzT ?_
        · rw [pt_add_toC]
          exact ⟨by rw [reC_pt]; exact hQQ x hxl _ ((hw.trans (min_le_right _ _)).trans (by norm_num)), by rw [imC_pt]; exact hθϱ⟩
        · rw [dist_eq_norm, add_sub_cancel_left, norm_toC]; exact hw.trans (min_le_left _ _)
      refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    · have h3 : ‖(ζ (r • w) : ℂ) * F (pt x θ + toC (r • w)) - F (pt x θ)‖ ≤ 2 * M' := by
        refine (norm_sub_le _ _).trans ?_
        have h4 : ‖(ζ (r • w) : ℂ) * F (pt x θ + toC (r • w))‖ ≤ M' := by
          by_cases hw1 : ‖r • w‖ ≤ 1
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hζI _).1]
            refine (mul_le_of_le_one_left (norm_nonneg _) (hζI _).2).trans (hM' _ ?_)
            rw [pt_add_toC]
            exact ⟨by rw [reC_pt]; exact hQQ x hxl _ hw1, by rw [imC_pt]; exact hθϱ⟩
          · rw [hζ0 _ (not_le.1 hw1).le]; simpa using hM'0
        linarith [hM' _ hzT]
      have h4 : gauss (0 - w) ≤ Real.exp (-(δ' ^ 2 / 4 / r ^ 2)) * Real.exp (-(1 / 8 * ‖w‖ ^ 2)) := by
        rw [zero_sub, gauss_neg, gauss, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h5 : δ' ^ 2 / r ^ 2 ≤ ‖w‖ ^ 2 := by
          rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) (hfar (not_le.1 hw)) 2
        have h6 : δ' ^ 2 / 4 / r ^ 2 = δ' ^ 2 / r ^ 2 / 4 := by ring
        rw [h6]; nlinarith [sq_nonneg ‖w‖]
      calc _ ≤ Real.exp (-(δ' ^ 2 / 4 / r ^ 2)) * Real.exp (-(1 / 8 * ‖w‖ ^ 2)) * c₀ * (2 * M') := by gcongr
        _ = 2 * M' * c₀ * Real.exp (-(δ' ^ 2 / 4 / r ^ 2)) * Real.exp (-(1 / 8 * ‖w‖ ^ 2)) := by ring
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  have h3 : ‖(c₀ : ℂ) * I₀ - c₀ * I₁‖ ≤ c₀ * (Z * ϱ * M' * K * Real.exp (-(1 / 32 / r ^ 2))) := by
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    exact mul_le_mul_of_nonneg_left hshift hc.le
  have h4 := norm_add₃_le (a := heatC (fun v => f (r • v)) ((r : ℂ)⁻¹ • pt x θ) - c₀ * I₀) (b := (c₀ : ℂ) * I₀ - c₀ * I₁) (c := (c₀ : ℂ) * I₁ - F (pt x θ))
  rw [show heatC (fun v => f (r • v)) ((r : ℂ)⁻¹ • pt x θ) - c₀ * I₀ + ((c₀ : ℂ) * I₀ - c₀ * I₁) + ((c₀ : ℂ) * I₁ - F (pt x θ)) =
    heatC (fun v => f (r • v)) ((r : ℂ)⁻¹ • pt x θ) - F (pt x θ) by ring] at h4
  linarith

end SGF.Strip
