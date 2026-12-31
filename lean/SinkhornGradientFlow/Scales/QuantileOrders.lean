module
public import SinkhornGradientFlow.Scales.Orders

/-! # The estimates (sc:mills) and (sc:gausslip) as stated

Manuscript, lines 12185–12213 and 12741. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace SGF

/-- **lines 12185–12200, (sc:mills)**: the slope against the distance from the mode, and the tail integrals of `p^α`, with
constants that depend on `j` and `α` only; both tails -/
theorem mills (j : ℕ) {α : ℝ} (hα : 0 < α) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsRankTarget U p →
    ∃ m : ℝ, deriv U m = 0 ∧ (∀ y, 1 / 2 * |y - m| ≤ |deriv U y| ∧ |deriv U y| ≤ 2 * |y - m|) ∧
      (∀ y ≥ m + 1, c * (lineDensity U y ^ α / deriv U y ^ (j + 1)) ≤ ∫ z in Ioi y, (z - y) ^ j * lineDensity U z ^ α ∧
        ∫ z in Ioi y, (z - y) ^ j * lineDensity U z ^ α ≤ C * (lineDensity U y ^ α / deriv U y ^ (j + 1))) ∧
      ∀ y ≤ m - 1, c * (lineDensity U y ^ α / |deriv U y| ^ (j + 1)) ≤
          ∫ z in Iio y, (y - z) ^ j * lineDensity U z ^ α ∧
        ∫ z in Iio y, (y - z) ^ j * lineDensity U z ^ α ≤ C * (lineDensity U y ^ α / |deriv U y| ^ (j + 1)) := by
  set c := Real.exp (-(1 + 4 / α)) / (j + 1) / α ^ (j + 1) with hc
  set C := Real.Gamma (j + 1) / α ^ (j + 1) with hC
  have hG : 0 < Real.Gamma (j + 1) := Real.Gamma_pos_of_pos (by positivity)
  have key (U : ℝ → ℝ) (p : PTwo ℝ) (h : IsRankTarget U p) (y : ℝ) (hy : mode U + 1 ≤ y) :
      c * (lineDensity U y ^ α / deriv U y ^ (j + 1)) ≤ ∫ z in Ioi y, (z - y) ^ j * lineDensity U z ^ α ∧
        ∫ z in Ioi y, (z - y) ^ j * lineDensity U z ^ α ≤ C * (lineDensity U y ^ α / deriv U y ^ (j + 1)) := by
    have ha : 1 / 2 ≤ deriv U y := by have := (h.deriv_sub (by linarith : mode U ≤ y)).1; rw [h.deriv_mode] at this; linarith
    obtain ⟨-, g2, g3⟩ := h.mills_rpow hα (Nat.cast_nonneg j) (by linarith : 0 < deriv U y)
    have hP : 0 < lineDensity U y ^ α := Real.rpow_pos_of_pos (h.density_pos y) _
    have e1 : (α * deriv U y) ^ ((j : ℝ) + 1) = α ^ (j + 1) * deriv U y ^ (j + 1) := by
      rw [← Nat.cast_succ, Real.rpow_natCast, mul_pow]
    simp only [Real.rpow_natCast] at g2 g3
    rw [e1] at g2 g3
    refine ⟨le_trans ?_ g3, g2.trans (le_of_eq (by rw [hC]; field_simp))⟩
    have : α / (α * deriv U y) ^ 2 ≤ 4 / α := by
      rw [div_le_div_iff₀ (by positivity) hα]; nlinarith [mul_pos hα hα, mul_le_mul ha ha (by norm_num) (by linarith)]
    calc _ = Real.exp (-(1 + 4 / α)) / (j + 1) * (lineDensity U y ^ α / (α ^ (j + 1) * deriv U y ^ (j + 1))) := by rw [hc]; field_simp
      _ ≤ _ := by gcongr
  refine ⟨c, C, by positivity, by positivity, fun U p h => ⟨mode U, h.deriv_mode, fun y => ?_, key U p h, fun y hy => ?_⟩⟩
  · have := h.abs_deriv y; exact ⟨by linarith [this.1], this.2⟩
  · obtain ⟨p', e, h'⟩ := h.exists_neg
    have k := key _ p' h' (-y) (by rw [h.mode_neg h']; linarith)
    have ha : deriv U y ≤ 0 := by have := h.deriv_mono (by linarith : y ≤ mode U); rwa [h.deriv_mode] at this
    have eI : ∫ z in Ioi (-y), (z - -y) ^ j * lineDensity (fun x => U (-x)) z ^ α = ∫ z in Iio y, (y - z) ^ j * lineDensity U z ^ α := by
      have k := integral_comp_neg_Ioi (-y) fun z => (y - z) ^ j * lineDensity U z ^ α
      rw [neg_neg] at k
      rw [← integral_Iic_eq_integral_Iio, ← k]
      refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
      rw [lineDensity_neg]; congr 2; ring
    rw [eI, lineDensity_neg, deriv_comp_neg', neg_neg, ← abs_of_nonpos ha] at k
    exact k

/-- **lines 12200–12209**: the orders of the mass, of `log(1/s)` and of the density at the rank `s ↓ 0` and at `1 - s`, and
the bounds of the density at the ranks of a compact interval, all uniform over the targets -/
theorem quantile_orders : (∃ s₀ c C : ℝ, 0 < s₀ ∧ s₀ < 1 / 2 ∧ 0 < c ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsRankTarget U p →
      ∀ s, 0 < s → s < s₀ → ∀ x, x = p.meas.quantile s ∨ x = p.meas.quantile (1 - s) →
        c * (lineDensity U x / |deriv U x|) ≤ s ∧ s ≤ C * (lineDensity U x / |deriv U x|) ∧
        c * |deriv U x| ^ 2 ≤ Real.log (1 / s) ∧ Real.log (1 / s) ≤ C * |deriv U x| ^ 2 ∧
        c * (s * √(Real.log (1 / s))) ≤ lineDensity U x ∧ lineDensity U x ≤ C * (s * √(Real.log (1 / s)))) ∧
    ∀ s₀, 0 < s₀ → s₀ < 1 / 2 → ∃ c C : ℝ, 0 < c ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsRankTarget U p →
      ∀ s ∈ Icc s₀ (1 - s₀), c ≤ lineDensity U (p.meas.quantile s) ∧ lineDensity U (p.meas.quantile s) ≤ C := by
  refine ⟨?_, fun s₀ h0 h1 => ?_⟩
  · have key (U : ℝ → ℝ) (p : PTwo ℝ) (h : IsRankTarget U p) (s : ℝ) (s0 : 0 < s) (s1 : s < Real.exp (-10)) (x : ℝ) (hx : p.meas.real (Ioi x) = s) :
        Real.exp (-10) * (lineDensity U x / |deriv U x|) ≤ s ∧ s ≤ Real.exp 10 * (lineDensity U x / |deriv U x|) ∧
        Real.exp (-10) * |deriv U x| ^ 2 ≤ Real.log (1 / s) ∧ Real.log (1 / s) ≤ Real.exp 10 * |deriv U x| ^ 2 ∧
        Real.exp (-10) * (s * √(Real.log (1 / s))) ≤ lineDensity U x ∧ lineDensity U x ≤ Real.exp 10 * (s * √(Real.log (1 / s))) := by
      have e1 := Real.exp_one_gt_d9
      have e3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
      have e310 : (8 : ℝ) ≤ Real.exp 3 := by rw [e3]; nlinarith [mul_le_mul e1.le e1.le (by norm_num) (by linarith)]
      have e10 : Real.exp 10 = Real.exp 3 * Real.exp 3 * Real.exp 3 * Real.exp 1 := by simp only [← Real.exp_add]; norm_num
      have h10 : (1024 : ℝ) ≤ Real.exp 10 := by
        rw [e10]
        have : (64 : ℝ) ≤ Real.exp 3 * Real.exp 3 := by nlinarith
        have : (512 : ℝ) ≤ Real.exp 3 * Real.exp 3 * Real.exp 3 := by nlinarith
        nlinarith
      have e10' : Real.exp (-10) = (Real.exp 10)⁻¹ := Real.exp_neg 10
      have h10' : Real.exp (-10) ≤ 1 / 1024 := by rw [e10', one_div]; gcongr
      have hxm : mode U + 1 ≤ x := by
        by_contra hlt
        have h1 := measureReal_mono (μ := p.meas) (Ioi_subset_Ioi (not_le.1 hlt).le)
        have h2 := (h.tail_mass (y := mode U + 1) (by linarith)).1
        have h3 := h.le_density (mode U + 1)
        have h4 := (h.abs_deriv (mode U + 1)).2
        rw [abs_of_nonneg (h.deriv_nonneg (by linarith))] at h4
        rw [add_sub_cancel_left] at h3 h4
        norm_num at h3 h4
        have h5 : Real.exp (-2) * (1 / 4 * Real.exp (-1) / 3) ≤ p.meas.real (Ioi (mode U + 1)) := by
          refine le_trans ?_ h2
          have := h.deriv_nonneg (by linarith : mode U ≤ mode U + 1)
          have hd1 := h.density_pos (mode U + 1)
          gcongr; linarith
        have h6 : Real.exp (-2) * (1 / 4 * Real.exp (-1) / 3) = Real.exp (-3) / 12 := by
          rw [show (-3 : ℝ) = -2 + -1 by norm_num, Real.exp_add]; ring
        have h7 : Real.exp (-10) ≤ Real.exp (-3) / 12 := by
          have : Real.exp (-10) = Real.exp (-3) * (Real.exp 3 * Real.exp 3 * Real.exp 1)⁻¹ := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_neg, ← Real.exp_add]; norm_num
          rw [this, div_eq_mul_inv]; gcongr; nlinarith
        linarith
      have hxm' : mode U ≤ x := by linarith
      have ha : 1 / 2 ≤ deriv U x := by have := (h.deriv_sub hxm').1; rw [h.deriv_mode] at this; linarith
      have hd := h.density_pos x
      obtain ⟨t1, t2⟩ := h.tail_mass hxm'
      obtain ⟨l1, l2⟩ := h.tail_log hxm'
      obtain ⟨d1, d2⟩ := h.density_tail hxm'
      rw [hx] at t1 t2 l1 l2 d1 d2
      rw [abs_of_pos (by linarith : 0 < deriv U x)]
      set a := deriv U x with hadef
      have hlog : 1 ≤ Real.log (1 / s) := by
        rw [one_div, Real.log_inv, le_neg, Real.log_le_iff_le_exp s0]
        exact s1.le.trans (Real.exp_le_exp.2 (by norm_num))
      have e2 : Real.exp 2 ≤ 9 := by
        have := Real.exp_one_lt_d9
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
      have e2' : 1 / 9 ≤ Real.exp (-2) := by rw [Real.exp_neg, one_div]; gcongr
      have e1' := Real.exp_one_lt_d9
      have q1 : lineDensity U x / (1 + a) ≤ lineDensity U x / a := by gcongr; linarith
      have q2 : lineDensity U x / a ≤ 3 * (lineDensity U x / (1 + a)) := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      have q0 : 0 < lineDensity U x / (1 + a) := by positivity
      have r1 : √(1 + Real.log (1 / s)) ≤ 2 * √(Real.log (1 / s)) := by
        rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩; rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
      have r2 : √(Real.log (1 / s)) ≤ √(1 + Real.log (1 / s)) := Real.sqrt_le_sqrt (by linarith)
      have r3 := Real.sqrt_nonneg (Real.log (1 / s))
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · calc _ ≤ 1 / 1024 * (3 * (lineDensity U x / (1 + a))) := by gcongr
          _ ≤ 1 / 9 * (lineDensity U x / (1 + a)) := by linarith
          _ ≤ Real.exp (-2) * (lineDensity U x / (1 + a)) := by gcongr
          _ ≤ s := t1
      · refine t2.trans ?_; gcongr; norm_num
      · calc Real.exp (-10) * a ^ 2 ≤ 1 / 1024 * (1 + a) ^ 2 := by gcongr; linarith
          _ ≤ _ := by linarith
      · calc Real.log (1 / s) ≤ 9 * (1 + a) ^ 2 := by linarith
          _ ≤ 1024 * a ^ 2 := by nlinarith
          _ ≤ _ := by gcongr
      · refine le_trans ?_ d1
        have : Real.exp (-10) ≤ (3 * Real.exp 1)⁻¹ := by rw [e10']; gcongr; linarith
        gcongr
      · refine d2.trans ?_
        calc _ ≤ 6 * 9 * (s * (2 * √(Real.log (1 / s)))) := by gcongr
          _ = 108 * (s * √(Real.log (1 / s))) := by ring
          _ ≤ _ := by gcongr; linarith
    have hs0 : Real.exp (-10) < 1 / 2 := by
      have := Real.add_one_le_exp (10 : ℝ)
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
    refine ⟨Real.exp (-10), Real.exp (-10), Real.exp 10, Real.exp_pos _, hs0, Real.exp_pos _, fun U p h s s0 s1 x hx => ?_⟩
    rcases hx with rfl | rfl
    · obtain ⟨p', e, h'⟩ := h.exists_neg
      have := key _ p' h' s s0 s1 (-p.meas.quantile s) (by
        rw [h.real_Iio_neg e, h.real_Iio, h.real_Iic_quantile ⟨s0, by linarith⟩])
      rwa [lineDensity_neg, deriv_comp_neg', neg_neg, abs_neg] at this
    · exact key U p h s s0 s1 _ (by rw [h.real_Ioi_quantile ⟨by linarith, by linarith⟩]; ring)
  · obtain ⟨C, hC, hd⟩ := density_order
    refine ⟨C⁻¹ * s₀, 1, by positivity, fun U p h s hs => ⟨?_, h.density_le_one _⟩⟩
    have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine le_trans ?_ (hd U p h s hs').1
    have hm : s₀ ≤ min s (1 - s) := le_min hs.1 (by linarith [hs.2])
    gcongr
    exact hm.trans (le_millsFun (h0.trans_le hm) ((min_le_left _ _).trans hs'.2.le))

/-- the quantile function of the target is differentiable, with derivative the inverse of the density -/
theorem IsRankTarget.hasDerivAt_quantile {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsRankTarget U p) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt p.meas.quantile (lineDensity U (p.meas.quantile s))⁻¹ s := by
  have hF (x : ℝ) : HasDerivAt (fun y : ℝ => p.meas.real (Iic y)) (lineDensity U x) x := by
    have e (y : ℝ) : p.meas.real (Iic y) = p.meas.real (Iic x) + ∫ z in x..y, lineDensity U z := by
      rw [h.potential.real_density measurableSet_Iic, h.potential.real_density measurableSet_Iic,
        intervalIntegral.integral_Iic_sub_Iic h.integrable_density.integrableOn h.integrable_density.integrableOn |>.symm]; ring
    rw [funext e]
    exact (intervalIntegral.integral_hasDerivAt_right (h.continuous_density.intervalIntegrable _ _)
      (h.continuous_density.stronglyMeasurableAtFilter _ _) h.continuous_density.continuousAt).const_add _
  refine HasDerivAt.of_local_left_inverse ?_ (hF _) (h.density_pos _).ne' ?_
  · have hm : StrictMonoOn p.meas.quantile (Ioo 0 1) := fun u hu v hv huv => by
      by_contra hle
      have := measureReal_mono (μ := p.meas) (Iic_subset_Iic.2 (not_lt.1 hle))
      rw [h.real_Iic_quantile hu, h.real_Iic_quantile hv] at this
      linarith
    refine hm.continuousAt_of_image_mem_nhds (isOpen_Ioo.mem_nhds hs) ?_
    have : p.meas.quantile '' Ioo 0 1 = univ := eq_univ_of_forall fun x => by
      have k := h.potential.strictMono_rankOf
      refine ⟨rankOf p.meas x, ⟨?_, ?_⟩, h.potential.quantile_rankOf x⟩
      · rw [← rankOf_bot p.meas]; exact k (EReal.bot_lt_coe x)
      · rw [← rankOf_top p.meas]; exact k (EReal.coe_lt_top x)
    rw [this]; exact univ_mem
  · filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu using h.real_Iic_quantile hu

/-- the densities of two targets at quantiles of the same rank are comparable -/
theorem density_quantile_comparable : ∃ C : ℝ, 0 < C ∧ ∀ (U U' : ℝ → ℝ) (p p' : PTwo ℝ), IsRankTarget U p → IsRankTarget U' p' →
    ∀ s ∈ Ioo (0 : ℝ) 1, lineDensity U (p.meas.quantile s) ≤ C * lineDensity U' (p'.meas.quantile s) := by
  obtain ⟨C, hC, hd⟩ := density_order
  refine ⟨C * C, by positivity, fun U U' p p' h h' s hs => ?_⟩
  have h1 := (hd U p h s hs).2
  have h2 := (hd U' p' h' s hs).1
  rw [inv_mul_le_iff₀ hC] at h2
  calc _ ≤ C * millsFun (min s (1 - s)) := h1
    _ ≤ C * (C * lineDensity U' (p'.meas.quantile s)) := by gcongr
    _ = _ := by ring

/-- **lines 12210–12213, (sc:gausslip)**: `Y'(s) = 1/(τ p(X_p(s)))`, and the derivatives of `X_G = τ⁻¹ X_γ` and of `Y` are
comparable at every rank, uniformly over the targets and over `τ` -/
theorem quantile_derivatives : ∃ c C : ℝ, 0 < c ∧ ∀ (U : ℝ → ℝ) (p P γ : PTwo ℝ) (τ : ℝ), IsRankTarget U p → 0 < τ →
    IsRescaled τ p P → γ.meas = gaussianReal 0 1 → ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun u => P.meas.quantile u) (τ * lineDensity U (p.meas.quantile s))⁻¹ s ∧
      ∃ a : ℝ, HasDerivAt (fun u => τ⁻¹ * γ.meas.quantile u) a s ∧
        c * (τ * lineDensity U (p.meas.quantile s))⁻¹ ≤ a ∧ a ≤ C * (τ * lineDensity U (p.meas.quantile s))⁻¹ := by
  obtain ⟨C, hC, hd⟩ := density_quantile_comparable
  refine ⟨C⁻¹, C, by positivity, fun U p P γ τ h hτ hP hγ s hs => ?_⟩
  have hg := isRankTarget_gaussian hγ
  have d1 := h.density_pos (p.meas.quantile s)
  have d2 := hg.density_pos (γ.meas.quantile s)
  have c1 := hd _ _ p γ h hg s hs
  have c2 := hd _ _ γ p hg h s hs
  constructor
  · have k : HasDerivAt (fun u => p.meas.quantile u / τ) ((lineDensity U (p.meas.quantile s))⁻¹ / τ) s := (h.hasDerivAt_quantile hs).div_const τ
    rw [mul_inv, mul_comm, ← div_eq_mul_inv]
    refine k.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
    have hP' : P.meas = p.meas.map fun x => x / τ := hP
    rw [hP', Measure.quantile_map_of_monotone (fun x y hxy => by gcongr) (by fun_prop) hu.1 hu.2]
  · refine ⟨τ⁻¹ * (lineDensity (fun x => x ^ 2 / 2) (γ.meas.quantile s))⁻¹, (hg.hasDerivAt_quantile hs).const_mul _, ?_, ?_⟩
    · rw [← mul_inv, ← mul_inv]; gcongr 1
      calc τ * _ ≤ τ * (C * lineDensity U (p.meas.quantile s)) := by gcongr
        _ = _ := by ring
    · rw [← mul_inv, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      calc 1 * (τ * _) ≤ τ * (C * lineDensity (fun x => x ^ 2 / 2) (γ.meas.quantile s)) := by rw [one_mul]; gcongr
        _ = _ := by ring

end SGF
