module
public import SinkhornGradientFlow.Flow.StepPath
public import SinkhornGradientFlow.Flow.Oscillation
public import SinkhornGradientFlow.Flow.ProductPlan
public import SinkhornGradientFlow.Flow.ProductFlow
public import SinkhornGradientFlow.Flow.DelayLaw

/-! # Statements of the introduction and Section 2

The upper bound of l. 634–636 of the manuscript: an oscillation of wavelength `1/n` of the Gaussian density moves the law by at most `3/n` in `W₂`.
On the line the difference of the distribution functions is at most `5 a φ / n`, by one integration by parts, so that the quantile functions differ by at
most `3/n` for `a ≤ 1/4`. In several dimensions the law is a product and only one factor changes. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF

namespace OscText

/-- the standard density on the line -/
def dens (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

theorem dens_eq (x : ℝ) : dens x = (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by simp [dens, gaussianPDFReal]
theorem dens_pos (x : ℝ) : 0 < dens x := gaussianPDFReal_pos 0 1 x one_ne_zero
theorem dens_neg (x : ℝ) : dens (-x) = dens x := by simp [dens_eq]
theorem integrable_dens : Integrable dens := integrable_gaussianPDFReal 0 1
theorem integral_dens : ∫ x, dens x = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero

theorem hasDerivAt_dens (x : ℝ) : HasDerivAt dens (-x * dens x) x := by
  have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-x) x := by
    refine (((hasDerivAt_pow 2 x).neg).div_const 2).congr_deriv ?_
    push_cast; ring
  have h2 := (h1.exp).const_mul (√(2 * Real.pi))⁻¹
  rw [show dens = fun x => (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) from funext dens_eq]
  exact h2.congr_deriv (by ring)

theorem continuous_dens : Continuous dens := continuous_iff_continuousAt.2 fun x => (hasDerivAt_dens x).continuousAt

theorem integrable_id_mul_dens : Integrable fun x => x * dens x := by
  have h := (integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul (√(2 * Real.pi))⁻¹
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [dens_eq]
  rw [show -(1 / 2) * x ^ 2 = -x ^ 2 / 2 by ring]; ring

theorem tendsto_dens_atBot : Tendsto dens atBot (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => -x ^ 2 / 2) atBot atBot := by
    have h2 : Tendsto (fun x : ℝ => x ^ 2) atBot atTop := tendsto_pow_atTop two_ne_zero |>.comp tendsto_abs_atBot_atTop |>.congr fun x => sq_abs x
    exact (tendsto_neg_atTop_atBot.comp h2).atBot_div_const two_pos
  have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul (√(2 * Real.pi))⁻¹
  rw [mul_zero] at h2
  exact h2.congr fun x => (dens_eq x).symm

/-- the primitive of `-y φ(y)` -/
theorem integral_neg_id_mul_dens (x : ℝ) : ∫ y in Iic x, -y * dens y = dens x := by
  have h := integral_Iic_of_hasDerivAt_of_tendsto (a := x) (continuous_dens.continuousWithinAt) (fun y _ => hasDerivAt_dens y)
    (integrable_id_mul_dens.neg.congr (ae_of_all _ fun y => by simp)).integrableOn tendsto_dens_atBot
  rw [h, sub_zero]

/-- the lower tail against the density -/
theorem integral_dens_Iic_le {x : ℝ} (hx : x ≤ 0) : ∫ y in Iic x, dens y ≤ 3 * dens x := by
  have hs : √(2 * Real.pi) ≤ 3 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith [Real.pi_lt_four]
  have h0 : 0 < √(2 * Real.pi) := by positivity
  have hi : Integrable fun y => √(2 * Real.pi) * dens x * dens (y - x) := (integrable_dens.comp_sub_right x).const_mul _
  calc ∫ y in Iic x, dens y ≤ ∫ y in Iic x, √(2 * Real.pi) * dens x * dens (y - x) := by
        refine setIntegral_mono_on integrable_dens.integrableOn hi.integrableOn measurableSet_Iic fun y hy => ?_
        have e : √(2 * Real.pi) * dens x * dens (y - x) = (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2 + -(y - x) ^ 2 / 2) := by
          rw [dens_eq, dens_eq, Real.exp_add]; field_simp
        rw [e, dens_eq]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        nlinarith [mul_nonneg_of_nonpos_of_nonpos hx (sub_nonpos.2 (mem_Iic.1 hy))]
    _ ≤ ∫ y, √(2 * Real.pi) * dens x * dens (y - x) := by
        refine setIntegral_le_integral hi (ae_of_all _ fun y => ?_)
        have := dens_pos x; have := dens_pos (y - x); simp only [Pi.zero_apply]; positivity
    _ = √(2 * Real.pi) * dens x := by rw [integral_const_mul, integral_sub_right_eq_self dens x, integral_dens, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (dens_pos x).le

/-- the oscillation, with integral zero -/
def osc (n x : ℝ) : ℝ := Real.cos (n * x) - Real.exp (-(n ^ 2 / 2))

theorem abs_osc_le (n x : ℝ) : |osc n x| ≤ 2 := by
  have h1 := Real.abs_cos_le_one (n * x)
  have h2 : Real.exp (-(n ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg n])
  have h3 := Real.exp_pos (-(n ^ 2 / 2))
  rw [abs_le] at h1 ⊢; unfold osc; constructor <;> linarith

theorem continuous_osc (n : ℝ) : Continuous (osc n) := by unfold osc; fun_prop

theorem integrable_osc (n : ℝ) : Integrable fun x => osc n x * dens x :=
  integrable_dens.bdd_mul (continuous_osc n).aestronglyMeasurable (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (abs_osc_le n x))

theorem integral_osc (n : ℝ) : ∫ x, osc n x * dens x = 0 := by
  have h1 : ∫ x, osc n x ∂(gaussianReal 0 1) = ∫ x, dens x • osc n x := integral_gaussianReal_eq_integral_smul one_ne_zero
  have h2 : ∫ x, Real.cos (n * x) ∂(gaussianReal 0 1) = Real.exp (-(n ^ 2 / 2)) := integral_cos_standardReal n
  have h3 : ∫ x, osc n x ∂(gaussianReal 0 1) = 0 := by
    unfold osc
    rw [integral_sub (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (Real.abs_cos_le_one _))) (integrable_const _), h2]
    simp
  rw [← h3, h1]
  exact integral_congr_ae (ae_of_all _ fun x => by simp [mul_comm])

/-- one integration by parts, in the lower half -/
theorem abs_integral_osc_le_of_nonpos {n x : ℝ} (hn : 1 ≤ n) (hx : x ≤ 0) : |∫ y in Iic x, osc n y * dens y| ≤ 5 * dens x / n := by
  have hn0 : 0 < n := by linarith
  set e := Real.exp (-(n ^ 2 / 2)) with he
  have he1 : e ≤ 1 / n := by
    rw [he, Real.exp_neg, one_div]
    exact inv_anti₀ hn0 (by nlinarith [Real.add_one_le_exp (n ^ 2 / 2), sq_nonneg (n - 1)])
  have he0 : 0 < e := Real.exp_pos _
  have hd (y : ℝ) : HasDerivAt (fun y => Real.sin (n * y) / n * dens y) (Real.cos (n * y) * dens y + Real.sin (n * y) / n * (-y * dens y)) y := by
    have h1 := (((hasDerivAt_id y).const_mul n).sin.div_const n).mul (hasDerivAt_dens y)
    refine h1.congr_deriv ?_
    simp only [id, mul_one]; field_simp
  have hsb (y : ℝ) : |Real.sin (n * y) / n| ≤ 1 / n := by
    rw [abs_div, abs_of_pos hn0]; gcongr; exact Real.abs_sin_le_one _
  have i1 : Integrable fun y => Real.cos (n * y) * dens y :=
    integrable_dens.bdd_mul (by fun_prop) (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (Real.abs_cos_le_one _))
  have i0 : Integrable fun y => -y * dens y := integrable_id_mul_dens.neg.congr (ae_of_all _ fun y => by simp)
  have i2 : Integrable fun y => Real.sin (n * y) / n * (-y * dens y) :=
    i0.bdd_mul (by fun_prop) (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hsb x))
  have ht : Tendsto (fun y => Real.sin (n * y) / n * dens y) atBot (𝓝 0) := by
    refine squeeze_zero_norm (a := fun y => 1 / n * dens y) (fun y => ?_) (by simpa using tendsto_dens_atBot.const_mul (1 / n))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (dens_pos y)]
    exact mul_le_mul_of_nonneg_right (hsb y) (dens_pos y).le
  have h1 := integral_Iic_of_hasDerivAt_of_tendsto (a := x) (hd x).continuousAt.continuousWithinAt (fun y _ => hd y) (i1.add i2).integrableOn ht
  rw [sub_zero, integral_add i1.integrableOn i2.integrableOn] at h1
  have h2 : ∫ y in Iic x, osc n y * dens y = Real.sin (n * x) / n * dens x - (∫ y in Iic x, Real.sin (n * y) / n * (-y * dens y)) - e * ∫ y in Iic x, dens y := by
    rw [← h1, add_sub_cancel_right, ← integral_const_mul, ← integral_sub i1.integrableOn (integrable_dens.const_mul e).integrableOn]
    exact integral_congr_ae (ae_of_all _ fun y => by simp only [osc]; ring)
  have h3 : |∫ y in Iic x, Real.sin (n * y) / n * (-y * dens y)| ≤ 1 / n * dens x := by
    rw [← integral_neg_id_mul_dens x, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (i0.const_mul _).integrableOn ((ae_restrict_iff' measurableSet_Iic).2 (ae_of_all _ fun y hy => ?_))
    have h4 : 0 ≤ -y * dens y := mul_nonneg (neg_nonneg.2 ((mem_Iic.1 hy).trans hx)) (dens_pos y).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h4]
    exact mul_le_mul_of_nonneg_right (hsb y) h4
  have h5 : |Real.sin (n * x) / n * dens x| ≤ 1 / n * dens x := by
    rw [abs_mul, abs_of_pos (dens_pos x)]; exact mul_le_mul_of_nonneg_right (hsb x) (dens_pos x).le
  have h6 : |e * ∫ y in Iic x, dens y| ≤ 1 / n * (3 * dens x) := by
    have h7 : 0 ≤ ∫ y in Iic x, dens y := integral_nonneg fun y => (dens_pos y).le
    rw [abs_of_nonneg (mul_nonneg he0.le h7)]
    exact mul_le_mul he1 (integral_dens_Iic_le hx) h7 (by positivity)
  have h8 : 5 * dens x / n = 1 / n * dens x + 1 / n * dens x + 1 / n * (3 * dens x) := by ring
  rw [h2, h8]
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h5 h3)) h6)

theorem abs_integral_osc_le {n : ℝ} (hn : 1 ≤ n) (x : ℝ) : |∫ y in Iic x, osc n y * dens y| ≤ 5 * dens x / n := by
  rcases le_total x 0 with hx | hx
  · exact abs_integral_osc_le_of_nonpos hn hx
  have h1 := abs_integral_osc_le_of_nonpos hn (neg_nonpos.2 hx)
  have h2 : ∫ y in Iic (-x), osc n y * dens y = ∫ y in Ioi x, osc n y * dens y := by
    have := integral_comp_neg_Iic (-x) fun y => osc n y * dens y
    rw [neg_neg] at this
    rw [← this]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [dens_neg, osc, mul_neg, Real.cos_neg]
  have h3 := intervalIntegral.integral_Iic_add_Ioi (b := x) (integrable_osc n).integrableOn (integrable_osc n).integrableOn
  rw [integral_osc] at h3
  rw [h2, dens_neg] at h1
  rwa [eq_neg_of_add_eq_zero_left h3, abs_neg]

/-- the density is at least its value at one of the two ends of an interval -/
theorem min_dens_le {x y z : ℝ} (h1 : x ≤ y) (h2 : y ≤ z) : min (dens x) (dens z) ≤ dens y := by
  have key {u v : ℝ} (h : v ^ 2 ≤ u ^ 2) : dens u ≤ dens v := by
    rw [dens_eq, dens_eq]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
  rcases le_total y 0 with hy | hy
  · exact (min_le_left _ _).trans (key (by nlinarith))
  · exact (min_le_right _ _).trans (key (by nlinarith))

/-- two laws on the line whose distribution functions agree up to a shift -/
theorem dist_le_of_cdf_le {q r : PTwo ℝ} {δ : ℝ} (h1 : ∀ x, cdf q.meas x ≤ cdf r.meas (x + δ)) (h2 : ∀ x, cdf r.meas x ≤ cdf q.meas (x + δ)) (hδ : 0 ≤ δ) :
    dist q r ≤ δ := by
  have key : ∀ᵐ u ∂StepText.ranks, ‖q.meas.quantile u - r.meas.quantile u‖ ≤ δ := by
    refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun u hu => ?_)
    have a1 : r.meas.quantile u ≤ q.meas.quantile u + δ :=
      (Measure.quantile_le_iff _ hu.1 hu.2).2 ((Measure.le_cdf_quantile _ hu.2).trans (h1 _))
    have a2 : q.meas.quantile u ≤ r.meas.quantile u + δ :=
      (Measure.quantile_le_iff _ hu.1 hu.2).2 ((Measure.le_cdf_quantile _ hu.2).trans (h2 _))
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have h3 := eLpNorm_le_of_ae_bound (p := 2) ((StepText.memLp_quantile q).aestronglyMeasurable.sub (StepText.memLp_quantile r).aestronglyMeasurable) key
  refine (ENNReal.ofReal_le_ofReal_iff hδ).1 ((StepText.ofReal_dist_eq q r).trans_le (h3.trans_eq ?_))
  simp [StepText.ranks]

/-- **the line**: the distance is at most `3/n` -/
theorem dist_osc_line_le {γ q : PTwo ℝ} (hγ : γ.meas = gaussianReal 0 1) {a n : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 4) (hn : 1 ≤ n)
    (hq : q.meas = γ.meas.withDensity fun x => ENNReal.ofReal (1 + a * osc n x)) : dist q γ ≤ 3 / n := by
  have hn0 : 0 < n := by linarith
  have hu (x : ℝ) : 1 / 2 ≤ 1 + a * osc n x := by
    have := (abs_le.1 (abs_osc_le n x)).1; nlinarith
  have hγd : γ.meas = volume.withDensity fun x => ENNReal.ofReal (dens x) := by rw [hγ, gaussianReal_of_var_ne_zero 0 one_ne_zero]; rfl
  have hqd : q.meas = volume.withDensity fun x => ENNReal.ofReal ((1 + a * osc n x) * dens x) := by
    have hm : Measurable fun x => ENNReal.ofReal (1 + a * osc n x) := (((continuous_osc n).const_mul a).const_add 1).measurable.ennreal_ofReal
    rw [hq, hγd, ← withDensity_mul _ continuous_dens.measurable.ennreal_ofReal hm]
    congr 1; funext x
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (dens_pos x).le, mul_comm]
  have iq : Integrable fun x => (1 + a * osc n x) * dens x :=
    (integrable_dens.add ((integrable_osc n).const_mul a)).congr (ae_of_all _ fun x => by simp only [Pi.add_apply]; ring)
  have cγ (x : ℝ) : cdf γ.meas x = ∫ y in Iic x, dens y := by
    rw [cdf_eq_real, measureReal_def, hγd, withDensity_apply _ measurableSet_Iic,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (dens_pos y).le) integrable_dens.integrableOn.1]
  have cq (x : ℝ) : cdf q.meas x = ∫ y in Iic x, (1 + a * osc n y) * dens y := by
    rw [cdf_eq_real, measureReal_def, hqd, withDensity_apply _ measurableSet_Iic,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => mul_nonneg (by linarith [hu y]) (dens_pos y).le) iq.integrableOn.1]
  have hdiff (x : ℝ) : |cdf q.meas x - cdf γ.meas x| ≤ 5 / 4 * dens x / n := by
    have e : cdf q.meas x - cdf γ.meas x = a * ∫ y in Iic x, osc n y * dens y := by
      rw [cq, cγ, ← integral_sub iq.integrableOn integrable_dens.integrableOn, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y => by ring)
    rw [e, abs_mul, abs_of_nonneg ha]
    calc _ ≤ 1 / 4 * (5 * dens x / n) := mul_le_mul ha' (abs_integral_osc_le hn x) (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have inc {w : ℝ → ℝ} (hw : Integrable w) (hw' : ∀ y, 1 / 2 * dens y ≤ w y) (x : ℝ) :
      3 / 2 * min (dens x) (dens (x + 3 / n)) / n ≤ (∫ y in Iic (x + 3 / n), w y) - ∫ y in Iic x, w y := by
    have hx : x ≤ x + 3 / n := by have : 0 < 3 / n := by positivity
                                  linarith
    rw [intervalIntegral.integral_Iic_sub_Iic hw.integrableOn hw.integrableOn]
    have h1 := intervalIntegral.integral_mono_on (f := fun _ => 1 / 2 * min (dens x) (dens (x + 3 / n))) hx intervalIntegrable_const
      hw.intervalIntegrable fun y hy => (mul_le_mul_of_nonneg_left (min_dens_le hy.1 hy.2) (by norm_num)).trans (hw' y)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    refine le_trans (le_of_eq ?_) h1
    field_simp; ring
  have iγ' (y : ℝ) : 1 / 2 * dens y ≤ dens y := by linarith [dens_pos y]
  have iq' (y : ℝ) : 1 / 2 * dens y ≤ (1 + a * osc n y) * dens y := mul_le_mul_of_nonneg_right (hu y) (dens_pos y).le
  refine dist_le_of_cdf_le (fun x => ?_) (fun x => ?_) (by positivity)
  all_goals
    have d1 := abs_le.1 (hdiff x)
    have d2 := abs_le.1 (hdiff (x + 3 / n))
    have b1 := inc integrable_dens iγ' x
    have b2 := inc iq iq' x
    rw [← cγ, ← cγ] at b1
    rw [← cq, ← cq] at b2
    have p1 : 0 < dens x / n := div_pos (dens_pos x) hn0
    have p2 : 0 < dens (x + 3 / n) / n := div_pos (dens_pos _) hn0
    simp only [mul_div_assoc] at d1 d2 b1 b2
    rcases min_choice (dens x) (dens (x + 3 / n)) with hm | hm <;> rw [hm] at b1 b2 <;> linarith [d1.1, d1.2, d2.1, d2.2]

/-- **every dimension**: the law is a product and one factor changes -/
theorem dist_oscLaw_le {d : ℕ} {γ q : PTwo (E d)} (hγ : γ.meas = stdGaussian (E d)) {a n : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 4) (hn : 1 ≤ n) (i : Fin d)
    (hq : q.meas = γ.meas.withDensity fun x => ENNReal.ofReal (oscDensity a n i x)) : dist q γ ≤ 3 / n := by
  classical
  have hu (x : ℝ) : 0 ≤ 1 + a * osc n x := by
    have := (abs_le.1 (abs_osc_le n x)).1; nlinarith
  have hm : Measurable fun x => ENNReal.ofReal (1 + a * osc n x) := (((continuous_osc n).const_mul a).const_add 1).measurable.ennreal_ofReal
  obtain ⟨g, hg⟩ : ∃ g : PTwo ℝ, g.meas = gaussianReal 0 1 :=
    ⟨lawOf (memLp_id_gaussianReal' 2 (by simp) |>.toLp id), (lawOf_meas _).trans ((Measure.map_congr (MemLp.coeFn_toLp _)).trans Measure.map_id)⟩
  have hc : Measurable fun x : E d => x i := by fun_prop
  -- the coordinate of the oscillating law
  set r := lawOf (((EuclideanSpace.proj i : E d →L[ℝ] ℝ).comp_memLp' q.memLp_id).toLp _) with hr
  have hr1 : r.meas = q.meas.map fun x => x i := (lawOf_meas _).trans (Measure.map_congr (MemLp.coeFn_toLp _))
  have hgi : γ.meas.map (fun x => x i) = gaussianReal 0 1 := by
    rw [hγ, ← map_pi_eq_stdGaussian, Measure.map_map hc measurable_toLp_pi]
    exact (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i).map_eq
  have hr2 : r.meas = g.meas.withDensity fun x => ENNReal.ofReal (1 + a * osc n x) := by
    rw [hr1, hg, ← hgi]
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply hc hs, hq, withDensity_apply _ (hc hs), withDensity_apply _ hs, setLIntegral_map hs hm hc]
    rfl
  have e1 : γ = piLaw fun _ => g := PTwo.ext_meas (by rw [hγ, piLaw_meas, ← map_pi_eq_stdGaussian]; simp only [hg])
  have e2 : q = piLaw fun j => if j = i then r else g := by
    refine PTwo.ext_meas ?_
    have hfm (j : Fin d) : Measurable fun x : ℝ => if j = i then ENNReal.ofReal (1 + a * osc n x) else 1 := by
      split_ifs
      · exact hm
      · exact measurable_const
    have h1 : (fun j => (if j = i then r else g).meas) = fun j => g.meas.withDensity fun x => if j = i then ENNReal.ofReal (1 + a * osc n x) else 1 := by
      funext j
      split_ifs
      · exact hr2
      · exact (withDensity_one).symm
    have h2 (x : Fin d → ℝ) : (∏ j, if j = i then ENNReal.ofReal (1 + a * osc n (x j)) else 1) = ENNReal.ofReal (1 + a * osc n (x i)) := by
      rw [Finset.prod_ite_eq' Finset.univ i fun j => ENNReal.ofReal (1 + a * osc n (x j)), if_pos (Finset.mem_univ i)]
    rw [piLaw_meas, hq, hγ, ← map_pi_eq_stdGaussian]
    have hs (j : Fin d) : SigmaFinite (g.meas.withDensity fun x => if j = i then ENNReal.ofReal (1 + a * osc n x) else 1) :=
      congrFun h1 j ▸ inferInstance
    simp only [h1]
    rw [pi_withDensity (fun _ : Fin d => g.meas) hfm]
    simp only [h2, hg]
    refine Measure.ext fun s hs => ?_
    have hm' : Measurable fun x : E d => ENNReal.ofReal (oscDensity a n i x) := continuous_oscDensity.measurable.ennreal_ofReal
    rw [Measure.map_apply measurable_toLp_pi hs, withDensity_apply _ (measurable_toLp_pi hs), withDensity_apply _ hs,
      setLIntegral_map hs hm' measurable_toLp_pi]
    rfl
  have h3 := dist_piLaw_sq (fun j => if j = i then r else g) fun _ => g
  rw [← e1, ← e2, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (fun h => (h (Finset.mem_univ i)).elim), if_pos rfl] at h3
  exact ((pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h3).trans_le (dist_osc_line_le hg ha ha' hn hr2)

end OscText
end SGF
