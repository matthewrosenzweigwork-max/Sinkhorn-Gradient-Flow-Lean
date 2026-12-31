module
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
import SinkhornGradientFlow.Flow.GaussPair
import SinkhornGradientFlow.Flow.Realize
import SinkhornGradientFlow.Flow.FlowDilation

/-! # One step of the iteration between centred Gaussian laws on the line

Manuscript, l. 8538–8561: the covariance function `c(w) = (√(ε²+4w²) - ε)/2`, the step from `N(0,s²)` towards `N(0,b²)`, and its form as a convex
combination of `s` and `b`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF
variable {ε : Coeff}

/-- the covariance of the entropic plan between `N(0,s²)` and `N(0,b²)` as a function of `w = s b` -/
def gaussCov (ε : Coeff) (w : ℝ) : ℝ := (√(ε.1 ^ 2 + 4 * w ^ 2) - ε.1) / 2

theorem gaussCov_eq (w : ℝ) : gaussCov ε w ^ 2 + ε.1 * gaussCov ε w = w ^ 2 := by
  have h := Real.sq_sqrt (show 0 ≤ ε.1 ^ 2 + 4 * w ^ 2 by positivity)
  unfold gaussCov; nlinarith

theorem gaussCov_pos {w : ℝ} (hw : 0 < w) : 0 < gaussCov ε w := by
  have hε := ε.2
  have : ε.1 < √(ε.1 ^ 2 + 4 * w ^ 2) := Real.lt_sqrt_of_sq_lt (by nlinarith [pow_pos hw 2])
  unfold gaussCov; linarith

theorem gaussCov_lt {w : ℝ} (hw : 0 < w) : gaussCov ε w < w := by
  have h1 := gaussCov_eq (ε := ε) w
  have h2 := gaussCov_pos (ε := ε) hw
  nlinarith [mul_pos ε.2 h2]

theorem continuous_gaussCov : Continuous (gaussCov ε) := by unfold gaussCov; fun_prop

theorem hasDerivAt_gaussCov {w : ℝ} (hw : 0 < w) : HasDerivAt (gaussCov ε) (2 * w / √(ε.1 ^ 2 + 4 * w ^ 2)) w ∧
    0 < 2 * w / √(ε.1 ^ 2 + 4 * w ^ 2) ∧ 2 * w / √(ε.1 ^ 2 + 4 * w ^ 2) < 1 := by
  have hε := ε.2
  have h0 : 0 < ε.1 ^ 2 + 4 * w ^ 2 := by positivity
  have h1 : HasDerivAt (fun w : ℝ => ε.1 ^ 2 + 4 * w ^ 2) (4 * (2 * w)) w := by
    have := ((hasDerivAt_pow 2 w).const_mul 4).const_add (ε.1 ^ 2)
    simpa using this
  refine ⟨?_, by positivity, ?_⟩
  · have h2 := ((h1.sqrt h0.ne').sub_const ε.1).div_const 2
    refine h2.congr_deriv ?_
    field_simp; ring
  · rw [div_lt_one (Real.sqrt_pos.2 h0)]
    exact Real.lt_sqrt_of_sq_lt (by nlinarith [pow_pos hε 2])

/-- the standard deviation after one step -/
def gaussNext (ε : Coeff) (b h s : ℝ) : ℝ := s + h / s * (gaussCov ε (s * b) - gaussCov ε (s ^ 2))

/-- **the convex combination**, l. 8556–8560 -/
theorem exists_convex {s b h : ℝ} (hs : 0 < s) (hb : 0 < b) :
    ∃ x ∈ uIcc (s ^ 2) (s * b), 0 < x ∧ gaussNext ε b h s = (1 - h * deriv (gaussCov ε) x) * s + h * deriv (gaussCov ε) x * b := by
  have hpos : ∀ x ∈ uIcc (s ^ 2) (s * b), 0 < x := fun x hx => (lt_min (by positivity) (by positivity) : 0 < min (s ^ 2) (s * b)).trans_le hx.1
  have key : ∀ {u v : ℝ}, 0 < u → u ≤ v → ∃ x ∈ Icc u v, gaussCov ε v - gaussCov ε u = deriv (gaussCov ε) x * (v - u) := fun {u v} hu huv => by
    rcases huv.eq_or_lt with rfl | hlt
    · exact ⟨u, left_mem_Icc.2 le_rfl, by simp⟩
    · obtain ⟨x, hx, h1⟩ := exists_hasDerivAt_eq_slope (gaussCov ε) _ hlt continuous_gaussCov.continuousOn fun x hx => (hasDerivAt_gaussCov (hu.trans hx.1)).1
      refine ⟨x, Ioo_subset_Icc_self hx, ?_⟩
      rw [(hasDerivAt_gaussCov (hu.trans hx.1)).1.deriv, h1, div_mul_cancel₀ _ (sub_pos.2 hlt).ne']
  obtain ⟨x, hx, h1⟩ : ∃ x ∈ uIcc (s ^ 2) (s * b), gaussCov ε (s * b) - gaussCov ε (s ^ 2) = deriv (gaussCov ε) x * (s * b - s ^ 2) := by
    rcases le_total (s ^ 2) (s * b) with hle | hle
    · obtain ⟨x, hx, h1⟩ := key (by positivity) hle
      exact ⟨x, by rwa [uIcc_of_le hle], h1⟩
    · obtain ⟨x, hx, h1⟩ := key (by positivity) hle
      exact ⟨x, by rwa [uIcc_of_ge hle], by linarith⟩
  refine ⟨x, hx, hpos x hx, ?_⟩
  rw [gaussNext, h1]; field_simp; ring

theorem gaussNext_pos {s b h : ℝ} (hs : 0 < s) (hb : 0 < b) (hh : 0 < h) (hh1 : h ≤ 1) : 0 < gaussNext ε b h s := by
  obtain ⟨x, -, hx, h1⟩ := exists_convex (ε := ε) (h := h) hs hb
  obtain ⟨h2, h3, h4⟩ := hasDerivAt_gaussCov (ε := ε) hx
  rw [h1, h2.deriv]
  have h5 : h * (2 * x / √(ε.1 ^ 2 + 4 * x ^ 2)) < 1 := by nlinarith
  have h6 : 0 < h * (2 * x / √(ε.1 ^ 2 + 4 * x ^ 2)) := by positivity
  exact add_pos (mul_pos (by linarith) hs) (mul_pos h6 hb)

/-- **one step between Gaussian laws**, l. 8546–8554 -/
theorem step_gaussian {s b h : ℝ} (hs : 0 < s) (hb : 0 < b) {q p : PTwo ℝ} (hq : q.meas = gaussianReal 0 (s ^ 2).toNNReal) (hp : p.meas = gaussianReal 0 (b ^ 2).toNNReal) :
    (step ε p h q).meas = gaussianReal 0 (gaussNext ε b h s ^ 2).toNNReal := by
  have h1 : ∀ x, condMean ε q p x = gaussCov ε (s * b) / s ^ 2 * x :=
    GaussPair.condMean_eq hs hb (gaussCov_pos (by positivity)) (by rw [gaussCov_eq]; ring) hq hp
  have h2 : ∀ x, condMean ε q q x = gaussCov ε (s ^ 2) / s ^ 2 * x :=
    GaussPair.condMean_eq hs hs (gaussCov_pos (by positivity)) (by rw [gaussCov_eq]; ring) hq hq
  have h3 : (fun x => x + h • velocity ε q p x) = fun x => gaussNext ε b h s / s * x := funext fun x => by
    rw [velocity, h1, h2, gaussNext, smul_eq_mul]; field_simp
  have h4 : (step ε p h q).meas = q.meas.map fun x => x + h • velocity ε q p x := PTwo.meas_mk _ _
  rw [h4, h3, hq, gaussianReal_map_const_mul, mul_zero]
  congr 1
  refine NNReal.eq ?_
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity), NNReal.coe_mk]
  field_simp

/-- **the distance of two centred Gaussian laws on the line** -/
theorem dist_gaussian {s b : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ b) {q p : PTwo ℝ} (hq : q.meas = gaussianReal 0 (s ^ 2).toNNReal) (hp : p.meas = gaussianReal 0 (b ^ 2).toNNReal) :
    dist q p = |s - b| := by
  have hv : ∀ {s : ℝ}, 0 ≤ s → ∀ {q : PTwo ℝ}, q.meas = gaussianReal 0 (s ^ 2).toNNReal → ∫ x, ‖x‖ ^ 2 ∂q.meas = s ^ 2 := fun {s} hs {q} hq => by
    have h1 := variance_id_gaussianReal (μ := 0) (v := (s ^ 2).toNNReal)
    rw [variance_eq_integral aemeasurable_id] at h1
    simp only [id, integral_id_gaussianReal, sub_zero] at h1
    simp only [Real.norm_eq_abs, sq_abs]
    rw [hq, h1, Real.coe_toNNReal _ (by positivity)]
  refine le_antisymm ?_ ?_
  · have hm : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := IsGaussian.memLp_two_id
    set Z : Lp ℝ 2 (gaussianReal 0 1) := hm.toLp id
    have hZ : (lawOf Z).meas = gaussianReal 0 1 := by
      rw [lawOf_meas, Measure.map_congr hm.coeFn_toLp, Measure.map_id]
    have e : ∀ {s : ℝ}, 0 ≤ s → ∀ {q : PTwo ℝ}, q.meas = gaussianReal 0 (s ^ 2).toNNReal → lawOf (s • Z) = q := fun {s} hs {q} hq => PTwo.ext_meas (by
      rw [lawOf_smul, hZ, hq]
      change (gaussianReal 0 1).map (fun x => s * x) = _
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1
      exact NNReal.eq (by rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_mk]))
    have hn : ‖Z‖ = 1 := by
      have h1 := norm_sq_eq_integral_lawOf Z
      rw [hv (s := 1) zero_le_one (q := lawOf Z) (by rw [hZ]; simp), one_pow] at h1
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
    have h2 := dist_lawOf_le (s • Z) (b • Z)
    rwa [e hs hq, e hb hp, ← sub_smul, norm_smul, hn, mul_one, Real.norm_eq_abs] at h2
  · obtain ⟨π, _, X, Y, -, -, -, h1, h2, h3⟩ := exists_isCoupling_norm_eq_dist q p
    have hX : ‖X‖ = s := by
      have h4 := norm_sq_eq_integral_lawOf X
      rw [h1, hv hs hq] at h4
      exact (pow_left_inj₀ (norm_nonneg _) hs two_ne_zero).1 h4
    have hY : ‖Y‖ = b := by
      have h4 := norm_sq_eq_integral_lawOf Y
      rw [h2, hv hb hp] at h4
      exact (pow_left_inj₀ (norm_nonneg _) hb two_ne_zero).1 h4
    rw [← h3, ← hX, ← hY]
    exact abs_norm_sub_norm_le X Y

end SGF
