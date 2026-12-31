module
public import SinkhornGradientFlow.DefsB.Rest3
public import SinkhornGradientFlow.DefsB.Rest4
import SinkhornGradientFlow.Scales.Potential
import SinkhornGradientFlow.Stationary.LineWeight
import SinkhornGradientFlow.Flow.Empirical
import SinkhornGradientFlow.Plans.Moments
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # N300: the loose class of targets and its compactness (manuscript, l. 13488–13513)

`U = -log p` is `C¹` with difference quotients of `U'` in `[1/2, 2]`, `p` is normalized and centered. The values and derivatives at zero are
bounded on the class, a subsequence of the derivatives converges locally uniformly by equicontinuity, and the densities have one Gaussian bound -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section

namespace SGF.LimitText

/-- the class of l. 13488–13492 with the normalizations of l. 13488 and 13512: `U = -log p` is `C¹` with difference quotients of `U'` in `[1/2, 2]`, `p` is centered -/
structure IsLoose (U : ℝ → ℝ) (p : PTwo ℝ) : Prop where
  contDiff : ContDiff ℝ 1 U
  slope : ∀ x y : ℝ, x < y → (deriv U y - deriv U x) / (y - x) ∈ Icc (1 / 2 : ℝ) 2
  potential : HasPotential p U
  mass : ∫ x, Real.exp (-U x) = 1
  centered : ∫ x, x ∂p.meas = 0

namespace IsLoose

variable {U : ℝ → ℝ} {p : PTwo ℝ}

theorem hasDerivAt (h : IsLoose U p) (x : ℝ) : HasDerivAt U (deriv U x) x :=
  (h.contDiff.differentiable one_ne_zero x).hasDerivAt

theorem deriv_sub (h : IsLoose U p) {x y : ℝ} (hxy : x ≤ y) :
    (y - x) / 2 ≤ deriv U y - deriv U x ∧ deriv U y - deriv U x ≤ 2 * (y - x) := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨h1, h2⟩ := h.slope x y hlt
    rw [le_div_iff₀ (sub_pos.2 hlt)] at h1
    rw [div_le_iff₀ (sub_pos.2 hlt)] at h2
    exact ⟨by linarith, h2⟩

theorem lipschitz (h : IsLoose U p) : LipschitzWith 2 (deriv U) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat]
  rcases le_total x y with hxy | hxy
  · have := h.deriv_sub hxy
    rw [abs_sub_comm, abs_of_nonneg (by linarith [this.1]), abs_sub_comm x, abs_of_nonneg (by linarith)]; exact this.2
  · have := h.deriv_sub hxy
    rw [abs_of_nonneg (by linarith [this.1]), abs_of_nonneg (by linarith)]; exact this.2

theorem taylor (h : IsLoose U p) (x t : ℝ) :
    t ^ 2 / 4 ≤ U (x + t) - U x - t * deriv U x ∧ U (x + t) - U x - t * deriv U x ≤ t ^ 2 := by
  have e (c s : ℝ) : HasDerivAt (fun s => U (x + s) - s * deriv U x - c * s ^ 2) (deriv U (x + s) - deriv U x - c * (2 * s)) s := by
    have h1 : HasDerivAt (fun s => U (x + s)) (deriv U (x + s)) s := (h.hasDerivAt (x + s)).comp_const_add x s
    have h2 := (hasDerivAt_pow 2 s).const_mul c
    exact ((h1.sub ((hasDerivAt_id' s).mul_const (deriv U x))).sub h2).congr_deriv (by push_cast; ring)
  have d1 (s : ℝ) (hs : 0 ≤ s) : s / 2 ≤ deriv U (x + s) - deriv U x ∧ deriv U (x + s) - deriv U x ≤ 2 * s := by
    have := h.deriv_sub (le_add_of_nonneg_right hs : x ≤ x + s)
    simpa using this
  have d2 (s : ℝ) (hs : s ≤ 0) : 2 * s ≤ deriv U (x + s) - deriv U x ∧ deriv U (x + s) - deriv U x ≤ s / 2 := by
    have := h.deriv_sub (by linarith : x + s ≤ x)
    constructor <;> linarith [this.1, this.2]
  constructor
  · have := le_of_deriv_sign (f := fun s => U (x + s) - s * deriv U x - 1 / 4 * s ^ 2) (e (1 / 4)) (y := 0)
      (fun z hz => by linarith [(d1 z hz.le).1]) (fun z hz => by linarith [(d2 z hz.le).2]) t
    simp only [add_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
    linarith
  · have := le_of_deriv_sign (f := fun s => -(U (x + s) - s * deriv U x - 1 * s ^ 2)) (fun s => (e 1 s).neg) (y := 0)
      (fun z hz => by linarith [(d1 z hz.le).2]) (fun z hz => by linarith [(d2 z hz.le).1]) t
    simp only [add_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
    linarith

theorem exists_mode (h : IsLoose U p) : ∃ m, deriv U m = 0 := by
  have h1 := h.deriv_sub (x := 0) (y := 2 * |deriv U 0|) (by positivity)
  have h2 := h.deriv_sub (x := -(2 * |deriv U 0|)) (y := 0) (by linarith [abs_nonneg (deriv U 0)])
  exact mem_range_of_exists_le_of_exists_ge h.lipschitz.continuous ⟨-(2 * |deriv U 0|), by linarith [h2.1, le_abs_self (deriv U 0)]⟩
    ⟨2 * |deriv U 0|, by linarith [h1.1, neg_abs_le (deriv U 0)]⟩

end IsLoose

theorem integral_gauss_shift (b m : ℝ) : ∫ x : ℝ, Real.exp (-b * (x - m) ^ 2) = √(Real.pi / b) := by
  rw [integral_sub_right_eq_self fun x : ℝ => Real.exp (-b * x ^ 2), integral_gaussian]

theorem integrable_gauss_shift {b : ℝ} (hb : 0 < b) (m : ℝ) : Integrable fun x : ℝ => Real.exp (-b * (x - m) ^ 2) :=
  (integrable_exp_neg_mul_sq hb).comp_sub_right m

/-- **l. 13488–13493**: the class contains the normalized targets of Appendix B -/
theorem loose_of_target {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsRankTarget U p) :
    IsLoose (fun x => U x + Real.log (∫ y, Real.exp (-U y))) p ∧ ∀ x, lineDensity (fun x => U x + Real.log (∫ y, Real.exp (-U y))) x = lineDensity U x := by
  set Z := ∫ y, Real.exp (-U y) with hZ
  have hZ0 : 0 < Z := integral_exp_pos h.potential.integrable_exp_neg_line
  set V := fun x => U x + Real.log Z with hV
  have dV : deriv V = deriv U := by funext x; rw [hV, deriv_add_const]
  have ev (x : ℝ) : Real.exp (-V x) = Real.exp (-U x) / Z := by
    rw [hV]; dsimp only; rw [neg_add, Real.exp_add, Real.exp_neg (Real.log Z), Real.exp_log hZ0, div_eq_mul_inv]
  have mass : ∫ x, Real.exp (-V x) = 1 := by
    simp_rw [ev]; rw [integral_div, ← hZ, div_self hZ0.ne']
  refine ⟨⟨?_, ?_, ?_, mass, h.centered⟩, fun x => ?_⟩
  · exact (h.contDiff.of_le one_le_two).add contDiff_const
  · intro x y hxy
    rw [dV]
    have := h.deriv_sub hxy.le
    exact ⟨by rw [le_div_iff₀ (sub_pos.2 hxy)]; linarith [this.1], by rw [div_le_iff₀ (sub_pos.2 hxy)]; exact this.2⟩
  · have e : p.meas = volume.withDensity fun y => ENNReal.ofReal (lineDensity U y) := h.potential.meas_eq_density
    rw [HasPotential, e, Measure.tilted]
    congr 1; funext y
    rw [mass, div_one, ev, lineDensity]
  · rw [lineDensity, lineDensity, mass, div_one, ev]

/-- **l. 13494–13497** -/
theorem loose_taylor {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsLoose U p) (x t : ℝ) :
    t ^ 2 / 4 ≤ U (x + t) - U x - t * deriv U x ∧ U (x + t) - U x - t * deriv U x ≤ t ^ 2 := by
  exact h.taylor x t

/-- **l. 13501–13506**: the bounds at the mode -/
theorem loose_bounds : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsLoose U p →
    |U 0| + |deriv U 0| ≤ C ∧ LipschitzWith 2 (deriv U) ∧ ∀ x, Real.exp (-U x) ≤ C * Real.exp (-(c * x ^ 2)) := by
  refine ⟨1 / 8, Real.exp 36 + 170, by norm_num, by positivity, fun U p h => ?_⟩
  obtain ⟨m, hm⟩ := h.exists_mode
  have low (x : ℝ) : U m + (x - m) ^ 2 / 4 ≤ U x := by
    have := (h.taylor m (x - m)).1
    rw [hm, mul_zero, sub_zero, add_sub_cancel] at this; linarith
  have up (x : ℝ) : U x ≤ U m + (x - m) ^ 2 := by
    have := (h.taylor m (x - m)).2
    rw [hm, mul_zero, sub_zero, add_sub_cancel] at this; linarith
  have intf : Integrable fun x => Real.exp (-U x) := h.potential.integrable_exp_neg_line
  have h4 : √(Real.pi / (1 / 4)) ≤ 4 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_four]
  have h1 : 1 ≤ √(Real.pi / 1) := Real.one_le_sqrt.2 (by linarith [Real.pi_gt_three])
  have e2 : (4 : ℝ) ≤ Real.exp 2 := by
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h3 := Real.add_one_le_exp 1
    nlinarith
  have um2 : U m ≤ 2 := by
    have k : ∫ x, Real.exp (-U x) ≤ ∫ x, Real.exp (-U m) * Real.exp (-(1 / 4) * (x - m) ^ 2) := by
      refine integral_mono intf ((integrable_gauss_shift (by norm_num) m).const_mul _) fun x => ?_
      dsimp only
      rw [← Real.exp_add, Real.exp_le_exp]; linarith [low x]
    rw [h.mass, integral_const_mul, integral_gauss_shift] at k
    have k2 : 1 ≤ Real.exp (-U m) * 4 := k.trans (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le)
    rw [Real.exp_neg, inv_mul_eq_div, one_le_div (Real.exp_pos _)] at k2
    exact Real.exp_le_exp.1 (k2.trans e2)
  have um0 : 0 ≤ U m := by
    have k : ∫ x, Real.exp (-U m) * Real.exp (-1 * (x - m) ^ 2) ≤ ∫ x, Real.exp (-U x) := by
      refine integral_mono ((integrable_gauss_shift one_pos m).const_mul _) intf fun x => ?_
      dsimp only
      rw [← Real.exp_add, Real.exp_le_exp]; linarith [up x]
    rw [h.mass, integral_const_mul, integral_gauss_shift] at k
    have k2 : Real.exp (-U m) * 1 ≤ 1 := (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans k
    rw [mul_one, Real.exp_le_one_iff] at k2
    linarith
  have fle (x : ℝ) : Real.exp (-U x) ≤ Real.exp (-(1 / 4) * (x - m) ^ 2) :=
    Real.exp_le_exp.2 (by linarith [low x])
  have ed : lineDensity U = fun x => Real.exp (-U x) := by
    funext x; rw [lineDensity, h.mass, div_one]
  have ix : Integrable fun x => x * Real.exp (-U x) := by
    have := (h.potential.integrable_density_iff fun x => x).1 (integrable_id_PTwo p)
    rwa [ed] at this
  have cen : ∫ x, x * Real.exp (-U x) = 0 := by
    have := h.potential.setIntegral_density MeasurableSet.univ fun x => x
    rw [setIntegral_univ, setIntegral_univ, ed, h.centered] at this
    exact this.symm
  have hm12 : |m| ≤ 12 := by
    have e : m = ∫ x, (m - x) * Real.exp (-U x) := by
      simp_rw [sub_mul]
      rw [integral_sub (intf.const_mul m) ix, integral_const_mul, h.mass, cen, mul_one, sub_zero]
    have k : ‖∫ x, (m - x) * Real.exp (-U x)‖ ≤ ∫ x, 2 * Real.exp (-(1 / 8) * (x - m) ^ 2) := by
      refine norm_integral_le_of_norm_le ((integrable_gauss_shift (by norm_num) m).const_mul _) (.of_forall fun x => ?_)
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, abs_sub_comm]
      refine (mul_le_mul_of_nonneg_left (fle x) (abs_nonneg _)).trans ?_
      have k1 : |x - m| ≤ 2 * Real.exp (1 / 8 * (x - m) ^ 2) := by
        have k2 := Real.add_one_le_exp (1 / 8 * (x - m) ^ 2)
        have k3 := sq_abs (x - m)
        nlinarith [sq_nonneg (|x - m| - 2)]
      refine (mul_le_mul_of_nonneg_right k1 (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [← e, integral_const_mul, integral_gauss_shift, Real.norm_eq_abs] at k
    have k4 : √(Real.pi / (1 / 8)) ≤ 6 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_four]
    linarith
  refine ⟨?_, h.lipschitz, fun x => ?_⟩
  · have d0 : |deriv U 0| ≤ 24 := by
      have := h.lipschitz.dist_le_mul 0 m
      rw [Real.dist_eq, Real.dist_eq, hm, sub_zero, zero_sub, abs_neg, NNReal.coe_ofNat] at this
      linarith
    have msq : m ^ 2 ≤ 144 := by
      have := sq_le_sq' (abs_le.1 hm12).1 (abs_le.1 hm12).2
      linarith
    have v0 : |U 0| ≤ 146 := by
      have a := low 0
      have b := up 0
      rw [zero_sub, neg_sq] at a b
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg m]
    linarith [Real.exp_pos 36]
  · have msq : m ^ 2 ≤ 144 := by
      have := sq_le_sq' (abs_le.1 hm12).1 (abs_le.1 hm12).2
      linarith
    have k1 : Real.exp (-U x) ≤ Real.exp 36 * Real.exp (-(1 / 8 * x ^ 2)) := by
      refine (fle x).trans ?_
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [sq_nonneg (x - 2 * m)]
    exact k1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) (Real.exp_pos _).le)

/-- pointwise convergence with a locally uniform Lipschitz bound is locally uniform convergence -/
theorem tendstoLocallyUniformly_of_lipschitz {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hL : ∀ x, ∃ L, 0 ≤ L ∧ ∀ i y, |y - x| ≤ 1 → |f i y - f i x| ≤ L * |y - x|)
    (hp : ∀ x, Tendsto (fun i => f i x) atTop (𝓝 (g x))) : TendstoLocallyUniformly f g atTop := by
  refine Metric.tendstoLocallyUniformly_iff.2 fun e he x => ?_
  obtain ⟨L, hL0, h⟩ := hL x
  set r := min 1 (e / (4 * (L + 1))) with hr
  have r0 : 0 < r := lt_min one_pos (by positivity)
  refine ⟨Metric.ball x r, Metric.ball_mem_nhds _ r0, ?_⟩
  have hLr : L * r ≤ e / 4 := by
    refine (mul_le_mul (le_add_of_nonneg_right zero_le_one : L ≤ L + 1) (min_le_right _ _) r0.le (by linarith)).trans (le_of_eq ?_)
    have : L + 1 ≠ 0 := by positivity
    field_simp
  filter_upwards [Metric.tendsto_nhds.1 (hp x) (e / 4) (by linarith)] with i hi y hy
  rw [Metric.mem_ball, Real.dist_eq] at hy
  have h1 : |y - x| ≤ 1 := hy.le.trans (min_le_left _ _)
  have k1 : |f i y - f i x| ≤ L * r := (h i y h1).trans (mul_le_mul_of_nonneg_left hy.le hL0)
  have k2 : |g y - g x| ≤ L * r := by
    have : |g y - g x| ≤ L * |y - x| :=
      le_of_tendsto ((hp y).sub (hp x)).abs (.of_forall fun j => h j y h1)
    exact this.trans (mul_le_mul_of_nonneg_left hy.le hL0)
  rw [Real.dist_eq] at hi ⊢
  have a1 := abs_le.1 k1
  have a2 := abs_le.1 k2
  have a3 := abs_lt.1 hi
  rw [abs_lt]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

theorem integrable_pow_gauss {c : ℝ} (hc : 0 < c) (n : ℕ) : Integrable fun x : ℝ => x ^ n * Real.exp (-(c * x ^ 2)) := by
  have := integrable_rpow_mul_exp_neg_mul_sq hc (s := (n : ℝ)) (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  simpa only [Real.rpow_natCast, neg_mul] using this

/-- **l. 13507–13513**: compactness of the class -/
theorem loose_compact {τ : ℝ} (U : ℕ → ℝ → ℝ) (p : ℕ → PTwo ℝ) (h : ∀ i, IsLoose (U i) (p i)) (hv : ∀ i, τ ^ 2 ≤ totalVar (p i)) :
    ∃ (φ : ℕ → ℕ) (U₀ : ℝ → ℝ) (p₀ : PTwo ℝ), StrictMono φ ∧ IsLoose U₀ p₀ ∧ τ ^ 2 ≤ totalVar p₀ ∧
      TendstoLocallyUniformly (fun i => U (φ i)) U₀ atTop ∧ TendstoLocallyUniformly (fun i => deriv (U (φ i))) (deriv U₀) atTop ∧
      Tendsto (fun i => ∫⁻ x, ENNReal.ofReal ((1 + |x| ^ 4) * |Real.exp (-U (φ i) x) - Real.exp (-U₀ x)|)) atTop (𝓝 0) ∧
      Tendsto (fun i => wassersteinEDist 4 (p (φ i)).meas p₀.meas) atTop (𝓝 0) := by
  obtain ⟨c, C, hc, hC, hb⟩ := loose_bounds
  have B (i : ℕ) := hb (U i) (p i) (h i)
  have v0 (i : ℕ) : |deriv (U i) 0| ≤ C := by linarith [(B i).1, abs_nonneg (U i 0)]
  have u0 (i : ℕ) : |U i 0| ≤ C := by linarith [(B i).1, abs_nonneg (deriv (U i) 0)]
  have lip (i : ℕ) (x y : ℝ) : |deriv (U i) x - deriv (U i) y| ≤ 2 * |x - y| := by
    have := (B i).2.1.dist_le_mul x y
    rwa [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat] at this
  have vb (i : ℕ) (x : ℝ) : |deriv (U i) x| ≤ C + 2 * |x| := by
    have h1 := lip i x 0
    rw [sub_zero] at h1
    linarith [abs_sub_abs_le_abs_sub (deriv (U i) x) (deriv (U i) 0), v0 i]
  set K : Set ((ℚ → ℝ) × ℝ) :=
    (univ.pi fun q : ℚ => Icc (-(C + 2 * |(q : ℝ)|)) (C + 2 * |(q : ℝ)|)) ×ˢ Icc (-C) C
  have hK : IsCompact K := (isCompact_univ_pi fun q => isCompact_Icc).prod isCompact_Icc
  have hmem (i : ℕ) : ((fun q : ℚ => deriv (U i) q), U i 0) ∈ K :=
    ⟨fun q _ => abs_le.1 (vb i q), abs_le.1 (u0 i)⟩
  obtain ⟨⟨W, a⟩, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  have hq (q : ℚ) : Tendsto (fun i => deriv (U (φ i)) q) atTop (𝓝 (W q)) := tendsto_pi_nhds.1 hlim.fst_nhds q
  have ha : Tendsto (fun i => U (φ i) 0) atTop (𝓝 a) := hlim.snd_nhds
  -- the derivatives converge at every point
  have cau (x : ℝ) : CauchySeq fun i => deriv (U (φ i)) x := by
    refine Metric.cauchySeq_iff.2 fun e he => ?_
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - e / 8 < x by linarith)
    have hxq : |x - (q : ℝ)| ≤ e / 8 := by rw [abs_le]; constructor <;> linarith
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (hq q).cauchySeq (e / 4) (by linarith)
    refine ⟨N, fun i hi j hj => ?_⟩
    have h1 := lip (φ i) x q
    have h2 := lip (φ j) q x
    rw [abs_sub_comm (q : ℝ)] at h2
    have h3 := hN i hi j hj
    rw [Real.dist_eq] at h3 ⊢
    have a1 := abs_le.1 h1
    have a2 := abs_le.1 h2
    have a3 := abs_lt.1 h3
    rw [abs_lt]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  choose V hV using fun x => cauchySeq_tendsto_of_complete (cau x)
  have Vlip (x y : ℝ) : |V x - V y| ≤ 2 * |x - y| :=
    le_of_tendsto ((hV x).sub (hV y)).abs (.of_forall fun i => lip (φ i) x y)
  have Vc : Continuous V := by
    refine (LipschitzWith.of_dist_le_mul (K := 2) fun x y => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat]; exact Vlip x y
  set U0 : ℝ → ℝ := fun x => a + ∫ t in (0 : ℝ)..x, V t with hU0
  have dU0 (x : ℝ) : HasDerivAt U0 (V x) x := (Vc.integral_hasStrictDerivAt 0 x).hasDerivAt.const_add a
  have eU0 : deriv U0 = V := funext fun x => (dU0 x).deriv
  have Ui (i : ℕ) (x : ℝ) : U i x = U i 0 + ∫ t in (0 : ℝ)..x, deriv (U i) t := by
    rw [intervalIntegral.integral_deriv_eq_sub (fun t _ => ((h i).hasDerivAt t).differentiableAt)
      ((B i).2.1.continuous.intervalIntegrable _ _)]
    ring
  have hU (x : ℝ) : Tendsto (fun i => U (φ i) x) atTop (𝓝 (U0 x)) := by
    have h1 : Tendsto (fun i => ∫ t in (0 : ℝ)..x, deriv (U (φ i)) t) atTop (𝓝 (∫ t in (0 : ℝ)..x, V t)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun t => C + 2 * |t|)
        (.of_forall fun i => (B (φ i)).2.1.continuous.aestronglyMeasurable)
        (.of_forall fun i => .of_forall fun t _ => by rw [Real.norm_eq_abs]; exact vb (φ i) t)
        (Continuous.intervalIntegrable (by fun_prop) _ _) (.of_forall fun t _ => hV t)
    exact (ha.add h1).congr fun i => (Ui (φ i) x).symm
  have tU : TendstoLocallyUniformly (fun i => U (φ i)) U0 atTop := by
    refine tendstoLocallyUniformly_of_lipschitz (fun x => ⟨C + 2 * (|x| + 1), by positivity, fun i y hy => ?_⟩) hU
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := U (φ i)) (s := Metric.closedBall x 1) (C := C + 2 * (|x| + 1))
      (fun z _ => ((h (φ i)).hasDerivAt z).differentiableAt) (fun z hz => ?_) (convex_closedBall x 1)
      (Metric.mem_closedBall_self zero_le_one) (show y ∈ Metric.closedBall x 1 by rwa [Metric.mem_closedBall, Real.dist_eq])
    · simpa only [Real.norm_eq_abs] using this
    · rw [Metric.mem_closedBall, Real.dist_eq] at hz
      rw [Real.norm_eq_abs]
      exact (vb (φ i) z).trans (by linarith [abs_sub_abs_le_abs_sub z x])
  have tV : TendstoLocallyUniformly (fun i => deriv (U (φ i))) (deriv U0) atTop := by
    rw [eU0]
    exact tendstoLocallyUniformly_of_lipschitz (fun x => ⟨2, by norm_num, fun i y _ => lip (φ i) y x⟩) hV
  -- the densities
  have U0c : Continuous U0 := continuous_iff_continuousAt.2 fun x => (dU0 x).continuousAt
  have fl (x : ℝ) : Tendsto (fun i => Real.exp (-U (φ i) x)) atTop (𝓝 (Real.exp (-U0 x))) :=
    (Real.continuous_exp.tendsto _).comp (hU x).neg
  have fb (i : ℕ) (x : ℝ) : Real.exp (-U i x) ≤ C * Real.exp (-(c * x ^ 2)) := (B i).2.2 x
  have f0b (x : ℝ) : Real.exp (-U0 x) ≤ C * Real.exp (-(c * x ^ 2)) := le_of_tendsto (fl x) (.of_forall fun i => fb (φ i) x)
  have mf (i : ℕ) : Continuous fun x => Real.exp (-U i x) := Real.continuous_exp.comp (h i).contDiff.continuous.neg
  have mf0 : Continuous fun x => Real.exp (-U0 x) := Real.continuous_exp.comp U0c.neg
  -- integrals against a function of polynomial growth
  have dct (F : ℝ → ℝ) (hF : Continuous F) (n : ℕ) (hFb : ∀ x, |F x| ≤ 1 + x ^ (2 * n)) :
      Integrable (fun x => F x * Real.exp (-U0 x)) ∧
      Tendsto (fun i => ∫ x, F x * Real.exp (-U (φ i) x)) atTop (𝓝 (∫ x, F x * Real.exp (-U0 x))) := by
    have ib : Integrable fun x : ℝ => (1 + x ^ (2 * n)) * (C * Real.exp (-(c * x ^ 2))) := by
      have := ((integrable_pow_gauss hc 0).add (integrable_pow_gauss hc (2 * n))).const_mul C
      refine this.congr (.of_forall fun x => ?_)
      simp only [Pi.add_apply, pow_zero, one_mul]; ring
    have bd (V : ℝ → ℝ) (hV : ∀ x, Real.exp (-V x) ≤ C * Real.exp (-(c * x ^ 2))) (x : ℝ) :
        ‖F x * Real.exp (-V x)‖ ≤ (1 + x ^ (2 * n)) * (C * Real.exp (-(c * x ^ 2))) := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul (hFb x) (hV x) (Real.exp_pos _).le (by rw [pow_mul]; positivity)
    refine ⟨ib.mono' (hF.mul mf0).aestronglyMeasurable (.of_forall (bd U0 f0b)), ?_⟩
    exact tendsto_integral_of_dominated_convergence _ (fun i => (hF.mul (mf (φ i))).aestronglyMeasurable) ib
      (fun i => .of_forall (bd (U (φ i)) (fb (φ i)))) (.of_forall fun x => (fl x).const_mul _)
  have mass0 : ∫ x, Real.exp (-U0 x) = 1 := by
    have k := (dct (fun _ => 1) continuous_const 0 fun x => by norm_num).2
    simp only [one_mul] at k
    exact tendsto_nhds_unique k (tendsto_const_nhds.congr fun i => ((h (φ i)).mass).symm)
  have if0 : Integrable fun x => Real.exp (-U0 x) := .of_integral_ne_zero (by rw [mass0]; exact one_ne_zero)
  set r : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (Real.exp (-U0 x)) with hr
  have rp : IsProbabilityMeasure r := by
    refine ⟨?_⟩
    rw [hr, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal if0 (.of_forall fun _ => (Real.exp_pos _).le), mass0, ENNReal.ofReal_one]
  have rint (F : ℝ → ℝ) : ∫ x, F x ∂r = ∫ x, F x * Real.exp (-U0 x) := by
    rw [hr, integral_withDensity_eq_integral_toReal_smul (by exact mf0.measurable.ennreal_ofReal)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]
  have r2 : HasFiniteMoment 2 r := by
    rw [hasFiniteMoment_iff_memLp_id, memLp_two_iff_integrable_sq aestronglyMeasurable_id, hr,
      integrable_withDensity_iff_integrable_smul' (by exact mf0.measurable.ennreal_ofReal)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine (dct (fun x => x ^ 2) (by fun_prop) 1 fun x => ?_).1.congr (.of_forall fun x => ?_)
    · rw [abs_of_nonneg (sq_nonneg x), mul_one]; linarith
    · dsimp only [id]
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]
  set p0 : PTwo ℝ := .mk ⟨r, rp⟩ r2 with hp0
  have p0m : p0.meas = r := PTwo.meas_mk _ _
  have pint (i : ℕ) (F : ℝ → ℝ) : ∫ x, F x ∂(p i).meas = ∫ x, F x * Real.exp (-U i x) := by
    have := (h i).potential.setIntegral_density MeasurableSet.univ F
    rw [setIntegral_univ, setIntegral_univ] at this
    rw [this]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [lineDensity, (h i).mass, div_one]
  have pot0 : HasPotential p0 U0 := by
    rw [HasPotential, p0m, hr, Measure.tilted]
    congr 1; funext x; rw [mass0, div_one]
  have cen0 : ∫ x, x ∂p0.meas = 0 := by
    have k := (dct (fun x => x) continuous_id 1 fun x => by
      rw [abs_le, mul_one]; constructor <;> nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1)]).2
    rw [p0m, rint]
    exact tendsto_nhds_unique k (tendsto_const_nhds.congr fun i => by rw [← pint, (h (φ i)).centered])
  have slope0 : ∀ x y : ℝ, x < y → (deriv U0 y - deriv U0 x) / (y - x) ∈ Icc (1 / 2 : ℝ) 2 := by
    intro x y hxy
    rw [eU0]
    exact isClosed_Icc.mem_of_tendsto (((hV y).sub (hV x)).div_const _) (.of_forall fun i => (h (φ i)).slope x y hxy)
  have loose0 : IsLoose U0 p0 :=
    ⟨contDiff_one_iff_deriv.2 ⟨fun x => (dU0 x).differentiableAt, by rw [eU0]; exact Vc⟩, slope0, pot0, mass0, cen0⟩
  have var (q : PTwo ℝ) (hq : ∫ x, x ∂q.meas = 0) : totalVar q = ∫ x, x ^ 2 ∂q.meas := by
    rw [totalVar, hq]
    simp only [sub_zero, Real.norm_eq_abs, sq_abs]
  have var0 : τ ^ 2 ≤ totalVar p0 := by
    have k := (dct (fun x => x ^ 2) (by fun_prop) 1 fun x => by
      rw [abs_of_nonneg (sq_nonneg x), mul_one]; linarith).2
    rw [var p0 cen0, p0m, rint]
    refine ge_of_tendsto k (.of_forall fun i => ?_)
    rw [← pint, ← var _ (h (φ i)).centered]
    exact hv (φ i)
  have w4 : Tendsto (fun i => ∫⁻ x, ENNReal.ofReal ((1 + |x| ^ 4) * |Real.exp (-U (φ i) x) - Real.exp (-U0 x)|)) atTop (𝓝 0) := by
    have e4 (x : ℝ) : |x| ^ 4 = x ^ 4 := Even.pow_abs (by decide) x
    have ib : Integrable fun x : ℝ => (1 + x ^ 4) * (C * Real.exp (-(c * x ^ 2))) := by
      have := ((integrable_pow_gauss hc 0).add (integrable_pow_gauss hc 4)).const_mul C
      refine this.congr (.of_forall fun x => ?_)
      simp only [Pi.add_apply, pow_zero, one_mul]; ring
    have h0 : Tendsto (fun i => ∫⁻ x, ENNReal.ofReal ((1 + |x| ^ 4) * |Real.exp (-U (φ i) x) - Real.exp (-U0 x)|)) atTop
        (𝓝 (∫⁻ _ : ℝ, 0)) := by
      refine tendsto_lintegral_of_dominated_convergence (fun x => ENNReal.ofReal ((1 + x ^ 4) * (C * Real.exp (-(c * x ^ 2)))))
        (fun i => ?_) (fun i => .of_forall fun x => ENNReal.ofReal_le_ofReal ?_) ?_ (.of_forall fun x => ?_)
      · have := (mf (φ i)).measurable
        have := mf0.measurable
        fun_prop
      · rw [e4]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [abs_le]
        constructor <;> linarith [Real.exp_pos (-U (φ i) x), Real.exp_pos (-U0 x), fb (φ i) x, f0b x]
      · rw [← ofReal_integral_eq_lintegral_ofReal ib (.of_forall fun x => by positivity)]
        exact ENNReal.ofReal_ne_top
      · have k := (((fl x).sub_const (Real.exp (-U0 x))).abs.const_mul (1 + |x| ^ 4))
        rw [sub_self, abs_zero, mul_zero] at k
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.tendsto_ofReal k
    rwa [lintegral_zero] at h0
  refine ⟨φ, U0, p0, hφ, loose0, var0, tU, tV, w4, ?_⟩
  -- `W₄` convergence: weak convergence and convergence of the fourth moments
  have mom (q : Measure ℝ) (hq : Integrable (fun x => x ^ 4) q) :
      ∫⁻ y, edist (0 : ℝ) y ^ (4 : ℝ≥0∞).toReal ∂q = ENNReal.ofReal (∫ x, x ^ 4 ∂q) := by
    rw [ofReal_integral_eq_lintegral_ofReal hq (.of_forall fun x => by positivity)]
    refine lintegral_congr fun y => ?_
    rw [ENNReal.toReal_ofNat, edist_dist, Real.dist_eq, zero_sub, abs_neg,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Even.pow_abs (by decide)]
  have d4 := dct (fun x => x ^ 4) (by fun_prop) 2 fun x => by
    rw [abs_of_nonneg (by positivity), show (2 : ℕ) * 2 = 4 from rfl]; linarith
  have i4 (i : ℕ) : Integrable (fun x => x ^ 4) (p i).meas := by
    rw [(h i).potential.integrable_density_iff]
    have ib := (integrable_pow_gauss hc 4).const_mul C
    have ed : lineDensity (U i) = fun x => Real.exp (-U i x) := by
      funext x; rw [lineDensity, (h i).mass, div_one]
    rw [ed]
    refine ib.mono' ((by fun_prop : Continuous fun x : ℝ => x ^ 4).mul (mf i)).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul_of_nonneg_left (fb i x) (by positivity)).trans (le_of_eq (by ring))
  have i40 : Integrable (fun x => x ^ 4) r := by
    rw [hr, integrable_withDensity_iff_integrable_smul' (by exact mf0.measurable.ennreal_ofReal)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine d4.1.congr (.of_forall fun x => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]
  have key := tendsto_wassersteinEDist_of_tendsto_probabilityMeasure_of_tendsto_lintegral (p := 4) (L := atTop)
    (μs := fun i => ((p (φ i) : ProbabilityMeasure ℝ))) (μ := (p0 : ProbabilityMeasure ℝ)) (by norm_num) ENNReal.ofNat_ne_top
    (by
      refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun F => ?_
      change Tendsto (fun i => ∫ x, F x ∂(p (φ i)).meas) atTop (𝓝 (∫ x, F x ∂p0.meas))
      simp_rw [pint]
      rw [p0m, rint]
      have F0 : (0 : ℝ) ≤ ‖F‖ := norm_nonneg _
      have k := (dct (fun x => (1 + ‖F‖)⁻¹ * F x) (by fun_prop) 0 fun x => by
        have h1 : |F x| ≤ 1 + ‖F‖ := by
          have := F.norm_coe_le_norm x
          rw [Real.norm_eq_abs] at this; linarith
        rw [abs_mul, abs_of_nonneg (by positivity), inv_mul_eq_div, mul_zero, pow_zero, div_le_iff₀ (by positivity)]
        linarith).2
      have k2 := k.const_mul (1 + ‖F‖)
      have ne : (1 + ‖F‖) ≠ 0 := by positivity
      simp only [mul_assoc, integral_const_mul, mul_inv_cancel_left₀ ne] at k2
      exact k2)
    0
    (by
      change ∫⁻ y, edist (0 : ℝ) y ^ (4 : ℝ≥0∞).toReal ∂p0.meas ≠ ⊤
      rw [p0m, mom r i40]; exact ENNReal.ofReal_ne_top)
    (by
      change Tendsto (fun i => ∫⁻ y, edist (0 : ℝ) y ^ (4 : ℝ≥0∞).toReal ∂(p (φ i)).meas) atTop
        (𝓝 (∫⁻ y, edist (0 : ℝ) y ^ (4 : ℝ≥0∞).toReal ∂p0.meas))
      rw [p0m, mom r i40]
      simp_rw [mom _ (i4 _), pint]
      rw [rint]
      exact ENNReal.tendsto_ofReal d4.2)
  exact key

end SGF.LimitText
