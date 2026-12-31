module
public import SinkhornGradientFlow.Violation.Setting
public import SinkhornGradientFlow.Violation.TailEvent
public import SinkhornGradientFlow.DefsB.Rest3
public import SinkhornGradientFlow.DefsB.Rest4
public import SinkhornGradientFlow.Independent.LooseClass
import SinkhornGradientFlow.Independent.SupportAtoms
import SinkhornGradientFlow.Independent.Dilation
import SinkhornGradientFlow.Flow.IterMoments
import SinkhornGradientFlow.Flow.UpdateLimit
import SinkhornGradientFlow.Stationary.LineWeight
import SinkhornGradientFlow.Scales.Potential
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Limits of the iterates over targets and steps (manuscript, l. 13553–13601)

The compactness argument of the initial steps for the samples. Targets, steps and laws are sequences; along a subsequence the population
iterate and the particle iterate converge weakly to the same law, which has no atoms and full support. Weak convergence to such a law gives
convergence of the quantiles at converging interior ranks -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF.OrbitLimit
open SGF.RankData

/-! ## quantiles of a weakly convergent sequence -/

theorem cdf_strictMono (μ : Measure ℝ) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] : StrictMono (cdf μ) := by
  intro x y hxy
  have h1 : 0 < μ.real (Ioo x y) := ENNReal.toReal_pos (isOpen_Ioo.measure_pos μ (nonempty_Ioo.2 hxy)).ne' (measure_ne_top _ _)
  have h2 : μ.real (Iic x) + μ.real (Ioo x y) ≤ μ.real (Iic y) := by
    rw [← measureReal_union (by
      refine disjoint_left.2 fun z hz hz' => ?_
      exact (not_lt.2 (mem_Iic.1 hz)) hz'.1) measurableSet_Ioo]
    exact measureReal_mono (union_subset (Iic_subset_Iic.2 hxy.le) (Ioo_subset_Iio_self.trans Iio_subset_Iic_self))
  rw [cdf_eq_real, cdf_eq_real]; linarith

theorem continuousOn_quantile_of_openPos (μ : Measure ℝ) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] :
    ContinuousOn μ.quantile (Ioo 0 1) :=
  Measure.continuousOn_quantile μ ((cdf_strictMono μ).strictMonoOn _)

/-- at converging interior ranks, the quantiles of a weakly convergent sequence converge to the quantile of an atomless limit
with full support -/
theorem tendsto_quantiles {r : ℕ → ProbabilityMeasure ℝ} {r0 : ProbabilityMeasure ℝ} (hr : Tendsto r atTop (𝓝 r0))
    [NullSingletonClass (r0 : Measure ℝ)] [(r0 : Measure ℝ).IsOpenPosMeasure] {s : ℕ → ℝ} {s0 : ℝ}
    (hs : Tendsto s atTop (𝓝 s0)) (h0 : s0 ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun i => (r i : Measure ℝ).quantile (s i)) atTop (𝓝 ((r0 : Measure ℝ).quantile s0)) ∧
    Tendsto (fun i => (r i : Measure ℝ).upperQuantile (s i)) atTop (𝓝 ((r0 : Measure ℝ).quantile s0)) := by
  set Q := (r0 : Measure ℝ).quantile with hQ
  have cQ : ContinuousOn Q (Ioo 0 1) := continuousOn_quantile_of_openPos _
  have hcdf (x : ℝ) : Tendsto (fun i => cdf (r i : Measure ℝ) x) atTop (𝓝 (cdf (r0 : Measure ℝ) x)) := by
    have h1 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hr (E := Iic x)
      (by rw [frontier_Iic]; exact measure_singleton x)
    have h2 := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h1
    simp only [cdf_eq_real]
    exact h2
  have pt (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : Tendsto (fun i => (r i : Measure ℝ).quantile u) atTop (𝓝 (Q u)) :=
    Measure.tendsto_quantile_of_continuousWithinAt (fun i => (r i : Measure ℝ)) (r0 : Measure ℝ) (D := univ)
      dense_univ (fun x _ => hcdf x) hu (cQ u hu)
  have near : ∀ e > 0, ∀ᶠ i in atTop, s i ∈ Ioo (0 : ℝ) 1 ∧ Q s0 - e < (r i : Measure ℝ).quantile (s i) ∧
      (r i : Measure ℝ).upperQuantile (s i) < Q s0 + e := by
    intro e he
    have ct : ContinuousAt Q s0 := (cQ s0 h0).continuousAt (isOpen_Ioo.mem_nhds h0)
    obtain ⟨d, d0, hd⟩ := Metric.continuousAt_iff.1 ct (e / 2) (by linarith)
    set t := min (d / 2) (min (s0 / 2) ((1 - s0) / 2)) with ht
    have t0 : 0 < t := lt_min (by linarith) (lt_min (by linarith [h0.1]) (by linarith [h0.2]))
    have t1 : t ≤ d / 2 := min_le_left _ _
    have t2 : t ≤ s0 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have t3 : t ≤ (1 - s0) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have ua : s0 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [h0.1], by linarith [h0.2]⟩
    have ub : s0 + t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [h0.1], by linarith [h0.2]⟩
    have qa : Q s0 - e / 2 < Q (s0 - t) := by
      have := hd (x := s0 - t) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      rw [Real.dist_eq, abs_lt] at this; linarith [this.1]
    have qb : Q (s0 + t) < Q s0 + e / 2 := by
      have := hd (x := s0 + t) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      rw [Real.dist_eq, abs_lt] at this; linarith [this.2]
    filter_upwards [(pt _ ua).eventually_const_lt (show Q s0 - e < Q (s0 - t) by linarith),
      (pt _ ub).eventually_lt_const (show Q (s0 + t) < Q s0 + e by linarith),
      hs.eventually_const_lt (show s0 - t < s0 by linarith), hs.eventually_lt_const (show s0 < s0 + t by linarith)]
      with i h1 h2 h3 h4
    have si : s i ∈ Ioo (0 : ℝ) 1 := ⟨ua.1.trans h3, h4.trans ub.2⟩
    refine ⟨si, h1.trans_le ((Measure.monotoneOn_quantile _) ua si h3.le), lt_of_le_of_lt ?_ h2⟩
    exact Measure.upperQuantile_le_quantile _ si.1 h4 ub.2
  refine ⟨Metric.tendsto_nhds.2 fun e he => ?_, Metric.tendsto_nhds.2 fun e he => ?_⟩
  · filter_upwards [near e he] with i hi
    have h1 := (r i : Measure ℝ).quantile_le_upperQuantile hi.1.1 hi.1.2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hi.2.1, hi.2.2]
  · filter_upwards [near e he] with i hi
    have h1 := (r i : Measure ℝ).quantile_le_upperQuantile hi.1.1 hi.1.2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hi.2.1, hi.2.2]

/-! ## moments and support -/

theorem gm_mono {a a' C C' : ℝ} {μ : Measure ℝ} (h : GaussianMomentLE a C μ) (ha : a' ≤ a) (hC : C ≤ C') : GaussianMomentLE a' C' μ :=
  (lintegral_mono fun _ => ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ha (sq_nonneg _)))).trans (h.trans (ENNReal.ofReal_le_ofReal hC))

theorem gm_has {a C : ℝ} (ha : 0 < a) {μ : Measure ℝ} (h : GaussianMomentLE a C μ) : HasGaussianMoment μ := by
  refine ⟨a, ha, ⟨by fun_prop, ?_⟩⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => (Real.exp_pos _).le)]
  exact h.trans_lt ENNReal.ofReal_lt_top

/-- the targets of the loose class have one Gaussian moment bound and full support -/
theorem loose_gaussian : ∃ c C : ℝ, 0 < c ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), LimitText.IsLoose U p →
    GaussianMomentLE c C p.meas ∧ p.meas.IsOpenPosMeasure := by
  obtain ⟨c, C, hc, hC, hb⟩ := LimitText.loose_bounds
  have ig : Integrable fun y : ℝ => C * Real.exp (-(c / 2) * y ^ 2) := (integrable_exp_neg_mul_sq (by linarith)).const_mul _
  refine ⟨c / 2, ∫ y : ℝ, C * Real.exp (-(c / 2) * y ^ 2), by linarith, fun U p h => ?_⟩
  refine ⟨?_, h.potential.volume_absolutelyContinuous_line.isOpenPosMeasure⟩
  have mU : Measurable U := h.contDiff.continuous.measurable
  have e : p.meas = volume.withDensity fun y => ENNReal.ofReal (Real.exp (-U y)) := by
    rw [h.potential.meas_eq_density]
    congr 1; funext y; rw [lineDensity, h.mass, div_one]
  rw [GaussianMomentLE, e, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    ofReal_integral_eq_lintegral_ofReal ig (.of_forall fun y => mul_nonneg hC.le (Real.exp_pos _).le)]
  refine lintegral_mono fun y => ?_
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, Real.norm_eq_abs, sq_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (mul_le_mul_of_nonneg_right ((hb U p h).2.2 y) (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- a dilation keeps a Gaussian moment, full support and the absence of atoms -/
theorem gm_dilate {c C l : ℝ} (hl : 0 < l) {p P : Measure ℝ} (h : P = p.map fun x => x / l) (hg : GaussianMomentLE c C p) :
    GaussianMomentLE (c * l ^ 2) C P := by
  rw [GaussianMomentLE, h, lintegral_map (by fun_prop) (by fun_prop)]
  refine le_trans (le_of_eq (lintegral_congr fun y => ?_)) hg
  congr 2
  rw [norm_div, Real.norm_of_nonneg hl.le]
  field_simp

theorem openPos_dilate {l : ℝ} (hl : 0 < l) {p P : Measure ℝ} (h : P = p.map fun x => x / l) [p.IsOpenPosMeasure] :
    P.IsOpenPosMeasure := by
  rw [h]
  exact (continuous_id.div_const l).isOpenPosMeasure_map fun y => ⟨y * l, by simp [hl.ne']⟩

/-- `W₄ → 0` gives convergence in `P₂` -/
theorem tendsto_of_w4 {q : ℕ → PTwo ℝ} {r : PTwo ℝ} (h : Tendsto (fun i => wassersteinEDist 4 (q i).meas r.meas) atTop (𝓝 0)) :
    Tendsto (fun i => (q i : ProbabilityMeasure ℝ)) atTop (𝓝 r) := by
  have h1 : Tendsto q atTop (𝓝 r) := by
    rw [tendsto_iff_edist_tendsto_0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun i => ?_
    rw [WassersteinSpace.edist_def]
    exact wassersteinEDist_mono_exponent (by norm_num) _ _
  exact (WassersteinSpace.continuous_toProbabilityMeasure.tendsto r).comp h1

/-! ## the iterates -/

/-- continuity of the orbit: the inputs converge weakly under one Gaussian moment bound and the steps converge -/
theorem tendsto_orbit {a C : ℝ} (ha : 0 < a) {ν q : PTwo ℝ} {νi qi : ℕ → PTwo ℝ} {h : ℝ} {hi : ℕ → ℝ}
    (hν : Tendsto (fun i => (νi i : ProbabilityMeasure ℝ)) atTop (𝓝 ν))
    (hq : Tendsto (fun i => (qi i : ProbabilityMeasure ℝ)) atTop (𝓝 q))
    (hC : ∀ i, GaussianMomentLE a C (qi i).meas ∧ GaussianMomentLE a C (νi i).meas)
    (hh : Tendsto hi atTop (𝓝 h)) (h01 : h ∈ Icc (0 : ℝ) 1) (hi01 : ∀ i, hi i ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    Tendsto (fun i => (orbit (νi i) (qi i) (hi i) k : ProbabilityMeasure ℝ)) atTop (𝓝 (orbit ν q h k)) := by
  obtain ⟨C1, hC1, hgm⟩ := IterationText.gaussian_moment_iterate a C 1 ha
  set c := 1 / (4 * C1 ^ 2 * Real.exp 1) with hc
  have c0 : 0 < c := by positivity
  have small : 2 * c * C1 ^ 2 * Real.exp 1 < 1 := by
    have : 2 * c * C1 ^ 2 * Real.exp 1 = 1 / 2 := by
      have := (Real.exp_pos 1).ne'
      have := hC1.ne'
      rw [hc]; field_simp; ring
    rw [this]; norm_num
  set C2 := 1 + ∑' l : ℕ, (2 * c * C1 ^ 2 * (l + 1 : ℕ)) ^ (l + 1) / (Nat.factorial (l + 1) : ℝ) with hC2
  have bound (i k : ℕ) : GaussianMomentLE c C2 (orbit (νi i) (qi i) (hi i) k).meas :=
    ((hgm unitCoeff (qi i) (νi i) le_rfl (hC i).1 (hC i).2 (fun _ => hi i) (fun _ => hi01 i) k).2 c c0 small).2
  induction k with
  | zero => exact hq
  | succ k ih =>
    have h1 := (IterationText.update_tendsto unitCoeff (q := orbit ν q h k) (ν := ν) (qi := fun i => orbit (νi i) (qi i) (hi i) k)
      (νi := νi) (h := h) (hi := hi) (a := min a c) (C := max C C2) (lt_min ha c0) ih hν
      (fun i => ⟨gm_mono (bound i k) (min_le_right _ _) (le_max_right _ _),
        gm_mono (hC i).2 (min_le_left _ _) (le_max_left _ _)⟩) hh h01).2.2.2
    exact (WassersteinSpace.continuous_toProbabilityMeasure.tendsto _).comp h1

/-- the iterates of an atomless law with full support, a target with full support, have both properties -/
theorem orbit_support {a C : ℝ} (ha : 0 < a) {ν q : PTwo ℝ} (hν : GaussianMomentLE a C ν.meas) (hq : GaussianMomentLE a C q.meas)
    (so : ν.meas.IsOpenPosMeasure) (qo : q.meas.IsOpenPosMeasure) (qa : NoAtoms q.meas) {h : ℝ} (h01 : h ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    (orbit ν q h k).meas.IsOpenPosMeasure ∧ NoAtoms (orbit ν q h k).meas := by
  obtain ⟨C1, hC1, hgm⟩ := IterationText.gaussian_moment_iterate a C 1 ha
  set c := 1 / (4 * C1 ^ 2 * Real.exp 1) with hc
  have c0 : 0 < c := by positivity
  have small : 2 * c * C1 ^ 2 * Real.exp 1 < 1 := by
    have : 2 * c * C1 ^ 2 * Real.exp 1 = 1 / 2 := by
      have := (Real.exp_pos 1).ne'
      have := hC1.ne'
      rw [hc]; field_simp; ring
    rw [this]; norm_num
  have mom (k : ℕ) : HasGaussianMoment (orbit ν q h k).meas :=
    gm_has c0 ((hgm unitCoeff q ν le_rfl hq hν (fun _ => h) (fun _ => h01) k).2 c c0 small).2
  have sm := gm_has ha hν
  induction k with
  | zero => exact ⟨qo, qa⟩
  | succ k ih => exact (IterationText.support_atoms unitCoeff sm so).1 _ h (mom k) h01 ih.1 ih.2

/-- along a subsequence the population iterate and the particle iterate converge to the same law, which has no atoms and full support -/
theorem exists_limit_orbit {τ a C : ℝ} (hτ : 0 < τ) (ha : 0 < a) (U : ℕ → ℝ → ℝ) (p P ν q₀ : ℕ → PTwo ℝ) (Γ : PTwo ℝ)
    (h : ℕ → ℝ) (j : ℕ → ℕ) (J : ℕ) (hT : ∀ i, IsRankTarget (U i) (p i)) (hr : ∀ i, IsRescaled τ (p i) (P i))
    (hΓ : Γ.meas = (gaussianReal 0 1).map (fun x => x / τ))
    (hm : ∀ i, GaussianMomentLE a C (q₀ i).meas ∧ GaussianMomentLE a C (ν i).meas)
    (hW : Tendsto (fun i => wassersteinEDist 4 (q₀ i).meas Γ.meas + wassersteinEDist 4 (ν i).meas (P i).meas) atTop (𝓝 0))
    (hh : ∀ i, h i ∈ Icc (0 : ℝ) 1) (hj : ∀ i, j i ≤ J) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ r : PTwo ℝ, NullSingletonClass r.meas ∧ r.meas.IsOpenPosMeasure ∧
      Tendsto (fun i => (orbit (ν (φ i)) (q₀ (φ i)) (h (φ i)) (j (φ i)) : ProbabilityMeasure ℝ)) atTop (𝓝 r) ∧
      Tendsto (fun i => (orbit (P (φ i)) Γ (h (φ i)) (j (φ i)) : ProbabilityMeasure ℝ)) atTop (𝓝 r) := by
  -- the targets converge along a subsequence
  set V : ℕ → ℝ → ℝ := fun i x => U i x + Real.log (∫ y, Real.exp (-U i y)) with hV
  have hL (i : ℕ) : LimitText.IsLoose (V i) (p i) := (LimitText.loose_of_target (hT i)).1
  obtain ⟨φ1, V0, p0, hφ1, hL0, -, -, -, -, hW0⟩ := LimitText.loose_compact (τ := 0) V p hL fun i => by
    rw [zero_pow two_ne_zero]; exact integral_nonneg fun x => sq_nonneg _
  obtain ⟨⟨h0, j0⟩, hmem, φ2, hφ2, hlim⟩ := (isCompact_Icc.prod (finite_Iic J).isCompact).tendsto_subseq
    (x := fun i => (h (φ1 i), j (φ1 i))) (s := Icc (0 : ℝ) 1 ×ˢ Iic J) fun i => ⟨hh _, hj _⟩
  set φ : ℕ → ℕ := φ1 ∘ φ2 with hφ
  have φm : StrictMono φ := hφ1.comp hφ2
  have hh0 : Tendsto (fun i => h (φ i)) atTop (𝓝 h0) := hlim.fst_nhds
  have hj0 : ∀ᶠ i in atTop, j (φ i) = j0 := by
    have := hlim.snd_nhds
    rwa [nhds_discrete, tendsto_pure] at this
  have h01 : h0 ∈ Icc (0 : ℝ) 1 := hmem.1
  obtain ⟨P0, hP0'⟩ := Dil.exists_scaled τ⁻¹ p0
  have hP0 : P0.meas = p0.meas.map fun x => x / τ := by
    rw [hP0']; congr 1; funext x; rw [smul_eq_mul, div_eq_inv_mul]
  -- `W₄` convergence of the laws
  have wP : Tendsto (fun i => wassersteinEDist 4 (P (φ i)).meas P0.meas) atTop (𝓝 0) := by
    have lip : LipschitzWith (Real.toNNReal τ⁻¹) fun x : ℝ => x / τ := by
      refine LipschitzWith.of_dist_le_mul fun x y => le_of_eq ?_
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (inv_nonneg.2 hτ.le), ← sub_div, abs_div, abs_of_pos hτ,
        div_eq_inv_mul]
    have h1 : Tendsto (fun i => (Real.toNNReal τ⁻¹ : ℝ≥0∞) * wassersteinEDist 4 (p (φ i)).meas p0.meas) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (hW0.comp hφ2.tendsto_atTop) (a := (Real.toNNReal τ⁻¹ : ℝ≥0∞))
        (Or.inr ENNReal.coe_ne_top)
      rwa [mul_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun i => ?_
    dsimp only
    rw [show (P (φ i)).meas = (p (φ i)).meas.map (fun x => x / τ) from hr _, hP0]
    exact wassersteinEDist_map_le_mul measurable_edist (by fun_prop) lip _ _
  have wq : Tendsto (fun i => wassersteinEDist 4 (q₀ (φ i)).meas Γ.meas) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hW.comp φm.tendsto_atTop) (fun _ => zero_le)
      fun i => le_self_add
  have wν : Tendsto (fun i => wassersteinEDist 4 (ν (φ i)).meas P0.meas) atTop (𝓝 0) := by
    have w1 : Tendsto (fun i => wassersteinEDist 4 (ν (φ i)).meas (P (φ i)).meas) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hW.comp φm.tendsto_atTop) (fun _ => zero_le)
        fun i => le_add_self
    have := w1.add wP
    rw [add_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => zero_le) fun i =>
      wassersteinEDist_triangle measurable_edist (by norm_num) _ _ _
  -- one Gaussian moment bound for all laws
  obtain ⟨c1, C1, c10, hg⟩ := loose_gaussian
  have gP (i : ℕ) : GaussianMomentLE (c1 * τ ^ 2) C1 (P i).meas :=
    gm_dilate hτ (p := (p i).meas) (hr i) (hg _ _ (hL i)).1
  have gP0 : GaussianMomentLE (c1 * τ ^ 2) C1 P0.meas := gm_dilate hτ hP0 (hg _ _ hL0).1
  obtain ⟨c2, c20, ig⟩ := IsGaussian.exists_integrable_exp_sq (gaussianReal 0 1)
  have g1 : GaussianMomentLE c2 (∫ x, Real.exp (c2 * ‖x‖ ^ 2) ∂(gaussianReal 0 1)) (gaussianReal 0 1) := by
    rw [GaussianMomentLE, ofReal_integral_eq_lintegral_ofReal ig (.of_forall fun x => (Real.exp_pos _).le)]
  set C2 := ∫ x, Real.exp (c2 * ‖x‖ ^ 2) ∂(gaussianReal 0 1)
  have gΓ : GaussianMomentLE (c2 * τ ^ 2) C2 Γ.meas := gm_dilate hτ hΓ g1
  set a' := min a (min (c1 * τ ^ 2) (c2 * τ ^ 2)) with ha'
  set C' := max C (max C1 C2) with hC'
  have a0 : 0 < a' := lt_min ha (lt_min (by positivity) (by positivity))
  have la : a' ≤ a := min_le_left _ _
  have l1 : a' ≤ c1 * τ ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have l2 : a' ≤ c2 * τ ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  have uC : C ≤ C' := le_max_left _ _
  have u1 : C1 ≤ C' := (le_max_left _ _).trans (le_max_right _ _)
  have u2 : C2 ≤ C' := (le_max_right _ _).trans (le_max_right _ _)
  have GΓ := gm_mono gΓ l2 u2
  have GP0 := gm_mono gP0 l1 u1
  -- full support and no atoms of the limit
  have p0o : p0.meas.IsOpenPosMeasure := (hg _ _ hL0).2
  have P0o : P0.meas.IsOpenPosMeasure := openPos_dilate hτ hP0
  have Γo : Γ.meas.IsOpenPosMeasure := by
    have := (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
    exact openPos_dilate hτ hΓ
  have Γa : NoAtoms Γ.meas := by
    have h1 := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    have : NullSingletonClass Γ.meas := by
      refine ⟨fun y => ?_⟩
      rw [hΓ, Measure.map_apply (by fun_prop) (MeasurableSet.singleton y)]
      refine measure_mono_null (fun x (hx : x / τ = y) => ?_) (measure_singleton (μ := gaussianReal 0 1) (y * τ))
      rw [mem_singleton_iff, ← hx, div_mul_cancel₀ _ hτ.ne']
    exact SupportProof.noAtoms_of_nullSingleton _
  have sup := orbit_support a0 GP0 GΓ P0o Γo Γa h01 j0
  refine ⟨φ, φm, orbit P0 Γ h0 j0, SupportProof.nullSingleton_of_noAtoms _ sup.2, sup.1, ?_, ?_⟩
  · have := tendsto_orbit a0 (ν := P0) (q := Γ) (νi := fun i => ν (φ i)) (qi := fun i => q₀ (φ i)) (h := h0)
      (hi := fun i => h (φ i)) (C := C') (tendsto_of_w4 wν) (tendsto_of_w4 wq)
      (fun i => ⟨gm_mono (hm _).1 la uC, gm_mono (hm _).2 la uC⟩) hh0 h01 (fun i => hh _) j0
    refine this.congr' ?_
    filter_upwards [hj0] with i hi
    rw [hi]
  · have := tendsto_orbit a0 (ν := P0) (q := Γ) (νi := fun i => P (φ i)) (qi := fun _ => Γ) (h := h0)
      (hi := fun i => h (φ i)) (C := C') (tendsto_of_w4 wP) tendsto_const_nhds
      (fun i => ⟨GΓ, gm_mono (gP _) l1 u1⟩) hh0 h01 (fun i => hh _) j0
    refine this.congr' ?_
    filter_upwards [hj0] with i hi
    rw [hi]

end SGF.OrbitLimit
