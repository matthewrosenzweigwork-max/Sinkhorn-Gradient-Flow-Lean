module
public import SinkhornGradientFlow.Strict.Labels
public import SinkhornGradientFlow.Empirical.Labels

/-! # The cutoff function and the weak neighborhood of Theorem 5.2

`φ(x) = min{1, (2 - dist(x,D)/(2r))₊}` for `D = {z_1,…,z_n}` (l. 5757–5768), and the weakly open set of laws with nearly the masses
`a_i` near the points `z_i` (l. 5867–5874). The masses are measured by continuous bumps. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace BoundedContinuousFunction
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {n : ℕ}

/-- the cutoff function around the points `z_i` -/
def siteCutoff (z : Fin n → V) (r : ℝ) (x : V) : ℝ := max 0 (min 1 (2 - Metric.infDist x (range z) / (2 * r)))

theorem siteCutoff_mem (z : Fin n → V) (r : ℝ) (x : V) : 0 ≤ siteCutoff z r x ∧ siteCutoff z r x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem lipschitzWith_siteCutoff (z : Fin n → V) {r : ℝ} (hr : 0 < r) :
    LipschitzWith ⟨1 / (2 * r), by positivity⟩ (siteCutoff z r) := by
  have h1 : LipschitzWith ⟨1 / (2 * r), by positivity⟩ fun x => 2 - Metric.infDist x (range z) / (2 * r) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h2 := (Metric.lipschitz_infDist_pt (range z)).dist_le_mul x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h2
    rw [Real.dist_eq, sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * r), abs_sub_comm]
    calc _ ≤ dist x y / (2 * r) := div_le_div_of_nonneg_right h2 (by positivity)
      _ = 1 / (2 * r) * dist x y := by ring
  exact (h1.const_min 1).const_max 0

theorem continuous_siteCutoff (z : Fin n → V) {r : ℝ} (hr : 0 < r) : Continuous (siteCutoff z r) :=
  (lipschitzWith_siteCutoff z hr).continuous

theorem siteCutoff_eq_one {z : Fin n → V} {r : ℝ} (hr : 0 < r) {x : V} {i : Fin n} (h : ‖x - z i‖ ≤ 2 * r) :
    siteCutoff z r x = 1 := by
  have h1 : Metric.infDist x (range z) / (2 * r) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact (Metric.infDist_le_dist_of_mem (mem_range_self i)).trans (by rwa [dist_eq_norm])
  rw [siteCutoff, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem mem_cthickening_of_siteCutoff_ne [NeZero n] {z : Fin n → V} {r : ℝ} (hr : 0 < r) {x : V} (h : siteCutoff z r x ≠ 0) :
    x ∈ Metric.cthickening (4 * r) (range z) := by
  obtain ⟨y, hy, hxy⟩ := (finite_range z).isCompact.exists_infDist_eq_dist (range_nonempty z) x
  refine Metric.mem_cthickening_of_dist_le x y _ _ hy ?_
  rw [← hxy]
  by_contra hcon
  refine h (max_eq_left ((min_le_right _ _).trans ?_))
  rw [sub_nonpos, le_div_iff₀ (by positivity)]
  linarith [not_le.1 hcon]

theorem isCutoff_siteCutoff [NeZero n] (z : Fin n → V) {r : ℝ} (hr : 0 < r) : IsCutoff (siteCutoff z r) :=
  ⟨HasCompactSupport.of_support_subset_isCompact (finite_range z).isCompact.cthickening
      fun _ hx => mem_cthickening_of_siteCutoff_ne hr hx, ⟨_, lipschitzWith_siteCutoff z hr⟩, siteCutoff_mem z r⟩

theorem integrable_siteCutoff (z : Fin n → V) {r : ℝ} (hr : 0 < r) (q : PTwo V) : Integrable (siteCutoff z r) q.meas :=
  Integrable.of_bound (continuous_siteCutoff z hr).aestronglyMeasurable 1 (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (siteCutoff_mem z r x).1]; exact (siteCutoff_mem z r x).2)

/-- the cutoff function has small mean if the points carry no mass -/
theorem exists_radius_integral_siteCutoff_lt [NeZero n] {p : PTwo V} {z : Fin n → V} (hz : p.meas (range z) = 0) {η : ℝ} (hη : 0 < η)
    {R : ℝ} (hR : 0 < R) : ∃ r > 0, r < R ∧ ∫ x, siteCutoff z r x ∂p.meas < η := by
  have h1 := tendsto_measure_cthickening_of_isClosed (μ := p.meas) (s := range z) ⟨1, one_pos, measure_ne_top _ _⟩
    (finite_range z).isClosed
  rw [hz] at h1
  have h2 : Tendsto (fun r : ℝ => 4 * r) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun r : ℝ => 4 * r) (𝓝 0) (𝓝 (4 * 0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 := (h1.comp h2).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hη))
  obtain ⟨r, hr1, hr2, hr3⟩ := (h3.and (((gt_mem_nhds hR).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  have hr0 : (0 : ℝ) < r := hr3
  refine ⟨r, hr0, hr2, ?_⟩
  have hS := (Metric.isClosed_cthickening (δ := 4 * r) (E := range z)).measurableSet
  calc _ ≤ ∫ x, (Metric.cthickening (4 * r) (range z)).indicator (fun _ => (1 : ℝ)) x ∂p.meas := by
        refine integral_mono (integrable_siteCutoff z hr0 p) ((integrable_const _).indicator hS) fun x => ?_
        by_cases hx : x ∈ Metric.cthickening (4 * r) (range z)
        · rw [indicator_of_mem hx]; exact (siteCutoff_mem z r x).2
        · rw [indicator_of_notMem hx]
          exact le_of_eq (not_ne_iff.1 fun h => hx (mem_cthickening_of_siteCutoff_ne hr0 h))
    _ = p.meas.real (Metric.cthickening (4 * r) (range z)) := by
        rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]
    _ < η := by
        rw [measureReal_def]
        exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 hr1 |>.trans_eq (ENNReal.toReal_ofReal hη.le)

/-- a continuous bump on the ball `B(z,c)` -/
def bump (y : V) (c : ℝ) : V →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min 1 (max 0 (1 - ‖x - y‖ / c))) (by fun_prop) 1 fun x => by
    rw [Real.norm_of_nonneg (le_min zero_le_one (le_max_left _ _))]
    exact min_le_left _ _

theorem bump_mem (y : V) (c : ℝ) (x : V) : 0 ≤ bump y c x ∧ bump y c x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem bump_self (y : V) (c : ℝ) : bump y c y = 1 := by
  change min 1 (max 0 (1 - ‖y - y‖ / c)) = 1
  simp

theorem bump_eq_zero {y : V} {c : ℝ} (hc : 0 < c) {x : V} (h : x ∉ Metric.closedBall y c) : bump y c x = 0 := by
  change min 1 (max 0 (1 - ‖x - y‖ / c)) = 0
  have h1 : c < ‖x - y‖ := by simpa [dist_eq_norm] using h
  have h2 : 1 ≤ ‖x - y‖ / c := (one_le_div hc).2 h1.le
  rw [max_eq_left (by linarith), min_eq_right zero_le_one]

/-- the mean of a bump is at most the mass of the ball -/
theorem integral_bump_le (y : V) {c : ℝ} (hc : 0 < c) (q : PTwo V) :
    ∫ x, bump y c x ∂q.meas ≤ q.meas.real (Metric.closedBall y c) := by
  have hS := (Metric.isClosed_closedBall (x := y) (ε := c)).measurableSet
  calc _ ≤ ∫ x, (Metric.closedBall y c).indicator (fun _ => (1 : ℝ)) x ∂q.meas := by
        refine integral_mono ((bump y c).integrable _) ((integrable_const _).indicator hS) fun x => ?_
        by_cases hx : x ∈ Metric.closedBall y c
        · rw [indicator_of_mem hx]; exact (bump_mem y c x).2
        · rw [indicator_of_notMem hx, bump_eq_zero hc hx]
    _ = _ := by rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]

/-- the weak neighborhood of `s` -/
def siteNhd (a : Weights n) (z : Fin n → V) (c β : ℝ) : Set (ProbabilityMeasure V) :=
  {q | ∀ i, a.1 i - β < ∫ x, bump (z i) c x ∂(q : Measure V)}

theorem isOpen_siteNhd (a : Weights n) (z : Fin n → V) (c β : ℝ) : IsOpen (siteNhd a z c β) := by
  have : siteNhd a z c β = ⋂ i, {q : ProbabilityMeasure V | a.1 i - β < ∫ x, bump (z i) c x ∂(q : Measure V)} := by
    ext q; simp [siteNhd]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (ProbabilityMeasure.continuous_integral (bump (z i) c))

theorem discrete_mem_siteNhd (a : Weights n) (z : Fin n → V) (c : ℝ) {β : ℝ} (hβ : 0 < β) :
    ((discrete a z : PTwo V) : ProbabilityMeasure V) ∈ siteNhd a z c β := fun i => by
  have h1 : ∫ x, bump (z i) c x ∂(discrete a z).meas = ∑ j, a.1 j * bump (z i) c (z j) := by
    rw [discrete_meas, integral_weightedPoints a.2.1]
  change _ < ∫ x, bump (z i) c x ∂(discrete a z).meas
  rw [h1]
  have h2 := Finset.single_le_sum (f := fun j => a.1 j * bump (z i) c (z j))
    (fun j _ => mul_nonneg (a.2.1 j) (bump_mem _ _ _).1) (Finset.mem_univ i)
  simp only [bump_self, mul_one] at h2
  linarith

end SGF
