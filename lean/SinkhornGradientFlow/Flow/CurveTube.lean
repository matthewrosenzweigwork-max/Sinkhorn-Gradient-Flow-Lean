module
public import SinkhornGradientFlow.Flow.StartDefs

/-! # The cover of a curve of finite length and the cutoff

Manuscript, l. 8701–8703, 8623–8627 and 8710–8714. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.StartText
variable {d : ℕ}

/-- **l. 8701–8703**: a curve of length `l` is covered by at most `1 + ⌈l/r⌉` balls of radius `r` with centres on it, and the
concentric balls of radius `3r` cover its `2r`-neighbourhood -/
theorem curve_cover {X : Type} [MetricSpace X] {c : ℝ → X} (hc : ContinuousOn c (Icc 0 1)) {l : ℝ≥0}
    (hl : eVariationOn c (Icc 0 1) ≤ l) {r : ℝ} (hr : 0 < r) :
    ∃ S : Finset ℝ, (S : Set ℝ) ⊆ Icc 0 1 ∧ S.card ≤ 1 + ⌈(l : ℝ) / r⌉₊ ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∃ u ∈ S, dist (c s) (c u) ≤ r) ∧
      ∀ y, (∃ s ∈ Icc (0 : ℝ) 1, dist y (c s) ≤ 2 * r) → ∃ u ∈ S, dist y (c u) ≤ 3 * r := by
  classical
  have _ := hc
  set v : ℝ → ℝ := fun s => (eVariationOn c (Icc 0 s)).toReal
  have hle : ∀ s ∈ Icc (0 : ℝ) 1, eVariationOn c (Icc 0 s) ≤ l := fun s hs => (eVariationOn.mono c (Icc_subset_Icc_right hs.2)).trans hl
  have hfin : ∀ s ∈ Icc (0 : ℝ) 1, eVariationOn c (Icc 0 s) ≠ ⊤ := fun s hs => ne_top_of_le_ne_top ENNReal.coe_ne_top (hle s hs)
  have hv0 : ∀ s, 0 ≤ v s := fun _ => ENNReal.toReal_nonneg
  have hvl : ∀ s ∈ Icc (0 : ℝ) 1, v s ≤ l := fun s hs => ENNReal.toReal_le_of_le_ofReal l.2 (by simpa using hle s hs)
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, s ≤ u → dist (c s) (c u) ≤ v u - v s := fun s hs u hu hsu => by
    have h1 := eVariationOn.Icc_add_Icc c (s := univ) hs.1 hsu (mem_univ s)
    simp only [univ_inter] at h1
    have h2 : edist (c s) (c u) ≤ eVariationOn c (Icc s u) := eVariationOn.edist_le c ⟨le_rfl, hsu⟩ ⟨hsu, le_rfl⟩
    have h3 : ENNReal.ofReal (v s + dist (c s) (c u)) ≤ ENNReal.ofReal (v u) := by
      rw [ENNReal.ofReal_add (hv0 s) dist_nonneg, ← edist_dist, ENNReal.ofReal_toReal (hfin s hs), ENNReal.ofReal_toReal (hfin u hu), ← h1]
      gcongr
    linarith [(ENNReal.ofReal_le_ofReal_iff (hv0 u)).1 h3]
  have hd' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, dist (c s) (c u) ≤ |v u - v s| := fun s hs u hu => by
    rcases le_total s u with h | h
    · exact (hd s hs u hu h).trans (le_abs_self _)
    · rw [dist_comm, abs_sub_comm]; exact (hd u hu s hs h).trans (le_abs_self _)
  set P : ℕ → ℝ → Prop := fun k s => s ∈ Icc (0 : ℝ) 1 ∧ ⌊v s / r⌋₊ = k
  set g : ℕ → ℝ := fun k => if h : ∃ s, P k s then h.choose else 0
  have hg : ∀ k, (∃ s, P k s) → P k (g k) := fun k h => by simp only [g, h, dite_true]; exact h.choose_spec
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∃ u ∈ (Finset.range (1 + ⌈(l : ℝ) / r⌉₊)).image g, dist (c s) (c u) ≤ r := fun s hs => by
    obtain ⟨h1, h2⟩ := hg _ ⟨s, hs, rfl⟩
    refine ⟨g ⌊v s / r⌋₊, Finset.mem_image_of_mem _ (Finset.mem_range.2 ?_), (hd' s hs _ h1).trans ?_⟩
    · have : ⌊v s / r⌋₊ ≤ ⌈(l : ℝ) / r⌉₊ := (Nat.floor_le_ceil _).trans (Nat.ceil_mono (by gcongr; exact hvl s hs))
      omega
    · have a1 := Nat.floor_le (div_nonneg (hv0 s) hr.le)
      have a2 := Nat.lt_floor_add_one (v s / r)
      have a3 := Nat.floor_le (div_nonneg (hv0 (g ⌊v s / r⌋₊)) hr.le)
      have a4 := Nat.lt_floor_add_one (v (g ⌊v s / r⌋₊) / r)
      rw [h2] at a3 a4
      rw [le_div_iff₀ hr] at a1 a3
      rw [div_lt_iff₀ hr] at a2 a4
      rw [abs_le]
      constructor <;> nlinarith
  refine ⟨(Finset.range (1 + ⌈(l : ℝ) / r⌉₊)).image g, fun u hu => ?_, Finset.card_image_le.trans (Finset.card_range _).le, key, fun y ⟨s, hs, hy⟩ => ?_⟩
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
    by_cases h : ∃ s, P k s
    · exact (hg k h).1
    · simp only [g, h, dite_false]; exact ⟨le_rfl, zero_le_one⟩
  · obtain ⟨u, hu, h1⟩ := key s hs
    exact ⟨u, hu, by linarith [dist_triangle y (c s) (c u)]⟩

theorem dist_proj_le (I : Finset (Fin d)) (x y : E d) : dist (proj I x) (proj I y) ≤ dist x y := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
  simp only [proj]
  split_ifs
  · exact le_rfl
  · rw [dist_self, zero_pow two_ne_zero]; positivity

/-- **l. 8623–8627 and 8710–8714**: the cutoff is a function with values in `[0,1]` and Lipschitz constant `1/r`, it equals one on the
`r`-neighbourhood and zero outside the `2r`-neighbourhood; so its integrals are bounded by the masses of the two tubes -/
theorem cutoff_bounds {n : ℕ} [NeZero n] {I : Finset (Fin d)} {l : ℝ≥0} {Γ : Fin n → ℝ → E d} (hΓ : IsCurveFamily I l Γ)
    {r : ℝ≥0} (hr : 0 < r) :
    (∀ x, 0 ≤ cutoff I Γ r x ∧ cutoff I Γ r x ≤ 1) ∧ LipschitzWith r⁻¹ (cutoff I Γ r) ∧
      (∀ x ∈ tube I Γ r, cutoff I Γ r x = 1) ∧ (∀ x ∉ tube I Γ (2 * r), cutoff I Γ r x = 0) ∧
      ∀ q : PTwo (E d), q.meas.real (tube I Γ r) ≤ ∫ x, cutoff I Γ r x ∂q.meas ∧
        ∫ x, cutoff I Γ r x ∂q.meas ≤ q.meas.real (tube I Γ (2 * r)) := by
  have _ := hΓ
  have hr0 : (0 : ℝ) < r := NNReal.coe_pos.2 hr
  have hne : (curves Γ).Nonempty := ⟨Γ 0 0, mem_iUnion.2 ⟨0, mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩⟩⟩
  have h1 : ∀ x, 0 ≤ cutoff I Γ r x ∧ cutoff I Γ r x ≤ 1 := fun x => ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have h2 : LipschitzWith r⁻¹ (cutoff I Γ r) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have a1 : |Metric.infDist (proj I x) (curves Γ) - Metric.infDist (proj I y) (curves Γ)| ≤ dist x y := by
      have := (Metric.lipschitz_infDist_pt (curves Γ)).dist_le_mul (proj I x) (proj I y)
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at this
      exact this.trans (dist_proj_le I x y)
    rw [Real.dist_eq, cutoff, cutoff]
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp; positivity) ((abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)))
    rw [show ∀ a b : ℝ, 2 - (r : ℝ)⁻¹ * a - (2 - (r : ℝ)⁻¹ * b) = (r : ℝ)⁻¹ * (b - a) from fun a b => by ring, abs_mul,
      abs_of_pos (inv_pos.2 hr0), abs_sub_comm, NNReal.coe_inv]
    gcongr
  have h3 : ∀ x ∈ tube I Γ r, cutoff I Γ r x = 1 := fun x ⟨i, s, hs, h⟩ => by
    have a1 : Metric.infDist (proj I x) (curves Γ) ≤ r := (Metric.infDist_le_dist_of_mem (mem_iUnion.2 ⟨i, mem_image_of_mem _ hs⟩)).trans h
    have a2 : (r : ℝ)⁻¹ * Metric.infDist (proj I x) (curves Γ) ≤ 1 := by rw [inv_mul_le_iff₀ hr0]; linarith
    rw [cutoff, max_eq_right (by linarith), min_eq_left (by linarith)]
  have h4 : ∀ x ∉ tube I Γ (2 * r), cutoff I Γ r x = 0 := fun x hx => by
    have a1 : 2 * r ≤ Metric.infDist (proj I x) (curves Γ) := by
      refine (Metric.le_infDist hne).2 fun y hy => ?_
      obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hy
      by_contra hcon
      exact hx ⟨i, s, hs, (not_le.1 hcon).le⟩
    have a2 : 2 ≤ (r : ℝ)⁻¹ * Metric.infDist (proj I x) (curves Γ) := by rw [← div_eq_inv_mul, le_div_iff₀ hr0]; exact a1
    rw [cutoff, max_eq_left (by linarith), min_eq_right zero_le_one]
  refine ⟨h1, h2, h3, h4, fun q => ?_⟩
  have hc := h2.continuous
  have hi : Integrable (cutoff I Γ r) q.meas := (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (h1 x).1]; exact (h1 x).2)
  constructor
  · have hm : MeasurableSet {x | cutoff I Γ r x = 1} := (isClosed_eq hc continuous_const).measurableSet
    calc q.meas.real (tube I Γ r) ≤ q.meas.real {x | cutoff I Γ r x = 1} := measureReal_mono h3
      _ = ∫ x, indicator {x | cutoff I Γ r x = 1} 1 x ∂q.meas := (integral_indicator_one hm).symm
      _ ≤ _ := integral_mono ((integrable_const (1 : ℝ)).indicator hm) hi fun x => by
          by_cases hx : x ∈ {x | cutoff I Γ r x = 1}
          · rw [indicator_of_mem hx, Pi.one_apply]; exact hx.ge
          · rw [indicator_of_notMem hx]; exact (h1 x).1
  · have hm : MeasurableSet {x | cutoff I Γ r x ≠ 0} := (isOpen_ne_fun hc continuous_const).measurableSet
    calc _ ≤ ∫ x, indicator {x | cutoff I Γ r x ≠ 0} 1 x ∂q.meas :=
          integral_mono hi ((integrable_const (1 : ℝ)).indicator hm) fun x => by
            by_cases hx : x ∈ {x | cutoff I Γ r x ≠ 0}
            · rw [indicator_of_mem hx, Pi.one_apply]; exact (h1 x).2
            · rw [indicator_of_notMem hx]; exact (not_not.1 hx).le
      _ = q.meas.real {x | cutoff I Γ r x ≠ 0} := integral_indicator_one hm
      _ ≤ _ := measureReal_mono fun x hx => by by_contra h; exact hx (h4 x h)

end SGF.StartText
