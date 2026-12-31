module
public import TauCeti.Probability.Quantile

/-! # Ranks along the iteration

Manuscript, Section 7.2, lines 8980–9041: the one-dimensional update of a scalar coordinate or of a radius, (ng:order) and
(ng:ranks), and the initial positions retained for all times. In the scalar case `f` is the update of the signed coordinate;
in the radial case it is `s ↦ T(se)·e`, which is odd. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace SGF

/-- l. 8986–8998: `f` is strictly increasing on `[-r, r]`, exceeds `r/2` to the right and is below `-r/2` to the left -/
structure IsRankUpdate (r : ℝ) (f : ℝ → ℝ) : Prop where
  continuous : Continuous f
  strictMonoOn : StrictMonoOn f (Icc (-r) r)
  right : ∀ s, r ≤ s → r / 2 < f s
  left : ∀ s, s ≤ -r → f s < -(r / 2)

variable {r : ℝ} {f : ℝ → ℝ} {μ : Measure ℝ}

/-- each `y` with `|y| < r/2` has a unique preimage, which is central, and `{f ≤ y} = {s ≤ z}` -/
theorem IsRankUpdate.exists_preimage (hf : IsRankUpdate r f) (hr : 0 < r) {y : ℝ} (hy : |y| < r / 2) :
    ∃ z ∈ Ioo (-r) r, f z = y ∧ (∀ s, f s = y → s = z) ∧ {s | f s ≤ y} = Iic z := by
  obtain ⟨y1, y2⟩ := abs_lt.1 hy
  have h1 := hf.left (-r) le_rfl
  have h2 := hf.right r le_rfl
  obtain ⟨z, hz, hzy⟩ := intermediate_value_Icc (by linarith : -r ≤ r) hf.continuous.continuousOn
    (show y ∈ Icc (f (-r)) (f r) from ⟨by linarith, by linarith⟩)
  have hz1 : -r ≠ z := fun h => by rw [← h] at hzy; linarith
  have hz2 : z ≠ r := fun h => by rw [h] at hzy; linarith
  have key (s : ℝ) : f s ≤ y ↔ s ≤ z := by
    rcases le_or_gt s (-r) with h | h
    · exact ⟨fun _ => by linarith [hz.1], fun _ => by linarith [hf.left s h]⟩
    rcases le_or_gt r s with h' | h'
    · exact ⟨fun h3 => by linarith [hf.right s h'], fun h3 => absurd (le_antisymm hz.2 (h'.trans h3)) hz2⟩
    rw [← hzy]
    exact hf.strictMonoOn.le_iff_le ⟨h.le, h'.le⟩ hz
  refine ⟨z, ⟨lt_of_le_of_ne hz.1 hz1, lt_of_le_of_ne hz.2 hz2⟩, hzy, fun s hs => ?_, Set.ext key⟩
  have h3 := (key s).1 hs.le
  by_contra h4
  have h5 : s < z := lt_of_le_of_ne h3 h4
  rcases le_or_gt s (-r) with h | h
  · linarith [hf.left s h]
  · have := hf.strictMonoOn ⟨h.le, h3.trans hz.2⟩ hz h5
    linarith

/-- **(ng:order)**, l. 8996 -/
theorem IsRankUpdate.cdf_map (hf : IsRankUpdate r f) (hr : 0 < r) {y : ℝ} (hy : |y| < r / 2) :
    ∃ z ∈ Ioo (-r) r, f z = y ∧ {s | f s ≤ y} = {s | s ≤ z} ∧
      ∀ μ : Measure ℝ, IsProbabilityMeasure μ → cdf (μ.map f) y = cdf μ z := by
  obtain ⟨z, h1, h2, -, h4⟩ := hf.exists_preimage hr hy
  refine ⟨z, h1, h2, h4, fun μ _ => ?_⟩
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hf.continuous.measurable.aemeasurable).2 inferInstance
  rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply hf.continuous.measurable measurableSet_Iic]
  exact congrArg μ.real h4

/-- **(ng:ranks)**, l. 9003: the update commutes with the quantile functions, even in the presence of atoms -/
theorem IsRankUpdate.apply_quantile (hf : IsRankUpdate r f) (hr : 0 < r) [IsProbabilityMeasure μ] {u : ℝ} (h0 : 0 < u)
    (h1 : u < 1) (hy : |(μ.map f).quantile u| < r / 2) : f (μ.quantile u) = (μ.map f).quantile u := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hf.continuous.measurable.aemeasurable).2 inferInstance
  set y := (μ.map f).quantile u with hydef
  obtain ⟨z, hz, hzy, -, hF⟩ := hf.cdf_map hr hy
  have e : μ.quantile u = z := by
    refine le_antisymm ((Measure.quantile_le_iff μ h0 h1).2 ?_) (le_of_forall_lt fun w hw => ?_)
    · rw [← hF μ inferInstance]
      exact Measure.le_cdf_quantile _ h1
    · -- a central preimage between `w` and `z`
      have hn : ∀ᶠ s in 𝓝[<] z, f s ∈ Ioo (-(r / 2)) (r / 2) :=
        (hf.continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds (by rw [hzy]; exact abs_lt.1 hy))).filter_mono
          nhdsWithin_le_nhds
      obtain ⟨s, hs1, hs2⟩ := (hn.and (Ioo_mem_nhdsLT (max_lt hw hz.1))).exists
      have hs4 : -r < s := (le_max_right _ _).trans_lt hs2.1
      have hs5 : f s < y := by
        rw [← hzy]
        exact hf.strictMonoOn ⟨hs4.le, hs2.2.le.trans hz.2.le⟩ ⟨hz.1.le, hz.2.le⟩ hs2.2
      obtain ⟨z', -, h6, -, h7⟩ := hf.exists_preimage hr (abs_lt.2 hs1)
      obtain ⟨z'', -, h9, h10, h11⟩ := hf.cdf_map hr (abs_lt.2 hs1)
      have h12 : s ≤ z'' := by
        have : s ∈ {t | f t ≤ f s} := le_refl (f s)
        rwa [h10] at this
      have h13 : cdf μ s < u := by
        have := (Measure.lt_quantile_iff (μ.map f) h0 h1).1 hs5
        rw [h11 μ inferInstance] at this
        exact ((monotone_cdf μ) h12).trans_lt this
      exact ((le_max_left _ _).trans_lt hs2.1).trans ((Measure.lt_quantile_iff μ h0 h1).2 h13)
  rw [e, hzy]

/-- the laws of the one-dimensional variable along a sequence of updates -/
@[expose] def rankLaw (f : ℕ → ℝ → ℝ) (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => μ
  | j + 1 => (rankLaw f μ j).map (f j)

/-- the position after `j` updates -/
@[expose] def rankIter (f : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => id
  | j + 1 => fun s => f j (rankIter f j s)

theorem isProbabilityMeasure_rankLaw {f : ℕ → ℝ → ℝ} (hf : ∀ j, IsRankUpdate r (f j)) [IsProbabilityMeasure μ] (j : ℕ) :
    IsProbabilityMeasure (rankLaw f μ j) := by
  induction j with
  | zero => exact ‹_›
  | succ j ih => exact (Measure.isProbabilityMeasure_map_iff (hf j).continuous.measurable.aemeasurable).2 ih

/-- a rank in `(η, 1-η)` has its quantile in `(-r/2, r/2)`, when each tail has mass at most `η` -/
theorem abs_quantile_lt [IsProbabilityMeasure μ] {ρ η u : ℝ} (hη : 0 ≤ η) (h1 : μ.real (Ici ρ) ≤ η)
    (h2 : μ.real (Iic (-ρ)) ≤ η) (hu : u ∈ Ioo η (1 - η)) : |μ.quantile u| < ρ := by
  have hu0 : 0 < u := hη.trans_lt hu.1
  have hu1 : u < 1 := by linarith [hu.2]
  refine abs_lt.2 ⟨(Measure.lt_quantile_iff μ hu0 hu1).2 ?_, ?_⟩
  · rw [cdf_eq_real]
    exact h2.trans_lt hu.1
  · by_contra h3
    have h4 := Measure.measureReal_Iio_quantile_le μ hu0 (t := u)
    have h5 : μ.real (Iio ρ) ≤ μ.real (Iio (μ.quantile u)) := measureReal_mono (Iio_subset_Iio (not_lt.1 h3))
    have h6 : μ.real (Iio ρ) = 1 - μ.real (Ici ρ) := by
      rw [← compl_Ici, probReal_compl_eq_one_sub measurableSet_Ici]
    linarith [hu.2]

/-- l. 9029–9036: the positions of retained ranks stay in `(-r/2, r/2)` at every step -/
theorem rankIter_quantile {f : ℕ → ℝ → ℝ} (hf : ∀ j, IsRankUpdate r (f j)) (hr : 0 < r) [IsProbabilityMeasure μ] {η u : ℝ}
    (hη : 0 ≤ η) (h1 : ∀ j, (rankLaw f μ j).real (Ici (r / 2)) ≤ η) (h2 : ∀ j, (rankLaw f μ j).real (Iic (-(r / 2))) ≤ η)
    (hu : u ∈ Ioo η (1 - η)) (j : ℕ) :
    rankIter f j (μ.quantile u) = (rankLaw f μ j).quantile u ∧ |rankIter f j (μ.quantile u)| < r / 2 := by
  have hP := isProbabilityMeasure_rankLaw (μ := μ) hf
  have hq (j : ℕ) : |(rankLaw f μ j).quantile u| < r / 2 := abs_quantile_lt hη (h1 j) (h2 j) hu
  have e : rankIter f j (μ.quantile u) = (rankLaw f μ j).quantile u := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change f j (rankIter f j (μ.quantile u)) = _
      rw [ih]
      exact (hf j).apply_quantile hr (hη.trans_lt hu.1) (by linarith [hu.2]) (hq (j + 1))
  exact ⟨e, by rw [e]; exact hq j⟩

/-- l. 9024–9041: the same initial positions suffice at every step; at most `2η` of the mass is discarded -/
theorem exists_retained_ranks {f : ℕ → ℝ → ℝ} (hf : ∀ j, IsRankUpdate r (f j)) (hr : 0 < r) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {η : ℝ} (hη : 0 ≤ η) (h1 : ∀ j, (rankLaw f μ j).real (Ici (r / 2)) ≤ η)
    (h2 : ∀ j, (rankLaw f μ j).real (Iic (-(r / 2))) ≤ η) :
    ∃ S : Set ℝ, MeasurableSet S ∧ μ.real Sᶜ ≤ 2 * η ∧ ∀ s ∈ S, ∀ j, |rankIter f j s| < r / 2 := by
  have mc : Measurable (cdf μ) := (monotone_cdf μ).measurable
  refine ⟨{s | cdf μ s ∈ Ioo η (1 - η) ∧ μ.quantile (cdf μ s) = s},
    (mc measurableSet_Ioo).inter (measurableSet_eq_fun ((Measure.measurable_quantile μ).comp mc) measurable_id), ?_,
    fun s hs j => ?_⟩
  · have h3 : {s | cdf μ s ∈ Ioo η (1 - η) ∧ μ.quantile (cdf μ s) = s}ᶜ =ᵐ[μ] cdf μ ⁻¹' (Ioo η (1 - η))ᶜ := by
      filter_upwards [Measure.quantile_cdf_ae μ] with s hs
      have h4 : ¬ (cdf μ s ∈ Ioo η (1 - η) ∧ μ.quantile (cdf μ s) = s) ↔ ¬ cdf μ s ∈ Ioo η (1 - η) :=
        not_congr ⟨fun h => h.1, fun h => ⟨h, hs⟩⟩
      exact h4
    rw [measureReal_congr h3, ← map_measureReal_apply mc measurableSet_Ioo.compl, Measure.cdf_map_eq_volume_restrict,
      measureReal_restrict_apply measurableSet_Ioo.compl]
    calc _ ≤ (volume : Measure ℝ).real (Icc 0 η ∪ Icc (1 - η) 1) := by
          refine measureReal_mono (fun u hu => ?_) (measure_union_lt_top measure_Icc_lt_top measure_Icc_lt_top).ne
          rcases le_or_gt u η with h | h
          · exact Or.inl ⟨hu.2.1, h⟩
          · exact Or.inr ⟨not_lt.1 fun h' => hu.1 ⟨h, h'⟩, hu.2.2⟩
      _ ≤ _ := (measureReal_union_le _ _).trans (by simp [hη]; linarith)
  · have := (rankIter_quantile hf hr hη h1 h2 hs.1 j).2
    rwa [hs.2] at this

end SGF
