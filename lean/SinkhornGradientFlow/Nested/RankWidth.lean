module
public import SinkhornGradientFlow.Admissible.Maps

/-! N298, l. 13350–13363 of the manuscript: the essential width of a quantile function on a rank interval, and the ranks of the
positions in a compact interval. The last identity of the row, `X_{q^ref}(1-s) = -X_q(s+)`, is `negLaw_quantile`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF

/-- **l. 13352–13355**: the essential width of `X_q` on `(u,v)` is `X_q(v-) - X_q(u+)`; the width in `ShortIntervals` is this number -/
theorem width_eq (q : PTwo ℝ) {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    Metric.ediam (q.meas.quantile '' Ioo u v) = ENNReal.ofReal (q.meas.quantile v - q.meas.upperQuantile u) ∧
    q.meas.upperQuantile u ≤ q.meas.quantile v ∧
    Tendsto q.meas.quantile (𝓝[<] v) (𝓝 (q.meas.quantile v)) ∧ Tendsto q.meas.quantile (𝓝[>] u) (𝓝 (q.meas.upperQuantile u)) := by
  have huv0 := hu.trans huv
  have hu1 := huv.trans hv
  set F := q.meas.quantile
  have mono : MonotoneOn F (Ioo 0 1) := Measure.monotoneOn_quantile _
  have le : q.meas.upperQuantile u ≤ F v := Measure.upperQuantile_le_quantile _ hu huv hv
  have L1 : Tendsto F (𝓝[<] v) (𝓝 (F v)) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · have h1 : cdf q.meas a < v := (Measure.lt_quantile_iff _ huv0 hv).1 ha
      filter_upwards [Ioo_mem_nhdsLT (max_lt h1 huv0)] with t ht
      exact (Measure.lt_quantile_iff _ ((le_max_right _ _).trans_lt ht.1) (ht.2.trans hv)).2 ((le_max_left _ _).trans_lt ht.1)
    · filter_upwards [Ioo_mem_nhdsLT huv0] with t ht
      exact (mono ⟨ht.1, ht.2.trans hv⟩ ⟨huv0, hv⟩ ht.2.le).trans_lt hb
  have L2 : Tendsto F (𝓝[>] u) (𝓝 (q.meas.upperQuantile u)) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT hu1] with t ht
      exact ha.trans_le (Measure.upperQuantile_le_quantile _ hu ht.1 ht.2)
    · obtain ⟨c, h1, h2⟩ := exists_between hb
      have h3 := Measure.lt_cdf_of_upperQuantile_lt _ hu1 h1
      filter_upwards [Ioo_mem_nhdsGT (lt_min h3 hu1)] with t ht
      exact ((Measure.quantile_le_iff _ (hu.trans ht.1) (ht.2.trans_le (min_le_right _ _))).2 (ht.2.le.trans (min_le_left _ _))).trans_lt h2
  refine ⟨le_antisymm ?_ ?_, le, L1, L2⟩
  · rw [← Real.ediam_Icc]
    refine Metric.ediam_mono ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨Measure.upperQuantile_le_quantile _ hu ht.1 (ht.2.trans hv), mono ⟨hu.trans ht.1, ht.2.trans hv⟩ ⟨huv0, hv⟩ ht.2.le⟩
  · have k : Tendsto (fun z : ℝ × ℝ => ENNReal.ofReal (F z.1 - F z.2)) (𝓝[<] v ×ˢ 𝓝[>] u) (𝓝 (ENNReal.ofReal (F v - q.meas.upperQuantile u))) :=
      ENNReal.tendsto_ofReal ((L1.comp tendsto_fst).sub (L2.comp tendsto_snd))
    refine le_of_tendsto k ?_
    filter_upwards [prod_mem_prod (Ioo_mem_nhdsLT huv) (Ioo_mem_nhdsGT huv)] with z hz
    have := Metric.edist_le_ediam_of_mem (mem_image_of_mem F hz.1) (mem_image_of_mem F hz.2)
    rw [edist_dist, Real.dist_eq] at this
    exact (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans this

/-- **l. 13358–13363**: the ranks of the positions in `[a,b]` -/
theorem rank_interval_iff (q : PTwo ℝ) {a b u v : ℝ} (hab : a ≤ b) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    (∀ᵐ t, t ∈ Ioo u v → q.meas.quantile t ∈ Icc a b) ↔ q.meas.real (Iio a) ≤ u ∧ v ≤ q.meas.real (Iic b) := by
  constructor
  · intro h
    have h' : ∀ᵐ t ∂volume.restrict (Ioo u v), q.meas.quantile t ∈ Icc a b := (ae_restrict_iff' measurableSet_Ioo).2 h
    -- ranks with the property near both ends
    have ex (c d : ℝ) (hc : u ≤ c) (hcd : c < d) (hd : d ≤ v) : ∃ t ∈ Ioo c d, q.meas.quantile t ∈ Icc a b := by
      by_contra hne
      push Not at hne
      have h1 : volume (Ioo c d) = 0 := measure_mono_null (fun t ht => fun hh => hne t ht (hh ⟨hc.trans_lt ht.1, ht.2.trans_le hd⟩)) h
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
      linarith
    constructor
    · refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
      obtain ⟨t, ht, h1⟩ := ex u (min c v) le_rfl (lt_min hc huv) (min_le_right _ _)
      have t0 : t ∈ Ioo (0 : ℝ) 1 := ⟨hu.trans_lt ht.1, ht.2.trans_le ((min_le_right _ _).trans hv)⟩
      calc _ ≤ q.meas.real (Iio (q.meas.quantile t)) := measureReal_mono (Iio_subset_Iio h1.1)
        _ ≤ t := (isRank_quantile t0).1
        _ ≤ c := ht.2.le.trans (min_le_left _ _)
    · refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
      obtain ⟨t, ht, h1⟩ := ex (max c u) v (le_max_right _ _) (max_lt hc huv) le_rfl
      have t0 : t ∈ Ioo (0 : ℝ) 1 := ⟨hu.trans_lt ((le_max_right _ _).trans_lt ht.1), ht.2.trans_le hv⟩
      calc c ≤ t := (le_max_left _ _).trans ht.1.le
        _ ≤ _ := (isRank_quantile t0).2
        _ ≤ _ := measureReal_mono (Iic_subset_Iic.2 h1.2)
  · rintro ⟨h1, h2⟩
    refine ae_of_all _ fun t ht => ?_
    have t0 : t ∈ Ioo (0 : ℝ) 1 := ⟨hu.trans_lt ht.1, ht.2.trans_le hv⟩
    exact ⟨(isRank_Iio a).le_quantile (h1.trans_lt ht.1) t0.2, (isRank_Iic b).quantile_le (ht.2.le.trans h2) t0.1 t0.2⟩

end SGF
