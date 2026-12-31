module
public import SinkhornGradientFlow.Defs.Shared
public import TauCeti.Probability.Quantile
import Mathlib.Tactic

/-! # Ranks

Manuscript lines 8032-8090: the quantile function of an image under an increasing map, and the collapse of the quantiles
with ranks in the interval of an atom of the weak limit (sc:collision). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set
open scoped ENNReal
noncomputable section
namespace SGF

theorem quantile_mem_support (μ : Measure ℝ) [IsProbabilityMeasure μ] {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : μ.quantile u ∈ μ.support := by
  by_contra hcon
  -- a neighbourhood of the quantile carries no mass
  obtain ⟨V, hV, hV0⟩ := (Measure.notMem_support_iff_exists).1 hcon
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hV
  have h0 : μ (Ioo a b) = 0 := measure_mono_null hsub hV0
  obtain ⟨c, hac, hcq⟩ := exists_between hab.1
  have h1 : cdf μ c < u := (Measure.lt_quantile_iff μ hu.1 hu.2).1 hcq
  have h2 : u ≤ cdf μ (μ.quantile u) := Measure.le_cdf_quantile μ hu.2
  have h3 : cdf μ (μ.quantile u) ≤ cdf μ c := by
    rw [cdf_eq_real, cdf_eq_real]
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    calc μ (Iic (μ.quantile u)) ≤ μ (Iic c ∪ Ioo a b) := measure_mono fun y hy => by
          rcases le_or_gt y c with h | h
          · exact .inl h
          · exact .inr ⟨hac.trans h, (mem_Iic.1 hy).trans_lt hab.2⟩
      _ ≤ μ (Iic c) + μ (Ioo a b) := measure_union_le _ _
      _ = μ (Iic c) := by rw [h0, add_zero]
  linarith

/-- `X_{T_# q} = T ∘ X_q` for a continuous map that is nondecreasing on the support -/
theorem quantile_map_of_monotoneOn {q : Measure ℝ} [IsProbabilityMeasure q] {T : ℝ → ℝ} (hT : Continuous T) (hmono : MonotoneOn T q.support)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : (q.map T).quantile u = T (q.quantile u) := by
  have : IsProbabilityMeasure (q.map T) := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have hX := quantile_mem_support q hu
  have hae : ∀ᵐ y ∂q, y ∈ q.support := Measure.support_mem_ae
  have hle (y : ℝ) : (q.map T).quantile u ≤ y ↔ T (q.quantile u) ≤ y := by
    rw [Measure.quantile_le_iff _ hu.1 hu.2, cdf_eq_real, measureReal_def, Measure.map_apply hT.measurable measurableSet_Iic, ← measureReal_def]
    constructor
    · intro h
      by_contra hcon
      push Not at hcon
      obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hT.continuousAt.eventually (lt_mem_nhds hcon))
      obtain ⟨c, hac, hcq⟩ := exists_between hab.1
      have h1 : cdf q c < u := (Measure.lt_quantile_iff q hu.1 hu.2).1 hcq
      have h2 : q.real (T ⁻¹' Iic y) ≤ cdf q c := by
        rw [cdf_eq_real]
        refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
        filter_upwards [hae] with z hz hzy
        by_contra hzc
        have hzc' : c < z := not_le.1 hzc
        rcases lt_or_ge z (q.quantile u) with h3 | h3
        · exact absurd (hsub ⟨hac.trans hzc', h3.trans hab.2⟩ : y < T z) (not_lt.2 hzy)
        · exact absurd (hcon.trans_le (hmono hX hz h3)) (not_lt.2 hzy)
      linarith
    · intro h
      refine (Measure.le_cdf_quantile q hu.2).trans ?_
      rw [cdf_eq_real]
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [hae] with z hz hzX
      exact (hmono hz hX hzX).trans h
  exact le_antisymm ((hle _).2 le_rfl) ((hle _).1 le_rfl)

/-- **(sc:collision)**: if `r_i ⇀ s`, the quantiles of `r_i` with a rank inside the interval of ranks of the atom `x` converge to `x` -/
theorem tendsto_quantile_atom {ι : Type*} {l : Filter ι} {r : ι → ProbabilityMeasure ℝ} {s : ProbabilityMeasure ℝ} (hr : Tendsto r l (𝓝 s))
    {x u : ℝ} (hu : u ∈ Ioo ((s : Measure ℝ).real (Iio x)) ((s : Measure ℝ).real (Iic x))) :
    Tendsto (fun i => (r i : Measure ℝ).quantile u) l (𝓝 x) := by
  have hu0 : 0 < u := measureReal_nonneg.trans_lt hu.1
  have hu1 : u < 1 := hu.2.trans_le measureReal_le_one
  have hu' : ENNReal.ofReal u ≠ ⊤ := ENNReal.ofReal_ne_top
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have h1 : limsup (fun i => (r i : Measure ℝ) (Iic a)) l < ENNReal.ofReal u := by
      refine (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hr isClosed_Iic).trans_lt ?_
      refine (measure_mono (Iic_subset_Iio.2 ha)).trans_lt ?_
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      exact (ENNReal.ofReal_lt_ofReal_iff hu0).2 hu.1
    filter_upwards [eventually_lt_of_limsup_lt h1] with i hi
    rw [Measure.lt_quantile_iff _ hu0 hu1, cdf_eq_real]
    exact ENNReal.toReal_lt_of_lt_ofReal hi
  · obtain ⟨c, hxc, hcb⟩ := exists_between hb
    have h1 : ENNReal.ofReal u < liminf (fun i => (r i : Measure ℝ) (Iio c)) l := by
      refine lt_of_lt_of_le ?_ (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hr isOpen_Iio)
      refine lt_of_lt_of_le ?_ (measure_mono (Iic_subset_Iio.2 hxc))
      exact (ENNReal.ofReal_lt_iff_lt_toReal hu0.le (measure_ne_top _ _)).2 hu.2
    filter_upwards [eventually_lt_of_lt_liminf h1] with i hi
    refine lt_of_le_of_lt ((Measure.quantile_le_iff _ hu0 hu1).2 ?_) hcb
    rw [cdf_eq_real]
    refine ((ENNReal.ofReal_lt_iff_lt_toReal hu0.le (measure_ne_top _ _)).1 hi).le.trans ?_
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Iio_subset_Iic_self)

/-- (sc:mass) from the constancy of the quantile function on the interval of ranks of an atom -/
theorem mass_le_of_quantile_const {q s : Measure ℝ} [IsProbabilityMeasure q] [IsProbabilityMeasure s] {x c : ℝ}
    (h : ∀ u ∈ Ioo (s.real (Iio x)) (s.real (Iic x)), q.quantile u = c) : s {x} ≤ q {c} := by
  have h1 : s.real (Iic x) = s.real (Iio x) + s.real {x} := by
    rw [← Iio_union_right, measureReal_union (by simp) (measurableSet_singleton x)]
  have h2 : volume (Ioo (s.real (Iio x)) (s.real (Iic x))) = s {x} := by
    rw [Real.volume_Ioo, h1, add_sub_cancel_left, ofReal_measureReal (measure_ne_top _ _)]
  rw [← h2, ← Measure.map_quantile_volume_Ioo q, Measure.map_apply (Measure.measurable_quantile q) (measurableSet_singleton c),
    Measure.restrict_apply ((Measure.measurable_quantile q) (measurableSet_singleton c))]
  exact measure_mono fun u hu => ⟨h u hu, measureReal_nonneg.trans_lt hu.1, hu.2.trans_le measureReal_le_one⟩

end SGF
