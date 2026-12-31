module
public import SinkhornGradientFlow.Iteration.FactorCoord
import TauCeti.Probability.Distributions.Gaussian.NullSets

/-! # The initial rank

Manuscript, Section 7.2, lines 9015–9017. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF

/-- the distribution function of a law without atoms is continuous -/
theorem continuous_cdf_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] : Continuous (cdf μ) := by
  refine continuous_iff_continuousAt.2 fun s => (monotone_cdf μ).continuousAt_iff_leftLim_eq_rightLim.2 ?_
  have k := (cdf μ).measure_singleton s
  rw [measure_cdf, measure_singleton] at k
  rw [StieltjesFunction.rightLim_eq]
  exact le_antisymm ((monotone_cdf μ).leftLim_le le_rfl) (by linarith [ENNReal.ofReal_eq_zero.1 k.symm])

section
variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U] {φ : U → ℝ}

/-- a non-empty open set of values has positive mass -/
theorem measure_values_pos (h : Continuous φ) {s : Set ℝ} (hs : IsOpen s) (hx : ∃ x, φ x ∈ s) : 0 < ((stdGaussian U).map φ).real s := by
  rw [map_measureReal_apply h.measurable hs.measurableSet]
  refine ENNReal.toReal_pos (fun h0 => ?_) (measure_ne_top _ _)
  exact ((hs.preimage h).measure_pos volume hx).ne' (Probability.volume_absolutelyContinuous_stdGaussian h0)

theorem cdf_lt_of_value (h : Continuous φ) {s t : ℝ} (hx : ∃ x, φ x ∈ Ioo s t) : cdf ((stdGaussian U).map φ) s < cdf ((stdGaussian U).map φ) t := by
  have hP : IsProbabilityMeasure ((stdGaussian U).map φ) := (Measure.isProbabilityMeasure_map_iff h.aemeasurable).2 inferInstance
  have k := measure_values_pos h isOpen_Ioo hx
  rw [cdf_eq_real, cdf_eq_real]
  have st : s ≤ t := by obtain ⟨x, h1, h2⟩ := hx; exact (h1.trans h2).le
  have e : ((stdGaussian U).map φ).real (Iic s) + ((stdGaussian U).map φ).real (Ioo s t) ≤ ((stdGaussian U).map φ).real (Iic t) := by
    have dj : Disjoint (Iic s) (Ioo s t) := disjoint_left.2 fun x (h1 : x ≤ s) (h2 : x ∈ Ioo s t) => not_lt.2 h1 h2.1
    rw [← measureReal_union dj measurableSet_Ioo]
    exact measureReal_mono (union_subset (Iic_subset_Iic.2 st) fun x (hx : x ∈ Ioo s t) => hx.2.le)
  linarith

theorem IsFactorCoord.exists_above [Nontrivial U] (h : IsFactorCoord φ) (s : ℝ) : ∃ x, s < φ x := by
  rcases h with ⟨-, e, he, rfl⟩ | rfl
  · refine ⟨(s + 1) • e, ?_⟩
    simp only
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he]; linarith
  · obtain ⟨x, hx⟩ := exists_norm_eq U (c := |s| + 1) (by positivity)
    exact ⟨x, by simp only; rw [hx]; linarith [le_abs_self s]⟩

/-- the values form an interval -/
theorem IsFactorCoord.ordConnected (h : IsFactorCoord φ) : (range φ).OrdConnected := (isPreconnected_range h.continuous).ordConnected

/-- **l. 9015–9017**: the initial distribution function is continuous and strictly increasing on the domain of the variable, the initial rank is uniform on
`(0,1)`, and the initial value is `F₀⁻¹(u)` -/
theorem initial_rank {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U] [Nontrivial U]
    {φ : U → ℝ} (h : IsFactorCoord φ) : Continuous (cdf ((stdGaussian U).map φ)) ∧ StrictMonoOn (cdf ((stdGaussian U).map φ)) (range φ) ∧
      (stdGaussian U).map (fun x => cdf ((stdGaussian U).map φ) (φ x)) = (volume : Measure ℝ).restrict (Ioo 0 1) ∧
      ∀ x, 0 < cdf ((stdGaussian U).map φ) (φ x) → ((stdGaussian U).map φ).quantile (cdf ((stdGaussian U).map φ) (φ x)) = φ x := by
  have hP : IsProbabilityMeasure ((stdGaussian U).map φ) := (Measure.isProbabilityMeasure_map_iff h.continuous.aemeasurable).2 inferInstance
  have hN := nullSingletonClass_map_factorCoord h
  have cF : Continuous (cdf ((stdGaussian U).map φ)) := continuous_cdf_of_noAtoms _
  have mono : StrictMonoOn (cdf ((stdGaussian U).map φ)) (range φ) := fun s hs t ht hst => by
    obtain ⟨x, hx⟩ := h.ordConnected.out hs ht (show (s + t) / 2 ∈ Icc s t from ⟨by linarith, by linarith⟩)
    exact cdf_lt_of_value h.continuous ⟨x, by rw [hx]; constructor <;> linarith⟩
  have sub : cdf ((stdGaussian U).map φ) ⁻¹' Ioo 0 1 ⊆ range φ := fun s hs => by
    obtain ⟨y, hy⟩ := h.exists_above s
    by_cases hx : ∃ x, φ x ≤ s
    · obtain ⟨x, hx⟩ := hx
      exact h.ordConnected.out ⟨x, rfl⟩ ⟨y, rfl⟩ ⟨hx, hy.le⟩
    · push Not at hx
      have h0 : cdf ((stdGaussian U).map φ) s = 0 := by
        rw [cdf_eq_real, map_measureReal_apply h.continuous.measurable measurableSet_Iic, show φ ⁻¹' Iic s = ∅ from by ext x; simpa using hx x]
        simp
      exact absurd hs.1 (by rw [h0]; exact lt_irrefl _)
  refine ⟨cF, mono, ?_, fun x hx => ?_⟩
  · have k := Measure.cdf_map_eq_volume_restrict ((stdGaussian U).map φ)
    rw [Measure.map_map cF.measurable h.continuous.measurable] at k
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact k
  · obtain ⟨y, hy⟩ := h.exists_above (φ x)
    have k : cdf ((stdGaussian U).map φ) (φ x) < 1 := (mono ⟨x, rfl⟩ ⟨y, rfl⟩ hy).trans_le (cdf_le_one _ _)
    exact Measure.quantile_cdf _ (mono.mono sub) ⟨hx, k⟩
end

end SGF
