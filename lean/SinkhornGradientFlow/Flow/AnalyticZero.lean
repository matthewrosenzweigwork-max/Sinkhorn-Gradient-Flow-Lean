module
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Analysis.Analytic.IsolatedZeros

/-! # Zeros of a real analytic map

The zero set of a real analytic map on a Euclidean space that does not vanish identically is Lebesgue null, by polar
coordinates about a point where the map is nonzero (manuscript, lines 3197–3208). -/

public section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace SGF

/-- the zeros on a line are countable -/
theorem countable_setOf_analytic_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → F}
    (hg : AnalyticOnNhd ℝ g univ) {r₀ : ℝ} (h0 : g r₀ ≠ 0) : {r | g r = 0}.Countable := by
  have e : {r | g r = 0} = ⋃ n : ℕ, {r ∈ Icc (-(n : ℝ)) n | g r = 0} := by
    ext r
    simp only [mem_ofPred_eq, mem_iUnion, mem_Icc]
    refine ⟨fun h => ?_, fun ⟨_, h⟩ => h.2⟩
    obtain ⟨n, hn⟩ := exists_nat_ge |r|
    exact ⟨n, abs_le.1 hn, h⟩
  rw [e]
  exact countable_iUnion fun n => (hg.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_univ (mem_univ r₀) h0
    isCompact_Icc (subset_univ _)).countable

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **the zero set of a nonzero real analytic map is a null set** -/
theorem volume_setOf_analytic_eq_zero {f : V → F} (hf : AnalyticOnNhd ℝ f univ) {x₀ : V} (h0 : f x₀ ≠ 0) :
    volume {x | f x = 0} = 0 := by
  have hcf : Continuous f := continuousOn_univ.1 hf.continuousOn
  -- move the point to the origin
  set G : Set V := {x | f (x₀ + x) = 0} with hG
  have hGm : MeasurableSet G := (isClosed_singleton.preimage (hcf.comp (continuous_const.add continuous_id))).measurableSet
  suffices h : volume G = 0 by
    have e : G = (fun x => x₀ + x) ⁻¹' {x | f x = 0} := rfl
    rwa [e, measure_preimage_add] at h
  have h0G : (0 : V) ∉ G := by simpa [hG] using h0
  -- polar coordinates
  have hpol := (volume : Measure V).measurePreserving_homeomorphUnitSphereProd
  set G' : Set ({0}ᶜ : Set V) := Subtype.val ⁻¹' G with hG'
  have hG'm : MeasurableSet G' := measurable_subtype_coe hGm
  have h1 : volume G = (volume : Measure V).comap (Subtype.val : ({0}ᶜ : Set V) → V) G' := by
    rw [comap_subtypeVal_apply (measurableSet_singleton _).compl, Subtype.image_preimage_coe]
    congr 1
    ext x
    refine ⟨fun h => ⟨fun h' => h0G (h' ▸ h), h⟩, fun h => h.2⟩
  have e2 : G' = homeomorphUnitSphereProd V ⁻¹' ((homeomorphUnitSphereProd V).symm ⁻¹' G') := by
    ext x; simp
  have hm2 : MeasurableSet ((homeomorphUnitSphereProd V).symm ⁻¹' G') :=
    (homeomorphUnitSphereProd V).symm.continuous.measurable hG'm
  rw [h1, e2, hpol.measure_preimage hm2.nullMeasurableSet, Measure.measure_prod_null hm2]
  refine ae_of_all _ fun w => ?_
  -- the zeros on the ray are countable
  have hline : AnalyticOnNhd ℝ (fun r : ℝ => f (x₀ + r • (w : V))) univ := by
    refine hf.comp (fun r _ => ?_) (mapsTo_univ _ _)
    exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hc := countable_setOf_analytic_eq_zero hline (r₀ := 0) (by simpa using h0)
  have hs : Prod.mk w ⁻¹' ((homeomorphUnitSphereProd V).symm ⁻¹' G') = Subtype.val ⁻¹' {r : ℝ | f (x₀ + r • (w : V)) = 0} := by
    ext r; simp [hG', hG]
  have h3 : (Measure.comap Subtype.val (volume : Measure ℝ))
      (Subtype.val ⁻¹' {r : ℝ | f (x₀ + r • (w : V)) = 0} : Set (Ioi (0 : ℝ))) = 0 := by
    rw [comap_subtypeVal_apply measurableSet_Ioi, Subtype.image_preimage_coe]
    exact measure_mono_null inter_subset_right (hc.measure_zero _)
  simp only [Pi.zero_apply]
  rw [hs]
  exact withDensity_absolutelyContinuous _ _ h3

end SGF
