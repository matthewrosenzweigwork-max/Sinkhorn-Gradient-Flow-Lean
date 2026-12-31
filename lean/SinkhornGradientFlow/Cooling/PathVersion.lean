module
public import SinkhornGradientFlow.Cooling.MeasurableField
public import TauCeti.MeasureTheory.Integral.Bochner.Lp
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Almost every label follows a characteristic (l. 10508–10522)

A solution in `L²` of `X' = v(t, X)`, for a field that is only measurable in time, has a version whose paths solve the
integral equation. -/

public section
open MeasureTheory TauCeti Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.CoolStart
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {v : ℝ → V → V} {T : ℝ}

theorem exists_solves_version (hv : StronglyMeasurable (Function.uncurry v)) {X D : ℝ → Lp V 2 P}
    (hDi : IntegrableOn D (Icc 0 T)) (hX : ∀ t ∈ Icc 0 T, X t = X 0 + ∫ s in (0 : ℝ)..t, D s)
    (hDv : ∀ s ∈ Icc 0 T, D s =ᵐ[P] fun w => v s (X s w)) :
    ∃ Y : Ω → ℝ → V, (∀ t ∈ Icc 0 T, X t =ᵐ[P] fun w => Y w t) ∧ (∀ w, Y w 0 = X 0 w) ∧ ∀ᵐ w ∂P, Solves v T (Y w) := by
  obtain ⟨W₀, hW₀, hWD₀, hWi₀⟩ := hDi.exists_integral_Lp_representative (Or.inl ENNReal.ofNat_ne_top)
  -- cut the representative off outside the interval of times
  set W : ℝ → Ω → V := fun s w => (Icc 0 T).indicator (fun s => W₀ s w) s with hW
  have hWm : StronglyMeasurable (Function.uncurry W) := by
    have : Function.uncurry W = (Icc 0 T ×ˢ univ).indicator (Function.uncurry W₀) := by
      ext ⟨s, w⟩
      simp only [hW, Function.uncurry_apply_pair]
      by_cases hs : s ∈ Icc 0 T
      · rw [indicator_of_mem hs, indicator_of_mem (show (s, w) ∈ Icc 0 T ×ˢ (univ : Set Ω) from ⟨hs, mem_univ w⟩)]
        rfl
      · rw [indicator_of_notMem hs, indicator_of_notMem fun h : (s, w) ∈ Icc 0 T ×ˢ (univ : Set Ω) => hs h.1]
    rw [this]
    exact hW₀.indicator (measurableSet_Icc.prod .univ)
  have hWD : ∀ᵐ s ∂(volume.restrict (Icc 0 T)), D s =ᵐ[P] W s := by
    filter_upwards [hWD₀, ae_restrict_mem measurableSet_Icc] with s h1 h2
    filter_upwards [h1] with w hw
    rw [hw, hW]; simp only [indicator_of_mem h2]
  have hWi : ∀ᵐ w ∂P, Integrable (fun s => W s w) := by
    filter_upwards [hWi₀] with w hw
    exact (integrable_indicator_iff measurableSet_Icc).2 hw.1
  set Y : Ω → ℝ → V := fun w t => X 0 w + ∫ s in (0 : ℝ)..t, W s w with hY
  have hXY : ∀ t ∈ Icc 0 T, X t =ᵐ[P] fun w => Y w t := by
    intro t ht
    have hsub : Ioc 0 t ⊆ Icc 0 T := fun s hs => ⟨hs.1.le, hs.2.trans ht.2⟩
    have h1 := (hDi.mono_set hsub).coeFn_integral_Lp (P := P) (X := W) hWm.aestronglyMeasurable
      (ae_restrict_of_ae_restrict_of_subset hsub hWD)
    rw [hX t ht, intervalIntegral.integral_of_le ht.1]
    filter_upwards [Lp.coeFn_add (X 0) (∫ s in Ioc 0 t, D s), h1] with w h2 h3
    rw [h2, Pi.add_apply, h3, hY]
    simp only [intervalIntegral.integral_of_le ht.1]
  refine ⟨Y, hXY, fun w => by simp [hY], ?_⟩
  -- a jointly measurable form of `Y`
  set J : ℝ × Ω → V := fun z => X 0 z.2 + ∫ r, (Ioc 0 z.1).indicator (fun r => W r z.2) r with hJ
  have hJY (s : ℝ) (hs : 0 ≤ s) (w : Ω) : J (s, w) = Y w s := by
    simp only [hJ, hY, intervalIntegral.integral_of_le hs, integral_indicator measurableSet_Ioc]
  have hJm : StronglyMeasurable J := by
    refine ((Lp.stronglyMeasurable (X 0)).comp_measurable measurable_snd).add ?_
    refine StronglyMeasurable.integral_prod_right (f := fun (z : ℝ × Ω) r => (Ioc 0 z.1).indicator (fun r => W r z.2) r) ?_
    have hS : MeasurableSet {u : (ℝ × Ω) × ℝ | 0 < u.2 ∧ u.2 ≤ u.1.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
    have e : (Function.uncurry fun (z : ℝ × Ω) r => (Ioc 0 z.1).indicator (fun r => W r z.2) r) =
        {u : (ℝ × Ω) × ℝ | 0 < u.2 ∧ u.2 ≤ u.1.1}.indicator fun u => Function.uncurry W (u.2, u.1.2) := by
      ext ⟨⟨s, w⟩, r⟩
      by_cases h : 0 < r ∧ r ≤ s
      · simp [Function.uncurry, indicator, h]
      · simp [Function.uncurry, indicator, h]
    rw [e]
    exact (hWm.comp_measurable (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).indicator hS
  have hset : MeasurableSet {z : ℝ × Ω | W z.1 z.2 = v z.1 (J z)} :=
    StronglyMeasurable.measurableSet_eq_fun hWm (hv.comp_measurable (measurable_fst.prodMk hJm.measurable))
  have hae : ∀ᵐ s ∂(volume.restrict (Icc 0 T)), ∀ᵐ w ∂P, W s w = v s (J (s, w)) := by
    filter_upwards [hWD, ae_restrict_mem measurableSet_Icc] with s h1 h2
    filter_upwards [h1, hDv s h2, hXY s h2] with w w1 w2 w3
    rw [← w1, w2, hJY s h2.1, w3]
  have hae' := (Measure.ae_ae_comm hset).1 hae
  filter_upwards [hae', hWi] with w h1 h2
  refine ⟨(continuous_const.add (intervalIntegral.continuous_primitive (fun a b => h2.intervalIntegrable) 0)).continuousOn,
    fun t ht => ?_⟩
  have h3 : Y w 0 = X 0 w := by simp [hY]
  rw [h3]
  simp only [hY]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have h4 := (ae_restrict_iff' measurableSet_Icc).1 h1
  filter_upwards [h4] with s hs hst
  rw [uIoc_of_le ht.1] at hst
  rw [hs ⟨hst.1.le, hst.2.trans ht.2⟩, hJY s hst.1.le]

end SGF.CoolStart
