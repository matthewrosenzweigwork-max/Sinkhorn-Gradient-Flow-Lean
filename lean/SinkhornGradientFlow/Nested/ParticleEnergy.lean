module
public import Mathlib
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.Empirical.EnergyGradient

/-! # N069, N158 and the cross table -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private theorem tableValue_self {N : ℕ} [NeZero N] (ε : Coeff) (c R : Fin N → Fin N → ℝ) :
    tableValue ε (fun _ => (N : ℝ)⁻¹) (fun _ => (N : ℝ)⁻¹) c R =
      ∑ i, ∑ j, R i j * (c i j - ε.1 * Real.log (N ^ 2 * R i j)) := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [show R i j / ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) = N ^ 2 * R i j by field_simp]

private theorem tableValue_cross {N J : ℕ} [NeZero N] (ε : Coeff) {b : Fin J → ℝ} (hb : ∀ j, 0 < b j)
    (c R : Fin N → Fin J → ℝ) : tableValue ε (fun _ => (N : ℝ)⁻¹) b c R =
      ∑ i, ∑ j, R i j * (c i j - ε.1 * Real.log (N * R i j / b j)) := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have := (hb j).ne'
  rw [show R i j / ((N : ℝ)⁻¹ * b j) = N * R i j / b j by field_simp]

theorem self_table (ε : Coeff) (N : ℕ) [NeZero N] : ∃ T : (Fin N → V) → Fin N → Fin N → ℝ,
    (∀ i j, AnalyticOnNhd ℝ (fun X => T X i j) univ) ∧ ∀ X,
      (∀ i j, 0 < T X i j) ∧ (∀ i, ∑ j, T X i j = (N : ℝ)⁻¹) ∧ (∀ j, ∑ i, T X i j = (N : ℝ)⁻¹) ∧
      optimalPlan ε (empirical X) (empirical X) = ∑ i, ∑ j, ENNReal.ofReal (T X i j) • Measure.dirac (X i, X j) ∧
      ∀ R : Fin N → Fin N → ℝ, (∀ i j, 0 ≤ R i j) → (∀ i, ∑ j, R i j = (N : ℝ)⁻¹) →
        (∀ j, ∑ i, R i j = (N : ℝ)⁻¹) →
        ∑ i, ∑ j, R i j * (⟪X i, X j⟫ - ε.1 * Real.log (N ^ 2 * R i j)) ≤
          ∑ i, ∑ j, T X i j * (⟪X i, X j⟫ - ε.1 * Real.log (N ^ 2 * T X i j)) ∧
        (∑ i, ∑ j, R i j * (⟪X i, X j⟫ - ε.1 * Real.log (N ^ 2 * R i j)) =
          ∑ i, ∑ j, T X i j * (⟪X i, X j⟫ - ε.1 * Real.log (N ^ 2 * T X i j)) → R = T X) := by
  refine ⟨selfPlanTable ε, (selfPlanTable_pos_analytic ε).2, fun X => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, -⟩ := selfPlanTable_spec ε X
  refine ⟨(selfPlanTable_pos_analytic ε).1 X, h1.2.1, h1.2.2, ?_, fun R h0 hr hc => ?_⟩
  · rw [h3, weightedPoints, Fintype.sum_prod_type]
  · simpa only [tableValue_self] using h2 R ⟨h0, hr, hc⟩

theorem cross_table (ε : Coeff) (N J : ℕ) [NeZero N] (b : Fin J → ℝ) (hb : ∀ j, 0 < b j) (hb1 : ∑ j, b j = 1) :
    ∃ T : (Fin N → V) × (Fin J → V) → Fin N → Fin J → ℝ,
    (∀ i j, AnalyticOnNhd ℝ (fun z => T z i j) univ) ∧ ∀ (X : Fin N → V) (y : Fin J → V),
      (∀ i j, 0 < T (X, y) i j) ∧ (∀ i, ∑ j, T (X, y) i j = (N : ℝ)⁻¹) ∧ (∀ j, ∑ i, T (X, y) i j = b j) ∧
      (∀ ν : PTwo V, ν.meas = ∑ j, ENNReal.ofReal (b j) • Measure.dirac (y j) →
        optimalPlan ε (empirical X) ν = ∑ i, ∑ j, ENNReal.ofReal (T (X, y) i j) • Measure.dirac (X i, y j) ∧
        payoff ε (empirical X) ν = ∑ i, ∑ j, T (X, y) i j * (⟪X i, y j⟫ - ε.1 * Real.log (N * T (X, y) i j / b j))) ∧
      ∀ R : Fin N → Fin J → ℝ, (∀ i j, 0 ≤ R i j) → (∀ i, ∑ j, R i j = (N : ℝ)⁻¹) → (∀ j, ∑ i, R i j = b j) →
        ∑ i, ∑ j, R i j * (⟪X i, y j⟫ - ε.1 * Real.log (N * R i j / b j)) ≤
          ∑ i, ∑ j, T (X, y) i j * (⟪X i, y j⟫ - ε.1 * Real.log (N * T (X, y) i j / b j)) ∧
        (∑ i, ∑ j, R i j * (⟪X i, y j⟫ - ε.1 * Real.log (N * R i j / b j)) =
          ∑ i, ∑ j, T (X, y) i j * (⟪X i, y j⟫ - ε.1 * Real.log (N * T (X, y) i j / b j)) → R = T (X, y)) := by
  have h0 := inv_card_pos N
  have h1 := sum_inv_card N
  refine ⟨fun z => optimalTable ε (fun _ => (N : ℝ)⁻¹) b fun i j => ⟪z.1 i, z.2 j⟫,
    fun i j => ((contDiff_optimalTable_inner (V := V) ε h0 hb h1 hb1).1 i j).analyticOnNhd, fun X y => ?_⟩
  have ht := isTable_optimalTable ε h0 hb h1 hb1 fun i j => ⟪X i, y j⟫
  refine ⟨optimalTable_pos ε h0 hb _, ht.2.1, ht.2.2, fun ν hν => ⟨?_, ?_⟩, fun R r0 hr hc => ?_⟩
  · rw [optimalPlan_eq_weightedPoints h0 hb h1 hb1 (empirical_eq_weightedPoints X) hν, weightedPoints, Fintype.sum_prod_type]
  · rw [payoff_eq_tableValue h0 hb h1 hb1 (empirical_eq_weightedPoints X) hν, tableValue_cross ε hb]
  · simpa only [tableValue_cross ε hb] using tableValue_le_optimalTable ε h0 hb h1 hb1 (fun i j => ⟪X i, y j⟫) ⟨r0, hr, hc⟩

theorem particle_energy (ε : Coeff) (N : ℕ) [NeZero N] {ν : PTwo V} (hν : ν.meas.support.Finite) :
    let F : (Fin N → V) → ℝ := fun X => sinkhornDiv ε (empirical X) ν
    AnalyticOnNhd ℝ F univ ∧ Tendsto F (Bornology.cobounded (Fin N → V)) atTop ∧
    ∀ X H, fderiv ℝ F X H = (N : ℝ)⁻¹ * ∑ i, ⟪H i, -velocity ε (empirical X) ν (X i)⟫ :=
  ⟨analyticOnNhd_sinkhornDiv_empirical ε hν, tendsto_sinkhornDiv_empirical ε ν, fderiv_sinkhornDiv_empirical ε hν⟩

end SGF
