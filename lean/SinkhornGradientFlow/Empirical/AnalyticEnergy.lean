module
public import SinkhornGradientFlow.Empirical.WeightedPoints

/-! # The payoffs of labelled points are real analytic in the positions

The optimal self table of `N` labels is strictly positive and real analytic in the positions, also at coincidences
(manuscript line 3424), hence so are the self payoff, the cross payoff with a law of finite support and the energy
`X ↦ S_ε(q_X,ν)` (lines 8181–8197). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {N : ℕ} [NeZero N]

theorem inv_card_pos (N : ℕ) [NeZero N] (_i : Fin N) : (0 : ℝ) < (N : ℝ)⁻¹ :=
  inv_pos.2 (Nat.cast_pos.2 (NeZero.pos N))

/-- the optimal self table of labelled points -/
@[expose] def selfPlanTable (ε : Coeff) (X : Fin N → V) : Fin N → Fin N → ℝ :=
  optimalTable ε (fun _ => (N : ℝ)⁻¹) (fun _ => (N : ℝ)⁻¹) fun i j => ⟪X i, X j⟫

/-- the self table is the unique maximizer of the finite problem, its image is the optimal self plan, and its value is the
self payoff -/
theorem selfPlanTable_spec (ε : Coeff) (X : Fin N → V) :
    (IsTable (fun _ => (N : ℝ)⁻¹) (fun _ => (N : ℝ)⁻¹) (selfPlanTable ε X) ∧
      ∀ π, IsTable (fun _ => (N : ℝ)⁻¹) (fun _ => (N : ℝ)⁻¹) π →
        tableValue ε (fun _ => (N : ℝ)⁻¹) (fun _ => (N : ℝ)⁻¹) (fun i j => ⟪X i, X j⟫) π ≤
            tableValue ε (fun _ => (N : ℝ)⁻¹) (fun _ => (N : ℝ)⁻¹) (fun i j => ⟪X i, X j⟫) (selfPlanTable ε X) ∧
          (tableValue ε (fun _ => (N : ℝ)⁻¹) (fun _ => (N : ℝ)⁻¹) (fun i j => ⟪X i, X j⟫) π =
            tableValue ε (fun _ => (N : ℝ)⁻¹) (fun _ => (N : ℝ)⁻¹) (fun i j => ⟪X i, X j⟫) (selfPlanTable ε X) →
              π = selfPlanTable ε X)) ∧
    optimalPlan ε (empirical X) (empirical X) =
      weightedPoints (fun z : Fin N × Fin N => selfPlanTable ε X z.1 z.2) (fun z => (X z.1, X z.2)) ∧
    payoff ε (empirical X) (empirical X) =
      tableValue ε (fun _ => (N : ℝ)⁻¹) (fun _ => (N : ℝ)⁻¹) (fun i j => ⟪X i, X j⟫) (selfPlanTable ε X) := by
  have h0 := inv_card_pos N
  have h1 := sum_inv_card N
  have hX := empirical_eq_weightedPoints X
  exact ⟨⟨isTable_optimalTable ε h0 h0 h1 h1 _, fun _ hπ => tableValue_le_optimalTable ε h0 h0 h1 h1 _ hπ⟩,
    optimalPlan_eq_weightedPoints h0 h0 h1 h1 hX hX, payoff_eq_tableValue h0 h0 h1 h1 hX hX⟩

/-- the self table is strictly positive and real analytic in the positions -/
theorem selfPlanTable_pos_analytic (ε : Coeff) :
    (∀ (X : Fin N → V) i j, 0 < selfPlanTable ε X i j) ∧
      ∀ i j, AnalyticOnNhd ℝ (fun X : Fin N → V => selfPlanTable ε X i j) univ := by
  have h0 := inv_card_pos N
  have h1 := sum_inv_card N
  refine ⟨fun X i j => optimalTable_pos ε h0 h0 _ i j, fun i j => ContDiff.analyticOnNhd ?_⟩
  exact ((contDiff_optimalTable_inner (V := V) ε h0 h0 h1 h1).1 i j).comp (contDiff_id.prodMk contDiff_id)

/-- the self payoff is real analytic in the positions -/
theorem analyticOnNhd_payoff_empirical_self (ε : Coeff) :
    AnalyticOnNhd ℝ (fun X : Fin N → V => payoff ε (empirical X) (empirical X)) univ := by
  have h0 := inv_card_pos N
  have h1 := sum_inv_card N
  rw [funext fun X : Fin N → V => (selfPlanTable_spec ε X).2.2]
  exact (((contDiff_optimalTable_inner (V := V) ε h0 h0 h1 h1).2).comp (contDiff_id.prodMk contDiff_id)).analyticOnNhd

/-- a law of finite support is a sum of finitely many atoms -/
theorem exists_weightedPoints_of_finite_support {ν : PTwo V} (hν : ν.meas.support.Finite) :
    ∃ (J : Type) (_ : Fintype J) (b : J → ℝ) (y : J → V), (∀ j, 0 < b j) ∧ ∑ j, b j = 1 ∧ Function.Injective y ∧
      ν.meas = weightedPoints b y := by
  classical
  set s : Finset V := hν.toFinset.filter fun y => ν.meas {y} ≠ 0 with hs
  have h0 : ν.meas (s : Set V)ᶜ = 0 := by
    have h1 : (s : Set V)ᶜ ⊆ ν.meas.supportᶜ ∪ ⋃ y ∈ hν.toFinset.filter fun y => ν.meas {y} = 0, {y} := by
      intro y hy
      by_cases h : y ∈ ν.meas.support
      · refine Or.inr (mem_biUnion (x := y) ?_ rfl)
        have : ¬ (ν.meas {y} ≠ 0) := fun h2 => hy (by simp [hs, h, h2])
        simpa [h] using this
      · exact Or.inl h
    refine measure_mono_null h1 (measure_union_null ?_ ?_)
    · exact mem_ae_iff.1 (Measure.support_mem_ae (μ := ν.meas))
    · refine (measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun y hy => ?_
      exact (Finset.mem_filter.1 hy).2
  have hm : ν.meas = weightedPoints (fun y : s => (ν.meas {(y : V)}).toReal) fun y => (y : V) := by
    ext A hA
    have e1 : ν.meas A = ν.meas ((s.filter (· ∈ A) : Finset V) : Set V) := by
      rw [Finset.coe_filter]
      refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
      filter_upwards [mem_ae_iff.2 h0] with y hy
      exact ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩
    rw [e1, ← sum_measure_singleton, weightedPoints, sum_apply, Finset.sum_filter, ← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [smul_apply, Measure.dirac_apply' _ hA, ENNReal.ofReal_toReal (measure_ne_top _ _), smul_eq_mul]
    by_cases h : (y : V) ∈ A <;> simp [h]
  have hpos : ∀ y : s, 0 < (ν.meas {(y : V)}).toReal := fun y =>
    ENNReal.toReal_pos (Finset.mem_filter.1 y.2).2 (measure_ne_top _ _)
  refine ⟨s, inferInstance, _, _, hpos, ?_, Subtype.val_injective, hm⟩
  have h1 := measure_univ (μ := ν.meas)
  have h2 := lintegral_weightedPoints (fun y : s => (ν.meas {(y : V)}).toReal) (fun y => (y : V)) (F := fun _ => 1) measurable_const
  rw [← hm, lintegral_one, h1] at h2
  simp only [mul_one] at h2
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => (hpos y).le] at h2
  exact ENNReal.ofReal_eq_one.1 h2.symm

/-- the cross payoff with a law of finite support is real analytic in the positions -/
theorem analyticOnNhd_payoff_empirical (ε : Coeff) {ν : PTwo V} (hν : ν.meas.support.Finite) :
    AnalyticOnNhd ℝ (fun X : Fin N → V => payoff ε (empirical X) ν) univ := by
  obtain ⟨J, _, b, y, hb, hb1, -, h⟩ := exists_weightedPoints_of_finite_support hν
  have h0 := inv_card_pos N
  have h1 := sum_inv_card N
  rw [funext fun X : Fin N → V => payoff_eq_tableValue h0 hb h1 hb1 (empirical_eq_weightedPoints X) h]
  exact (((contDiff_optimalTable_inner (V := V) ε h0 hb h1 hb1).2).comp (contDiff_id.prodMk contDiff_const)).analyticOnNhd

/-- the energy of labelled points is real analytic when the target has finite support -/
theorem analyticOnNhd_sinkhornDiv_empirical (ε : Coeff) {ν : PTwo V} (hν : ν.meas.support.Finite) :
    AnalyticOnNhd ℝ (fun X : Fin N → V => sinkhornDiv ε (empirical X) ν) univ := by
  have e : (fun X : Fin N → V => sinkhornDiv ε (empirical X) ν) = fun X : Fin N → V =>
      2⁻¹ * payoff ε (empirical X) (empirical X) + payoff ε ν ν / 2 - payoff ε (empirical X) ν := by
    funext X; unfold sinkhornDiv payoff; ring
  rw [e]
  exact ((analyticOnNhd_const.mul (analyticOnNhd_payoff_empirical_self ε)).add analyticOnNhd_const).sub
    (analyticOnNhd_payoff_empirical ε hν)

end SGF
