module
public import SinkhornGradientFlow.Cooling.MeasurableField

/-! # A perturbed characteristic with delayed positions (l. 10473–10479) -/

public section
open MeasureTheory TauCeti Filter Topology Set
open scoped NNReal
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.CoolStart
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem continuousOn_of_eq_add_integral {y G : ℝ → V} {T : ℝ} (hT : 0 ≤ T)
    (hy : ∀ t ∈ Icc 0 T, IntervalIntegrable G volume 0 t ∧ y t = y 0 + ∫ s in (0 : ℝ)..t, G s) : ContinuousOn y (Icc 0 T) := by
  have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := G) (a := 0) (b := T)
    (by rw [uIcc_of_le hT]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 (hy T ⟨hT, le_rfl⟩).1)
  rw [uIcc_of_le hT] at h1
  exact (continuousOn_const.add h1).congr fun t ht => (hy t ht).2

/-- the distance of a path with a perturbed field and delayed positions from a characteristic -/
theorem norm_sub_le_of_perturbed {v w : ℝ → V → V} {y z y' : ℝ → V} {T R δ κ : ℝ} {K : ℝ≥0} (hδ0 : 0 ≤ δ) (hκ0 : 0 ≤ κ)
    (hy : ∀ t ∈ Icc 0 T, IntervalIntegrable (fun s => w s (y' s)) volume 0 t ∧ y t = y 0 + ∫ s in (0 : ℝ)..t, w s (y' s))
    (hz : ∀ t ∈ Icc 0 T, IntervalIntegrable (fun s => v s (z s)) volume 0 t ∧ z t = z 0 + ∫ s in (0 : ℝ)..t, v s (z s))
    (h0 : y 0 = z 0) (hyR : ∀ s ∈ Icc 0 T, ‖y' s‖ ≤ R) (hzR : ∀ s ∈ Icc 0 T, ‖z s‖ ≤ R)
    (hK : ∀ s ∈ Icc 0 T, LipschitzOnWith K (v s) (Metric.closedBall 0 R))
    (hδ : ∀ s ∈ Icc 0 T, ‖w s (y' s) - v s (y' s)‖ ≤ δ) (hκ : ∀ s ∈ Icc 0 T, ‖y' s - y s‖ ≤ κ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖y t - z t‖ ≤ T * (δ + K * κ) * Real.exp (K * T) := by
  have hT := ht.1.trans ht.2
  have hu : ContinuousOn (fun s => ‖y s - z s‖) (Icc 0 T) :=
    ((continuousOn_of_eq_add_integral hT hy).sub (continuousOn_of_eq_add_integral hT hz)).norm
  have hKκ : 0 ≤ δ + K * κ := by positivity
  have key : ∀ s ∈ Icc 0 T, ‖y s - z s‖ ≤ T * (δ + K * κ) + K * ∫ r in (0 : ℝ)..s, ‖y r - z r‖ := by
    intro s hs
    have hui : IntervalIntegrable (fun r => ‖y r - z r‖) volume 0 s :=
      (hu.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)).intervalIntegrable
    have e : y s - z s = ∫ r in (0 : ℝ)..s, (w r (y' r) - v r (z r)) := by
      rw [intervalIntegral.integral_sub (hy s hs).1 (hz s hs).1, (hy s hs).2, (hz s hs).2, h0]; abel
    rw [e]
    calc _ ≤ ∫ r in (0 : ℝ)..s, ((δ + K * κ) + K * ‖y r - z r‖) := by
          refine intervalIntegral.norm_integral_le_of_norm_le hs.1 (ae_of_all _ fun r hr => ?_)
            (intervalIntegrable_const.add (hui.const_mul _))
          have hr' : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.trans hs.2⟩
          have h1 := (hK r hr').norm_sub_le (mem_closedBall_zero_iff.2 (hyR r hr')) (mem_closedBall_zero_iff.2 (hzR r hr'))
          have h2 : ‖y' r - z r‖ ≤ κ + ‖y r - z r‖ := (norm_sub_le_norm_sub_add_norm_sub _ (y r) _).trans (by gcongr; exact hκ r hr')
          have h3 := mul_le_mul_of_nonneg_left h2 K.coe_nonneg
          have h4 := norm_sub_le_norm_sub_add_norm_sub (w r (y' r)) (v r (y' r)) (v r (z r))
          linarith [hδ r hr']
      _ = s * (δ + K * κ) + K * ∫ r in (0 : ℝ)..s, ‖y r - z r‖ := by
          rw [intervalIntegral.integral_add intervalIntegrable_const (hui.const_mul _), intervalIntegral.integral_const,
            intervalIntegral.integral_const_mul, smul_eq_mul, sub_zero]
      _ ≤ _ := by gcongr; exact hs.2
  have h1 := le_mul_exp_of_le_add_mul_integral (φ := fun s => ‖y s - z s‖) (hu.integrableOn_compact isCompact_Icc) K.coe_nonneg
    ((ae_restrict_mem measurableSet_Icc).mono key) ht (key t ht)
  refine h1.trans ?_
  gcongr
  linarith [ht.2]

end SGF.CoolStart
