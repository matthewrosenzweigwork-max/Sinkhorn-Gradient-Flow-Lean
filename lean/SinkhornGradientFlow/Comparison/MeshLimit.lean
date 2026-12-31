module
public import SinkhornGradientFlow.Comparison.MeshTimes
public import SinkhornGradientFlow.Comparison.BridgeLink
import Mathlib.Tactic

/-! # The limit of the mesh

Appendix A.2 of the manuscript: as the mesh gets finer the mesh kernels converge pointwise to the bridge kernel `K^D`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set unitInterval
open scoped ENNReal NNReal

namespace SGF

/-- Riemann sums with one arbitrary time in each cell -/
theorem tendsto_riemann {h : ℝ → ℝ} (hc : ContinuousOn h (Icc 0 1)) {T : ℕ → ℕ → ℝ} (hT : ∀ m, InCells (m + 1) (T m)) :
    Tendsto (fun m : ℕ => ∑ j ∈ Finset.range (m + 1), (1 / ((m + 1 : ℕ) : ℝ)) * h (T m j)) atTop (𝓝 (∫ τ in Icc (0 : ℝ) 1, h τ)) := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous hc
  rw [Metric.uniformContinuousOn_iff] at hu
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨η, hη, hu⟩ := hu (ε / 2) (by positivity)
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / η)
  refine ⟨m₀, fun m hm => ?_⟩
  set M : ℝ := ((m + 1 : ℕ) : ℝ) with hM
  have hM0 : 0 < M := by positivity
  have hMη : 1 / M < η := by
    rw [div_lt_iff₀ hM0, ← div_lt_iff₀' hη]
    refine hm₀.trans_le ?_
    rw [hM]; exact_mod_cast hm.trans (Nat.le_succ m)
  have hle (j : ℕ) : (j : ℝ) / M ≤ ((j + 1 : ℕ) : ℝ) / M := by gcongr; linarith
  have hsub (j : ℕ) (hj : j < m + 1) : Icc ((j : ℝ) / M) (((j + 1 : ℕ) : ℝ) / M) ⊆ Icc 0 1 := fun x hx => by
    have h1 : ((j + 1 : ℕ) : ℝ) / M ≤ 1 := by rw [div_le_one hM0, hM]; exact_mod_cast hj
    exact ⟨le_trans (by positivity) hx.1, hx.2.trans h1⟩
  have hii (j : ℕ) (hj : j < m + 1) : IntervalIntegrable h volume ((j : ℝ) / M) (((j + 1 : ℕ) : ℝ) / M) :=
    (hc.mono (by rw [uIcc_of_le (hle j)]; exact hsub j hj)).intervalIntegrable
  have hsumI := intervalIntegral.sum_integral_adjacent_intervals (f := h) (μ := volume) (a := fun j : ℕ => (j : ℝ) / M) (n := m + 1) hii
  have hI : ∫ τ in Icc (0 : ℝ) 1, h τ = ∑ j ∈ Finset.range (m + 1), ∫ τ in ((j : ℝ) / M)..(((j + 1 : ℕ) : ℝ) / M), h τ := by
    rw [hsumI, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simp only [Nat.cast_zero, zero_div]
    rw [← hM, div_self hM0.ne']
  rw [Real.dist_eq, hI, ← Finset.sum_sub_distrib]
  have hterm (j : ℕ) (hj : j ∈ Finset.range (m + 1)) :
      |1 / M * h (T m j) - ∫ τ in ((j : ℝ) / M)..(((j + 1 : ℕ) : ℝ) / M), h τ| ≤ ε / 2 * (1 / M) := by
    have hj' := Finset.mem_range.1 hj
    have hTj := hT m j hj'
    have hw : ((j + 1 : ℕ) : ℝ) / M - j / M = 1 / M := by push_cast; ring
    have e1 : 1 / M * h (T m j) = ∫ _τ in ((j : ℝ) / M)..(((j + 1 : ℕ) : ℝ) / M), h (T m j) := by
      rw [intervalIntegral.integral_const, hw, smul_eq_mul]
    rw [e1, ← intervalIntegral.integral_sub (_root_.intervalIntegrable_const) (hii j hj'), ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2) fun τ hτ => ?_).trans ?_
    · rw [uIoc_of_le (hle j)] at hτ
      have hTm : T m j ∈ Icc ((j : ℝ) / M) (((j + 1 : ℕ) : ℝ) / M) := ⟨hTj.1.le, by push_cast; exact hTj.2.le⟩
      have hτm : τ ∈ Icc ((j : ℝ) / M) (((j + 1 : ℕ) : ℝ) / M) := ⟨hτ.1.le, hτ.2⟩
      have hd : dist (T m j) τ < η := by
        rw [Real.dist_eq]
        refine lt_of_le_of_lt ?_ hMη
        rw [← hw, abs_le]; constructor <;> linarith [hTm.1, hTm.2, hτm.1, hτm.2]
      exact (hu _ (hsub j hj' hTm) _ (hsub j hj' hτm) hd).le
    · rw [hw, abs_of_pos (by positivity)]
  calc _ ≤ ∑ j ∈ Finset.range (m + 1), ε / 2 * (1 / M) := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    _ = ε / 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hM]; field_simp
    _ < ε := by linarith

/-- **the mesh kernels converge to the bridge kernel** -/
theorem tendsto_meshKernel {C : ℝ} {D : ℝ → ℝ → ℝ} (hD : IsBridgePotential C D) {T : ℕ → ℕ → ℝ} (hM : ∀ m, IsMesh (T m))
    (hT : ∀ m, InCells (m + 1) (T m)) (x y : ℝ) :
    Tendsto (fun m : ℕ => meshKernel (T m) (expWeight (1 / ((m + 1 : ℕ) : ℝ)) fun j => D (T m j)) (m + 1) x y) atTop
      (𝓝 (bridgeKernel D x y)) := by
  have hw (m j : ℕ) := (hD.isMeshPotential (hM m)).isMeshWeight (δ := 1 / ((m + 1 : ℕ) : ℝ)) (by positivity) j
  simp only [fun m => meshKernel_eq_bridge (hM m) (hw m) m x y]
  refine Tendsto.const_mul _ ?_
  refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp C)
    (fun m => ((continuous_bridgeWeight (hM m) (fun i => (hw m i).continuous) (m + 1) y).comp
      (Continuous.prodMk_right x)).aestronglyMeasurable) (integrable_const _) (fun m => .of_forall fun v => ?_)
    (.of_forall fun v => ?_)
  · refine (abs_prod_weight_le (hw m) _ _).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]; congr 1; field_simp
  · let g : ℝ → ℝ := fun τ => (1 - τ) * y + τ * x + v (projIcc 0 1 zero_le_one τ)
    let h : ℝ → ℝ := fun τ => D τ (g τ)
    have hg : Continuous g := by
      have : Continuous fun τ : ℝ => v (projIcc 0 1 zero_le_one τ) := v.continuous.comp continuous_projIcc
      fun_prop
    have hh : ContinuousOn h (Icc 0 1) :=
      hD.continuousOn.comp (continuous_id.prodMk hg).continuousOn fun τ hτ => ⟨hτ, mem_univ _⟩
    have hval : ∫ τ : I, D τ ((1 - (τ : ℝ)) * y + τ * x + v τ) = ∫ τ in Icc (0 : ℝ) 1, h τ := by
      rw [← integral_subtype measurableSet_Icc h]
      refine integral_congr_ae (.of_forall fun τ => ?_)
      simp only [h, g, projIcc_val]
    rw [hval]
    refine ((Real.continuous_exp.tendsto _).comp (tendsto_riemann hh hT)).congr fun m => ?_
    simp only [Function.comp, expWeight]
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [h, g]
    rw [projIcc_of_mem zero_le_one ⟨((hM m).mem i).1.le, ((hM m).mem i).2.le⟩]
    rfl

end SGF
