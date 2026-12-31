module
public import SinkhornGradientFlow.Independent.LooseLimits
public import SinkhornGradientFlow.Scales.CellOsc
import SinkhornGradientFlow.Scales.CellOrders
import SinkhornGradientFlow.Scales.EndOrders

/-! # N300, l. 13493: the cells of the optimal partition in the wider class

(sc:cellosc), (sc:thirds) and (sc:endorders). The optimal partitions of the approximating targets converge, so the weak inequalities pass to the
limit; the strict order of the cuts is a property of the partition itself. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section

namespace SGF.LimitText
open SGF.RankData

/-- the optimal partitions of the approximating targets -/
theorem Conv₁.exists_partitions {V : ℕ → ℝ → ℝ} {q : ℕ → PTwo ℝ} {U : ℝ → ℝ} {p : PTwo ℝ} (l : Conv₁ V q U p) {n : ℕ} (hn : 1 ≤ n) {z : ℕ → EReal}
    (hz : IsLloyd p.meas ⊥ ⊤ n z) : ∃ w : ℕ → ℕ → EReal, (∀ i, IsOptimalPartition (q i).meas ⊥ ⊤ n (w i)) ∧
      (∀ j ≤ n, Tendsto (fun i => w i j) atTop (𝓝 (z j))) ∧ ∀ j, 0 < j → j < n → Tendsto (fun i => realCut (w i) j) atTop (𝓝 (realCut z j)) := by
  have hp := l.conv.limit.potential
  choose w hw using fun i => (l.conv.loose i).potential.exists_isOptimalPartition (bot_lt_top (α := EReal)).le hn
  obtain ⟨z', hz'⟩ := hp.exists_isOptimalPartition (bot_lt_top (α := EReal)).le hn
  have k (j : ℕ) (hj : j ≤ n) : Tendsto (fun i => w i j) atTop (𝓝 (z j)) := by
    rw [← hp.lloyd_unique l.conv.limit.strictConvexOn (hp.optimal_isLloyd bot_lt_top hz') hz j hj]
    exact l.conv.tendsto_cuts tendsto_const_nhds tendsto_const_nhds bot_lt_top hn (.of_forall hw) hz' j hj
  refine ⟨w, hw, k, fun j h0 h1 => ?_⟩
  have e := hz.coe_toReal h0 h1
  exact (EReal.tendsto_toReal (a := z j) (by rw [← e]; exact EReal.coe_ne_top _) (by rw [← e]; exact EReal.coe_ne_bot _)).comp (k j h1.le)

/-- **l. 12819–12826, (sc:cellosc)**; for the targets of the text: `exists_cellosc` -/
theorem loose_cellosc {η : ℝ} (hη : 0 < η) : ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsLoose U p → ∀ n ≥ N₀, ∀ z : ℕ → EReal,
    IsLloyd p.meas ⊥ ⊤ n z → realCut z 1 ≤ mode U - 4 ∧ mode U + 4 ≤ realCut z (n - 1) ∧
    ∀ j, 0 < j → j + 1 < n → realCut z j < realCut z (j + 1) ∧ realCut z (j + 1) - realCut z j ≤ η ∧
      ∀ y ∈ Icc (realCut z j) (realCut z (j + 1)), (1 + |deriv U y|) * (realCut z (j + 1) - realCut z j) ≤ 50 := by
  obtain ⟨N₀, h3, H⟩ := exists_cellosc hη
  refine ⟨N₀, h3, fun U p h n hn z hz => ?_⟩
  obtain ⟨V, q, hV, l⟩ := exists_approx h
  obtain ⟨w, hw, -, hr⟩ := l.exists_partitions (by omega : 1 ≤ n) hz
  have key (i : ℕ) := H (V i) (q i) (hV i) n hn (w i) ((hV i).potential.optimal_isLloyd bot_lt_top (hw i))
  refine ⟨le_of_tendsto_of_tendsto' (hr 1 one_pos (by omega)) (l.tendsto_mode.sub_const 4) fun i => (key i).1,
    le_of_tendsto_of_tendsto' (l.tendsto_mode.add_const 4) (hr (n - 1) (by omega) (by omega)) fun i => (key i).2.1, fun j h0 h1 => ?_⟩
  have r1 := hr j h0 (by omega)
  have r2 := hr (j + 1) (by omega) h1
  have hlt := realCut_lt hz h0 h1
  refine ⟨hlt, le_of_tendsto' (r2.sub r1) fun i => ((key i).2.2 j h0 h1).2.1, fun y hy => ?_⟩
  have hc : Tendsto (fun i => max (realCut (w i) j) (min y (realCut (w i) (j + 1)))) atTop (𝓝 y) := by
    have := r1.max ((tendsto_const_nhds (x := y)).min r2)
    rwa [min_eq_left hy.2, max_eq_right hy.1] at this
  refine le_of_tendsto' (((l.tendsto_slope hc).abs.const_add 1).mul (r2.sub r1)) fun i => ((key i).2.2 j h0 h1).2.2 _ ⟨le_max_left _ _, ?_⟩
  exact max_le ((key i).2.2 j h0 h1).1.le (min_le_right _ _)

/-- **l. 12789–12792, (sc:thirds)**; for the targets of the text: `thirds` -/
theorem loose_thirds : ∃ C : ℝ, 1 ≤ C ∧ ∃ N₀ : ℕ, ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsLoose U p → ∀ n ≥ N₀, ∀ z : ℕ → EReal,
    IsOptimalPartition p.meas ⊥ ⊤ n z → ∀ j < n, C⁻¹ / n ≤ ∫ y in cell (z j) (z (j + 1)), lineDensity U y ^ (1 / 3 : ℝ) ∧
      ∫ y in cell (z j) (z (j + 1)), lineDensity U y ^ (1 / 3 : ℝ) ≤ C / n := by
  obtain ⟨C, hC, N₀, H⟩ := thirds
  refine ⟨C, hC, N₀, fun U p h n hn z hz j hj => ?_⟩
  obtain ⟨V, q, hV, l⟩ := exists_approx h
  obtain ⟨w, hw, hr, -⟩ := l.exists_partitions (by omega : 1 ≤ n) (h.potential.optimal_isLloyd bot_lt_top hz)
  have key (i : ℕ) := H (V i) (q i) (hV i) n hn (w i) (hw i) j hj
  have k := l.tendsto_cell_rpow (α := 1 / 3) (by norm_num) (hr j hj.le) (hr (j + 1) hj) (.of_forall fun i => (hw i).1.2.2 j hj) (hz.1.2.2 j hj)
  exact ⟨ge_of_tendsto' k fun i => (key i).1, le_of_tendsto' k fun i => (key i).2⟩

/-- **l. 12913–12918, (sc:endorders)**; for the targets of the text: `end_orders` -/
theorem loose_end_orders : ∃ C : ℝ, 1 ≤ C ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsLoose U p → ∀ n ≥ N₀, ∀ z : ℕ → EReal,
    IsOptimalPartition p.meas ⊥ ⊤ n z → ∀ y m : ℝ, (y = realCut z (n - 1) ∧ m = p.meas.real (Ioi y)) ∨ (y = realCut z 1 ∧ m = p.meas.real (Iio y)) →
      C⁻¹ * √(Real.log n) ≤ |deriv U y| ∧ |deriv U y| ≤ C * √(Real.log n) ∧
      C⁻¹ * (Real.log n ^ (3 / 2 : ℝ) / n ^ 3) ≤ lineDensity U y ∧ lineDensity U y ≤ C * (Real.log n ^ (3 / 2 : ℝ) / n ^ 3) ∧
      C⁻¹ * (Real.log n / n ^ 3) ≤ m ∧ m ≤ C * (Real.log n / n ^ 3) := by
  obtain ⟨C, hC, N₀, h3, H⟩ := end_orders
  refine ⟨C, hC, N₀, h3, fun U p h n hn z hz y m hy => ?_⟩
  obtain ⟨V, q, hV, l⟩ := exists_approx h
  obtain ⟨w, hw, -, hr⟩ := l.exists_partitions (by omega : 1 ≤ n) (h.potential.optimal_isLloyd bot_lt_top hz)
  have cR (r : PTwo ℝ) (x : ℝ) : r.meas.real (Ioi x) = r.meas.real (cell x ⊤) := by congr 1; ext t; simp [cell]
  have cL (r : PTwo ℝ) (x : ℝ) : r.meas.real (Iio x) = r.meas.real (cell ⊥ x) := by congr 1; ext t; simp [cell]
  obtain ⟨y', m', ly, lm, hy'⟩ : ∃ y' m' : ℕ → ℝ, Tendsto y' atTop (𝓝 y) ∧ Tendsto m' atTop (𝓝 m) ∧
      ∀ i, (y' i = realCut (w i) (n - 1) ∧ m' i = (q i).meas.real (Ioi (y' i))) ∨ (y' i = realCut (w i) 1 ∧ m' i = (q i).meas.real (Iio (y' i))) := by
    rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have k := hr (n - 1) (by omega) (by omega)
      refine ⟨_, _, k, ?_, fun i => .inl ⟨rfl, rfl⟩⟩
      simp only [cR]
      exact l.conv.tendsto_real_cell le_rfl ((continuous_coe_real_ereal.tendsto _).comp k) tendsto_const_nhds (.of_forall fun _ => le_top) le_top
    · have k := hr 1 (by omega) (by omega)
      refine ⟨_, _, k, ?_, fun i => .inr ⟨rfl, rfl⟩⟩
      simp only [cL]
      exact l.conv.tendsto_real_cell le_rfl tendsto_const_nhds ((continuous_coe_real_ereal.tendsto _).comp k) (.of_forall fun _ => bot_le) bot_le
  have key (i : ℕ) := H (V i) (q i) (hV i) n hn (w i) (hw i) (y' i) (m' i) (hy' i)
  have hs := (l.tendsto_slope ly).abs
  have hd := l.tendsto_density ly
  exact ⟨ge_of_tendsto' hs fun i => (key i).1, le_of_tendsto' hs fun i => (key i).2.1, ge_of_tendsto' hd fun i => (key i).2.2.1,
    le_of_tendsto' hd fun i => (key i).2.2.2.1, ge_of_tendsto' lm fun i => (key i).2.2.2.2.1, le_of_tendsto' lm fun i => (key i).2.2.2.2.2⟩

end SGF.LimitText
