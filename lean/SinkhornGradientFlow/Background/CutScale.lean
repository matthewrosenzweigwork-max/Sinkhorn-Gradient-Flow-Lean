module
public import SinkhornGradientFlow.Background.CutData
public import SinkhornGradientFlow.Background.CutCount

/-! # The parameters of the array of Section 5.4 for small `a`

Manuscript, l. 6309-6348 and l. 7826-7845. The displacement `t`, the radius `r` and the products of powers of `a⁻¹`, `e^{C/a}` and
`e^{-c/a²}` tend to zero; for small `a` the displaced nodes stay bounded and the retained sites have mass at most `C (R + 1)^d`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N}

/-- the Gaussian factor wins against every power of `a⁻¹` and `e^{C/a}` -/
theorem tendsto_power_exp (κ C : ℝ) {c : ℝ} (hc : 0 < c) : Tendsto (fun a : ℝ => a⁻¹ ^ κ * Real.exp (C / a) * Real.exp (-(c / a ^ 2))) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => x ^ κ * Real.exp (-1 * x)) atTop (𝓝 0) := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero κ 1 one_pos
  refine squeeze_zero' ?_ ?_ (h1.comp tendsto_inv_nhdsGT_zero)
  · filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    positivity
  · filter_upwards [self_mem_nhdsWithin, tendsto_inv_nhdsGT_zero.eventually_ge_atTop ((C + 1) / c)] with a (ha : 0 < a) h2
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg (inv_pos.2 ha).le _)
    rw [div_le_iff₀ hc] at h2
    have h3 : C / a + -(c / a ^ 2) = (C - a⁻¹ * c) * a⁻¹ := by field_simp; ring
    rw [h3]
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_pos.2 ha).le

theorem eventually_small {ε : ℝ} (hε : 0 < ε) : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ a ≤ ε :=
  Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hε))

namespace Data

theorem t_rpow (a p : ℝ) : D.t a ^ p = Real.exp (-(p * D.b / a ^ 2)) := by
  rw [t, ← Real.exp_mul]; congr 1; ring

theorem r_eq (a : ℝ) : D.r a = Real.exp (-(D.L₁ * D.b / a ^ 2)) := D.t_rpow a _

theorem l_eq (a : ℝ) : D.l a = Real.exp (-(D.us ^ 2 / 2 / a ^ 2)) * Real.exp (-(D.B * D.b / a ^ 2)) := by
  rw [l, t_rpow]; congr 3; rw [div_div]

namespace OK
variable (hD : D.OK)
include hD

theorem L₁_pos : 0 < D.L₁ := by have := hD.L₁_gt; have : (0 : ℝ) ≤ D.J := Nat.cast_nonneg _; linarith
theorem B_pos : 0 < D.B := by have := hD.B_gt; have : (0 : ℝ) ≤ D.J := Nat.cast_nonneg _; linarith

/-- a power of `t` against powers of `a⁻¹` and `e^{C/a}` -/
theorem tendsto_t_rpow (κ C : ℝ) {p : ℝ} (hp : 0 < p) : Tendsto (fun a => a⁻¹ ^ κ * Real.exp (C / a) * D.t a ^ p) (𝓝[>] 0) (𝓝 0) := by
  simp_rw [t_rpow]; exact tendsto_power_exp κ C (mul_pos hp hD.b_pos)

theorem tendsto_t : Tendsto D.t (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun a => D.t_pos a⟩
  simpa using hD.tendsto_t_rpow 0 0 one_pos

/-- `r / a^n → 0` -/
theorem tendsto_r (κ : ℝ) : Tendsto (fun a => a⁻¹ ^ κ * D.r a) (𝓝[>] 0) (𝓝 0) := by
  simpa [r] using hD.tendsto_t_rpow κ 0 hD.L₁_pos

theorem r_le_id : ∀ᶠ a in 𝓝[>] (0 : ℝ), D.r a ≤ a := by
  filter_upwards [(hD.tendsto_r 1).eventually_le_const one_pos, self_mem_nhdsWithin] with a h (ha : 0 < a)
  rwa [Real.rpow_one, inv_mul_le_iff₀ ha, mul_one] at h

/-- the interpolation properties at `t = t(a)` -/
theorem interp_t : ∀ᶠ a in 𝓝[>] (0 : ℝ), IsTrigPoly D.𝓛 D.n₀ (D.C * (D.t a)⁻¹ ^ D.J) (D.P (D.t a)) ∧ ∀ i, ‖D.wt (D.t a) i - D.w i‖ ≤ D.C * D.t a ∧
    gradient (D.P (D.t a)) (D.wt (D.t a) i) = 0 ∧ ∀ v, iteratedFDeriv ℝ 2 (D.P (D.t a)) (D.wt (D.t a) i) ![v, v] ≤ -D.c * ‖v‖ ^ 2 :=
  hD.tendsto_t.eventually hD.interp

/-- one bound of the displaced nodes -/
theorem exists_node_bound : ∃ W : ℝ, 0 < W ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ k, ‖D.wt (D.t a) k‖ ≤ W := by
  have hC := hD.C_pos
  refine ⟨∑ k, ‖D.w k‖ + D.C, by positivity, ?_⟩
  filter_upwards [hD.interp_t, (tendsto_nhdsWithin_iff.1 hD.tendsto_t).1.eventually_le_const one_pos] with a h1 h2 k
  have h3 := (h1.2 k).1
  have h4 : ‖D.w k‖ ≤ ∑ k, ‖D.w k‖ := Finset.single_le_sum (f := fun k => ‖D.w k‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
  have h5 := norm_add_le (D.wt (D.t a) k - D.w k) (D.w k)
  rw [sub_add_cancel] at h5
  nlinarith

/-- all smallness conditions used below, with the bound `W` of the nodes -/
theorem exists_scale : ∃ W : ℝ, 0 < W ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ a ≤ 1 ∧ D.r a ≤ a ∧ D.t a ≤ 1 ∧ (∀ k, ‖D.wt (D.t a) k‖ ≤ W) ∧
    ∀ X, D.IsMotion a X → ∀ j, ‖X j‖ ≤ a := by
  obtain ⟨W, hW, h⟩ := hD.exists_node_bound
  refine ⟨W, hW, ?_⟩
  filter_upwards [h, hD.r_le_id, eventually_small one_pos, (tendsto_nhdsWithin_iff.1 hD.tendsto_t).1.eventually_le_const one_pos] with a h1 h2 h3 h4
  exact ⟨h3.1, h3.2, h2, h4, h1, fun X hX j => (hX.1 j).trans h2⟩

theorem mass_nonneg {a : ℝ} (ha : 0 ≤ a) (j : Fin N × D.𝓛) : 0 ≤ D.mass a j := Cut.mass_nonneg (fun k => (hD.cubature.pos k).le) ha j

/-- the retained sites have mass at most `C (R + 1)^d` -/
theorem exists_ret_mass : ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), (∑' j : D.ret a, D.mass a j.1) ≤ C * (D.R a + 1) ^ d := by
  obtain ⟨_, _⟩ := hD.isZLattice
  obtain ⟨W, hW, h⟩ := hD.exists_scale
  obtain ⟨C, hC, hm⟩ := Cut.mass_ball_le (𝓛 := D.𝓛) (fun k => (hD.cubature.pos k).le) hD.cubature.sum_one W
  refine ⟨C * (√d + 1) ^ d, by positivity, ?_⟩
  filter_upwards [h] with a ⟨ha, _, _, _, hw, _⟩
  have hR : 0 ≤ D.R a := (div_pos hD.B₀_pos ha).le
  have h1 := hm (D.wt (D.t a)) a 0 hw ha (fun j => by simpa using ha.le) 0 (√d * D.R a) (hD.finite_ret ha).toFinset (by positivity) fun j hj => by
    have := D.norm_pos0_le ((hD.finite_ret ha).mem_toFinset.1 hj)
    rw [abs_of_nonneg hR] at this
    simpa only [Pi.zero_apply, add_zero, sub_zero, Data.pos0_eq] using this
  rw [tsum_subtype (D.ret a) fun j => D.mass a j, tsum_eq_sum (s := (hD.finite_ret ha).toFinset)
    (fun j hj => indicator_of_notMem (fun h => hj ((hD.finite_ret ha).mem_toFinset.2 h)) _)]
  calc _ = ∑ j ∈ (hD.finite_ret ha).toFinset, Cut.mass D.𝓛 D.om a j :=
        Finset.sum_congr rfl fun j hj => indicator_of_mem ((hD.finite_ret ha).mem_toFinset.1 hj) _
    _ ≤ C * (√d * D.R a + a) ^ d := h1
    _ ≤ C * ((√d + 1) * (D.R a + 1)) ^ d := by gcongr; nlinarith [Real.sqrt_nonneg d]
    _ = _ := by rw [mul_pow]; ring
end OK
end Data
end SGF.Arr
