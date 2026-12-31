module
public import SinkhornGradientFlow.Independent.LooseCuts
import SinkhornGradientFlow.Independent.UniformLimits
import SinkhornGradientFlow.Quantizer.Balanced
import Mathlib.NumberTheory.Real.Irrational

/-! # N300: the inverse coordinate converges with the target (manuscript, l. 13531–13541)

At `j + θ` the inverse coordinate is the rank of a moving cut, which converges; monotonicity gives uniform convergence. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section

namespace SGF.LimitText
open SGF.RankData

section coordinate
variable {S : RankData} (hg : IsRankCoordinate S.p.meas S.n S.z S.g)
include hg

theorem ginv_g' {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : S.ginv (S.g s) = s := hg.strictMonoOn.injOn.leftInvOn_invFunOn hs

theorem g_ginv' {r : ℝ} (hr : r ∈ Icc (0 : ℝ) S.n) : S.ginv r ∈ Icc (0 : ℝ) 1 ∧ S.g (S.ginv r) = r := by
  have h : r ∈ S.g '' Icc 0 1 := by
    refine intermediate_value_Icc zero_le_one hg.continuousOn ?_
    rwa [hg.zero, hg.one]
  exact ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩

theorem g_mem' {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : S.g s ∈ Icc (0 : ℝ) S.n := by
  have h := hg.strictMonoOn.monotoneOn
  exact ⟨by rw [← hg.zero]; exact h (left_mem_Icc.2 zero_le_one) hs hs.1, by rw [← hg.one]; exact h hs (right_mem_Icc.2 zero_le_one) hs.2⟩

theorem ginv_strictMonoOn' : StrictMonoOn S.ginv (Icc 0 S.n) := fun r hr r' hr' h => by
  obtain ⟨h1, h2⟩ := g_ginv' hg hr
  obtain ⟨h3, h4⟩ := g_ginv' hg hr'
  rw [← hg.strictMonoOn.lt_iff_lt h1 h3, h2, h4]; exact h

theorem ginv_continuousOn' : ContinuousOn S.ginv (Icc 0 S.n) := by
  obtain ⟨ψ, h1, -, h3, -⟩ := exists_extended_inverse hg.continuousOn hg.strictMonoOn
  refine h1.continuousOn.congr fun r hr => ?_
  obtain ⟨h4, h5⟩ := g_ginv' hg hr
  rw [← h3 _ h4, h5]

theorem ginv_zero' : S.ginv 0 = 0 := by simpa only [hg.zero] using ginv_g' hg (left_mem_Icc.2 zero_le_one)
theorem ginv_n' : S.ginv S.n = 1 := by rw [← hg.one, ginv_g' hg (right_mem_Icc.2 zero_le_one)]

/-- the moving cuts for one parameter -/
theorem exists_moving {U : ℝ → ℝ} (hU : IsLoose U S.p) (hn : 3 ≤ S.n) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    ∃ (a b : ℝ) (x : ℕ → EReal), a = S.p.meas.quantile (θ * rankOf S.p.meas (S.z 1)) ∧
      IsLeast {b' : ℝ | S.z (S.n - 1) ≤ b' ∧ ∃ x, ResidualsHold S.p.meas S.n a b' x} b ∧ a < b ∧ IsOptimalPartition S.p.meas a b (S.n - 1) x ∧
      ∀ j ≤ S.n - 1, S.ginv (j + θ) = rankOf S.p.meas (x j) := by
  obtain ⟨N, hN'⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ S.n by omega)
  have hN : 2 ≤ N := by omega
  have hp := hU.potential
  have hc := hU.strictConvexOn
  have hz := hg.cuts
  have mv := hg.moving
  have gg := fun s hs => ginv_g' hg (s := s) hs
  rw [hN'] at hz mv ⊢
  simp only [Nat.add_sub_cancel] at *
  have hl := hp.optimal_isLloyd bot_lt_top hz
  obtain ⟨ξ, -, h2, h3⟩ := hp.exists_moving_cuts hc hN hl
  obtain ⟨a, b, e1, e2, h4, h5, h6⟩ := h3 θ hθ
  obtain ⟨h7, h8⟩ := h2 θ (Ioo_subset_Icc_self hθ)
  rw [e1] at h7 h8
  rw [e2] at h7
  have hab : (a : EReal) < b := by
    obtain ⟨c, hc1, hc2⟩ : ∃ c : ℝ, S.z 1 = c ∧ True := ⟨_, (hl.coe_toReal one_pos (by omega)).symm, trivial⟩
    obtain ⟨d, hd1, hd2⟩ : ∃ d : ℝ, S.z N = d ∧ True := ⟨_, (hl.coe_toReal (by omega : 0 < N) (by omega)).symm, trivial⟩
    have := hp.cuts_lt hc hN hl hc1 hd1
    rw [hc1] at h4; rw [hd1] at h5
    exact h4.trans ((EReal.coe_lt_coe_iff.2 this).trans h5)
  have hx := hp.optCuts_optimal hab.le (by omega : 1 ≤ N)
  obtain ⟨k1, k2⟩ := hp.least_of_residMin_eq_zero hc hN hl h4 h5 hx h6
  have r0 := (rankOf_first_mem hp (by omega : 3 ≤ N + 1) hz).1
  refine ⟨a, b, optCuts S.p.meas N a b, ?_, ⟨⟨h5.le, _, k1⟩, fun b' ⟨hb1, x', hb2⟩ => k2 b' x' hb1 hb2⟩, EReal.coe_lt_coe_iff.1 hab, hx, fun j hj => ?_⟩
  · rw [← h8, hp.quantile_rankOf]
  · have k3 := mv a b _ h4 h5.le k1 k2 j hj
    rw [← rankOf_coe, h8] at k3
    have k4 : S.g (rankOf S.p.meas (optCuts S.p.meas N a b j)) = j + θ := by
      refine k3.trans ?_
      rw [show S.p.meas.real {y : ℝ | (y : EReal) ≤ S.z 1} = rankOf S.p.meas (S.z 1) from rfl, mul_div_cancel_right₀ _ r0.ne']
    rw [← k4, gg _ (rankOf_mem _ _)]

end coordinate

variable {D : ℕ → RankData} {D₀ : RankData}

theorem tendsto_ginv_noninteger (hU : Conv (fun i => (D i).U) (fun i => (D i).p) D₀.U D₀.p) (hn : 3 ≤ D₀.n) (hs : ∀ i, (D i).n = D₀.n)
    (hg : ∀ i, IsRankCoordinate (D i).p.meas (D i).n (D i).z (D i).g) (hg₀ : IsRankCoordinate D₀.p.meas D₀.n D₀.z D₀.g) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    {j : ℕ} (hj : j < D₀.n) : Tendsto (fun i => (D i).ginv (j + θ)) atTop (𝓝 (D₀.ginv (j + θ))) := by
  obtain ⟨a₀, b₀, x₀, a1, b1, c1, d1, e1⟩ := exists_moving hg₀ hU.limit hn hθ
  choose a b x a2 b2 c2 d2 e2 using fun i => exists_moving (hg i) (hU.loose i) (by rw [hs i]; exact hn) hθ
  have hz (i : ℕ) := (hg i).cuts
  simp only [hs] at hz a2 b2 d2 e2
  obtain ⟨la, -, -, lb⟩ := second_end_converge hU hn hz hg₀.cuts hθ a2 a1 b2 b1
  have lx := hU.tendsto_cuts ((continuous_coe_real_ereal.tendsto a₀).comp la) ((continuous_coe_real_ereal.tendsto b₀).comp lb) (EReal.coe_lt_coe_iff.2 c1)
    (by omega : 1 ≤ D₀.n - 1) (.of_forall d2) d1 j (by omega)
  rw [e1 j (by omega)]
  exact (hU.tendsto_rankOf le_rfl lx).congr fun i => (e2 i j (by omega)).symm

/-- **l. 13531–13541**: `(g⁽ⁱ⁾)⁻¹ → g⁻¹` uniformly -/
theorem tendstoUniformlyOn_ginv (hU : Conv (fun i => (D i).U) (fun i => (D i).p) D₀.U D₀.p) (hn : 3 ≤ D₀.n) (hs : ∀ i, (D i).n = D₀.n)
    (hg : ∀ i, IsRankCoordinate (D i).p.meas (D i).n (D i).z (D i).g) (hg₀ : IsRankCoordinate D₀.p.meas D₀.n D₀.z D₀.g) :
    TendstoUniformlyOn (fun i => (D i).ginv) D₀.ginv atTop (Icc 0 D₀.n) := by
  refine tendstoUniformlyOn_of_monotoneOn (.of_forall fun i => ?_) (ginv_continuousOn' hg₀) (fun x y hx hxy hy => ?_) ?_ ?_
  · have := (ginv_strictMonoOn' (hg i)).monotoneOn
    rwa [hs i] at this
  · obtain ⟨d, hd, h1, h2⟩ := exists_irrational_btwn hxy
    refine ⟨d, ⟨h1, h2⟩, ?_⟩
    have d0 : 0 ≤ d := by linarith
    have hj : ⌊d⌋₊ < D₀.n := (Nat.floor_lt d0).2 (by linarith)
    have f1 := Nat.floor_le d0
    have f2 := Nat.lt_floor_add_one d
    have f3 : (⌊d⌋₊ : ℝ) ≠ d := fun h => hd ⟨⌊d⌋₊, by push_cast; exact h⟩
    have := tendsto_ginv_noninteger hU hn hs hg hg₀ (θ := d - ⌊d⌋₊) ⟨by linarith [lt_of_le_of_ne f1 f3], by linarith⟩ hj
    simpa only [add_sub_cancel] using this
  · simp only [ginv_zero' hg₀, ginv_zero' (hg _)]; exact tendsto_const_nhds
  · rw [ginv_n' hg₀]
    refine tendsto_const_nhds.congr fun i => ?_
    rw [← hs i, ginv_n' (hg i)]

end SGF.LimitText
