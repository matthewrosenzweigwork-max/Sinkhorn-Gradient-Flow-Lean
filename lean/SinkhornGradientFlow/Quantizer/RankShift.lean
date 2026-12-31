module
public import SinkhornGradientFlow.Quantizer.Coordinate
import SinkhornGradientFlow.Functional.Moments

/-! # The shifts `F`, `F₋` along the moving cuts

Manuscript, (sc:gdef), lines 12589–12596: `F` and `F₋` move a cut of a partition between two exterior cuts to its
neighbours. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF

theorem rankOf_mem (p : PTwo ℝ) (x : EReal) : rankOf p.meas x ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩

theorem IsRankTarget.strictConvexOn {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsRankTarget U p) : StrictConvexOn ℝ univ U :=
  (HessianGE.strongConvexOn h.contDiff h.ge).strictConvexOn (by norm_num)

namespace RankData
variable {S : RankData} (hS : S.Valid)
include hS

namespace Valid

theorem hp : HasPotential S.p S.U := hS.target.potential
theorem hU : StrictConvexOn ℝ univ S.U := hS.target.strictConvexOn

theorem lloyd : IsLloyd S.p.meas ⊥ ⊤ S.n S.z := hS.hp.optimal_isLloyd bot_lt_top hS.coordinate.cuts

theorem ginv_g {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : S.ginv (S.g s) = s := hS.coordinate.strictMonoOn.injOn.leftInvOn_invFunOn hs

theorem g_ginv {r : ℝ} (hr : r ∈ Icc (0 : ℝ) S.n) : S.ginv r ∈ Icc (0 : ℝ) 1 ∧ S.g (S.ginv r) = r := by
  have h : r ∈ S.g '' Icc 0 1 := by
    refine intermediate_value_Icc zero_le_one hS.coordinate.continuousOn ?_
    rwa [hS.coordinate.zero, hS.coordinate.one]
  exact ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩

theorem g_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : S.g s ∈ Icc (0 : ℝ) S.n := by
  have h := hS.coordinate.strictMonoOn.monotoneOn
  exact ⟨by rw [← hS.coordinate.zero]; exact h (left_mem_Icc.2 zero_le_one) hs hs.1, by rw [← hS.coordinate.one]; exact h hs (right_mem_Icc.2 zero_le_one) hs.2⟩

theorem ginv_strictMonoOn : StrictMonoOn S.ginv (Icc 0 S.n) := fun r hr r' hr' h => by
  obtain ⟨h1, h2⟩ := hS.g_ginv hr
  obtain ⟨h3, h4⟩ := hS.g_ginv hr'
  rw [← hS.coordinate.strictMonoOn.lt_iff_lt h1 h3, h2, h4]; exact h

theorem ginv_continuousOn : ContinuousOn S.ginv (Icc 0 S.n) := by
  obtain ⟨ψ, h1, -, h3, -⟩ := exists_extended_inverse hS.coordinate.continuousOn hS.coordinate.strictMonoOn
  refine h1.continuousOn.congr fun r hr => ?_
  obtain ⟨h4, h5⟩ := hS.g_ginv hr
  rw [← h3 _ h4, h5]

theorem n_pos : (0 : ℝ) < S.n := by have := hS.three_le; exact_mod_cast (by omega : 0 < S.n)

/-- **the moving partitions in terms of `g`**: `ξ θ` is the partition with exterior cuts `a`, `b(a)`, preceded by `-∞` and followed by `∞` -/
theorem exists_chain : ∃ ξ : ℝ → ℕ → EReal,
    (∀ θ ∈ Icc (0 : ℝ) 1, IsLloyd S.p.meas (ξ θ 0) (ξ θ (S.n - 1)) (S.n - 1) (ξ θ)) ∧
    (∀ j ≤ S.n - 1, ξ 0 j = S.z j ∧ ξ 1 j = S.z (j + 1) ∧ StrictMonoOn (fun θ => rankOf S.p.meas (ξ θ j)) (Icc 0 1)) ∧
    (∀ θ ∈ Icc (0 : ℝ) 1, ∀ j ≤ S.n - 1, S.g (rankOf S.p.meas (ξ θ j)) = j + θ) ∧
    ∀ θ ∈ Ioo (0 : ℝ) 1, ∃ a b : ℝ, ξ θ 0 = a ∧ ξ θ (S.n - 1) = b ∧ (a : EReal) < S.z 1 ∧ S.z (S.n - 1) < b ∧ residMin S.p.meas (S.n - 1) a b = 0 := by
  have h3 := hS.three_le
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ S.n by omega)
  have hN2 : 2 ≤ N := by omega
  have hN' : S.n - 1 = N := by omega
  have hl := hS.lloyd
  rw [hN] at hl
  obtain ⟨ξ, h1, h2, h4⟩ := hS.hp.exists_moving_cuts hS.hU hN2 hl
  rw [hN']
  refine ⟨ξ, fun θ hθ => (h2 θ hθ).1, fun j hj => ⟨(h1 j hj).1, (h1 j hj).2.1, (h1 j hj).2.2.2⟩, fun θ hθ j hj => ?_, h4⟩
  have r0 : 0 < rankOf S.p.meas (S.z 1) := by
    rw [← rankOf_bot S.p.meas]; exact hS.hp.strictMono_rankOf (hl.1 ▸ hl.2.2.1 0 (by omega))
  -- interior values of the parameter
  have key : ∀ θ ∈ Ioo (0 : ℝ) 1, S.g (rankOf S.p.meas (ξ θ j)) = j + θ := fun θ hθ => by
    obtain ⟨a, b, ea, eb, ha, hb, h0⟩ := h4 θ hθ
    obtain ⟨hL, hr⟩ := h2 θ (Ioo_subset_Icc_self hθ)
    have hlt : (a : EReal) < b := ha.trans_le ((show S.z 1 ≤ S.z N by
      have e1 := (hl.coe_toReal one_pos (by omega)).symm
      have e2 := (hl.coe_toReal (by omega : 0 < N) (by omega)).symm
      rw [e1, e2]; exact EReal.coe_le_coe_iff.2 (hS.hp.cuts_lt hS.hU hN2 hl e1 e2).le).trans hb.le)
    rw [ea, eb] at hL
    rw [ea] at hr
    obtain ⟨k1, k2⟩ := hS.hp.least_of_residMin_eq_zero hS.hU hN2 hl ha hb ((hS.hp.isLloyd_iff hS.hU hlt (by omega)).1 hL) h0
    have := hS.coordinate.moving a b (ξ θ) ha (by rw [hN']; exact hb.le) (by rw [hN]; exact k1) (by rw [hN', hN]; exact k2) j (by omega)
    refine this.trans ?_
    rw [← rankOf_coe]
    change (j : ℝ) + rankOf S.p.meas a / rankOf S.p.meas (S.z 1) = j + θ
    rw [hr, mul_div_cancel_right₀ _ r0.ne']
  have hc : ContinuousOn (fun θ => S.g (rankOf S.p.meas (ξ θ j))) (Icc 0 1) := by
    refine hS.coordinate.continuousOn.comp (h1 j hj).2.2.1 fun θ _ => ?_
    exact ⟨measureReal_nonneg, measureReal_le_one⟩
  have hc2 : ContinuousOn (fun θ : ℝ => (j : ℝ) + θ) (Icc 0 1) := by fun_prop
  have := (show EqOn (fun θ => S.g (rankOf S.p.meas (ξ θ j))) (fun θ : ℝ => (j : ℝ) + θ) (Ioo 0 1) from key).of_subset_closure hc hc2
    Ioo_subset_Icc_self (by rw [closure_Ioo (by norm_num)])
  exact this hθ

theorem cut_eq {j : ℕ} (hj : j ≤ S.n) : S.cut j = rankOf S.p.meas (S.z j) := by
  have h3 := hS.three_le
  obtain ⟨ξ, -, h1, h2, -⟩ := hS.exists_chain
  have hmem (x : EReal) : rankOf S.p.meas x ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  rw [RankData.cut]
  rcases Nat.lt_or_ge (S.n - 1) j with h | h
  · obtain rfl : j = S.n := by omega
    have := h2 1 (right_mem_Icc.2 zero_le_one) (S.n - 1) le_rfl
    rw [(h1 _ le_rfl).2.1, Nat.sub_add_cancel (by omega), Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel] at this
    rw [← this, hS.ginv_g (hmem _)]
  · have := h2 0 (left_mem_Icc.2 zero_le_one) j h
    rw [(h1 _ h).1, add_zero] at this
    rw [← this, hS.ginv_g (hmem _)]

theorem F_eq {ξ : ℕ → EReal} {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (h : ∀ j ≤ S.n - 1, S.g (rankOf S.p.meas (ξ j)) = j + θ) {j : ℕ} (hj : j < S.n - 1) :
    S.F (rankOf S.p.meas (ξ j)) = rankOf S.p.meas (ξ (j + 1)) := by
  have h1 := h (j + 1) (by omega)
  push_cast at h1
  have h2 : (j : ℝ) + 1 + θ ≤ S.n := by
    have : ((j + 2 : ℕ) : ℝ) ≤ S.n := by exact_mod_cast (by omega : j + 2 ≤ S.n)
    push_cast at this; linarith [hθ.2]
  rw [RankData.F, h j hj.le, min_eq_right (by linarith), show (j : ℝ) + θ + 1 = j + 1 + θ by ring, ← h1, hS.ginv_g (rankOf_mem _ _)]

theorem Fm_eq {ξ : ℕ → EReal} {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (h : ∀ j ≤ S.n - 1, S.g (rankOf S.p.meas (ξ j)) = j + θ) {j : ℕ} (hj : j < S.n - 1) :
    S.Fm (rankOf S.p.meas (ξ (j + 1))) = rankOf S.p.meas (ξ j) := by
  have h1 := h j hj.le
  rw [RankData.Fm, h (j + 1) (by omega), max_eq_right (by push_cast; linarith [hθ.1, Nat.cast_nonneg (α := ℝ) j]),
    show ((j + 1 : ℕ) : ℝ) + θ - 1 = j + θ by push_cast; ring, ← h1, hS.ginv_g (rankOf_mem _ _)]

theorem ginv_n : S.ginv S.n = 1 := by rw [← hS.coordinate.one, hS.ginv_g (right_mem_Icc.2 zero_le_one)]
theorem ginv_zero : S.ginv 0 = 0 := by simpa only [hS.coordinate.zero] using hS.ginv_g (left_mem_Icc.2 zero_le_one)

theorem cut_mem {j : ℕ} (hj : j ≤ S.n) : S.cut j ∈ Icc (0 : ℝ) 1 := by rw [hS.cut_eq hj]; exact ⟨measureReal_nonneg, measureReal_le_one⟩

theorem g_cut {j : ℕ} (hj : j ≤ S.n) : S.g (S.cut j) = j := (hS.g_ginv ⟨Nat.cast_nonneg j, by exact_mod_cast hj⟩).2

theorem cut_lt {i j : ℕ} (hij : i < j) (hj : j ≤ S.n) : S.cut i < S.cut j := by
  rw [← hS.coordinate.strictMonoOn.lt_iff_lt (hS.cut_mem (by omega)) (hS.cut_mem hj), hS.g_cut (by omega), hS.g_cut hj]
  exact_mod_cast hij

theorem cut_zero : S.cut 0 = 0 := by rw [RankData.cut, Nat.cast_zero, hS.ginv_zero]
theorem cut_n : S.cut S.n = 1 := hS.ginv_n

/-- `F` in terms of the coordinate -/
theorem g_F {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : S.F s ∈ Icc (0 : ℝ) 1 ∧ S.g (S.F s) = min (S.n : ℝ) (S.g s + 1) :=
  hS.g_ginv ⟨le_min hS.n_pos.le (by linarith [(hS.g_mem hs).1]), min_le_left _ _⟩

theorem g_Fm {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : S.Fm s ∈ Icc (0 : ℝ) 1 ∧ S.g (S.Fm s) = max 0 (S.g s - 1) :=
  hS.g_ginv ⟨le_max_left _ _, max_le hS.n_pos.le (by linarith [(hS.g_mem hs).2])⟩

theorem F_monotoneOn : MonotoneOn S.F (Icc 0 1) := fun s hs t ht h => by
  rw [← hS.coordinate.strictMonoOn.le_iff_le (hS.g_F hs).1 (hS.g_F ht).1, (hS.g_F hs).2, (hS.g_F ht).2]
  exact min_le_min le_rfl (add_le_add_left (hS.coordinate.strictMonoOn.monotoneOn hs ht h) 1)

theorem Fm_monotoneOn : MonotoneOn S.Fm (Icc 0 1) := fun s hs t ht h => by
  rw [← hS.coordinate.strictMonoOn.le_iff_le (hS.g_Fm hs).1 (hS.g_Fm ht).1, (hS.g_Fm hs).2, (hS.g_Fm ht).2]
  exact max_le_max le_rfl (sub_le_sub_right (hS.coordinate.strictMonoOn.monotoneOn hs ht h) 1)

theorem F_continuousOn : ContinuousOn S.F (Icc 0 1) := by
  refine hS.ginv_continuousOn.comp (continuousOn_const.inf (hS.coordinate.continuousOn.add continuousOn_const)) fun s hs => ?_
  exact ⟨le_min hS.n_pos.le (by linarith [(hS.g_mem hs).1]), min_le_left _ _⟩

theorem Fm_continuousOn : ContinuousOn S.Fm (Icc 0 1) := by
  refine hS.ginv_continuousOn.comp (continuousOn_const.sup (hS.coordinate.continuousOn.sub continuousOn_const)) fun s hs => ?_
  exact ⟨le_max_left _ _, max_le hS.n_pos.le (by linarith [(hS.g_mem hs).2])⟩

theorem lt_F {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) : s < S.F s := by
  have hs' := Ico_subset_Icc_self hs
  rw [← hS.coordinate.strictMonoOn.lt_iff_lt hs' (hS.g_F hs').1, (hS.g_F hs').2]
  refine lt_min ?_ (by linarith)
  rw [← hS.coordinate.one]; exact hS.coordinate.strictMonoOn hs' (right_mem_Icc.2 zero_le_one) hs.2

theorem Fm_lt {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : S.Fm s < s := by
  have hs' := Ioc_subset_Icc_self hs
  rw [← hS.coordinate.strictMonoOn.lt_iff_lt (hS.g_Fm hs').1 hs', (hS.g_Fm hs').2]
  refine max_lt ?_ (by linarith)
  rw [← hS.coordinate.zero]; exact hS.coordinate.strictMonoOn (left_mem_Icc.2 zero_le_one) hs' hs.1

theorem F_cut {j : ℕ} (hj : j < S.n) : S.F (S.cut j) = S.cut (j + 1) := by
  have h : ((j + 1 : ℕ) : ℝ) ≤ S.n := by exact_mod_cast hj
  rw [RankData.F, hS.g_cut hj.le, RankData.cut, min_eq_right (by push_cast at h; exact h)]; push_cast; rfl

theorem Fm_cut {j : ℕ} (hj : j < S.n) : S.Fm (S.cut (j + 1)) = S.cut j := by
  rw [RankData.Fm, hS.g_cut (by omega), RankData.cut, max_eq_right (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])]; push_cast; rw [add_sub_cancel_right]

theorem F_eq_one {s : ℝ} (hs : S.cut (S.n - 1) ≤ s) (h1 : s ≤ 1) : S.F s = 1 := by
  have h3 := hS.three_le
  have h0 := hS.cut_mem (j := S.n - 1) (by omega)
  have := hS.coordinate.strictMonoOn.monotoneOn h0 ⟨h0.1.trans hs, h1⟩ hs
  rw [hS.g_cut (by omega), Nat.cast_sub (by omega), Nat.cast_one] at this
  rw [RankData.F, min_eq_left (by linarith), hS.ginv_n]

theorem Fm_eq_zero {s : ℝ} (hs : s ≤ S.cut 1) (h0 : 0 ≤ s) : S.Fm s = 0 := by
  have h3 := hS.three_le
  have h1 := hS.cut_mem (j := 1) (by omega)
  have := hS.coordinate.strictMonoOn.monotoneOn ⟨h0, hs.trans h1.2⟩ h1 hs
  rw [hS.g_cut (by omega), Nat.cast_one] at this
  rw [RankData.Fm, max_eq_left (by linarith), hS.ginv_zero]

/-- `F₋` inverts `F` below the last cut -/
theorem Fm_F {s : ℝ} (hs : 0 ≤ s) (h1 : s ≤ S.cut (S.n - 1)) : S.Fm (S.F s) = s := by
  have h3 := hS.three_le
  have h0 := hS.cut_mem (j := S.n - 1) (by omega)
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs, h1.trans h0.2⟩
  have := hS.coordinate.strictMonoOn.monotoneOn hs' h0 h1
  rw [hS.g_cut (by omega), Nat.cast_sub (by omega), Nat.cast_one] at this
  rw [RankData.Fm, (hS.g_F hs').2, min_eq_right (by linarith), add_sub_cancel_right, max_eq_right (hS.g_mem hs').1, hS.ginv_g hs']

theorem F_Fm {s : ℝ} (hs : S.cut 1 ≤ s) (h1 : s ≤ 1) : S.F (S.Fm s) = s := by
  have h3 := hS.three_le
  have h0 := hS.cut_mem (j := 1) (by omega)
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨h0.1.trans hs, h1⟩
  have := hS.coordinate.strictMonoOn.monotoneOn h0 hs' hs
  rw [hS.g_cut (by omega), Nat.cast_one] at this
  rw [RankData.F, (hS.g_Fm hs').2, max_eq_right (by linarith), sub_add_cancel, min_eq_right (hS.g_mem hs').2, hS.ginv_g hs']

/-- every rank below one belongs to a moving partition -/
theorem exists_param {ξ : ℝ → ℕ → EReal} (h : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ j ≤ S.n - 1, S.g (rankOf S.p.meas (ξ θ j)) = j + θ) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    ∃ θ ∈ Ico (0 : ℝ) 1, ∃ j ≤ S.n - 1, s = rankOf S.p.meas (ξ θ j) ∧ S.g s = j + θ := by
  have hs' := Ico_subset_Icc_self hs
  have h0 := (hS.g_mem hs').1
  have hlt : S.g s < S.n := by rw [← hS.coordinate.one]; exact hS.coordinate.strictMonoOn hs' (right_mem_Icc.2 zero_le_one) hs.2
  have hj : ⌊S.g s⌋₊ < S.n := (Nat.floor_lt h0).2 hlt
  have e : ((⌊S.g s⌋₊ : ℕ) : ℝ) + (S.g s - ⌊S.g s⌋₊) = S.g s := by ring
  have hθ : S.g s - ⌊S.g s⌋₊ ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.2 (Nat.floor_le h0), by linarith [Nat.lt_floor_add_one (S.g s)]⟩
  refine ⟨_, hθ, ⌊S.g s⌋₊, by omega, ?_, e.symm⟩
  refine hS.coordinate.strictMonoOn.injOn hs' ⟨measureReal_nonneg, measureReal_le_one⟩ ?_
  rw [h _ (Ico_subset_Icc_self hθ) _ (by omega), e]

end Valid
end RankData
end SGF
