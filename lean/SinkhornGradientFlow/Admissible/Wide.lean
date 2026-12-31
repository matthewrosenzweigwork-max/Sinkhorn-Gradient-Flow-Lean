module
public import SinkhornGradientFlow.Admissible.UnitIntervals
public import SinkhornGradientFlow.Admissible.Reflect

/-! # The self factor on wide intervals, for steps larger than one half

Manuscript, Appendix B, lines 13663–13692: (sc:wideb). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

theorem big_reflect_pair {Q : RankData → Prop} (hQ : ∀ᶠ S in big, Q S) : ∀ᶠ S in big, S.Valid ∧ ∃ S', S'.Valid ∧ S.IsReflection S' ∧ Q S' := by
  filter_upwards [big_valid, big_reflect hQ] with S hS h
  obtain ⟨S', hS', hr⟩ := hS.exists_reflection
  exact ⟨hS, S', hS', hr, h S' hS' hr⟩

/-- lines 13668–13683: the clipped target position grows at most linearly along the chain -/
theorem exists_chain {R₀ : ℝ} (hR : 0 < R₀) {P₂ : ℕ} (hP : 2 ≤ P₂) : ∃ A : ℝ, 0 < A ∧ ∀ᶠ S in big, ∀ (q : Measure ℝ) [IsProbabilityMeasure q],
    S.TestHigh R₀ P₂ q → ∀ x z s t, IsRank q x s → IsRank q z t → x ≤ z → S.pos t - S.pos s ≤ A / R₀ * (S.τ * (z - x)) + A * S.len t := by
  have c1 := one_le_cellConst
  refine ⟨((3 : ℕ) + 1) * cellConst ^ (3 + 1), by positivity, ?_⟩
  set A := ((3 : ℕ) + 1) * cellConst ^ (3 + 1)
  have hA : 0 < A := by positivity
  filter_upwards [big_cells, near_high hR hP, eventually_L (eventually_ge_atTop R₀⁻¹)] with S hc hn hL q _ hq
  obtain ⟨hS, hc⟩ := hc
  have ht0 := hS.tau_pos
  have key : ∀ (N : ℕ) x z s t, IsRank q x s → IsRank q z t → x ≤ z → z - x ≤ N → S.pos t - S.pos s ≤ A / R₀ * (S.τ * (z - x)) + A * S.len t := by
    intro N
    induction N with
    | zero =>
      intro x z s t hx hz hxz h0
      rcases le_total t s with h | h
      · have := hS.pos_mono h
        have := hc.len_pos hS t
        have : 0 ≤ z - x := by linarith
        have : 0 ≤ A / R₀ * (S.τ * (z - x)) + A * S.len t := by positivity
        linarith
      · have h1 := (hc.near_cells hS (hn q hq x z s t hx hz hxz (by have := hS.L_pos s; have : 0 < R₀ * S.L s := by positivity
                                                                    simp at h0; linarith) h).symm).2
        have : 0 ≤ z - x := by linarith
        have : 0 ≤ A / R₀ * (S.τ * (z - x)) := by positivity
        linarith [le_abs_self (S.pos t - S.pos s)]
    | succ N ih =>
      intro x z s t hx hz hxz h0
      push_cast at h0
      have hzx : 0 ≤ z - x := by linarith
      rcases le_total t s with h | h
      · have := hS.pos_mono h
        have := hc.len_pos hS t
        have : 0 ≤ A / R₀ * (S.τ * (z - x)) + A * S.len t := by positivity
        linarith
      rcases le_or_gt (z - x) (R₀ * S.L s) with h1 | h1
      · have h1 := (hc.near_cells hS (hn q hq x z s t hx hz hxz h1 h).symm).2
        have : 0 ≤ A / R₀ * (S.τ * (z - x)) := by positivity
        linarith [le_abs_self (S.pos t - S.pos s)]
      · have hL1 : 1 ≤ R₀ * S.L s := by have := hL s; rwa [inv_le_iff_one_le_mul₀' hR] at this
        set x₁ := x + R₀ * S.L s with hx₁
        have hr := isRank_Iic (q := q) x₁
        set s₁ := q.real (Iic x₁)
        have hss : s ≤ s₁ := hx.le_of_lt hr (by linarith)
        have a1 := (hc.near_cells hS (hn q hq x x₁ s s₁ hx hr (by linarith) (by linarith) hss)).2
        have a2 := ih x₁ z s₁ t hr hz (by linarith) (by linarith)
        have a3 : A * S.len s = A / R₀ * (S.τ * (x₁ - x)) := by
          rw [len, hx₁, ← hS.tau_mul_L]; field_simp; ring
        have a4 := neg_abs_le (S.pos s - S.pos s₁)
        have a5 : A / R₀ * (S.τ * (z - x)) = A / R₀ * (S.τ * (z - x₁)) + A / R₀ * (S.τ * (x₁ - x)) := by ring
        rw [a5, ← a3]
        linarith
  intro x z s t hx hz hxz
  exact key ⌈z - x⌉₊ x z s t hx hz hxz (Nat.le_ceil _)

theorem CellScales.mu_of_pos {S : RankData} {C : ℝ} (hc : S.CellScales C) (hS : S.Valid) {R s t : ℝ} (hR : 0 ≤ R) (h : |S.pos t - S.pos s| ≤ R * S.len s) :
    S.mu t ≤ Real.exp (C * R + (C * R) ^ 2) ^ 2 * S.mu s := by
  have h1 := (hc.near_density hS hR h).1
  rw [← hS.third_cube] at h1
  have t1 := hS.third_pos s
  have t2 := hS.third_pos t
  have n0 := hS.n_pos
  have C0 : 0 ≤ C := by linarith [hc.one_le]
  set E := Real.exp (C * R + (C * R) ^ 2)
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have h2 : S.third t ≤ E * S.third s := by
    refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) (h1.trans ?_)
    rw [mul_pow]
    gcongr
    exact le_self_pow₀ hE three_ne_zero
  rw [hS.mu_eq, hS.mu_eq, mul_div_assoc', ← mul_pow]
  gcongr

theorem exists_wide_right {R₀ : ℝ} (hR₀ : 0 < R₀) {P₂ : ℕ} (hP : 2 ≤ P₂) {R : ℝ} (hR : 0 ≤ R) : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ S in big,
    ∀ (q : Measure ℝ) [IsProbabilityMeasure q], S.TestHigh R₀ P₂ q → ∀ x z s t, IsRank q x s → IsRank q z t → x ≤ z → z - x ≤ R * S.L s →
      S.mu t ≤ C * S.mu s := by
  obtain ⟨A, hA, h⟩ := exists_chain hR₀ hP
  have c1 := one_le_cellConst
  set R' := A / R₀ * R + A
  have hR' : 0 < R' := by positivity
  set E := Real.exp (cellConst * R' + (cellConst * R') ^ 2)
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  refine ⟨E ^ 2, one_le_pow₀ hE, ?_⟩
  filter_upwards [h, big_cells] with S h hc q _ hq x z s t hx hz hxz hzx
  obtain ⟨hS, hc⟩ := hc
  have hn := hS.n_pos
  have t1 := hS.third_pos s
  have t2 := hS.third_pos t
  have ht0 := hS.tau_pos
  have l0 := hc.len_pos hS s
  have mono (h1 : S.third t ≤ S.third s) : S.mu t ≤ E ^ 2 * S.mu s := by
    have : S.mu t ≤ S.mu s := by rw [hS.mu_eq, hS.mu_eq]; gcongr
    exact this.trans (le_mul_of_one_le_left (hS.mu_pos s).le (one_le_pow₀ hE))
  rcases le_total (S.third t) (S.third s) with h1 | h1
  · exact mono h1
  · refine hc.mu_of_pos hS hR'.le ?_
    rcases le_total s t with h2 | h2
    · have h3 := h q hq x z s t hx hz hxz
      have h4 : S.len t ≤ S.len s := by rw [len, len]; gcongr
      rw [abs_of_nonneg (sub_nonneg.2 (hS.pos_mono h2))]
      calc _ ≤ A / R₀ * (S.τ * (R * S.L s)) + A * S.len s := h3.trans (by gcongr)
        _ = A / R₀ * R * (S.τ * S.L s) + A * S.len s := by ring
        _ = _ := by rw [hS.tau_mul_L, len]; ring
    · rcases hxz.lt_or_eq with h3 | rfl
      · have e : s = t := le_antisymm (hx.le_of_lt hz h3) h2
        rw [e, sub_self, abs_zero]; rw [e] at l0; positivity
      · have h3 := h q hq x x t s hz hx le_rfl
        rw [sub_self, mul_zero, mul_zero, zero_add] at h3
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hS.pos_mono h2))]
        refine h3.trans (mul_le_mul_of_nonneg_right ?_ l0.le)
        have : 0 ≤ A / R₀ * R := by positivity
        linarith

/-- **(sc:wideb)**, with the ranks and the masses at the distance `R L(s)` -/
theorem wide {R₀ : ℝ} (hR₀ : 0 < R₀) {P₂ : ℕ} (hP : 2 ≤ P₂) {R : ℝ} (hR : 0 ≤ R) : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ S in big,
    ∀ q : PTwo ℝ, S.TestHigh R₀ P₂ q.meas → ∀ x z s, IsRank q.meas x s → |z - x| ≤ R * S.L s →
      (∀ t, IsRank q.meas z t → S.mu t ≤ C * S.mu s) ∧ factorSum q z ≤ C * √(S.mu s) ∧
      rowFactor q (Icc z (z + 1)) ≤ ENNReal.ofReal (C * √(S.mu s)) := by
  obtain ⟨A, hA, h⟩ := exists_wide_right hR₀ hP hR
  obtain ⟨B, hB, h'⟩ := local_factor
  refine ⟨A * B, by nlinarith, ?_⟩
  filter_upwards [h, big_reflect_pair h, h', spread_high hR₀ hP] with S h hr h' hsp q hq x z s hx hzx
  obtain ⟨hS, S', hS', hr, hn⟩ := hr
  have key (t : ℝ) (ht : IsRank q.meas z t) : S.mu t ≤ A * S.mu s := by
    rcases le_total x z with h1 | h1
    · exact h q.meas hq x z s t hx ht h1 ((le_abs_self _).trans hzx)
    · have := hn (negLaw q).meas (TestHigh.neg hS hS' hr hq) (-x) (-z) (1 - s) (1 - t) hx.neg ht.neg (neg_le_neg h1) (by
        rw [hS.L_neg hS' hr, sub_sub_cancel]
        exact le_trans (by linarith [neg_abs_le (z - x)]) hzx)
      rwa [hS.mu_neg hS' hr, hS.mu_neg hS' hr, sub_sub_cancel, sub_sub_cancel] at this
  have ms := hS.mu_pos s
  have hz := isRank_Iic (q := q.meas) z
  obtain ⟨-, k1, k2, -⟩ := h' q (hsp q.meas hq) z _ hz
  have k3 : B * √(S.mu (q.meas.real (Iic z))) ≤ A * B * √(S.mu s) := by
    have : √(S.mu (q.meas.real (Iic z))) ≤ A * √(S.mu s) := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt ms.le]
      exact (key _ hz).trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hA two_ne_zero) ms.le)
    calc _ ≤ B * (A * √(S.mu s)) := by gcongr
      _ = _ := by ring
  refine ⟨fun t ht => (key t ht).trans ?_, k2.trans k3, ?_⟩
  · exact mul_le_mul_of_nonneg_right (by nlinarith) ms.le
  · have := k1 0
    simp only [Int.cast_zero, add_zero, Int.natAbs_zero, pow_zero, mul_one] at this
    exact this.trans (ENNReal.ofReal_le_ofReal k3)

end RankData
end SGF
