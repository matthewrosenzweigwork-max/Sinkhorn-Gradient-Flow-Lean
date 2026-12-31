module

public import SinkhornGradientFlow.Slow.Bregman

/-! # Proposition C.11: the entries of the Hessian of `𝓑` and its first two derivatives along a segment (l. 17764–17785) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText

variable {J e e' : ℕ} [NeZero J]

theorem fact_pos (α : Ix J e e') : 0 < fact α := Finset.prod_pos fun _ _ => Nat.cast_pos.2 (Nat.factorial_pos _)

/-- second order Taylor bounds on `[0,1]` -/
theorem taylor_lower {f g k : ℝ → ℝ} (hf : ∀ r, HasDerivAt f (g r) r) (hg : ∀ r, HasDerivAt g (k r) r) (f0 : f 0 = 0) (g0 : g 0 = 0) {A : ℝ}
    (h : ∀ r ∈ Icc (0 : ℝ) 1, A ≤ k r) : A / 2 ≤ f 1 := by
  have d1 : ∀ r, HasDerivAt (fun r => g r - A * r) (k r - A) r := fun r => by simpa using (hg r).fun_sub ((hasDerivAt_id r).const_mul A)
  have m1 : MonotoneOn (fun r => g r - A * r) (Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun r _ => (d1 r).continuousAt.continuousWithinAt)
    (fun r _ => (d1 r).differentiableAt.differentiableWithinAt) fun r hr => by
      rw [(d1 r).deriv]; exact sub_nonneg.2 (h r (interior_subset hr))
  have p1 : ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ g r - A * r := fun r hr => by
    have := m1 (left_mem_Icc.2 zero_le_one) hr hr.1
    simpa [g0] using this
  have d2 : ∀ r, HasDerivAt (fun r => f r - A / 2 * r ^ 2) (g r - A * r) r := fun r => by
    refine ((hf r).fun_sub ((hasDerivAt_pow 2 r).const_mul (A / 2))).congr_deriv ?_
    push_cast; ring
  have m2 : MonotoneOn (fun r => f r - A / 2 * r ^ 2) (Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun r _ => (d2 r).continuousAt.continuousWithinAt)
    (fun r _ => (d2 r).differentiableAt.differentiableWithinAt) fun r hr => by
      rw [(d2 r).deriv]; exact p1 r (interior_subset hr)
  have := m2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [f0] at this
  linarith

theorem taylor_upper {f g k : ℝ → ℝ} (hf : ∀ r, HasDerivAt f (g r) r) (hg : ∀ r, HasDerivAt g (k r) r) (f0 : f 0 = 0) (g0 : g 0 = 0) {A : ℝ}
    (h : ∀ r ∈ Icc (0 : ℝ) 1, k r ≤ A) : f 1 ≤ A / 2 := by
  have := taylor_lower (f := fun r => -f r) (g := fun r => -g r) (k := fun r => -k r) (fun r => (hf r).fun_neg) (fun r => (hg r).fun_neg)
    (by simp [f0]) (by simp [g0]) (A := -A) fun r hr => neg_le_neg (h r hr)
  linarith

namespace Data

variable (D : Data J e e')

/-- the Hessian of `𝓑` in the moments -/
def hess (t : ℝ) (m : Ix J e e' → ℝ) (α α' : Ix J e e') : ℝ := ∑ n ∈ Finset.Icc 1 48, t ^ (n - 1) * D.bregH t n α α' m

theorem K_eq (s : D.Selection) (t : ℝ) (m : Ix J e e' → ℝ) (γ γ' : Ix J e e') :
    s.K t m γ γ' = ∑ α ∈ orders J e e' 1 48, ∑ α' ∈ orders J e e' 1 48, s.chg α γ * s.chg α' γ' * D.hess t m α α' := by
  unfold Selection.K hess
  rfl

theorem hess_symm (t : ℝ) (m : Ix J e e' → ℝ) (α α' : Ix J e e') : D.hess t m α α' = D.hess t m α' α := by
  unfold hess bregH
  exact Finset.sum_congr rfl fun n _ => by rw [pderiv_comm]

theorem bregH_zero {t : ℝ} {m : Ix J e e' → ℝ} {n : ℕ} {α α' : Ix J e e'} (h : n < max (Finsupp.degree α) (Finsupp.degree α')) : D.bregH t n α α' m = 0 := by
  rcases lt_max_iff.1 h with h | h
  · rw [bregH, pderiv_comm, pderiv_EnU_zero h, map_zero, map_zero]
  · rw [bregH, pderiv_EnU_zero h, map_zero, map_zero]

open Classical in
/-- the bounds for the entries -/
theorem hess_bounds (R : ℝ) : ∃ C ≥ 0, ∀ t ∈ Ioo 0 D.t₁, t ≤ 1 → ∀ m : Ix J e e' → ℝ, (∀ α ∈ orders J e e' 1 48, |m α| ≤ R) →
    ∀ α ∈ orders J e e' 1 48, ∀ α' ∈ orders J e e' 1 48,
      |D.hess t m α α'| ≤ C * t ^ (max (Finsupp.degree α) (Finsupp.degree α') - 1) ∧
      (Finsupp.degree α = Finsupp.degree α' → |D.hess t m α α' - t ^ (Finsupp.degree α - 1) * if α = α' then (fact α)⁻¹ else 0| ≤ C * t ^ Finsupp.degree α) := by
  choose! C C0 h using fun (n : ℕ) (hn : n ∈ Finset.Icc 1 48) (α α' : Ix J e e') => D.poly_bounded R 48
    (P := MvPolynomial.pderiv (Sum.inl α) (MvPolynomial.pderiv (Sum.inl α') (Mom.EnU _ n)))
    fun v hv => (fun h : 1 ≤ v.order ∧ v.order ≤ n => ⟨h.1, h.2.trans (Finset.mem_Icc.1 hn).2⟩) (EnU_vars n v (mem_vars_pderiv (mem_vars_pderiv hv)))
  set I := orders J e e' 1 48
  have le : ∀ α ∈ I, ∀ α' ∈ I, ∑ n ∈ Finset.Icc 1 48, C n α α' ≤ ∑ α ∈ I, ∑ α' ∈ I, ∑ n ∈ Finset.Icc 1 48, C n α α' := fun α hα α' hα' =>
    (Finset.single_le_sum (f := fun α' => ∑ n ∈ Finset.Icc 1 48, C n α α') (fun α' _ => Finset.sum_nonneg fun n hn => C0 n hn α α') hα').trans
      (Finset.single_le_sum (f := fun α => ∑ α' ∈ I, ∑ n ∈ Finset.Icc 1 48, C n α α') (fun α _ => Finset.sum_nonneg fun α' _ => Finset.sum_nonneg fun n hn => C0 n hn α α') hα)
  refine ⟨∑ α ∈ I, ∑ α' ∈ I, ∑ n ∈ Finset.Icc 1 48, C n α α', Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun α' _ => Finset.sum_nonneg fun n hn => C0 n hn α α',
    fun t ht t1 m hm α hα α' hα' => ⟨?_, fun e => ?_⟩⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le α hα α' hα') (pow_nonneg ht.1.le _))
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    rcases lt_or_ge n (max (Finsupp.degree α) (Finsupp.degree α')) with l | l
    · rw [D.bregH_zero l, mul_zero, abs_zero]
      exact mul_nonneg (C0 n hn α α') (pow_nonneg ht.1.le _)
    · rw [abs_mul, abs_of_nonneg (pow_nonneg ht.1.le _), mul_comm]
      exact mul_le_mul (h n hn α α' t ht m hm).1 (pow_le_pow_of_le_one ht.1.le t1 (Nat.sub_le_sub_right l 1)) (pow_nonneg ht.1.le _) (C0 n hn α α')
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le α hα α' hα') (pow_nonneg ht.1.le _))
    have hj := mem_orders.1 hα
    have mem : Finsupp.degree α ∈ Finset.Icc 1 48 := Finset.mem_Icc.2 hj
    have top : D.bregH t (Finsupp.degree α) α α' m = if α = α' then (fact α)⁻¹ else 0 := by
      rw [bregH, pderiv_EnU_second (Finset.mem_Icc.2 ⟨hj.1, hj.2.trans (by norm_num)⟩) rfl e.symm]
      split_ifs
      · rw [MvPolynomial.eval_C]; rfl
      · rw [map_zero]
    rw [← top, hess, ← Finset.add_sum_erase _ _ mem, add_sub_cancel_left, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun n hn => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset (Finsupp.degree α) _) fun n hn _ => mul_nonneg (C0 n hn α α') (pow_nonneg ht.1.le _)))
    obtain ⟨ne, hn⟩ := Finset.mem_erase.1 hn
    rcases lt_or_gt_of_ne ne with l | l
    · rw [D.bregH_zero (lt_max_of_lt_left l), mul_zero, abs_zero]
      exact mul_nonneg (C0 n hn α α') (pow_nonneg ht.1.le _)
    · rw [abs_mul, abs_of_nonneg (pow_nonneg ht.1.le _), mul_comm]
      exact mul_le_mul (h n hn α α' t ht m hm).1 (pow_le_pow_of_le_one ht.1.le t1 (by omega)) (pow_nonneg ht.1.le _) (C0 n hn α α')

/-- the derivative of a polynomial in the moments along a segment from zero -/
theorem hasDerivAt_point {P : MvPolynomial (MomentVar (Bx J e e' ⊕ Unit)) ℝ} {N : ℕ} (hP : ∀ v ∈ P.vars, 1 ≤ v.order ∧ v.order ≤ N) (t : ℝ) (m : Ix J e e' → ℝ) (r : ℝ) :
    HasDerivAt (fun r : ℝ => MvPolynomial.eval (D.point t (r • m)) P) (∑ α ∈ orders J e e' 1 N, MvPolynomial.eval (D.point t (r • m)) (MvPolynomial.pderiv (Sum.inl α) P) * m α) r := by
  have h := hasDerivAt_eval_line (I := (orders J e e' 1 N).disjSum (orders J e e' 1 N)) (P := P) (fun v hv => by
    rcases v with α | α
    · exact Finset.inl_mem_disjSum.2 (mem_orders.2 (hP _ hv))
    · exact Finset.inr_mem_disjSum.2 (mem_orders.2 (hP _ hv))) (Sum.elim (rawMoment D.star) (rawMoment (D.p t).meas)) (Sum.elim m 0) r
  have e : ∀ r : ℝ, (fun v => (Sum.elim (rawMoment D.star) (rawMoment (D.p t).meas) v : ℝ) + r * (Sum.elim m 0 v : ℝ)) = D.point t (r • m) := fun r => by
    funext v
    rcases v with α | α
    · rfl
    · change rawMoment (D.p t).meas α + r * 0 = rawMoment (D.p t).meas α
      rw [mul_zero, add_zero]
  simp only [e] at h
  rw [Finset.sum_disjSum] at h
  simpa using h

theorem hasDerivAt_calB (t : ℝ) (m : Ix J e e' → ℝ) (r : ℝ) :
    HasDerivAt (fun r : ℝ => D.calB t (r • m)) (∑ α ∈ orders J e e' 1 48, D.calBD t α (r • m) * m α) r := by
  have h : ∀ n ∈ Finset.Icc 1 48, HasDerivAt (fun r : ℝ => t ^ (n - 1) * D.breg t n (r • m)) (t ^ (n - 1) * ∑ α ∈ orders J e e' 1 48, D.bregD t n α (r • m) * m α) r := fun n hn => by
    have hn := Finset.mem_Icc.1 hn
    refine HasDerivAt.const_mul _ ?_
    have h1 := D.hasDerivAt_point (EnU_vars n) t m r
    have h2 : HasDerivAt (fun r : ℝ => ∑ α ∈ orders J e e' 1 n, MvPolynomial.eval (D.base t) (MvPolynomial.pderiv (Sum.inl α) (Mom.EnU _ n)) * (r • m) α)
        (∑ α ∈ orders J e e' 1 n, MvPolynomial.eval (D.base t) (MvPolynomial.pderiv (Sum.inl α) (Mom.EnU _ n)) * m α) r :=
      HasDerivAt.fun_sum fun α _ => by simpa using ((hasDerivAt_id r).mul_const (m α)).const_mul _
    refine ((h1.sub_const _).fun_sub h2).congr_deriv ?_
    rw [← Finset.sum_sub_distrib]
    have sub : orders J e e' 1 n ⊆ orders J e e' 1 48 := fun α hα => mem_orders.2 ⟨(mem_orders.1 hα).1, (mem_orders.1 hα).2.trans hn.2⟩
    rw [← Finset.sum_subset sub fun α _ hα => ?_]
    · exact Finset.sum_congr rfl fun α _ => by rw [bregD, sub_mul]
    · have : n < Finsupp.degree α := by
        by_contra c
        have h48 := mem_orders.1 ‹α ∈ orders J e e' 1 48›
        exact hα (mem_orders.2 ⟨h48.1, not_lt.1 c⟩)
      rw [bregD, pderiv_EnU_zero this, map_zero, map_zero, sub_self, zero_mul]
  refine (HasDerivAt.fun_sum h).congr_deriv ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [calBD, Finset.sum_mul]
  exact Finset.sum_congr rfl fun n _ => by ring

theorem hasDerivAt_calBD (t : ℝ) (m : Ix J e e' → ℝ) (α : Ix J e e') (r : ℝ) :
    HasDerivAt (fun r : ℝ => D.calBD t α (r • m)) (∑ β ∈ orders J e e' 1 48, D.hess t (r • m) α β * m β) r := by
  have h : ∀ n ∈ Finset.Icc 1 48, HasDerivAt (fun r : ℝ => t ^ (n - 1) * D.bregD t n α (r • m)) (t ^ (n - 1) * ∑ β ∈ orders J e e' 1 48, D.bregH t n α β (r • m) * m β) r := fun n hn => by
    have hn := Finset.mem_Icc.1 hn
    refine HasDerivAt.const_mul _ ?_
    have h1 := D.hasDerivAt_point (N := 48) (P := MvPolynomial.pderiv (Sum.inl α) (Mom.EnU _ n)) (fun v hv => ⟨(EnU_vars n v (mem_vars_pderiv hv)).1, (EnU_vars n v (mem_vars_pderiv hv)).2.trans hn.2⟩) t m r
    refine (h1.sub_const _).congr_deriv (Finset.sum_congr rfl fun β _ => ?_)
    rw [bregH, pderiv_comm]
  refine (HasDerivAt.fun_sum h).congr_deriv ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [hess, Finset.sum_mul]
  exact Finset.sum_congr rfl fun n _ => by ring

theorem continuous_hess (t : ℝ) (m : Ix J e e' → ℝ) (α β : Ix J e e') : Continuous fun r : ℝ => D.hess t (r • m) α β := by
  refine continuous_finsetSum _ fun n _ => continuous_const.mul ?_
  exact continuous_iff_continuousAt.2 fun r => (D.hasDerivAt_point (N := n) (fun v hv => EnU_vars n v (mem_vars_pderiv (mem_vars_pderiv hv))) t m r).continuousAt

end Data

end SGF.SlowText
