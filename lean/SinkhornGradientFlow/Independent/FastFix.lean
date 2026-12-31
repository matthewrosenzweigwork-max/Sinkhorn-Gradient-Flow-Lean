module

public import Mathlib

/-! # Lemma `ng:lem:fast` (line 16819): the forward orbit as a fixed point

`P W(τ) = -κ e^{-2τ} x + ∫₀^τ e^{-2(τ-u)} P N(W(u)) du`, `Q W(τ) = -∫_τ^∞ Q N(W(u)) du`, `Q = 1 - P`, solved in the
weight `e^{1.9 τ}`. -/

public section

open MeasureTheory Filter Topology Set
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace SGF.Fast

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

lemma int_exp_le (s : ℝ) : ∫ u in (0 : ℝ)..s, Real.exp (0.1 * u) ≤ 10 * Real.exp (0.1 * s) := by
  have h : ∫ u in (0 : ℝ)..s, Real.exp (0.1 * u) = 10 * Real.exp (0.1 * s) - 10 := by
    have d : ∀ u, HasDerivAt (fun u => 10 * Real.exp (0.1 * u)) (Real.exp (0.1 * u)) u := fun u => by
      have := (((hasDerivAt_id u).const_mul (0.1 : ℝ)).exp).const_mul (10 : ℝ)
      refine this.congr_deriv ?_
      simp only [id_eq]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => d u)
      ((by fun_prop : Continuous fun u => Real.exp (0.1 * u)).intervalIntegrable _ _)]
    simp
  rw [h]; linarith

lemma int_tail (s : ℝ) : IntegrableOn (fun u => Real.exp (-1.9 * u)) (Ioi s) ∧
    ∫ u in Ioi s, Real.exp (-1.9 * u) = Real.exp (-1.9 * s) / 1.9 := by
  have h : (-1.9 : ℝ) < 0 := by norm_num
  refine ⟨integrableOn_exp_mul_Ioi h s, ?_⟩
  rw [integral_exp_mul_Ioi h]
  ring

/-- the estimate of the two integral operators: norms `10` and `1 / 1.9` in the weighted norm -/
lemma op_le {P : H →L[ℝ] H} (Pn : ∀ w, ‖P w‖ ≤ ‖w‖) (Qn : ∀ w, ‖w - P w‖ ≤ ‖w‖) {f : ℝ → H} (cf : Continuous f)
    {M : ℝ} (M0 : 0 ≤ M) (hf : ∀ u, 0 ≤ u → ‖f u‖ ≤ M * Real.exp (-1.9 * u)) {s : ℝ} (s0 : 0 ≤ s) :
    IntegrableOn (fun u => f u - P (f u)) (Ioi 0) ∧
    ‖Real.exp (-2 * s) • ∫ u in (0 : ℝ)..s, Real.exp (2 * u) • P (f u)‖
        + ‖(∫ u in Ioi (0 : ℝ), (f u - P (f u))) - ∫ u in (0 : ℝ)..s, (f u - P (f u))‖
      ≤ (10 + 1 / 1.9) * M * Real.exp (-1.9 * s) := by
  have cq : Continuous fun u => f u - P (f u) := cf.sub (P.continuous.comp cf)
  have iq : ∀ b : ℝ, 0 ≤ b → IntegrableOn (fun u => f u - P (f u)) (Ioi b) ∧
      ‖∫ u in Ioi b, (f u - P (f u))‖ ≤ M * (Real.exp (-1.9 * b) / 1.9) := by
    intro b b0
    have bound : ∀ᵐ u ∂volume.restrict (Ioi b), ‖f u - P (f u)‖ ≤ M * Real.exp (-1.9 * u) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact (Qn _).trans (hf u (b0.trans (le_of_lt hu)))
    have dom : IntegrableOn (fun u => M * Real.exp (-1.9 * u)) (Ioi b) := (int_tail b).1.const_mul M
    refine ⟨dom.mono' cq.aestronglyMeasurable bound, ?_⟩
    refine (norm_integral_le_of_norm_le dom bound).trans_eq ?_
    rw [integral_const_mul, (int_tail b).2]
  refine ⟨(iq 0 le_rfl).1, ?_⟩
  have e : (∫ u in Ioi (0 : ℝ), (f u - P (f u))) - ∫ u in (0 : ℝ)..s, (f u - P (f u))
      = ∫ u in Ioi s, (f u - P (f u)) := by
    rw [← intervalIntegral.integral_interval_add_Ioi (iq 0 le_rfl).1 (iq s s0).1, add_sub_cancel_left]
  have first : ‖Real.exp (-2 * s) • ∫ u in (0 : ℝ)..s, Real.exp (2 * u) • P (f u)‖
      ≤ 10 * M * Real.exp (-1.9 * s) := by
    have le : ‖∫ u in (0 : ℝ)..s, Real.exp (2 * u) • P (f u)‖ ≤ M * ∫ u in (0 : ℝ)..s, Real.exp (0.1 * u) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.norm_integral_le_of_norm_le s0 (.of_forall fun u hu => ?_)
        ((by fun_prop : Continuous fun u => M * Real.exp (0.1 * u)).intervalIntegrable _ _)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine (mul_le_mul_of_nonneg_left ((Pn _).trans (hf u hu.1.le)) (Real.exp_pos _).le).trans_eq ?_
      rw [mul_left_comm, ← Real.exp_add]
      ring_nf
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (le.trans (mul_le_mul_of_nonneg_left (int_exp_le s) M0))
      (Real.exp_pos _).le).trans_eq ?_
    have : Real.exp (-2 * s) * Real.exp (0.1 * s) = Real.exp (-1.9 * s) := by
      rw [← Real.exp_add]; ring_nf
    rw [← this]; ring
  have second := (iq s s0).2
  rw [e]
  refine (add_le_add first second).trans_eq ?_
  ring

/-- **the forward orbit**: with `N` Lipschitz of small constant on the ball of radius `r = 2κ|x|` and `N 0 = 0`,
there is a solution of `W' = -2 P W + N(W)` on `τ ≥ 0` with `P W(0) = -κ x`, `|W(τ)| ≤ r e^{-1.9 τ}` and
`|Q W(0)| ≤ κ |x|` -/
theorem forward_orbit {P : H →L[ℝ] H} (Pn : ∀ w, ‖P w‖ ≤ ‖w‖) (Qn : ∀ w, ‖w - P w‖ ≤ ‖w‖)
    (PP : ∀ w, P (P w) = P w) {x : H} (Px : P x = x) {N : H → H} (N0 : N 0 = 0) {κ L r : ℝ} (κ0 : 0 ≤ κ)
    (hr : r = 2 * κ * ‖x‖) (L0 : 0 ≤ L) (L1 : L ≤ 1 / 25)
    (lip : ∀ w w', ‖w‖ ≤ r → ‖w'‖ ≤ r → ‖N w - N w'‖ ≤ L * ‖w - w'‖) :
    ∃ W : ℝ → H, (∀ τ, 0 ≤ τ → ‖W τ‖ ≤ r * Real.exp (-1.9 * τ)) ∧
      (∀ τ, 0 ≤ τ → HasDerivWithinAt W (-(2 : ℝ) • P (W τ) + N (W τ)) (Ici 0) τ) ∧
      P (W 0) = -(κ • x) ∧ ‖W 0 - P (W 0)‖ ≤ κ * ‖x‖ := by
  have r0 : 0 ≤ r := by rw [hr]; positivity
  let Ball := Metric.closedBall (0 : ℝ →ᵇ H) r
  have : CompleteSpace Ball := Metric.isClosed_closedBall.completeSpace_coe
  have : Nonempty Ball := ⟨⟨0, Metric.mem_closedBall_self r0⟩⟩
  -- the path and the nonlinearity along it
  set w : (ℝ →ᵇ H) → ℝ → H := fun Y u => Real.exp (-1.9 * max u 0) • Y (max u 0) with hw
  have wle : ∀ Y : Ball, ∀ u, ‖w Y u‖ ≤ r * Real.exp (-1.9 * max u 0) := by
    intro Y u
    simp only [hw, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [mul_comm r]
    refine mul_le_mul_of_nonneg_left ((Y.1.norm_coe_le_norm _).trans ?_) (Real.exp_pos _).le
    exact mem_closedBall_zero_iff.1 Y.2
  have wr : ∀ Y : Ball, ∀ u, ‖w Y u‖ ≤ r := fun Y u => by
    refine (wle Y u).trans (mul_le_of_le_one_right r0 (Real.exp_le_one_iff.2 ?_))
    have := le_max_right u 0
    linarith
  set g : (ℝ →ᵇ H) → ℝ → H := fun Y u => N (w Y u) with hg
  have gc : ∀ Y : Ball, Continuous (g Y) := by
    intro Y
    have cw : Continuous (w Y) := by
      simp only [hw]
      exact (by fun_prop : Continuous fun u : ℝ => Real.exp (-1.9 * max u 0)).smul
        (Y.1.continuous.comp (by fun_prop))
    have : LipschitzOnWith L.toNNReal N (Metric.closedBall 0 r) := by
      refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L L0]
      exact lip a b (mem_closedBall_zero_iff.1 ha) (mem_closedBall_zero_iff.1 hb)
    exact this.continuousOn.comp_continuous cw fun u => mem_closedBall_zero_iff.2 (wr Y u)
  have gle : ∀ Y : Ball, ∀ u, 0 ≤ u → ‖g Y u‖ ≤ L * r * Real.exp (-1.9 * u) := by
    intro Y u u0
    have h := lip (w Y u) 0 (wr Y u) (by simpa using r0)
    rw [N0, sub_zero, sub_zero] at h
    refine h.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((wle Y u).trans_eq ?_) L0
    rw [max_eq_left u0]
  have gdiff : ∀ Y Y' : Ball, ∀ u, 0 ≤ u → ‖g Y u - g Y' u‖ ≤ L * dist Y Y' * Real.exp (-1.9 * u) := by
    intro Y Y' u u0
    refine (lip _ _ (wr Y u) (wr Y' u)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ L0
    simp only [hw, max_eq_left u0, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [mul_comm (dist Y Y')]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [Subtype.dist_eq, dist_eq_norm]
    exact (Y.1 - Y'.1).norm_coe_le_norm u
  -- the right-hand side
  set Φ : (ℝ →ᵇ H) → ℝ → H := fun Y s => -(κ * Real.exp (-2 * s)) • x
      + Real.exp (-2 * s) • (∫ u in (0 : ℝ)..s, Real.exp (2 * u) • P (g Y u))
      - ((∫ u in Ioi (0 : ℝ), (g Y u - P (g Y u))) - ∫ u in (0 : ℝ)..s, (g Y u - P (g Y u))) with hΦ
  have cP : ∀ Y : Ball, Continuous fun u => Real.exp (2 * u) • P (g Y u) := fun Y =>
    (by fun_prop : Continuous fun u : ℝ => Real.exp (2 * u)).smul (P.continuous.comp (gc Y))
  have cq : ∀ Y : Ball, Continuous fun u => g Y u - P (g Y u) := fun Y => (gc Y).sub (P.continuous.comp (gc Y))
  have dΦ : ∀ Y : Ball, ∀ s, HasDerivAt (Φ Y) ((2 * κ * Real.exp (-2 * s)) • x
      + (Real.exp (-2 * s) • (Real.exp (2 * s) • P (g Y s))
        + (-2 * Real.exp (-2 * s)) • ∫ u in (0 : ℝ)..s, Real.exp (2 * u) • P (g Y u))
      + (g Y s - P (g Y s))) s := by
    intro Y s
    have de : HasDerivAt (fun s : ℝ => Real.exp (-2 * s)) (-2 * Real.exp (-2 * s)) s := by
      refine (((hasDerivAt_id s).const_mul (-2 : ℝ)).exp).congr_deriv ?_
      simp only [id_eq]; ring
    have a : HasDerivAt (fun s => -(κ * Real.exp (-2 * s)) • x) ((2 * κ * Real.exp (-2 * s)) • x) s := by
      refine ((de.const_mul κ).neg.smul_const x).congr_deriv ?_
      congr 1; ring
    have b := de.smul ((cP Y).integral_hasStrictDerivAt 0 s).hasDerivAt
    have c := (((cq Y).integral_hasStrictDerivAt 0 s).hasDerivAt).const_sub
      (∫ u in Ioi (0 : ℝ), (g Y u - P (g Y u)))
    refine ((a.add b).sub c).congr_deriv ?_
    rw [sub_neg_eq_add]
  have cΦ : ∀ Y : Ball, Continuous (Φ Y) := fun Y =>
    continuous_iff_continuousAt.2 fun s => (dΦ Y s).continuousAt
  -- the estimates
  have split : ∀ Y : Ball, ∀ s, 0 ≤ s → ‖Φ Y s‖ ≤ r * Real.exp (-1.9 * s) := by
    intro Y s s0
    have o := (op_le Pn Qn (gc Y) (mul_nonneg L0 r0) (gle Y) s0).2
    have h1 : ‖-(κ * Real.exp (-2 * s)) • x‖ ≤ r / 2 * Real.exp (-1.9 * s) := by
      rw [neg_smul, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg κ0 (Real.exp_pos _).le), hr]
      have : Real.exp (-2 * s) ≤ Real.exp (-1.9 * s) := Real.exp_le_exp.2 (by linarith)
      have := mul_le_mul_of_nonneg_left this (mul_nonneg κ0 (norm_nonneg x))
      nlinarith
    have h2 : (10 + 1 / 1.9) * (L * r) ≤ r / 2 := by
      have := mul_le_mul_of_nonneg_right L1 r0
      nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-1.9 * s)).le
    simp only [hΦ]
    refine (norm_sub_le _ _).trans ?_
    have h4 := norm_add_le (-(κ * Real.exp (-2 * s)) • x)
      (Real.exp (-2 * s) • ∫ u in (0 : ℝ)..s, Real.exp (2 * u) • P (g Y u))
    nlinarith
  have lipΦ : ∀ Y Y' : Ball, ∀ s, 0 ≤ s → ‖Φ Y s - Φ Y' s‖ ≤ 1 / 2 * dist Y Y' * Real.exp (-1.9 * s) := by
    intro Y Y' s s0
    have M0 : 0 ≤ L * dist Y Y' := mul_nonneg L0 dist_nonneg
    have o := op_le Pn Qn ((gc Y).sub (gc Y')) M0 (gdiff Y Y') s0
    have i1 := (op_le Pn Qn (gc Y) (mul_nonneg L0 r0) (gle Y) s0).1
    have i2 := (op_le Pn Qn (gc Y') (mul_nonneg L0 r0) (gle Y') s0).1
    have e1 : (∫ u in (0 : ℝ)..s, Real.exp (2 * u) • P (g Y u - g Y' u))
        = (∫ u in (0 : ℝ)..s, Real.exp (2 * u) • P (g Y u)) - ∫ u in (0 : ℝ)..s, Real.exp (2 * u) • P (g Y' u) := by
      rw [← intervalIntegral.integral_sub ((cP Y).intervalIntegrable _ _) ((cP Y').intervalIntegrable _ _)]
      exact intervalIntegral.integral_congr fun u _ => by simp only [map_sub, smul_sub]
    have e2 : ∀ u, (g Y u - g Y' u) - P (g Y u - g Y' u) = (g Y u - P (g Y u)) - (g Y' u - P (g Y' u)) := by
      intro u; rw [map_sub]; abel
    have e3 : (∫ u in Ioi (0 : ℝ), ((g Y u - g Y' u) - P (g Y u - g Y' u)))
        = (∫ u in Ioi (0 : ℝ), (g Y u - P (g Y u))) - ∫ u in Ioi (0 : ℝ), (g Y' u - P (g Y' u)) := by
      rw [← integral_sub i1 i2]
      exact integral_congr_ae (.of_forall e2)
    have e4 : (∫ u in (0 : ℝ)..s, ((g Y u - g Y' u) - P (g Y u - g Y' u)))
        = (∫ u in (0 : ℝ)..s, (g Y u - P (g Y u))) - ∫ u in (0 : ℝ)..s, (g Y' u - P (g Y' u)) := by
      rw [← intervalIntegral.integral_sub ((cq Y).intervalIntegrable _ _) ((cq Y').intervalIntegrable _ _)]
      exact intervalIntegral.integral_congr fun u _ => e2 u
    have o2 := o.2
    simp only [Pi.sub_apply] at o2
    rw [e1, e3, e4] at o2
    have d : Φ Y s - Φ Y' s = Real.exp (-2 * s) • ((∫ u in (0 : ℝ)..s, Real.exp (2 * u) • P (g Y u))
          - ∫ u in (0 : ℝ)..s, Real.exp (2 * u) • P (g Y' u))
        - (((∫ u in Ioi (0 : ℝ), (g Y u - P (g Y u))) - ∫ u in Ioi (0 : ℝ), (g Y' u - P (g Y' u)))
          - ((∫ u in (0 : ℝ)..s, (g Y u - P (g Y u))) - ∫ u in (0 : ℝ)..s, (g Y' u - P (g Y' u)))) := by
      simp only [hΦ, smul_sub]; abel
    rw [d]
    refine (norm_sub_le _ _).trans (o2.trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have := mul_le_mul_of_nonneg_right L1 (dist_nonneg (x := Y) (y := Y'))
    nlinarith
  -- the map in the weighted variable
  have weigh : ∀ s : ℝ, Real.exp (1.9 * s) * Real.exp (-1.9 * s) = 1 := fun s => by
    rw [← Real.exp_add, show 1.9 * s + -1.9 * s = 0 by ring, Real.exp_zero]
  set F : (ℝ →ᵇ H) → ℝ → H := fun Y τ => Real.exp (1.9 * max τ 0) • Φ Y (max τ 0) with hF
  have cF : ∀ Y : Ball, Continuous (F Y) := fun Y =>
    (by fun_prop : Continuous fun τ : ℝ => Real.exp (1.9 * max τ 0)).smul ((cΦ Y).comp (by fun_prop))
  have Fle : ∀ Y : Ball, ∀ τ, ‖F Y τ‖ ≤ r := by
    intro Y τ
    simp only [hF, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (split Y _ (le_max_right _ _)) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, weigh, mul_one]
  let T : Ball → Ball := fun Y => ⟨BoundedContinuousFunction.ofNormedAddCommGroup (F Y) (cF Y) r (Fle Y),
    mem_closedBall_zero_iff.2 ((BoundedContinuousFunction.norm_le r0).2 (Fle Y))⟩
  have contract : ContractingWith (1 / 2) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun Y Y' => ?_⟩
    have c : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [c, Subtype.dist_eq]
    refine (BoundedContinuousFunction.dist_le (mul_nonneg (by norm_num) dist_nonneg)).2 fun τ => ?_
    change dist (F Y τ) (F Y' τ) ≤ _
    rw [dist_eq_norm]
    simp only [hF, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (lipΦ Y Y' _ (le_max_right _ _)) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, weigh, mul_one]
  set Y := ContractingWith.fixedPoint T contract with hY
  have fix : T Y = Y := contract.fixedPoint_isFixedPt
  have val : ∀ τ, 0 ≤ τ → w Y τ = Φ Y τ := by
    intro τ τ0
    have h : F Y τ = Y.1 τ := congrArg (fun Z : Ball => Z.1 τ) fix
    simp only [hF, max_eq_left τ0] at h
    simp only [hw, max_eq_left τ0]
    rw [← h, smul_smul, mul_comm, weigh, one_smul]
  have Pq : ∀ u, P (g Y u - P (g Y u)) = 0 := fun u => by rw [map_sub, PP, sub_self]
  have iq := (op_le Pn Qn (gc Y) (mul_nonneg L0 r0) (gle Y) le_rfl).1
  have PΦ : ∀ s, P (Φ Y s) = -(κ * Real.exp (-2 * s)) • x
      + Real.exp (-2 * s) • ∫ u in (0 : ℝ)..s, Real.exp (2 * u) • P (g Y u) := by
    intro s
    have a : P (∫ u in (0 : ℝ)..s, Real.exp (2 * u) • P (g Y u))
        = ∫ u in (0 : ℝ)..s, Real.exp (2 * u) • P (g Y u) := by
      rw [← P.intervalIntegral_comp_comm ((cP Y).intervalIntegrable _ _)]
      exact intervalIntegral.integral_congr fun u _ => by simp only [map_smul, PP]
    have b : P (∫ u in Ioi (0 : ℝ), (g Y u - P (g Y u))) = 0 := by
      rw [← P.integral_comp_comm iq]
      exact integral_eq_zero_of_ae (.of_forall Pq)
    have c : P (∫ u in (0 : ℝ)..s, (g Y u - P (g Y u))) = 0 := by
      rw [← P.intervalIntegral_comp_comm ((cq Y).intervalIntegrable _ _)]
      simp only [Pq, intervalIntegral.integral_zero]
    simp only [hΦ, map_sub, map_add, map_smul, a, b, c, Px, sub_self, sub_zero]
  refine ⟨w Y, fun τ τ0 => ?_, fun τ τ0 => ?_, ?_, ?_⟩
  · rw [val τ τ0]; exact split Y τ τ0
  · have gv : g Y τ = N (w Y τ) := rfl
    have d := (dΦ Y τ).hasDerivWithinAt (s := Ici 0)
    have d' := d.congr (fun s hs => val s hs) (val τ τ0)
    refine d'.congr_deriv ?_
    rw [val τ τ0, PΦ τ, ← val τ τ0, ← gv]
    have e1 : Real.exp (-2 * τ) • (Real.exp (2 * τ) • P (g Y τ)) = P (g Y τ) := by
      rw [smul_smul, ← Real.exp_add, show -2 * τ + 2 * τ = 0 by ring, Real.exp_zero, one_smul]
    rw [e1]
    module
  · rw [val 0 le_rfl, PΦ 0]
    simp
  · have e : w Y 0 - P (w Y 0) = -∫ u in Ioi (0 : ℝ), (g Y u - P (g Y u)) := by
      rw [val 0 le_rfl, PΦ 0]
      simp only [hΦ, intervalIntegral.integral_same, smul_zero, add_zero, sub_zero]
      abel
    have o := (op_le Pn Qn (gc Y) (mul_nonneg L0 r0) (gle Y) le_rfl).2
    simp only [intervalIntegral.integral_same, smul_zero, norm_zero, zero_add, sub_zero, mul_zero,
      Real.exp_zero, mul_one] at o
    rw [e, norm_neg]
    refine o.trans ?_
    have := mul_le_mul_of_nonneg_right L1 r0
    nlinarith [norm_nonneg x, mul_nonneg κ0 (norm_nonneg x)]

end SGF.Fast
