module

public import SinkhornGradientFlow.Independent.FastField
public import SinkhornGradientFlow.Independent.EndSetup

/-! # The speed of the orbits of Lemma `ng:lem:fast`, uniformly in `t` (lines 18520 to 18524) -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set Finset SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.Fast

variable {J e : ℕ} [NeZero J] {S : SiteArray J e} {v : ZMod J → E (J - 1)} {η : ℝ}

/-- `F₀` is Lipschitz on balls -/
lemma F0t_lip {R0 : ℝ} (R00 : 0 ≤ R0) (U U' : Tup S) (hU : ‖U‖ ≤ R0) (hU' : ‖U'‖ ≤ R0) :
    ‖F0t U - F0t U'‖ ≤ (1 + 3 * R0 ^ 2) * ‖U - U'‖ := by
  set C : Tup S → Tup S → Tup S → Tup S := fun A B W => WithLp.toLp 2 fun i => ∑ j, ⟪A j, W i⟫ • B j with hC
  have bound : ∀ A B W : Tup S, ‖C A B W‖ ≤ ‖A‖ * ‖B‖ * ‖W‖ := by
    intro A B W
    have each : ∀ i, ‖C A B W i‖ ≤ ‖A‖ * ‖B‖ * ‖W i‖ := by
      intro i
      change ‖∑ j, ⟪A j, W i⟫ • B j‖ ≤ _
      refine (norm_sum_le _ _).trans ?_
      have h : ∀ j, ‖⟪A j, W i⟫ • B j‖ ≤ (‖A j‖ * ‖B j‖) * ‖W i‖ := fun j => by
        rw [norm_smul, mul_right_comm]
        exact mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
      refine (sum_le_sum fun j _ => h j).trans ?_
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_
      rw [← PiLp.norm_sq_eq_of_L2, ← PiLp.norm_sq_eq_of_L2, Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_sq (norm_nonneg _)]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2 _ W, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (each i) 2
  have e : F0t U - F0t U' = (U - U') - (C (U - U') U U + C U' (U - U') U + C U' U' (U - U')) := by
    refine PiLp.ext fun i => ?_
    change (U i - ∑ j, ⟪U j, U i⟫ • U j) - (U' i - ∑ j, ⟪U' j, U' i⟫ • U' j)
      = (U i - U' i) - ((∑ j, ⟪U j - U' j, U i⟫ • U j) + (∑ j, ⟪U' j, U i⟫ • (U j - U' j))
        + ∑ j, ⟪U' j, U i - U' i⟫ • U' j)
    simp only [inner_sub_left, inner_sub_right, sub_smul, smul_sub, sum_sub_distrib]
    abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have n := norm_nonneg (U - U')
  have a : ‖C (U - U') U U‖ ≤ R0 ^ 2 * ‖U - U'‖ := by
    refine (bound _ _ _).trans ?_
    rw [sq, mul_comm (R0 * R0), ← mul_assoc ‖U - U'‖]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hU n) hU (norm_nonneg _) (mul_nonneg n R00)
  have b : ‖C U' (U - U') U‖ ≤ R0 ^ 2 * ‖U - U'‖ := by
    refine (bound _ _ _).trans ?_
    calc ‖U'‖ * ‖U - U'‖ * ‖U‖ ≤ R0 * ‖U - U'‖ * R0 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hU' n) hU (norm_nonneg _) (mul_nonneg R00 n)
      _ = R0 ^ 2 * ‖U - U'‖ := by ring
  have c : ‖C U' U' (U - U')‖ ≤ R0 ^ 2 * ‖U - U'‖ := by
    refine (bound _ _ _).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hU' hU' (norm_nonneg _) R00) n
  have t1 := norm_add_le (C (U - U') U U + C U' (U - U') U) (C U' U' (U - U'))
  have t2 := norm_add_le (C (U - U') U U) (C U' (U - U') U)
  linarith

end SGF.Fast

namespace SGF.EndText

open SGF.Fast

variable {J e e' : ℕ} [NeZero J]

/-- **l. 18520–18524**: the field of (ng:eq:fast-exp) vanishes at `0` and at `x` and is Lipschitz on bounded sets of
centred tuples, uniformly in `t`; the norm is `|W|_a = (Σ a_i |W_i|²)^{1/2}` -/
theorem field_speed (D : Setup J e e') (ρ : ℝ) : ∃ K : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ε : Coeff, ε.1 = t⁻¹ →
    ∀ (z : Fin D.S.n → Blk J e) (q : PTwo (Blk J e)), (∀ i, ‖z i‖ ≤ ρ) → ∑ i, D.S.a i • z i = 0 →
      q.meas = ∑ i, ENNReal.ofReal (D.S.a i) • Measure.dirac (z i) →
        √(∑ i, D.S.a i * ‖ε.1 • velocity ε q (D.p₁ t) (z i)‖ ^ 2) ≤
          K * min (√(∑ i, D.S.a i * ‖z i‖ ^ 2)) (√(∑ i, D.S.a i * ‖z i - D.S.x i‖ ^ 2)) := by
  have hS : D.S.IsCode D.v D.η := D.pair.code
  set x := (site hS : Tup D.S) with hx
  set R0 := |ρ| + ‖x‖ with hR0
  have R00 : 0 ≤ R0 := add_nonneg (abs_nonneg _) (norm_nonneg _)
  obtain ⟨t₀, K, t00, t01, K0, hK⟩ := field_lip hS D.block₁ D.c₀_pos D.time_pos R00
  refine ⟨K + (1 + 3 * R0 ^ 2), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min t00 D.time_pos)] with t ht ε hε z q zb zc hq
  have t0 : 0 < t := ht.1
  have tt : t < t₀ := ht.2.trans_le (min_le_left _ _)
  have tt1 : t < D.t₁ := ht.2.trans_le (min_le_right _ _)
  have ti : t ∈ Ioo 0 D.t₁ := ⟨t0, tt1⟩
  have t1 : t ≤ 1 := tt.le.trans t01
  have ev : (D.p₁ t).meas.map Neg.neg = (D.p₁ t).meas := target_even D.block₁ ti
  -- the tuple in the variable `U`
  have sq : ∀ i, √(D.S.a i) * √(D.S.a i) = D.S.a i := fun i => Real.mul_self_sqrt (hS.pos i).le
  have ns : ∀ (W : Tup D.S) (w : Fin D.S.n → Blk J e), (∀ i, W i = √(D.S.a i) • w i) →
      √(∑ i, D.S.a i * ‖w i‖ ^ 2) = ‖W‖ := fun W w h => by
    rw [PiLp.norm_eq_of_L2]
    congr 1
    exact sum_congr rfl fun i _ => by
      rw [h, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hS.pos i).le]
  set U : Tup D.S := WithLp.toLp 2 fun i => √(D.S.a i) • z i with hU
  have Ui : ∀ i, U i = √(D.S.a i) • z i := fun _ => rfl
  have Zz : ∀ i, Zp i U = z i := fun i => by
    rw [Zp_apply, Ui, inv_smul_smul₀ (sqrt_pos hS i).ne']
  have qq : q = qU U := by
    refine PTwo.ext_meas ?_
    rw [hq, qU_meas hS, CodeArr.atomic]
    exact sum_congr rfl fun i _ => by rw [Zz]
  have cU : Cen U := by
    unfold Cen
    rw [← zc]
    exact sum_congr rfl fun i _ => by rw [Ui, smul_smul, sq]
  have cx : Cen x := cen_odd hS (site hS)
  have c0 : Cen (0 : Tup D.S) := by
    unfold Cen
    exact sum_eq_zero fun i _ => by rw [PiLp.zero_apply, smul_zero]
  have nU : ‖U‖ ≤ R0 := by
    rw [← ns U z Ui]
    refine (Real.sqrt_le_sqrt (y := |ρ| ^ 2) ?_).trans ?_
    · have h : ∀ i, D.S.a i * ‖z i‖ ^ 2 ≤ D.S.a i * |ρ| ^ 2 := fun i =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((zb i).trans (le_abs_self _)) 2) (hS.pos i).le
      refine (sum_le_sum fun i _ => h i).trans_eq ?_
      rw [← sum_mul, hS.sum_one, one_mul]
    · rw [Real.sqrt_sq (abs_nonneg _)]
      exact le_add_of_nonneg_right (norm_nonneg _)
  have nx : ‖x‖ ≤ R0 := le_add_of_nonneg_left (abs_nonneg _)
  have n0 : ‖(0 : Tup D.S)‖ ≤ R0 := by rw [norm_zero]; exact R00
  -- the field
  have F0v : Ftup (D.p₁ t) ε (0 : Tup D.S) = 0 := by
    have h := congrArg Subtype.val (Ft_zero hS (D.p₁ t) ev ε)
    exact h
  have Fx : Ftup (D.p₁ t) ε x = 0 := by
    have h := congrArg Subtype.val (Ft_site hS D.block₁ ti ev ε hε)
    exact h
  have G0 : F0t (0 : Tup D.S) = 0 := by
    refine PiLp.ext fun i => ?_
    change (0 : Tup D.S) i - ∑ j, ⟪(0 : Tup D.S) j, (0 : Tup D.S) i⟫ • (0 : Tup D.S) j = 0
    simp only [PiLp.zero_apply, smul_zero, sum_const_zero, sub_zero]
  have Gx : F0t x = 0 := by
    have h := congrArg Subtype.val (F0_site hS)
    rw [F0t_coe] at h
    exact h
  have lip : ∀ W : Tup D.S, Cen W → ‖W‖ ≤ R0 → Ftup (D.p₁ t) ε W = 0 → F0t W = 0 →
      ‖Ftup (D.p₁ t) ε U‖ ≤ (K + (1 + 3 * R0 ^ 2)) * ‖U - W‖ := by
    intro W cW nW FW GW
    have h := hK t t0 tt tt1 ε hε ev U W cU cW nU nW
    rw [FW, GW, sub_zero, sub_zero] at h
    have g := F0t_lip R00 U W nU nW
    rw [GW, sub_zero] at g
    have s := norm_add_le (Ftup (D.p₁ t) ε U - F0t U) (F0t U)
    rw [sub_add_cancel] at s
    have kt : K * t * ‖U - W‖ ≤ K * ‖U - W‖ :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right K0 t1) (norm_nonneg _)
    rw [add_mul]
    exact s.trans (add_le_add (h.trans kt) g)
  have lhs : √(∑ i, D.S.a i * ‖ε.1 • velocity ε q (D.p₁ t) (z i)‖ ^ 2) = ‖Ftup (D.p₁ t) ε U‖ :=
    ns _ _ fun i => by
      rw [qq, ← Zz i]
      rfl
  have r1 : √(∑ i, D.S.a i * ‖z i‖ ^ 2) = ‖U - 0‖ := by
    rw [sub_zero]; exact ns U z Ui
  have r2 : √(∑ i, D.S.a i * ‖z i - D.S.x i‖ ^ 2) = ‖U - x‖ :=
    ns _ _ fun i => by
      rw [PiLp.sub_apply, smul_sub, Ui]
      rfl
  have K1 : 0 ≤ K + (1 + 3 * R0 ^ 2) := by positivity
  rw [lhs, r1, r2, mul_min_of_nonneg _ _ K1]
  exact le_min (lip 0 c0 n0 F0v G0) (lip x cx nx Fx Gx)

end SGF.EndText
