module

public import SinkhornGradientFlow.Independent.FastPoly
public import SinkhornGradientFlow.Independent.ExpansionMain

/-! # Lemma `ng:lem:fast` (lines 16784-16795): the remainder `R_t` is `O(t²)`-Lipschitz in the positions -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set Finset SGF Metric
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat ContDiff

noncomputable section

namespace SGF.Fast

open SGF.Ident

variable {J e : ℕ} [NeZero J] {S : SiteArray J e} {v : ZMod J → E (J - 1)} {η : ℝ}

omit [NeZero J] in
lemma norm_top_le {Ω F : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup F]
    {f : Lp F ⊤ μ} {C : ℝ} (C0 : 0 ≤ C) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : ‖f‖ ≤ C := by
  refine (Lp.norm_le_of_ae_bound C0 h).trans_eq ?_
  have : measureUnivNNReal μ = 1 := by simp [measureUnivNNReal]
  rw [this, NNReal.coe_one, Real.one_rpow, one_mul]

/-- `∇R_t(Z_i) · e_k`, `R_t` the remainder of the expansion at `q_Z` -/
def Qt (ε : Coeff) (p : PTwo (Blk J e)) (U : Tup S) (i : Fin S.n) (k : Fin (J - 1) ⊕ Fin e) : ℝ :=
  fderiv ℝ (remainderJ (Mom.EnU (Fin (J - 1) ⊕ Fin e)) ε (qU U) p) (Zp i U) (bv k)

lemma contDiff_remainderJ (ε : Coeff) (q : PTwo (Blk J e)) {p : PTwo (Blk J e)} (gp : HasGaussianMoment p.meas) :
    ContDiff ℝ ∞ (remainderJ (Mom.EnU (Fin (J - 1) ⊕ Fin e)) ε q p) := by
  have : remainderJ (Mom.EnU (Fin (J - 1) ⊕ Fin e)) ε q p = fun x => energyJ ε q p x - ∑ n ∈ Finset.Icc 1 49,
      ε.1⁻¹ ^ (n - 1) * momentJ (Mom.EnU (Fin (J - 1) ⊕ Fin e) n) n q.meas p.meas x := rfl
  rw [this]
  exact ((energyJ_smooth_velocity ε q p gp).1).sub
    (ContDiff.sum fun n _ => contDiff_const.mul (contDiff_momentJ _ _ _ n))

theorem rem_lip (hS : S.IsCode v η) {a C₁ : ℝ} (a0 : 0 < a) {R0 : ℝ} (R00 : 0 ≤ R0) :
    ∃ t₀ K : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ 0 ≤ K ∧ ∀ t, 0 < t → t < t₀ → ∀ ε : Coeff, ε.1 = t⁻¹ → ∀ p : PTwo (Blk J e),
      Integrable (fun y => Real.exp (a * ‖y‖ ^ 2)) p.meas → ∫ y, Real.exp (a * ‖y‖ ^ 2) ∂p.meas ≤ C₁ →
      ∀ U U' : Tup S, ‖U‖ ≤ R0 → ‖U'‖ ≤ R0 → ∀ i k,
        |Qt ε p U i k - Qt ε p U' i k| ≤ t * t * (K * ‖U - U'‖) := by
  classical
  set Ms := ∑ j : Fin S.n, (√(S.a j))⁻¹ with hMs
  have Ms0 : 0 ≤ Ms := sum_nonneg fun _ _ => inv_nonneg.2 (Real.sqrt_nonneg _)
  set b := fun k : Fin (J - 1) ⊕ Fin e => (bv k : Blk J e) with hb
  have bn : ∀ k, ‖b k‖ = 1 := fun k => by simp [hb]
  have P1 := prob_lab hS
  obtain ⟨N, hN0, hN1, hN2⟩ : ∃ N : ℕ, Ident.N0 a C₁ ≤ N ∧ Cj a C₁ 1 ≤ N ∧ Cj a C₁ 2 ≤ N :=
    ⟨Ident.N0 a C₁ + ⌈Cj a C₁ 1⌉₊ + ⌈Cj a C₁ 2⌉₊, by omega,
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Cj a C₁ 1⌉₊ ≤ Ident.N0 a C₁ + ⌈Cj a C₁ 1⌉₊ + ⌈Cj a C₁ 2⌉₊)),
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Cj a C₁ 2⌉₊ ≤ Ident.N0 a C₁ + ⌈Cj a C₁ 1⌉₊ + ⌈Cj a C₁ 2⌉₊))⟩
  obtain ⟨te, te0, hte⟩ := exists_t0 1 N
  have Cj0 : ∀ j, 0 ≤ Cj a C₁ j := fun j => by unfold Cj; positivity
  set KR := (Cj a C₁ 1 + Cj a C₁ 2) * Ms with hKR
  have KR0 : 0 ≤ KR := mul_nonneg (add_nonneg (Cj0 _) (Cj0 _)) Ms0
  refine ⟨min (min te (Real.exp (-(Ms * R0 + 1) ^ 2))) (min 1 (Real.exp (-1))), KR,
    lt_min (lt_min te0 (Real.exp_pos _)) (lt_min one_pos (Real.exp_pos _)),
    (min_le_right _ _).trans (min_le_left _ _), KR0, ?_⟩
  intro t t0 tt ε hε p ia la U U' hU hU' i k
  have tte : t < te := tt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have t1' : t ≤ 1 := tt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  set L := 1 * √(Real.log (1 / t)) with hL
  have lg : ∀ c : ℝ, 0 ≤ c → t < Real.exp (-c ^ 2) → c ≤ L := by
    intro c c0' h
    have h1 := Real.log_lt_log t0 h
    rw [Real.log_exp] at h1
    have h2 : c ^ 2 ≤ Real.log (1 / t) := by rw [one_div, Real.log_inv]; linarith
    rw [hL, one_mul]
    exact Real.le_sqrt_of_sq_le h2
  have L1 : 1 ≤ L := by
    refine lg 1 zero_le_one (tt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans_eq ?_)))
    norm_num
  have LR : Ms * R0 ≤ L := by
    have := lg (Ms * R0 + 1) (by positivity) (tt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    linarith
  have sm := hte t t0 tte L hL L1
  have base1 : 1 ≤ 3 * (L + 3) := by linarith
  have small : Small a C₁ L t := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ base1 hN0) t0.le) sm
  have decay : ∀ j, Cj a C₁ j ≤ N → t ^ 49 * (1 + L) ^ Cj a C₁ j ≤ t * t := by
    intro j hj
    have h1 : (1 + L) ^ Cj a C₁ j ≤ (3 * (L + 3)) ^ N := by
      refine (Real.rpow_le_rpow (by linarith) (by linarith : 1 + L ≤ 3 * (L + 3)) (Cj0 j)).trans ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le base1 hj
    have h2 : t * (1 + L) ^ Cj a C₁ j ≤ 1 := (mul_le_mul_of_nonneg_left h1 t0.le).trans sm.le
    have h3 : t ^ 49 * (1 + L) ^ Cj a C₁ j = t ^ 48 * (t * (1 + L) ^ Cj a C₁ j) := by ring
    rw [h3]
    refine (mul_le_of_le_one_right (pow_nonneg t0.le _) h2).trans ?_
    rw [← sq]
    exact pow_le_pow_of_le_one t0.le t1' (by norm_num)
  set T : Ident.Target (Fin (J - 1) ⊕ Fin e) a C₁ := ⟨p, a0, ia, la⟩ with hT
  have Tp : T.p = p := rfl
  have gp : HasGaussianMoment p.meas := ⟨a, a0, ia⟩
  -- the labels
  have Ym : ∀ U : Tup S, MemLp (fun i => Zp i U) ⊤ (lab S) := fun U =>
    MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable (Ms * ‖U‖) (.of_forall fun i => sum_norm_le U i)
  set Y : Tup S → Lp (Blk J e) ⊤ (lab S) := fun U => (Ym U).toLp _ with hY
  have Yn : ∀ U : Tup S, ‖Y U‖ ≤ Ms * ‖U‖ := fun U => by
    have h : ∀ᵐ i ∂lab S, ‖Y U i‖ ≤ Ms * ‖U‖ := by
      filter_upwards [(Ym U).coeFn_toLp] with i hi
      rw [hi]; exact sum_norm_le U i
    exact norm_top_le (mul_nonneg Ms0 (norm_nonneg _)) h
  have Yd : ‖Y U - Y U'‖ ≤ Ms * ‖U - U'‖ := by
    have : Y U - Y U' = Y (U - U') := by
      simp only [hY]
      rw [← MemLp.toLp_sub]
      exact MemLp.toLp_congr _ _ (.of_forall fun i => by simp only [Pi.sub_apply, map_sub])
    rw [this]; exact Yn _
  have law : ∀ U : Tup S, lawOfBdd (Y U) = qU U := fun U => by
    refine PTwo.ext_meas ?_
    rw [Ident.lawOfBdd_meas, qU_meas hS, Measure.map_congr ((Ym U).coeFn_toLp), map_lab hS]
  have YL : ∀ U : Tup S, ‖U‖ ≤ R0 → ‖Y U‖ ≤ L := fun U hU =>
    (Yn U).trans ((mul_le_mul_of_nonneg_left hU Ms0).trans LR)
  have ZL : ∀ (U : Tup S) i, ‖U‖ ≤ R0 → ‖Zp i U‖ ≤ L := fun U i hU =>
    (sum_norm_le U i).trans ((mul_le_mul_of_nonneg_left hU Ms0).trans LR)
  set R : Tup S → Blk J e → ℝ := fun U => remainderJ (Mom.EnU (Fin (J - 1) ⊕ Fin e)) ε (qU U) p with hR
  have Jd : ∀ (U : Tup S) n, ContDiff ℝ ∞ (momentJ (Mom.EnU (Fin (J - 1) ⊕ Fin e) n) n (qU U).meas p.meas) :=
    fun U n => contDiff_momentJ _ _ _ n
  have Es : ∀ U : Tup S, ContDiff ℝ ∞ (energyJ ε (qU U) p) := fun U =>
    (energyJ_smooth_velocity ε (qU U) p gp).1
  have Rs : ∀ U : Tup S, ContDiff ℝ ∞ (R U) := fun U => contDiff_remainderJ ε _ gp
  have GjR : ∀ (j : ℕ) (w : Fin j → Blk J e) (x : Blk J e) (U : Tup S),
      Gj (P := lab S) T ε w x (Y U) = iteratedFDeriv ℝ j (R U) x w := fun j w x U => by
    unfold Gj
    rw [law U, Tp]
  -- the remainder is Lipschitz in the tuple, through the law and through the point
  change |fderiv ℝ (R U) (Zp i U) (b k) - fderiv ℝ (R U') (Zp i U') (b k)| ≤ t * t * (KR * ‖U - U'‖)
  have one : ∀ (x : Blk J e) (W : Tup S), Gj (P := lab S) T ε ![b k] x (Y W) = fderiv ℝ (R W) x (b k) := by
    intro x W
    rw [GjR, iteratedFDeriv_one_apply]
    rfl
  have pv : ∏ i : Fin 1, ‖(![b k] : Fin 1 → Blk J e) i‖ = 1 := by simp [bn]
  -- through the law
  have A : |fderiv ℝ (R U) (Zp i U) (b k) - fderiv ℝ (R U') (Zp i U) (b k)|
      ≤ Cj a C₁ 1 * t ^ 49 * (1 + L) ^ Cj a C₁ 1 * ‖Y U - Y U'‖ := by
    rw [← one, ← one, ← Real.norm_eq_abs]
    have x0 := ZL U i hU
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := closedBall (0 : Lp (Blk J e) ⊤ (lab S)) L)
      (f := Gj (P := lab S) T ε ![b k] (Zp i U)) (fun X hX => ?_) (fun X hX => ?_) (convex_closedBall _ _)
      (mem_closedBall_zero_iff.2 (YL U' hU')) (mem_closedBall_zero_iff.2 (YL U hU))
    · exact (Gj_contDiffAt T ε ![b k] t0 hε L1 small (mem_closedBall_zero_iff.1 hX) x0).differentiableAt
        (by norm_num)
    · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg (Cj0 _) (pow_nonneg t0.le _))
        (Real.rpow_nonneg (by linarith) _)) fun h => ?_
      have g := Gj_bound T ε ![b k] t0 hε L1 small (mem_closedBall_zero_iff.1 hX) x0 (k := 1) (by norm_num)
        ![h]
      rw [iteratedFDeriv_one_apply] at g
      have ph : ∏ i : Fin 1, ‖(![h] : Fin 1 → Lp (Blk J e) ⊤ (lab S)) i‖ = ‖h‖ := by simp
      rw [ph, pv, mul_one] at g
      rw [Real.norm_eq_abs]
      exact g
  -- through the point
  have B : |fderiv ℝ (R U') (Zp i U) (b k) - fderiv ℝ (R U') (Zp i U') (b k)|
      ≤ Cj a C₁ 2 * t ^ 49 * (1 + L) ^ Cj a C₁ 2 * ‖Zp i U - Zp i U'‖ := by
    rw [← Real.norm_eq_abs]
    have dR : Differentiable ℝ (fderiv ℝ (R U')) :=
      ((Rs U').fderiv_right (m := ∞) (by norm_num)).differentiable (by simp)
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := closedBall (0 : Blk J e) L)
      (f := fun x => fderiv ℝ (R U') x (b k)) (fun x _ => (dR x).clm_apply (differentiableAt_const _))
      (fun x hx => ?_) (convex_closedBall _ _) (mem_closedBall_zero_iff.2 (ZL U' i hU'))
      (mem_closedBall_zero_iff.2 (ZL U i hU))
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg (Cj0 _) (pow_nonneg t0.le _))
      (Real.rpow_nonneg (by linarith) _)) fun h => ?_
    have e2 : fderiv ℝ (fun x => fderiv ℝ (R U') x (b k)) x h
        = Gj (P := lab S) T ε ![h, b k] x (Y U') := by
      rw [fderiv_clm_apply (dR x) (differentiableAt_const _), GjR, iteratedFDeriv_two_apply]
      simp
    rw [e2, Real.norm_eq_abs]
    have g := Gj_bound T ε ![h, b k] t0 hε L1 small (YL U' hU') (mem_closedBall_zero_iff.1 hx) (k := 0)
      (by norm_num) (P := lab S) ![]
    rw [iteratedFDeriv_zero_apply] at g
    have ph : ∏ i : Fin 2, ‖(![h, b k] : Fin 2 → Blk J e) i‖ = ‖h‖ := by simp [Fin.prod_univ_two, bn]
    have pe : ∏ i : Fin 0, ‖(![] : Fin 0 → Lp (Blk J e) ⊤ (lab S)) i‖ = 1 := prod_of_isEmpty _
    rw [ph, pe, mul_one] at g
    exact g
  have Zd : ‖Zp i U - Zp i U'‖ ≤ Ms * ‖U - U'‖ := by
    rw [← map_sub]; exact sum_norm_le _ i
  have A' : |fderiv ℝ (R U) (Zp i U) (b k) - fderiv ℝ (R U') (Zp i U) (b k)|
      ≤ Cj a C₁ 1 * (t * t) * (Ms * ‖U - U'‖) := by
    refine A.trans ?_
    rw [mul_assoc (Cj a C₁ 1)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (decay 1 hN1) (Cj0 _)) Yd (norm_nonneg _)
      (mul_nonneg (Cj0 _) (mul_nonneg t0.le t0.le))
  have B' : |fderiv ℝ (R U') (Zp i U) (b k) - fderiv ℝ (R U') (Zp i U') (b k)|
      ≤ Cj a C₁ 2 * (t * t) * (Ms * ‖U - U'‖) := by
    refine B.trans ?_
    rw [mul_assoc (Cj a C₁ 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (decay 2 hN2) (Cj0 _)) Zd (norm_nonneg _)
      (mul_nonneg (Cj0 _) (mul_nonneg t0.le t0.le))
  refine (abs_sub_le _ (fderiv ℝ (R U') (Zp i U) (b k)) _).trans ((add_le_add A' B').trans_eq ?_)
  rw [hKR]; ring

end SGF.Fast
