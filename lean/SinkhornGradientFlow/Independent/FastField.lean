module

public import SinkhornGradientFlow.Independent.FastComp

/-! # Lemma `ng:lem:fast` (line 16782): `F_t = (I - Σ(Z)) Z + R_t` with `R_t` Lipschitz of constant `O(t)`

The expansion of Lemma `ng:lem:expansion` (C.2) is used with its bounds on the derivatives in the labels, since the
positions also enter through the self potential. -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set Finset SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat ContDiff

noncomputable section

namespace SGF.Fast

variable {J e : ℕ} [NeZero J] {S : SiteArray J e} {v : ZMod J → E (J - 1)} {η : ℝ}

/-- **`F_t - F₀` is Lipschitz of constant `O(t)`** on every ball -/
theorem field_lip (hS : S.IsCode v η) {δ θ₀ t₁ c₀ : ℝ} {Ck : ℕ → ℝ} {p : ℝ → PTwo (Blk J e)}
    {r : ℝ → Blk J e → ℝ} (hp : IsBlockFamily S δ θ₀ t₁ c₀ Ck p r) (c0 : 0 < c₀) (t10 : 0 < t₁) {R0 : ℝ}
    (R00 : 0 ≤ R0) :
    ∃ t₀ K : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ 0 ≤ K ∧ ∀ t, 0 < t → t < t₀ → t < t₁ → ∀ ε : Coeff, ε.1 = t⁻¹ →
      ∀ ev : (p t).meas.map Neg.neg = (p t).meas, ∀ U U' : Tup S, Cen U → Cen U' → ‖U‖ ≤ R0 → ‖U'‖ ≤ R0 →
        ‖(Ftup (p t) ε U - F0t U) - (Ftup (p t) ε U' - F0t U')‖ ≤ K * t * ‖U - U'‖ := by
  classical
  obtain ⟨a, C₁, a0, mom⟩ := target_moments hp
  set Tt := Ioo (0 : ℝ) (min t₁ 1) with hTt
  have poly := poly_lip hS (T := Tt) (fun t ht => ⟨ht.1, ht.2.le.trans (min_le_right _ _)⟩) p
    (fun β => ⟨_, fun t ht => ((mom t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩).2.2 β).2⟩) R0
  choose Kp Kp0 hKp using poly
  obtain ⟨tr, KR, tr0, tr1, KR0, hrem⟩ := rem_lip hS (C₁ := C₁) a0 R00
  set Kik : Fin S.n → (Fin (J - 1) ⊕ Fin e) → ℝ := fun i k => |θ₀| + √(S.a i) * (Kp i k + KR) with hKik
  refine ⟨min tr (min 1 t₁), ∑ i, ∑ k, Kik i k, lt_min tr0 (lt_min one_pos t10),
    (min_le_right _ _).trans (min_le_left _ _),
    sum_nonneg fun i _ => sum_nonneg fun k _ => add_nonneg (abs_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (Kp0 i k) KR0)), ?_⟩
  intro t t0 tt tt1 ε hε ev U U' cU cU' hU hU'
  have ht : t ∈ Ioo 0 t₁ := ⟨t0, tt1⟩
  have t1' : t ≤ 1 := tt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have tT : t ∈ Tt := ⟨t0, lt_min tt1 (tt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))⟩
  obtain ⟨ia, la, mon⟩ := mom t ht
  have gp : HasGaussianMoment (p t).meas := ⟨a, a0, ia⟩
  have cov : ∀ y : Blk J e, ∫ z, ⟪y, z⟫ ^ 2 ∂(p t).meas = (1 - θ₀ * t ^ 30) * ‖y‖ ^ 2 := by
    intro y
    have := Target.block_cov hp c0 ht y y
    rw [real_inner_self_eq_norm_sq] at this
    rw [← this]
    exact integral_congr_ae (.of_forall fun z => by
      change ⟪y, z⟫ ^ 2 = ⟪z, y⟫ * ⟪z, y⟫
      rw [real_inner_comm, sq])
  have cm := comps hS (θ₀ := θ₀) t0.ne' ε hε (p t) ev gp (target_allMoments hp ht) (fun α => (mon α).1) cov
  set b := fun k : Fin (J - 1) ⊕ Fin e => (bv k : Blk J e) with hb
  have bn : ∀ k, ‖b k‖ = 1 := fun k => by simp [hb]
  -- conclusion
  have each : ∀ (i : Fin S.n) (k : Fin (J - 1) ⊕ Fin e),
      |⟪((Ftup (p t) ε U - F0t U) - (Ftup (p t) ε U' - F0t U')) i, b k⟫|
        ≤ Kik i k * t * ‖U - U'‖ := by
    intro i k
    change |⟪(Ftup (p t) ε U - F0t U) i - (Ftup (p t) ε U' - F0t U') i, bv k⟫| ≤ _
    rw [inner_sub_left, cm U cU, cm U' cU']
    have P := (hKp i k t tT U U' hU hU').2
    have Q := hrem t t0 (tt.trans_le (min_le_left _ _)) ε hε (p t) ia la U U' hU hU' i k
    change |-(θ₀ * t ^ 30) * ⟪U i, b k⟫ - √(S.a i) * (t * Pt (p t) t U i k + t⁻¹ * Qt ε (p t) U i k)
      - (-(θ₀ * t ^ 30) * ⟪U' i, b k⟫
        - √(S.a i) * (t * Pt (p t) t U' i k + t⁻¹ * Qt ε (p t) U' i k))| ≤ _
    set P1 := Pt (p t) t U i k
    set P2 := Pt (p t) t U' i k
    set Q1 := Qt ε (p t) U i k
    set Q2 := Qt ε (p t) U' i k
    have C : |⟪U i, b k⟫ - ⟪U' i, b k⟫| ≤ ‖U - U'‖ := by
      rw [← inner_sub_left, ← PiLp.sub_apply]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [bn, mul_one]
      exact PiLp.norm_apply_le _ i
    have e : -(θ₀ * t ^ 30) * ⟪U i, b k⟫ - √(S.a i) * (t * P1 + t⁻¹ * Q1)
        - (-(θ₀ * t ^ 30) * ⟪U' i, b k⟫ - √(S.a i) * (t * P2 + t⁻¹ * Q2))
        = -(θ₀ * t ^ 30) * (⟪U i, b k⟫ - ⟪U' i, b k⟫)
          + -(√(S.a i) * (t * (P1 - P2) + t⁻¹ * (Q1 - Q2))) := by ring
    rw [e]
    have T1 : |-(θ₀ * t ^ 30) * (⟪U i, b k⟫ - ⟪U' i, b k⟫)| ≤ |θ₀| * t * ‖U - U'‖ := by
      rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (pow_nonneg t0.le 30)]
      refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) C (abs_nonneg _)
        (mul_nonneg (abs_nonneg _) t0.le)
      have := pow_le_pow_of_le_one t0.le t1' (show 1 ≤ 30 by norm_num)
      rwa [pow_one] at this
    have T2 : |t * (P1 - P2) + t⁻¹ * (Q1 - Q2)| ≤ t * ((Kp i k + KR) * ‖U - U'‖) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos t0, abs_of_pos (inv_pos.2 t0), add_mul, mul_add]
      refine add_le_add (mul_le_mul_of_nonneg_left P t0.le) ?_
      refine (mul_le_mul_of_nonneg_left Q (inv_pos.2 t0).le).trans_eq ?_
      rw [mul_assoc t t, ← mul_assoc t⁻¹ t, inv_mul_cancel₀ t0.ne', one_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg (√(S.a i) * _), abs_mul √(S.a i), abs_of_nonneg (Real.sqrt_nonneg (S.a i))]
    refine (add_le_add T1 (mul_le_mul_of_nonneg_left T2 (Real.sqrt_nonneg _))).trans_eq ?_
    rw [hKik]; ring
  set D := (Ftup (p t) ε U - F0t U) - (Ftup (p t) ε U' - F0t U') with hD
  have nle : ‖D‖ ≤ ∑ i, ∑ k, |⟪D i, b k⟫| := by
    have h1 : ‖D‖ ≤ ∑ i, ‖D i‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)).1 ?_
      rw [PiLp.norm_sq_eq_of_L2]
      exact sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
    refine h1.trans (sum_le_sum fun i _ => ?_)
    have r := (EuclideanSpace.basisFun (Fin (J - 1) ⊕ Fin e) ℝ).sum_repr' (D i)
    conv_lhs => rw [← r]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
    rw [norm_smul, (EuclideanSpace.basisFun (Fin (J - 1) ⊕ Fin e) ℝ).orthonormal.1 k, mul_one, Real.norm_eq_abs,
      real_inner_comm, EuclideanSpace.basisFun_apply]
  refine nle.trans ((sum_le_sum fun i _ => sum_le_sum fun k _ => each i k).trans_eq ?_)
  simp only [← sum_mul]

/-- the same on odd tuples -/
theorem field_lip_odd (hS : S.IsCode v η) {δ θ₀ t₁ c₀ : ℝ} {Ck : ℕ → ℝ} {p : ℝ → PTwo (Blk J e)}
    {r : ℝ → Blk J e → ℝ} (hp : IsBlockFamily S δ θ₀ t₁ c₀ Ck p r) (c0 : 0 < c₀) (t10 : 0 < t₁) {R0 : ℝ}
    (R00 : 0 ≤ R0) :
    ∃ t₀ K : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ 0 ≤ K ∧ ∀ t, 0 < t → t < t₀ → t < t₁ → ∀ ε : Coeff, ε.1 = t⁻¹ →
      ∀ ev : (p t).meas.map Neg.neg = (p t).meas, ∀ U U' : Odd S, ‖U‖ ≤ R0 → ‖U'‖ ≤ R0 →
        ‖(Ft hS (p t) ev ε U - F0 U) - (Ft hS (p t) ev ε U' - F0 U')‖ ≤ K * t * ‖U - U'‖ := by
  obtain ⟨t₀, K, a, b, c, h⟩ := field_lip hS hp c0 t10 R00
  refine ⟨t₀, K, a, b, c, fun t x y z ε hε ev U U' hU hU' => ?_⟩
  have := h t x y z ε hε ev (U : Tup S) (U' : Tup S) (cen_odd hS U) (cen_odd hS U') hU hU'
  rw [← F0t_coe, ← F0t_coe] at this
  exact this

end SGF.Fast
