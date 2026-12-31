module

public import SinkhornGradientFlow.Independent.FastExp
public import SinkhornGradientFlow.Independent.FastTarget
public import SinkhornGradientFlow.Flow.Empirical

/-! # (ng:eq:fast-exp), lines 16783 to 16788 -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set Finset SGF Metric
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat ContDiff

noncomputable section

namespace SGF.Fast

/-- a map that vanishes on a subspace has no derivatives along it -/
lemma iteratedFDeriv_apply_eq_zero_of_vanish {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {D : E → F} (V : Submodule ℝ E) (hD : ∀ x ∈ V, D x = 0) {x : E}
    (hx : x ∈ V) (c : ContDiffAt ℝ 2 D x) {k : ℕ} (hk : k ≤ 2) (h : Fin k → E) (hh : ∀ l, h l ∈ V) :
    iteratedFDeriv ℝ k D x h = 0 := by
  have line : ∀ u : E, HasDerivAt (fun s : ℝ => x + s • u) u 0 := fun u => by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  have first : ∀ y ∈ V, DifferentiableAt ℝ D y → ∀ u ∈ V, fderiv ℝ D y u = 0 := by
    intro y hy d u hu
    have l : HasDerivAt (fun s : ℝ => y + s • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add y
    have d0 : HasFDerivAt D (fderiv ℝ D y) (y + (0 : ℝ) • u) := by
      rw [zero_smul, add_zero]
      exact d.hasFDerivAt
    have h1 := d0.comp_hasDerivAt (0 : ℝ) l
    have h2 : HasDerivAt (fun s : ℝ => D (y + s • u)) 0 0 := by
      refine (hasDerivAt_const (0 : ℝ) (0 : F)).congr_of_eventuallyEq (.of_forall fun s => ?_)
      exact hD _ (V.add_mem hy (V.smul_mem s hu))
    exact h1.unique h2
  rcases k with - | - | - | k
  · rw [iteratedFDeriv_zero_apply]
    exact hD x hx
  · rw [iteratedFDeriv_one_apply]
    exact first x hx (c.differentiableAt (by norm_num)) _ (hh 0)
  · rw [iteratedFDeriv_two_apply]
    have dd : DifferentiableAt ℝ (fderiv ℝ D) x :=
      (c.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have d0 : HasFDerivAt (fderiv ℝ D) (fderiv ℝ (fderiv ℝ D) x) (x + (0 : ℝ) • h 0) := by
      rw [zero_smul, add_zero]
      exact dd.hasFDerivAt
    have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ D (x + s • h 0) (h 1)) (fderiv ℝ (fderiv ℝ D) x (h 0) (h 1)) 0 :=
      (ContinuousLinearMap.apply ℝ F (h 1)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (d0.comp_hasDerivAt (0 : ℝ) (line (h 0)))
    have t : Tendsto (fun s : ℝ => x + s • h 0) (𝓝 0) (𝓝 x) := by
      have := (line (h 0)).continuousAt.tendsto
      simpa using this
    have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ D (x + s • h 0) (h 1)) 0 0 := by
      refine (hasDerivAt_const (0 : ℝ) (0 : F)).congr_of_eventuallyEq ?_
      filter_upwards [t.eventually (c.eventually (by simp))] with s hs
      exact first _ (V.add_mem hx (V.smul_mem s (hh 0))) (hs.differentiableAt (by norm_num)) _ (hh 1)
    exact h1.unique h2
  · omega

lemma smul_rearrange {M : Type*} [AddCommGroup M] [Module ℝ M] (x y c d : ℝ) (w : M) (h : y * y = d) :
    (y * (x * c)) • (y • w) = x • (d • (c • w)) := by
  subst h
  rw [smul_smul, smul_smul, smul_smul]
  congr 1
  ring

end SGF.Fast

namespace SGF.FastText

open SGF.Fast SGF.Ident SGF.Pot SGF.Bnd SGF.Fml SGF.Mom

variable {J e : ℕ} [NeZero J]

/-- **l. 16783–16788, (ng:eq:fast-exp)**: `F_t(Z) = (I - Σ(Z))Z + R_t(Z)` with `R_t(0) = 0` and `‖R_t‖_{C²} ≤ Ct` on
bounded sets of centred tuples: derivatives in centred directions. L. 16797 differs from this by `θ₀ t^30 Z` -/
theorem fast_expansion (D : BlockData J e) (ρ : ℝ) : ∃ K t₀ : ℝ, 0 < t₀ ∧ ∀ t, 0 < t → t < t₀ → t < D.t₁ →
    ∀ ε : Coeff, ε.1 = t⁻¹ →
      let R : (Fin D.S.n → Blk J e) → Fin D.S.n → Blk J e := fun Z => field ε (D.p t) D.a Z - limitField D.a Z
      R 0 = 0 ∧ ∀ Z, (∀ i, ‖Z i‖ ≤ ρ) → ContDiffAt ℝ 2 R Z ∧ (Centered D.a Z → ∀ k ≤ 2,
        ∀ h : Fin k → Fin D.S.n → Blk J e, (∀ l, Centered D.a (h l)) →
          ‖iteratedFDeriv ℝ k R Z h‖ ≤ K * t * ∏ l, ‖h l‖) := by
  classical
  obtain ⟨a, C₁, a0, mom⟩ := target_moments D.block
  set T := Ioo (0 : ℝ) (min D.t₁ 1) with hT
  have mem : ∀ t ∈ T, t ∈ Ioo 0 D.t₁ := fun t ht => ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  set R0 := |ρ| with hR0
  set Ms : Fin D.S.n → Fin (J - 1) ⊕ Fin e → ℝ → (Fin D.S.n → Blk J e) → ℝ := fun i k t Z =>
    (-1) * (D.θ₀ * t ^ 29 * Z i k + ∑ n ∈ Finset.Icc 3 49, t ^ (n - 3) * gJ (D.p t) n i k Z) with hMs
  have le1 : ∀ t ∈ T, ∀ n : ℕ, |t ^ n| ≤ 1 := fun t ht n => by
    rw [abs_of_nonneg (pow_nonneg ht.1.le _)]
    exact pow_le_one₀ ht.1.le (ht.2.le.trans (min_le_right _ _))
  have sbM : ∀ i k, SB T R0 (Ms i k) := by
    intro i k
    refine (SB.const (-1)).mul (((SB.param (fun t => D.θ₀ * t ^ 29) ⟨|D.θ₀|, fun t ht => ?_⟩).mul
      (SB.clm (coordCLM i k))).add (SB.sum _ fun n _ => (SB.param (fun t => t ^ (n - 3)) ⟨1, fun t ht => le1 t ht _⟩).mul
      (SB_gJ D.p (fun β => ⟨_, fun t ht => ((mom t (mem t ht)).2.2 β).2⟩) R0 n i k)))
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (le1 t ht _)
  have bd : ∃ Km, 0 ≤ Km ∧ ∀ i k, ∀ t ∈ T, ∀ Z : Fin D.S.n → Blk J e, ‖Z‖ ≤ R0 → ∀ m ≤ 2,
      ‖iteratedFDeriv ℝ m (Ms i k t) Z‖ ≤ Km := by
    choose Kf Kf0 hK using fun p : Fin D.S.n × (Fin (J - 1) ⊕ Fin e) => (sbM p.1 p.2).2
    refine ⟨∑ p, Kf p, sum_nonneg fun p _ => Kf0 p, fun i k t ht Z hZ m hm => ?_⟩
    exact (hK (i, k) t ht Z hZ m hm).trans (single_le_sum (fun p _ => Kf0 p) (mem_univ (i, k)))
  obtain ⟨Km, Km0, hKm⟩ := bd
  set L := R0 + 1 with hL
  have L1 : 1 ≤ L := le_add_of_nonneg_left (abs_nonneg _)
  set N := Nx a C₁ with hN
  set c := (3 * (L + 3)) ^ N with hc
  have c0 : 0 < c := by
    have : 0 < L + 3 := by linarith
    positivity
  set Kt : ℝ := (Fintype.card (Fin D.S.n × (Fin (J - 1) ⊕ Fin e)) : ℝ) * (Km + 2) with hKt
  refine ⟨Kt, min 1 c⁻¹, lt_min one_pos (inv_pos.2 c0), fun t t0 tt tD ε hε => ?_⟩
  have t1 : t < 1 := tt.trans_le (min_le_left _ _)
  have tT : t ∈ T := ⟨t0, lt_min tD t1⟩
  have small : t * (3 * (L + 3)) ^ Nx a C₁ < 1 := by
    have h := mul_lt_mul_of_pos_right (tt.trans_le (min_le_right _ _)) c0
    rwa [inv_mul_cancel₀ c0.ne'] at h
  intro R
  have td := mem t tT
  obtain ⟨ia, ile, mon⟩ := mom t td
  set Tg : Ident.Target (Fin (J - 1) ⊕ Fin e) a C₁ := ⟨D.p t, a0, ia, ile⟩ with hTg
  have gp : HasGaussianMoment (D.p t).meas := ⟨a, a0, ia⟩
  have ev : (D.p t).meas.map Neg.neg = (D.p t).meas := target_even D.block td
  have cov : ∀ y : Blk J e, ∫ z, ⟪y, z⟫ ^ 2 ∂(D.p t).meas = (1 - D.θ₀ * t ^ 30) * ‖y‖ ^ 2 := by
    intro y
    have := Target.block_cov D.block D.low_pos td y y
    rw [real_inner_self_eq_norm_sq] at this
    rw [← this]
    refine integral_congr_ae (.of_forall fun z => ?_)
    change ⟪y, z⟫ ^ 2 = ⟪z, y⟫ * ⟪z, y⟫
    rw [sq, real_inner_comm]
  have aw : ∀ Z : Fin D.S.n → Blk J e, discrete D.a Z = qU (S := D.S) (Uz Z) := by
    intro Z
    refine PTwo.ext_meas ?_
    have m : (discrete D.a Z).meas = discreteMeasure D.a Z := PTwo.meas_mk _ _
    rw [qU_Uz_meas D.code, m]
    unfold discreteMeasure
    rw [D.weights]
  -- the field through the momenta, at every tuple
  have fld : ∀ Z i, field ε (D.p t) D.a Z i = ∑ k, (-(t⁻¹ * ((∑ n ∈ Finset.Icc 1 49, t ^ (n - 1) * gJ (D.p t) n i k Z)
      + Qz ε (D.p t) i k Z))) • bv k := by
    intro Z i
    have coef : ∀ k, ⟪velocity ε (qU (S := D.S) (Uz Z)) (D.p t) (Z i), bv k⟫
        = -((∑ n ∈ Finset.Icc 1 49, t ^ (n - 1) * gJ (D.p t) n i k Z) + Qz ε (D.p t) i k Z) := by
      intro k
      set q := qU (S := D.S) (Uz Z) with hq
      have Jd : ∀ n, Differentiable ℝ (momentJ (Mom.EnU (Fin (J - 1) ⊕ Fin e) n) n q.meas (D.p t).meas) := fun n =>
        (contDiff_momentJ _ _ _ n).differentiable (by simp)
      have E1 : energyJ ε q (D.p t) = fun y => (∑ n ∈ Finset.Icc 1 49,
          t ^ (n - 1) * momentJ (Mom.EnU (Fin (J - 1) ⊕ Fin e) n) n q.meas (D.p t).meas y)
          + remainderJ (Mom.EnU (Fin (J - 1) ⊕ Fin e)) ε q (D.p t) y := by
        funext y
        have h : ε.1⁻¹ = t := by rw [hε, inv_inv]
        have r : remainderJ (Mom.EnU (Fin (J - 1) ⊕ Fin e)) ε q (D.p t) y = energyJ ε q (D.p t) y
            - ∑ n ∈ Finset.Icc 1 49, ε.1⁻¹ ^ (n - 1)
              * momentJ (Mom.EnU (Fin (J - 1) ⊕ Fin e) n) n q.meas (D.p t).meas y := rfl
        rw [r, h]
        ring
      have s : DifferentiableAt ℝ (fun y => ∑ n ∈ Finset.Icc 1 49,
          t ^ (n - 1) * momentJ (Mom.EnU (Fin (J - 1) ⊕ Fin e) n) n q.meas (D.p t).meas y) (Z i) :=
        DifferentiableAt.fun_sum fun n _ => ((Jd n) _).const_mul _
      have dR : DifferentiableAt ℝ (remainderJ (Mom.EnU (Fin (J - 1) ⊕ Fin e)) ε q (D.p t)) (Z i) :=
        (contDiff_remainderJ ε q gp).differentiable (by simp) _
      rw [(energyJ_smooth_velocity ε q (D.p t) gp).2 (Z i), inner_neg_left, gradient,
        InnerProductSpace.toDual_symm_apply, E1, fderiv_fun_add s dR,
        fderiv_fun_sum fun n _ => ((Jd n) _).const_mul _, add_apply, sum_apply]
      have hQ : fderiv ℝ (remainderJ (Mom.EnU (Fin (J - 1) ⊕ Fin e)) ε q (D.p t)) (Z i) (bv k)
          = Qz ε (D.p t) i k Z := rfl
      have hS : ∀ n ∈ Finset.Icc 1 49, (fderiv ℝ (fun y => t ^ (n - 1)
          * momentJ (Mom.EnU (Fin (J - 1) ⊕ Fin e) n) n q.meas (D.p t).meas y) (Z i)) (bv k)
          = t ^ (n - 1) * gJ (D.p t) n i k Z := by
        intro n _
        rw [fderiv_const_mul ((Jd n) _), smul_apply, smul_eq_mul]
        exact congrArg _ (fderiv_momentJ D.code (D.p t) n i k Z)
      rw [hQ, sum_congr rfl hS]
    have h1 : field ε (D.p t) D.a Z i = t⁻¹ • velocity ε (qU (S := D.S) (Uz Z)) (D.p t) (Z i) := by
      change ε.1 • velocity ε (discrete D.a Z) (D.p t) (Z i) = _
      rw [aw, hε]
    have h2 := (EuclideanSpace.basisFun (Fin (J - 1) ⊕ Fin e) ℝ).sum_repr'
      (velocity ε (qU (S := D.S) (Uz Z)) (D.p t) (Z i))
    simp only [EuclideanSpace.basisFun_apply] at h2
    rw [h1]
    conv_lhs => rw [← h2]
    rw [smul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [real_inner_comm, coef k, smul_smul, mul_neg]
  have cg : ∀ n i k, ContDiff ℝ ∞ (fun Z : Fin D.S.n → Blk J e => gJ (D.p t) n i k Z) := fun n i k =>
    (SB_gJ D.p (fun β => ⟨_, fun t ht => ((mom t (mem t ht)).2.2 β).2⟩) R0 n i k).1 t tT
  have cZ : ∀ i k, ContDiff ℝ ∞ (fun Z : Fin D.S.n → Blk J e => Z i k) := fun i k => (coordCLM i k).contDiff
  have qz : ∀ i k, ∀ Z : Fin D.S.n → Blk J e, ‖Z‖ ≤ R0 → ContDiffAt ℝ ∞ (Qz ε (D.p t) i k) Z ∧
      ∀ m ≤ 2, ‖iteratedFDeriv ℝ m (Qz ε (D.p t) i k) Z‖ ≤ 2 * t ^ 48 := fun i k Z hZ =>
    Qz_smooth D.code ε Tg t0 hε L1 small i k Z (hZ.trans_lt (lt_add_one _))
  have cR : ∀ Z : Fin D.S.n → Blk J e, ‖Z‖ ≤ R0 → ContDiffAt ℝ 2 R Z := by
    intro Z hZ
    have two : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
    have f : ContDiffAt ℝ 2 (field ε (D.p t) D.a) Z := by
      refine contDiffAt_pi.2 fun i => ?_
      have e1 : (fun Z => field ε (D.p t) D.a Z i) = fun Z => ∑ k,
          (-(t⁻¹ * ((∑ n ∈ Finset.Icc 1 49, t ^ (n - 1) * gJ (D.p t) n i k Z) + Qz ε (D.p t) i k Z))) • bv k :=
        funext fun Z => fld Z i
      rw [e1]
      refine ContDiffAt.sum fun k _ => ?_
      have s1 : ContDiffAt ℝ 2 (fun Z => ∑ n ∈ Finset.Icc 1 49, t ^ (n - 1) * gJ (D.p t) n i k Z) Z :=
        ContDiffAt.sum fun n _ => contDiffAt_const.mul ((cg n i k).of_le two).contDiffAt
      have s2 : ContDiffAt ℝ 2 (fun Z => -(t⁻¹ * ((∑ n ∈ Finset.Icc 1 49, t ^ (n - 1) * gJ (D.p t) n i k Z)
          + Qz ε (D.p t) i k Z))) Z := (contDiffAt_const.mul (s1.add ((qz i k Z hZ).1.of_le two))).neg
      exact s2.smul (contDiffAt_const (c := (bv k : Blk J e)))
    have g : ContDiff ℝ 2 (limitField (V := Blk J e) D.a) := by
      refine contDiff_pi.2 fun i => ?_
      have e1 : (fun Z : Fin D.S.n → Blk J e => limitField D.a Z i)
          = fun Z => Z i - ∑ j, D.a.1 j • (⟪Z j, Z i⟫ • Z j) := by
        funext Z
        simp only [limitField, tupleCov, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          innerSL_apply_apply]
      rw [e1]
      have pr : ∀ j : Fin D.S.n, ContDiff ℝ 2 (fun Z : Fin D.S.n → Blk J e => Z j) := fun j =>
        (ContinuousLinearMap.proj j : (Fin D.S.n → Blk J e) →L[ℝ] Blk J e).contDiff
      refine (pr i).sub (ContDiff.sum fun j _ => ?_)
      have inn : ContDiff ℝ 2 (fun Z : Fin D.S.n → Blk J e => ⟪Z j, Z i⟫) := (pr j).inner ℝ (pr i)
      exact (inn.smul (pr j)).const_smul (D.a.1 j)
    exact f.sub g.contDiffAt
  have R00 : R 0 = 0 := by
    funext i
    have v0 : velocity ε (qU (S := D.S) (Uz (S := D.S) 0)) (D.p t) 0 = 0 := by
      have e0 : Uz (S := D.S) 0 = ((0 : Odd D.S) : Tup D.S) := by
        refine PiLp.ext fun j => ?_
        change √(D.S.a j) • (0 : Blk J e) = 0
        rw [smul_zero]
      have h := velocity_neg D.code ε (0 : Odd D.S) ev 0
      rw [← e0, neg_zero] at h
      have two : (2 : ℝ) • velocity ε (qU (S := D.S) (Uz (S := D.S) 0)) (D.p t) 0 = 0 := by
        rw [two_smul]
        nth_rewrite 1 [h]
        exact neg_add_cancel _
      exact (smul_eq_zero.1 two).resolve_left two_ne_zero
    change ε.1 • velocity ε (discrete D.a 0) (D.p t) ((0 : Fin D.S.n → Blk J e) i) - limitField D.a 0 i = 0
    rw [aw, Pi.zero_apply, v0, smul_zero, zero_sub, neg_eq_zero]
    simp [limitField, tupleCov]
  refine ⟨R00, fun Z hZ => ?_⟩
  have nZ : ‖Z‖ ≤ R0 := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => (hZ i).trans (le_abs_self _)
  refine ⟨cR Z nZ, fun cen k hk h hcen => ?_⟩
  -- the expression that equals `R` on centred tuples
  set cf : Fin D.S.n × (Fin (J - 1) ⊕ Fin e) → (Fin D.S.n → Blk J e) → ℝ := fun p Z =>
    t * Ms p.1 p.2 t Z - t⁻¹ * Qz ε (D.p t) p.1 p.2 Z with hcf
  set Lm : Fin D.S.n × (Fin (J - 1) ⊕ Fin e) → (ℝ →L[ℝ] (Fin D.S.n → Blk J e)) := fun p =>
    (ContinuousLinearMap.single ℝ (fun _ : Fin D.S.n => Blk J e) p.1).comp
      (ContinuousLinearMap.toSpanSingleton ℝ (bv p.2 : Blk J e)) with hLm
  set G : (Fin D.S.n → Blk J e) → Fin D.S.n → Blk J e := fun Z => ∑ p, Lm p (cf p Z) with hG
  set V : Submodule ℝ (Fin D.S.n → Blk J e) :=
    LinearMap.ker (∑ j, D.a.1 j • (LinearMap.proj j : (Fin D.S.n → Blk J e) →ₗ[ℝ] Blk J e)) with hV
  have memV : ∀ Z : Fin D.S.n → Blk J e, Z ∈ V ↔ Centered D.a Z := by
    intro Z
    rw [hV, LinearMap.mem_ker, LinearMap.sum_apply]
    rfl
  have agree : ∀ Z ∈ V, R Z - G Z = 0 := by
    intro Z hZ
    rw [memV] at hZ
    have hW : Cen (S := D.S) (Uz Z) := by
      change ∑ j, √(D.S.a j) • (√(D.S.a j) • Z j) = 0
      refine (sum_congr rfl fun j _ => ?_).trans hZ
      rw [smul_smul, Real.mul_self_sqrt (D.code.pos j).le, D.weights]
    have cm := comps D.code (θ₀ := D.θ₀) t0.ne' ε hε (D.p t) ev gp (target_allMoments D.block td)
      (fun α => (mon α).1) cov (Uz Z) hW
    have coef : ∀ i k, ⟪R Z i, bv k⟫ = cf (i, k) Z := by
      intro i k
      have sa := sqrt_pos D.code i
      have e1 : (Ftup (D.p t) ε (Uz (S := D.S) Z) - F0t (Uz Z)) i = √(D.S.a i) • R Z i := by
        have f1 : (Ftup (D.p t) ε (Uz (S := D.S) Z)) i = √(D.S.a i) • field ε (D.p t) D.a Z i := by
          change √(D.S.a i) • ε.1 • velocity ε (qU (S := D.S) (Uz Z)) (D.p t) (Zp i (Uz Z)) = _
          rw [Zp_Uz D.code, ← aw]
          rfl
        have f2 : (F0t (Uz (S := D.S) Z)) i = √(D.S.a i) • limitField D.a Z i := by
          have g1 : (F0t (Uz (S := D.S) Z)) i = √(D.S.a i) • Z i
              - ∑ j, ⟪√(D.S.a j) • Z j, √(D.S.a i) • Z i⟫ • (√(D.S.a j) • Z j) := rfl
          have g2 : limitField D.a Z i = Z i - ∑ j, D.a.1 j • (⟪Z j, Z i⟫ • Z j) := by
            simp only [limitField, tupleCov, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
              innerSL_apply_apply]
          have g3 : ∀ j, ⟪√(D.S.a j) • Z j, √(D.S.a i) • Z i⟫ • (√(D.S.a j) • Z j)
              = √(D.S.a i) • (D.a.1 j • (⟪Z j, Z i⟫ • Z j)) := by
            intro j
            have ip : ⟪√(D.S.a j) • Z j, √(D.S.a i) • Z i⟫ = √(D.S.a j) * (√(D.S.a i) * ⟪Z j, Z i⟫) := by
              rw [real_inner_smul_left, real_inner_smul_right]
            have aj : √(D.S.a j) * √(D.S.a j) = D.a.1 j := by
              rw [Real.mul_self_sqrt (D.code.pos j).le]
              exact (congrFun D.weights j).symm
            rw [ip]
            exact smul_rearrange _ _ _ _ _ aj
          rw [g1, g2, smul_sub, smul_sum, sum_congr rfl fun j _ => g3 j]
        change (Ftup (D.p t) ε (Uz (S := D.S) Z)) i - (F0t (Uz (S := D.S) Z)) i
          = √(D.S.a i) • (field ε (D.p t) D.a Z i - limitField D.a Z i)
        rw [f1, f2, smul_sub]
      have h := cm i k
      have w : (Uz (S := D.S) Z) i = √(D.S.a i) • Z i := rfl
      have zk : ⟪Z i, bv k⟫ = Z i k := by
        rw [EuclideanSpace.inner_single_right]
        simp
      have pt : Pt (D.p t) t (Uz (S := D.S) Z) i k = ∑ n ∈ Finset.Icc 3 49, t ^ (n - 3) * gJ (D.p t) n i k Z := by
        refine sum_congr rfl fun n _ => ?_
        unfold dJm
        rw [Zp_Uz D.code]
        exact congrArg _ (fderiv_momentJ D.code (D.p t) n i k Z)
      have qt : Qt ε (D.p t) (Uz (S := D.S) Z) i k = Qz ε (D.p t) i k Z := by
        unfold Qt Qz
        rw [Zp_Uz D.code]
      rw [e1, w, real_inner_smul_left, real_inner_smul_left, zk, pt, qt] at h
      refine mul_left_cancel₀ sa.ne' (h.trans ?_)
      simp only [hcf, hMs]
      ring
    have expand : R Z = G Z := by
      funext i
      have h2 := (EuclideanSpace.basisFun (Fin (J - 1) ⊕ Fin e) ℝ).sum_repr' (R Z i)
      simp only [EuclideanSpace.basisFun_apply] at h2
      have g : G Z i = ∑ k, cf (i, k) Z • bv k := by
        simp only [hG, Finset.sum_apply]
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single i]
        · refine sum_congr rfl fun k _ => ?_
          simp [hLm]
        · intro j _ ji
          refine sum_eq_zero fun k _ => ?_
          simp [hLm, Pi.single_eq_of_ne ji.symm]
        · simp
      rw [g, ← h2]
      refine sum_congr rfl fun k _ => ?_
      rw [real_inner_comm, coef]
    rw [expand, sub_self]
  have two : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  have cMs : ∀ p : Fin D.S.n × (Fin (J - 1) ⊕ Fin e), ContDiffAt ℝ 2 (Ms p.1 p.2 t) Z := fun p =>
    (((sbM p.1 p.2).1 t tT).of_le two).contDiffAt
  have ccf : ∀ p, ContDiffAt ℝ 2 (cf p) Z := fun p =>
    (contDiffAt_const.mul (cMs p)).sub (contDiffAt_const.mul ((qz p.1 p.2 Z nZ).1.of_le two))
  have cG : ContDiffAt ℝ 2 G Z :=
    ContDiffAt.sum fun p _ => (Lm p).contDiff.contDiffAt.comp Z (ccf p)
  have k2 : (k : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hk
  have eqD : iteratedFDeriv ℝ k R Z h = iteratedFDeriv ℝ k G Z h := by
    have z := iteratedFDeriv_apply_eq_zero_of_vanish V agree ((memV Z).2 cen) ((cR Z nZ).sub cG) hk h
      (fun l => (memV _).2 (hcen l))
    change (iteratedFDeriv ℝ k (R - G) Z) h = 0 at z
    rw [iteratedFDeriv_sub_apply ((cR Z nZ).of_le k2) (cG.of_le k2)] at z
    exact sub_eq_zero.1 z
  have bcf : ∀ p, ‖iteratedFDeriv ℝ k (cf p) Z‖ ≤ (Km + 2) * t := by
    intro p
    have c1 : ContDiffAt ℝ k (Ms p.1 p.2 t) Z := (cMs p).of_le k2
    have c2 : ContDiffAt ℝ k (Qz ε (D.p t) p.1 p.2) Z := ((qz p.1 p.2 Z nZ).1.of_le two).of_le k2
    have e1 : cf p = t • Ms p.1 p.2 t - t⁻¹ • Qz ε (D.p t) p.1 p.2 := rfl
    have c3 : ContDiffAt ℝ k (t • Ms p.1 p.2 t) Z := c1.const_smul t
    have c4 : ContDiffAt ℝ k (t⁻¹ • Qz ε (D.p t) p.1 p.2) Z := c2.const_smul t⁻¹
    rw [e1, iteratedFDeriv_sub_apply c3 c4, iteratedFDeriv_const_smul_apply c1,
      iteratedFDeriv_const_smul_apply c2]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg t0.le, Real.norm_of_nonneg (inv_nonneg.2 t0.le)]
    have h1 := mul_le_mul_of_nonneg_left (hKm p.1 p.2 t tT Z nZ k hk) t0.le
    have h2 := mul_le_mul_of_nonneg_left ((qz p.1 p.2 Z nZ).2 k hk) (inv_nonneg.2 t0.le)
    have h3 : t⁻¹ * (2 * t ^ 48) = 2 * t ^ 47 := by
      rw [show t ^ 48 = t * t ^ 47 from pow_succ' t 47]
      field_simp
    have h4 : t ^ 47 ≤ t := pow_le_of_le_one t0.le t1.le (by norm_num)
    rw [h3] at h2
    nlinarith only [h1, h2, h4]
  have bG : ‖iteratedFDeriv ℝ k G Z‖ ≤ Kt * t := by
    have e1 : G = fun Z => ∑ p, (Lm p ∘ cf p) Z := rfl
    rw [e1, iteratedFDeriv_fun_sum_apply fun p _ => ((Lm p).contDiff.contDiffAt.comp Z (ccf p)).of_le k2]
    refine (norm_sum_le _ _).trans ?_
    have each : ∀ p ∈ (univ : Finset (Fin D.S.n × (Fin (J - 1) ⊕ Fin e))),
        ‖iteratedFDeriv ℝ k (Lm p ∘ cf p) Z‖ ≤ (Km + 2) * t := by
      intro p _
      have nL : ‖Lm p‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => ?_
        rw [one_mul]
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
        change ‖Pi.single (M := fun _ : Fin D.S.n => Blk J e) p.1 (r • bv p.2) j‖ ≤ ‖r‖
        by_cases hj : j = p.1
        · subst hj
          rw [Pi.single_eq_same, norm_smul]
          simp [bv]
        · rw [Pi.single_eq_of_ne hj, norm_zero]
          exact norm_nonneg _
      refine ((Lm p).norm_iteratedFDeriv_comp_left (ccf p) k2).trans ?_
      exact (mul_le_of_le_one_left (norm_nonneg _) nL).trans (bcf p)
    refine (sum_le_sum each).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul, hKt]
    ring
  rw [eqD]
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right bG (prod_nonneg fun _ _ => norm_nonneg _))

end SGF.FastText
