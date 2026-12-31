module

public import SinkhornGradientFlow.Independent.FastPoly
public import SinkhornGradientFlow.Independent.FastRem

/-! # Lemma `ng:lem:fast` (lines 16782-16795): the components of `F_t - F₀` -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set Finset SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat ContDiff

noncomputable section

namespace SGF.Fast

variable {J e : ℕ} [NeZero J] {S : SiteArray J e} {v : ZMod J → E (J - 1)} {η : ℝ}

/-- `√a_i Σ_j a_j (Z_i · Z_j)(b · Z_j) = (Σ(Z) U_i) · b` -/
lemma sum_Sig (hS : S.IsCode v η) (U : Tup S) (i : Fin S.n) (b : Blk J e) :
    √(S.a i) * ∑ j, S.a j * (⟪Zp i U, Zp j U⟫ * ⟪b, Zp j U⟫) = ⟪∑ j, ⟪U j, U i⟫ • U j, b⟫ := by
  rw [sum_inner, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hj := Real.sq_sqrt (hS.pos j).le
  have pj := (sqrt_pos hS j).ne'
  have pi := (sqrt_pos hS i).ne'
  rw [real_inner_smul_left, Zp_apply, Zp_apply]
  simp only [real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (U j) (U i), real_inner_comm (U j) b]
  have : S.a j * ((√(S.a j))⁻¹ * (√(S.a j))⁻¹) = 1 := by
    rw [← mul_inv, ← sq, hj, mul_inv_cancel₀ (hS.pos j).ne']
  calc _ = (√(S.a i) * (√(S.a i))⁻¹) * (S.a j * ((√(S.a j))⁻¹ * (√(S.a j))⁻¹))
        * (⟪U j, U i⟫ * ⟪U j, b⟫) := by ring
    _ = _ := by rw [mul_inv_cancel₀ pi, this, one_mul, one_mul]

/-- the component `i`, `k` of `F_t(Z) - F₀(Z)` -/
theorem comps (hS : S.IsCode v η) {t θ₀ : ℝ} (t0 : t ≠ 0) (ε : Coeff) (hε : ε.1 = t⁻¹) (p : PTwo (Blk J e))
    (ev : p.meas.map Neg.neg = p.meas) (gp : HasGaussianMoment p.meas) (allp : HasAllMoments p.meas)
    (mon : ∀ α : (Fin (J - 1) ⊕ Fin e) →₀ ℕ, Integrable (monomialAt α) p.meas)
    (cov : ∀ y : Blk J e, ∫ z, ⟪y, z⟫ ^ 2 ∂p.meas = (1 - θ₀ * t ^ 30) * ‖y‖ ^ 2)
    (W : Tup S) (hW : Cen W) (i : Fin S.n) (k : Fin (J - 1) ⊕ Fin e) :
    ⟪(Ftup p ε W - F0t W) i, bv k⟫ = -(θ₀ * t ^ 30) * ⟪W i, bv k⟫
      - √(S.a i) * (t * Pt p t W i k + t⁻¹ * Qt ε p W i k) := by
  unfold Pt dJm Qt
  set b := fun k : Fin (J - 1) ⊕ Fin e => (bv k : Blk J e) with hb
  change ⟪(Ftup p ε W - F0t W) i, b k⟫ = -(θ₀ * t ^ 30) * ⟪W i, b k⟫
    - √(S.a i) * (t * (∑ n ∈ Finset.Icc 3 49, t ^ (n - 3) *
        fderiv ℝ (momentJ (Mom.EnU (Fin (J - 1) ⊕ Fin e) n) n (qU W).meas p.meas) (Zp i W) (b k))
      + t⁻¹ * fderiv ℝ (remainderJ (Mom.EnU (Fin (J - 1) ⊕ Fin e)) ε (qU W) p) (Zp i W) (b k))
  set R : Tup S → Blk J e → ℝ := fun U => remainderJ (Mom.EnU (Fin (J - 1) ⊕ Fin e)) ε (qU U) p with hR
  have Jd : ∀ (U : Tup S) n, ContDiff ℝ ∞ (momentJ (Mom.EnU (Fin (J - 1) ⊕ Fin e) n) n (qU U).meas p.meas) :=
    fun U n => contDiff_momentJ _ _ _ n
  have Rs : ∀ U : Tup S, ContDiff ℝ ∞ (R U) := fun U => contDiff_remainderJ ε _ gp
  set x := Zp i W with hx
  set Jn := fun n => momentJ (Mom.EnU (Fin (J - 1) ⊕ Fin e) n) n (qU W).meas p.meas with hJn
  have allq := allMoments_qU hS W
  have q1 : ∀ β : (Fin (J - 1) ⊕ Fin e) →₀ ℕ, β.degree = 1 → rawMoment (qU W).meas β = 0 := fun β hβ =>
    rawMoment_cen hS hW hβ
  have p1 : ∀ β : (Fin (J - 1) ⊕ Fin e) →₀ ℕ, β.degree = 1 → rawMoment p.meas β = 0 := fun β hβ =>
    rawMoment_odd ev (by rw [hβ]; exact odd_one)
  have J1 : Jn 1 = fun _ => 0 := by
    funext y
    change momentJ (Mom.EnU (Fin (J - 1) ⊕ Fin e) 1) 1 (qU W).meas p.meas y = 0
    rw [momentJ_low (qU W) p allq allp le_rfl (by norm_num) q1 p1]
    refine sum_eq_zero fun α hα => ?_
    have d : α.degree = 1 := degree_of_mem hα
    rw [q1 α d, p1 α d, sub_self, zero_mul]
  have J2 : Jn 2 = fun y => (∑ j, S.a j * ⟪y, Zp j W⟫ ^ 2) / 2 - (1 - θ₀ * t ^ 30) * ‖y‖ ^ 2 / 2 := by
    funext y
    change momentJ (Mom.EnU (Fin (J - 1) ⊕ Fin e) 2) 2 (qU W).meas p.meas y = _
    have iq : ∀ α : (Fin (J - 1) ⊕ Fin e) →₀ ℕ, Integrable (monomialAt α) (qU W).meas := fun α =>
      integrable_qU hS W _ (differentiable_monomialAt α).continuous
    rw [momentJ_two (qU W) p allq allp q1 p1 iq (fun α => (mon α)), integral_qU hS]
    have c : ∫ z, ⟪y, z⟫ ^ 2 ∂p.meas = (1 - θ₀ * t ^ 30) * ‖y‖ ^ 2 := cov y
    rw [c]
    simp only [smul_eq_mul]
  have d2 : fderiv ℝ (Jn 2) x (b k)
      = (∑ j, S.a j * (⟪x, Zp j W⟫ * ⟪b k, Zp j W⟫)) - (1 - θ₀ * t ^ 30) * ⟪x, b k⟫ := by
    have h1 : ∀ j, HasFDerivAt (fun y : Blk J e => S.a j * ⟪y, Zp j W⟫ ^ 2)
        (S.a j • ((2 * ⟪x, Zp j W⟫) • (innerSL ℝ (Zp j W)))) x := fun j => by
      have l : HasFDerivAt (fun y : Blk J e => ⟪y, Zp j W⟫) (innerSL ℝ (Zp j W)) x := by
        refine (innerSL ℝ (Zp j W)).hasFDerivAt.congr_of_eventuallyEq (.of_forall fun y => ?_)
        change ⟪y, Zp j W⟫ = ⟪Zp j W, y⟫
        rw [real_inner_comm]
      refine ((l.pow 2).const_mul (S.a j)).congr_fderiv ?_
      rw [nsmul_eq_mul]
      norm_num
    have h2 : HasFDerivAt (fun y : Blk J e => ‖y‖ ^ 2) (2 • (innerSL ℝ x)) x := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have h := ((HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => h1 j).mul_const (2 : ℝ)⁻¹).sub
      ((h2.const_mul (1 - θ₀ * t ^ 30)).mul_const (2 : ℝ)⁻¹)
    have eJ : Jn 2 = fun y => (∑ j, S.a j * ⟪y, Zp j W⟫ ^ 2) * (2 : ℝ)⁻¹
        - (1 - θ₀ * t ^ 30) * ‖y‖ ^ 2 * (2 : ℝ)⁻¹ := by
      rw [J2]
      funext y
      rw [div_eq_mul_inv, div_eq_mul_inv]
    rw [eJ]
    refine (congrArg (fun L : Blk J e →L[ℝ] ℝ => L (b k)) h.fderiv).trans ?_
    simp only [sub_apply, smul_apply, sum_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply]
    rw [mul_sum]
    congr 1
    · refine sum_congr rfl fun j _ => ?_
      rw [real_inner_comm (b k)]
      ring
    · ring
  have split : ∀ f : ℕ → ℝ, ∑ n ∈ Finset.Icc 1 49, f n = f 1 + f 2 + ∑ n ∈ Finset.Icc 3 49, f n := by
    intro f
    have : Finset.Icc 1 49 = insert 1 (insert 2 (Finset.Icc 3 49)) := by decide
    rw [this, sum_insert (by decide), sum_insert (by decide), add_assoc]
  have E1 : energyJ ε (qU W) p = fun y => (∑ n ∈ Finset.Icc 1 49, t ^ (n - 1) * Jn n y) + R W y := by
    funext y
    have : R W y = energyJ ε (qU W) p y - ∑ n ∈ Finset.Icc 1 49, t ^ (n - 1) * Jn n y := by
      have h : ε.1⁻¹ = t := by rw [hε, inv_inv]
      change energyJ ε (qU W) p y - _ = _
      simp only [h]
      rfl
    rw [this]; ring
  have dJ : ∀ n, Differentiable ℝ (Jn n) := fun n => (Jd W n).differentiable (by simp)
  have dE : fderiv ℝ (energyJ ε (qU W) p) x (b k)
      = t * fderiv ℝ (Jn 2) x (b k) + (∑ n ∈ Finset.Icc 3 49, t ^ (n - 1) * fderiv ℝ (Jn n) x (b k))
        + fderiv ℝ (R W) x (b k) := by
    have s : DifferentiableAt ℝ (fun y => ∑ n ∈ Finset.Icc 1 49, t ^ (n - 1) * Jn n y) x :=
      DifferentiableAt.fun_sum fun n _ => ((dJ n) x).const_mul _
    rw [E1, fderiv_fun_add s (((Rs W).differentiable (by simp)) x),
      fderiv_fun_sum fun n _ => ((dJ n) x).const_mul _, add_apply, sum_apply]
    have c : ∀ n, (fderiv ℝ (fun y => t ^ (n - 1) * Jn n y) x) (b k) = t ^ (n - 1) * fderiv ℝ (Jn n) x (b k) := by
      intro n
      rw [fderiv_const_mul ((dJ n) x), smul_apply, smul_eq_mul]
    rw [sum_congr rfl fun n _ => c n, split]
    have z : fderiv ℝ (Jn 1) x (b k) = 0 := by
      rw [J1]
      simp
    rw [z]
    norm_num
  have vel : ⟪velocity ε (qU W) p x, b k⟫ = -fderiv ℝ (energyJ ε (qU W) p) x (b k) := by
    rw [(energyJ_smooth_velocity ε (qU W) p gp).2 x, inner_neg_left, gradient,
      InnerProductSpace.toDual_symm_apply]
  have high : ∑ n ∈ Finset.Icc 3 49, t ^ (n - 1) * fderiv ℝ (Jn n) x (b k)
      = t * (t * ∑ n ∈ Finset.Icc 3 49, t ^ (n - 3) * fderiv ℝ (Jn n) x (b k)) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun n hn => ?_
    have h3 := (Finset.mem_Icc.1 hn).1
    rw [show n - 1 = (n - 3) + 2 by omega, pow_add]
    ring
  have sig := sum_Sig hS W i (b k)
  rw [← hx] at sig
  have zs : √(S.a i) * ⟪x, b k⟫ = ⟪W i, b k⟫ := by
    rw [hx, Zp_apply, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ (sqrt_pos hS i).ne', one_mul]
  have split2 : (Ftup p ε W - F0t W) i
      = √(S.a i) • ε.1 • velocity ε (qU W) p x - (W i - ∑ j, ⟪W j, W i⟫ • W j) := rfl
  rw [split2, inner_sub_left, inner_sub_left (W i), real_inner_smul_left, real_inner_smul_left, vel, dE, d2, high,
    ← sig, ← zs, hε]
  field_simp
  ring

end SGF.Fast
