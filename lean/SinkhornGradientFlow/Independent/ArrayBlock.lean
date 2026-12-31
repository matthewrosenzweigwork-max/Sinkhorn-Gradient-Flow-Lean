module

public import SinkhornGradientFlow.Independent.ArrayDual

/-! # Lemma `ng:lem:code-array` (line 15969), step 7: covariance and velocity of a block target

At a fixed time, from `F - G = t^{32} A` and `A = 0`, `∇A = 0`, `D²A = -θ G I` at the sites: the
covariance is `(1 - θ t^{30}) I`, the velocity is `t^{31} Y` and has derivative `-θ t^{31} I` there. -/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory TauCeti Finset
open scoped ContDiff RealInnerProductSpace ENNReal

noncomputable section

namespace SGF.CodeArr

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
variable {x : Fin n → EuclideanSpace ℝ ι} {a : Fin n → ℝ} {s : ℝ → Fin n → ℝ} {τs t θ : ℝ}

/-- the data of one block target at the time `t` -/
structure BlockAt (x : Fin n → EuclideanSpace ℝ ι) (a : Fin n → ℝ) (s : ℝ → Fin n → ℝ) (τs t θ : ℝ)
    (h A : EuclideanSpace ℝ ι → ℝ) : Prop where
  scal : Scal s τs
  time : t ∈ Ioo (-τs) τs
  t0 : t ≠ 0
  eq : ∀ i, s t i * Gs s x t (x i) = a i
  pos : ∀ i, 0 < a i
  sum_one : ∑ i, a i = 1
  cov : ∀ u w, ∑ i, a i * ⟪x i, u⟫ * ⟪x i, w⟫ = ⟪u, w⟫
  smooth : ContDiff ℝ ∞ h
  small : ∀ y, |h y| ≤ 1 / 2
  mass : ∫ y, (1 + h y) ∂(stdGaussian (EuclideanSpace ℝ ι)) = 1
  even : ∀ y, h (-y) = h y
  smoothA : ContDiff ℝ ∞ A
  expansion : ∀ z, Fh s x (fun y => 1 + h y) (t, z) = Gs s x t z + t ^ 32 * A z
  val : ∀ i, A (x i) = 0
  grad : ∀ i, fderiv ℝ A (x i) = 0
  hess : ∀ i u v, fderiv ℝ (fderiv ℝ A) (x i) u v = -(θ * Gs s x t (x i)) * ⟪u, v⟫

variable {h A : EuclideanSpace ℝ ι → ℝ}

lemma BlockAt.expLe (B : BlockAt x a s τs t θ h A) : ExpLe fun y => 1 + h y := by
  refine .of_bounded (measurable_const.add B.smooth.continuous.measurable) (H := 3 / 2) fun z => ?_
  have := abs_le.1 (B.small z)
  rw [abs_of_nonneg (by linarith [this.1])]
  linarith [this.2]

lemma BlockAt.meas_eq (B : BlockAt x a s τs t θ h A) : (toPTwo (tilt h)).meas = tilt h :=
  meas_toPTwo (isProbability_tilt B.smooth.continuous.measurable B.small B.mass) (memLp_tilt B.small)

/-- the covariance of the block target -/
theorem BlockAt.covariance (B : BlockAt x a s τs t θ h A) (u w : EuclideanSpace ℝ ι) :
    covarianceBilin (toPTwo (tilt h)).meas u w = (1 - θ * t ^ 30) * ⟪u, w⟫ := by
  have m := B.smooth.continuous.measurable
  have S := B.scal
  have mean : ∫ y, y ∂(tilt h) = 0 := by
    rw [integral_tilt m B.small]
    exact integral_odd fun y => by rw [B.even, smul_neg]
  have := isProbability_tilt m B.small B.mass
  rw [B.meas_eq, covarianceBilin_apply (memLp_tilt B.small)]
  have e0 : ∫ y, id y ∂(tilt h) = 0 := mean
  rw [e0]
  simp only [sub_zero]
  rw [integral_tilt m B.small]
  set M := ∫ y, (1 + h y) • (⟪u, y⟫ * ⟪w, y⟫) ∂(stdGaussian (EuclideanSpace ℝ ι)) with hM
  set F : EuclideanSpace ℝ ι → ℝ := fun z => Fh s x (fun y => 1 + h y) (t, z) with hF
  have Fsm : ContDiff ℝ ∞ F := differentiable_Fh S B.time B.expLe
  have h1e : ExpLe fun y => ⟪u, y⟫ * (1 + h y) := (expLe_inner u).mul B.expLe
  have h2e : ExpLe fun y => ⟪w, y⟫ * (⟪u, y⟫ * (1 + h y)) := (expLe_inner w).mul h1e
  -- the second derivative of `F`
  have d2F : ∀ z, fderiv ℝ (fderiv ℝ F) z w u
      = t ^ 2 * Fh s x (fun y => ⟪w, y⟫ * (⟪u, y⟫ * (1 + h y))) (t, z) := by
    intro z
    have d : DifferentiableAt ℝ (fderiv ℝ F) z :=
      ((Fsm.fderiv_right (m := ∞) (by norm_num)).differentiable (by simp)) z
    have e1 : fderiv ℝ (fun z => fderiv ℝ F z u) z w = fderiv ℝ (fderiv ℝ F) z w u := by
      rw [fderiv_clm_apply d (differentiableAt_const u)]
      simp
    have e2 : (fun z => fderiv ℝ F z u)
        = fun z => t * Fh s x (fun y => ⟪u, y⟫ * (1 + h y)) (t, z) :=
      funext fun z => fderiv_Fh S B.time B.expLe z u
    have dg : DifferentiableAt ℝ (fun z => Fh s x (fun y => ⟪u, y⟫ * (1 + h y)) (t, z)) z :=
      ((differentiable_Fh S B.time h1e).differentiable (by simp)) z
    rw [← e1, e2, fderiv_const_mul dg, smul_apply, fderiv_Fh S B.time h1e, smul_eq_mul]
    ring
  have left : ∑ i, s t i * fderiv ℝ (fderiv ℝ F) (x i) w u = t ^ 2 * M := by
    have e : ∑ i, s t i * fderiv ℝ (fderiv ℝ F) (x i) w u
        = t ^ 2 * ∑ i, s t i * Fh s x (fun y => ⟪w, y⟫ * (⟪u, y⟫ * (1 + h y))) (t, x i) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [d2F]; ring
    rw [e, sum_s_Fh S B.time h2e, hM]
    refine congrArg _ (integral_congr_ae (.of_forall fun y => ?_))
    change ⟪w, y⟫ * (⟪u, y⟫ * (1 + h y)) = (1 + h y) * (⟪u, y⟫ * ⟪w, y⟫)
    ring
  have Gsm : ContDiff ℝ ∞ (Gs s x t) := (contDiff_Gs s x t).of_le le_top
  have FGA : F = fun z => (∑ _k : Unit, (1 : ℝ) * Gs s x t z) + t ^ 32 * A z := by
    funext z
    simp [hF, B.expansion]
  obtain ⟨-, d2⟩ := fderiv_comb (fun _ : Unit => (1 : ℝ)) (fun _ => Gs s x t) A (t ^ 32)
    (fun _ => Gsm) B.smoothA F FGA
  have right : ∑ i, s t i * fderiv ℝ (fderiv ℝ F) (x i) w u = (t ^ 2 - t ^ 32 * θ) * ⟪u, w⟫ := by
    have e : ∀ i, s t i * fderiv ℝ (fderiv ℝ F) (x i) w u
        = s t i * fderiv ℝ (fderiv ℝ (Gs s x t)) (x i) w u - t ^ 32 * θ * ⟪u, w⟫ * a i := by
      intro i
      rw [d2]
      simp only [Finset.univ_unique, sum_singleton, one_smul, add_apply, smul_apply, smul_eq_mul, B.hess]
      rw [← B.eq i, real_inner_comm u w]
      ring
    have G2 : ∑ i, s t i * fderiv ℝ (fderiv ℝ (Gs s x t)) (x i) w u = t ^ 2 * ⟪u, w⟫ := by
      have e1 : ∀ i, s t i * fderiv ℝ (fderiv ℝ (Gs s x t)) (x i) w u
          = ∑ j, t ^ 2 * (s t j * (⟪u, x j⟫ * ⟪w, x j⟫)) * (s t i * Real.exp (t * ⟪x j, x i⟫)) := by
        intro i
        rw [fderiv_fderiv_Gs, mul_sum, mul_sum]
        exact sum_congr rfl fun j _ => by rw [real_inner_comm (x i)]; ring
      rw [sum_congr rfl fun i _ => e1 i, sum_comm, ← B.cov, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [← mul_sum, show (∑ i, s t i * Real.exp (t * ⟪x j, x i⟫)) = Gs s x t (x j) from rfl, ← B.eq j,
        real_inner_comm u, real_inner_comm w]
      ring
    rw [sum_congr rfl fun i _ => e i, sum_sub_distrib, G2, ← mul_sum, B.sum_one]
    ring
  have key : t ^ 2 * M = t ^ 2 * ((1 - θ * t ^ 30) * ⟪u, w⟫) := by
    rw [← left, right]; ring
  exact mul_left_cancel₀ (pow_ne_zero 2 B.t0) key

/-- the coordinates of a functional as a vector -/
def vecL : (EuclideanSpace ℝ ι →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ ι :=
  ∑ k : ι, (ContinuousLinearMap.apply ℝ ℝ (eι k : EuclideanSpace ℝ ι)).smulRight (eι k : EuclideanSpace ℝ ι)

lemma inner_vecL (u : EuclideanSpace ℝ ι) (L : EuclideanSpace ℝ ι →L[ℝ] ℝ) : ⟪u, vecL L⟫ = L u := by
  have r := (EuclideanSpace.basisFun ι ℝ).sum_repr u
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at r
  conv_rhs => rw [← r]
  rw [vecL, sum_apply, inner_sum, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.apply_apply, real_inner_smul_right, map_smul,
    smul_eq_mul]
  simp only [eι, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  ring

/-- `Y = (F G)⁻¹ (G ∇A - A ∇G)` with `F = G + t^{32} A` -/
def Yf (s : ℝ → Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ ι) (t : ℝ) (A : EuclideanSpace ℝ ι → ℝ)
    (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ((Gs s x t z + t ^ 32 * A z) * Gs s x t z)⁻¹ •
    vecL (Gs s x t z • fderiv ℝ A z - A z • fderiv ℝ (Gs s x t) z)

lemma BlockAt.Fpos (B : BlockAt x a s τs t θ h A) (z : EuclideanSpace ℝ ι) :
    0 < Gs s x t z + t ^ 32 * A z := by
  rw [← B.expansion]
  exact Fh_pos B.scal B.time B.smooth.continuous.measurable B.small z

/-- the velocity of the block target -/
theorem BlockAt.velocity_eq (B : BlockAt x a s τs t θ h A) {ε : Coeff} {q : PTwo (EuclideanSpace ℝ ι)}
    (hε : ε.1 = t⁻¹) (hq : q.meas = atomic x a) (z : EuclideanSpace ℝ ι) :
    velocity ε q (toPTwo (tilt h)) z = t ^ 31 • Yf s x t A z := by
  have S := B.scal
  have m := B.smooth.continuous.measurable
  have ha := fun i => (B.pos i).le
  have dc := dual_cross S B.time B.t0 B.eq ha hq hε m B.small B.meas_eq
    (fun i => by rw [B.expansion, B.val, mul_zero, add_zero])
  have ds := dual_self S B.time B.t0 B.eq ha hq hε
  refine ext_inner_left ℝ fun u => ?_
  have G0 := S.Gs_pos B.time z (x := x)
  have F0 := B.Fpos z
  have ex : ∀ y, Real.exp ((⟪z, y⟫ - pot s x t y) / ε.1) = ker s x (t, z) y := fun y => by
    rw [hε]; exact exp_row S B.time B.t0 z y
  -- the block row
  have cross : ⟪u, condMean ε q (toPTwo (tilt h)) z⟫
      = (Gs s x t z + t ^ 32 * A z)⁻¹ * Fh s x (fun y => ⟪u, y⟫ * (1 + h y)) (t, z) := by
    have Z : ∫ y, ker s x (t, z) y ∂(tilt h) = Gs s x t z + t ^ 32 * A z := by
      rw [integral_tilt m B.small, ← B.expansion]
      exact integral_congr_ae (.of_forall fun y => mul_comm _ _)
    rw [dc.condMean_eq, rowLaw, B.meas_eq, integral_tilted]
    simp only [ex]
    rw [Z, integral_tilt m B.small]
    set F := Gs s x t z + t ^ 32 * A z
    have kl := expLe_ker (x := x) S (p := (t, z)) ⟨B.time, mem_univ _⟩
    have int : Integrable (fun y => (1 + h y) • (ker s x (t, z) y / F) • y)
        (stdGaussian (EuclideanSpace ℝ ι)) := by
      have nl : ExpLe fun y : EuclideanSpace ℝ ι => ‖y‖ := by
        refine ⟨measurable_norm, 1, 1, fun y => ?_⟩
        rw [abs_norm, one_mul, one_mul]
        linarith [Real.add_one_le_exp ‖y‖]
      have i := ((kl.mul (B.expLe.mul nl)).integrable).const_mul F⁻¹
      refine i.mono' ?_ (.of_forall fun y => le_of_eq ?_)
      · have c : Continuous fun y => ker s x (t, z) y := by
          unfold ker
          exact (Real.continuous_exp.comp (continuous_const.mul (continuous_const.inner continuous_id))).mul
            ((contDiff_Gs s x t).continuous.inv₀ fun y => (S.Gs_pos B.time y).ne')
        exact ((continuous_const.add B.smooth.continuous).smul
          ((c.div_const F).smul continuous_id)).aestronglyMeasurable
      · have h0 : 0 ≤ 1 + h y := by have := (abs_le.1 (B.small y)).1; linarith
        have k0 : 0 ≤ ker s x (t, z) y := (mul_pos (Real.exp_pos _) (inv_pos.2 (S.Gs_pos B.time y))).le
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (div_nonneg k0 F0.le)]
        ring
    rw [← integral_inner int, Fh, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    change ⟪u, (1 + h y) • (ker s x (t, z) y / F) • y⟫ = F⁻¹ * (ker s x (t, z) y * (⟪u, y⟫ * (1 + h y)))
    rw [real_inner_smul_right, real_inner_smul_right]
    ring
  -- the self row
  have self : ⟪u, condMean ε q q z⟫
      = (Gs s x t z)⁻¹ * ∑ j, s t j * Real.exp (t * ⟪z, x j⟫) * ⟪u, x j⟫ := by
    have Z : ∫ y, ker s x (t, z) y ∂(atomic x a) = Gs s x t z := by
      rw [integral_atomic ha]
      exact sum_a_ker S B.time B.eq z
    rw [ds.condMean_eq, rowLaw, hq, integral_tilted]
    simp only [ex]
    rw [Z, integral_atomic ha, inner_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have Gj := (S.Gs_pos B.time (x j) (x := x)).ne'
    rw [real_inner_smul_right, real_inner_smul_right, ker, ← B.eq j]
    field_simp
  -- assemble
  have dF : t * Fh s x (fun y => ⟪u, y⟫ * (1 + h y)) (t, z)
      = fderiv ℝ (Gs s x t) z u + t ^ 32 * fderiv ℝ A z u := by
    rw [← fderiv_Fh S B.time B.expLe z u]
    have dG : DifferentiableAt ℝ (Gs s x t) z :=
      ((contDiff_Gs s x t).of_le (le_top : (1 : WithTop ℕ∞) ≤ ω)).differentiable one_ne_zero z
    have dA : DifferentiableAt ℝ A z := (B.smoothA.differentiable (by simp)) z
    rw [show (fun z => Fh s x (fun y => 1 + h y) (t, z)) = fun z => Gs s x t z + t ^ 32 * A z from
      funext B.expansion, fderiv_fun_add dG (dA.const_mul _), fderiv_const_mul dA, add_apply, smul_apply,
      smul_eq_mul]
  have dG : t * ∑ j, s t j * Real.exp (t * ⟪z, x j⟫) * ⟪u, x j⟫ = fderiv ℝ (Gs s x t) z u :=
    (fderiv_Gs s x t z u).symm
  have c1 : Fh s x (fun y => ⟪u, y⟫ * (1 + h y)) (t, z)
      = t⁻¹ * (fderiv ℝ (Gs s x t) z u + t ^ 32 * fderiv ℝ A z u) := by
    rw [← dF, inv_mul_cancel_left₀ B.t0]
  have c2 : ∑ j, s t j * Real.exp (t * ⟪z, x j⟫) * ⟪u, x j⟫ = t⁻¹ * fderiv ℝ (Gs s x t) z u := by
    rw [← dG, inv_mul_cancel_left₀ B.t0]
  rw [velocity, inner_sub_right, cross, self, c1, c2, real_inner_smul_right, Yf, real_inner_smul_right,
    inner_vecL, sub_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  have t0 := B.t0
  have Fn := F0.ne'
  have Gn := G0.ne'
  generalize fderiv ℝ (Gs s x t) z u = P
  generalize fderiv ℝ A z u = R
  generalize Gs s x t z = G at Fn Gn ⊢
  generalize A z = V at Fn ⊢
  field_simp
  ring

/-- value and derivative of the velocity at the sites -/
theorem BlockAt.velocity_sites (B : BlockAt x a s τs t θ h A) {ε : Coeff}
    {q : PTwo (EuclideanSpace ℝ ι)} (hε : ε.1 = t⁻¹) (hq : q.meas = atomic x a) (i : Fin n) :
    velocity ε q (toPTwo (tilt h)) (x i) = 0 ∧
      ∀ u, fderiv ℝ (velocity ε q (toPTwo (tilt h))) (x i) u = -(θ * t ^ 31) • u := by
  have S := B.scal
  have G0 := S.Gs_pos B.time (x i) (x := x)
  set W : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] ℝ :=
    fun z => Gs s x t z • fderiv ℝ A z - A z • fderiv ℝ (Gs s x t) z with hW
  set c : EuclideanSpace ℝ ι → ℝ := fun z => ((Gs s x t z + t ^ 32 * A z) * Gs s x t z)⁻¹ with hc
  have Yc : Yf s x t A = fun z => c z • vecL (W z) := rfl
  have W0 : W (x i) = 0 := by simp [hW, B.grad, B.val]
  have eq : velocity ε q (toPTwo (tilt h)) = fun z => t ^ 31 • Yf s x t A z :=
    funext fun z => B.velocity_eq hε hq z
  refine ⟨?_, fun u => ?_⟩
  · rw [eq]
    change t ^ 31 • Yf s x t A (x i) = 0
    rw [Yc]
    change t ^ 31 • c (x i) • vecL (W (x i)) = 0
    rw [W0, map_zero, smul_zero, smul_zero]
  have Gsm : ContDiff ℝ ∞ (Gs s x t) := (contDiff_Gs s x t).of_le le_top
  have dG : DifferentiableAt ℝ (Gs s x t) (x i) := (Gsm.differentiable (by simp)) _
  have dA : DifferentiableAt ℝ A (x i) := (B.smoothA.differentiable (by simp)) _
  have ddG : DifferentiableAt ℝ (fderiv ℝ (Gs s x t)) (x i) :=
    ((Gsm.fderiv_right (m := ∞) (by norm_num)).differentiable (by simp)) _
  have ddA : DifferentiableAt ℝ (fderiv ℝ A) (x i) :=
    ((B.smoothA.fderiv_right (m := ∞) (by norm_num)).differentiable (by simp)) _
  have hW' : HasFDerivAt W (Gs s x t (x i) • fderiv ℝ (fderiv ℝ A) (x i)) (x i) := by
    have p := (dG.hasFDerivAt.smul ddA.hasFDerivAt).sub (dA.hasFDerivAt.smul ddG.hasFDerivAt)
    refine p.congr_fderiv ?_
    rw [B.grad, B.val, zero_smul, zero_add]
    refine ContinuousLinearMap.ext fun v => ?_
    simp [B.grad]
  have dc : DifferentiableAt ℝ c (x i) := by
    have F0 := B.Fpos (x i)
    exact ((dG.add (dA.const_mul _)).mul dG).inv (mul_pos F0 G0).ne'
  have hY : HasFDerivAt (Yf s x t A)
      (c (x i) • vecL.comp (Gs s x t (x i) • fderiv ℝ (fderiv ℝ A) (x i))) (x i) := by
    have p := dc.hasFDerivAt.smul (vecL.hasFDerivAt.comp (x i) hW')
    rw [Yc]
    refine p.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [W0]
  have hv : HasFDerivAt (velocity ε q (toPTwo (tilt h)))
      (t ^ 31 • (c (x i) • vecL.comp (Gs s x t (x i) • fderiv ℝ (fderiv ℝ A) (x i)))) (x i) := by
    rw [eq]
    exact hY.fun_const_smul (t ^ 31)
  rw [hv.fderiv]
  have vH : vecL (fderiv ℝ (fderiv ℝ A) (x i) u) = -(θ * Gs s x t (x i)) • u := by
    refine ext_inner_left ℝ fun w => ?_
    rw [inner_vecL, B.hess, real_inner_smul_right, real_inner_comm w]
  have cv : c (x i) = (Gs s x t (x i) * Gs s x t (x i))⁻¹ := by
    simp [hc, B.val]
  rw [smul_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_apply, map_smul, vH, cv, smul_smul,
    smul_smul, smul_smul]
  congr 1
  have := G0.ne'
  field_simp

end SGF.CodeArr
