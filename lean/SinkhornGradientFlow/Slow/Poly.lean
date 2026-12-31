module

public import SinkhornGradientFlow.Slow.Basis

/-! # Proposition C.11: calculus and bounds for polynomials of the position -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat ContDiff

noncomputable section

namespace SGF.SlowText

section general

variable {ι : Type} [Fintype ι]

/-- the gradient of a polynomial -/
@[expose] def polyGrad (p : MvPolynomial ι ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun s => MvPolynomial.eval x (MvPolynomial.pderiv s p)

theorem hasGradientAt_eval (p : MvPolynomial ι ℝ) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y : EuclideanSpace ℝ ι => MvPolynomial.eval y p) (polyGrad p x) x := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : polyGrad (MvPolynomial.C a) x = 0 := by ext s; simp [polyGrad]
    rw [this]
    simpa using hasGradientAt_const x a
  | add p q hp hq =>
    have : polyGrad (p + q) x = polyGrad p x + polyGrad q x := by ext s; simp [polyGrad]
    rw [this]
    simp only [map_add]
    rw [hasGradientAt_iff_hasFDerivAt] at hp hq ⊢
    rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    have hX : HasFDerivAt (fun y : EuclideanSpace ℝ ι => y i) (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ ι →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ ι →L[ℝ] ℝ).hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt] at hp ⊢
    have h := hp.mul hX
    simp only [map_mul, MvPolynomial.eval_X]
    refine h.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    have e1 : ⟪polyGrad (p * MvPolynomial.X i) x, v⟫ = ∑ s, (MvPolynomial.eval x p * (if s = i then v s else 0) + x i * (v s * MvPolynomial.eval x (MvPolynomial.pderiv s p))) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [polyGrad, RCLike.inner_apply, conj_trivial, Derivation.leibniz, MvPolynomial.pderiv_X, map_add, smul_eq_mul, map_mul, MvPolynomial.eval_X]
      by_cases h : s = i
      · subst h
        simp
        ring
      · rw [Pi.single_eq_of_ne (Ne.symm h), ite_eq_right h, map_zero]
        ring
    rw [InnerProductSpace.toDual_apply_apply, e1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i), ← Finset.mul_sum]
    change MvPolynomial.eval x p * v i + x i * ⟪polyGrad p x, v⟫ = _
    rw [PiLp.inner_apply]
    rfl

theorem contDiff_eval (p : MvPolynomial ι ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n fun y : EuclideanSpace ℝ ι => MvPolynomial.eval y p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (contDiff_piLp_apply (p := 2) (i := i))

theorem monomialAt_eq_eval (α : ι →₀ ℕ) : monomialAt α = fun x : EuclideanSpace ℝ ι => MvPolynomial.eval x (MvPolynomial.monomial α 1) :=
  by classical exact funext fun x => (Mom.eval_monomial_one x α).symm

theorem contDiff_monomialAt (α : ι →₀ ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n (monomialAt α) := by
  classical
  rw [monomialAt_eq_eval]
  exact contDiff_eval _

theorem gradient_monomialAt_apply [DecidableEq ι] (α : ι →₀ ℕ) (x : EuclideanSpace ℝ ι) (s : ι) :
    gradient (monomialAt α) x s = α s * monomialAt (α - Finsupp.single s 1) x := by
  rw [monomialAt_eq_eval, (hasGradientAt_eval _ x).gradient]
  change MvPolynomial.eval x (MvPolynomial.pderiv s (MvPolynomial.monomial α 1)) = _
  rw [MvPolynomial.pderiv_monomial, one_mul, ← Mom.eval_monomial_one, ← mul_one ((α s : ℕ) : ℝ), ← MvPolynomial.C_mul_monomial, map_mul, MvPolynomial.eval_C, mul_one]

theorem abs_monomialAt_le (α : ι →₀ ℕ) {x : EuclideanSpace ℝ ι} {R : ℝ} (hR : ∀ i, |x i| ≤ R) : |monomialAt α x| ≤ R ^ Finsupp.degree α := by
  rw [monomialAt, Finset.abs_prod, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hR i) _

theorem abs_apply_le (x : EuclideanSpace ℝ ι) (i : ι) : |x i| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le x i

theorem norm_le_of_apply_le {x : EuclideanSpace ℝ ι} {R : ℝ} (hR : 0 ≤ R) (h : ∀ i, |x i| ≤ R) : ‖x‖ ≤ Fintype.card ι * R := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : ι, R ^ 2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2
    _ = Fintype.card ι * R ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (Fintype.card ι * R) ^ 2 := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg R)
      exact_mod_cast Nat.le_self_pow two_ne_zero _

theorem norm_gradient_monomialAt_le (α : ι →₀ ℕ) {x : EuclideanSpace ℝ ι} {R : ℝ} (h1 : 1 ≤ R) (hR : ∀ i, |x i| ≤ R) :
    ‖gradient (monomialAt α) x‖ ≤ Fintype.card ι * (Finsupp.degree α * R ^ Finsupp.degree α) := by
  classical
  have h0 : 0 ≤ R := zero_le_one.trans h1
  refine norm_le_of_apply_le (by positivity) fun s => ?_
  rw [gradient_monomialAt_apply, abs_mul, Nat.abs_cast]
  have h2 : (α s : ℝ) ≤ Finsupp.degree α := Nat.cast_le.2 (by
    rw [Finsupp.degree_eq_sum]
    exact Finset.single_le_sum (fun i _ => Nat.zero_le (α i)) (Finset.mem_univ s))
  refine mul_le_mul h2 ((abs_monomialAt_le _ hR).trans (pow_le_pow_right₀ h1 (Finsupp.degree_mono tsub_le_self))) (abs_nonneg _) (Nat.cast_nonneg _)

end general

section joint

variable {J e e' : ℕ}

theorem lastCoord_gradient_monomialAt (α : Ix J e e') (x : Jt J e e') : lastCoord (gradient (monomialAt α) x) = dLast α x := by
  classical
  rw [lastCoord, gradient_monomialAt_apply, monomialAt_eq, dLast, mul_assoc]
  have h1 : zPart (α - Finsupp.single (Sum.inr ()) 1) = zPart α := by
    ext s
    simp [zPart_apply]
  have h2 : hPart (α - Finsupp.single (Sum.inr ()) 1) = hPart α - 1 := by simp [hPart]
  rw [h1, h2]
  rfl

theorem blocks_add (x y : Jt J e e') : blocks (x + y) = blocks x + blocks y := rfl
theorem blocks_smul (r : ℝ) (x : Jt J e e') : blocks (r • x) = r • blocks x := rfl
theorem blocks_sub (x y : Jt J e e') : blocks (x - y) = blocks x - blocks y := rfl
theorem lastCoord_add (x y : Jt J e e') : lastCoord (x + y) = lastCoord x + lastCoord y := rfl
theorem lastCoord_smul (r : ℝ) (x : Jt J e e') : lastCoord (r • x) = r * lastCoord x := rfl
theorem lastCoord_sub (x y : Jt J e e') : lastCoord (x - y) = lastCoord x - lastCoord y := rfl

/-- the block part as a linear map -/
def blocksL : Jt J e e' →ₗ[ℝ] EuclideanSpace ℝ (Bx J e e') where
  toFun := blocks
  map_add' := blocks_add
  map_smul' := blocks_smul

/-- the last coordinate as a linear map -/
def lastL : Jt J e e' →ₗ[ℝ] ℝ where
  toFun := lastCoord
  map_add' := lastCoord_add
  map_smul' := lastCoord_smul

theorem blocks_sum {κ : Type*} (I : Finset κ) (f : κ → Jt J e e') : blocks (∑ k ∈ I, f k) = ∑ k ∈ I, blocks (f k) :=
  map_sum (blocksL (J := J) (e := e) (e' := e')) f I

theorem lastCoord_sum {κ : Type*} (I : Finset κ) (f : κ → Jt J e e') : lastCoord (∑ k ∈ I, f k) = ∑ k ∈ I, lastCoord (f k) :=
  map_sum (lastL (J := J) (e := e) (e' := e')) f I

theorem continuous_blocks : Continuous (blocks : Jt J e e' → _) := (blocksL (J := J) (e := e) (e' := e')).continuous_of_finiteDimensional

theorem continuous_lastCoord : Continuous (lastCoord : Jt J e e' → ℝ) := (lastL (J := J) (e := e) (e' := e')).continuous_of_finiteDimensional

theorem inner_eq (x y : Jt J e e') : ⟪x, y⟫ = ⟪blocks x, blocks y⟫ + lastCoord x * lastCoord y := by
  have h : ∑ u : Unit, ⟪x (.inr u), y (.inr u)⟫ = lastCoord x * lastCoord y := by
    rw [Fintype.sum_unique]
    exact mul_comm _ _
  rw [PiLp.inner_apply, Fintype.sum_sum_type, h, PiLp.inner_apply]
  rfl

theorem norm_sq_eq (x : Jt J e e') : ‖x‖ ^ 2 = ‖blocks x‖ ^ 2 + lastCoord x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq, real_inner_self_eq_norm_sq, sq (lastCoord x)]

theorem norm_blocks_le (x : Jt J e e') : ‖blocks x‖ ≤ ‖x‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [norm_sq_eq x]; exact le_add_of_nonneg_right (sq_nonneg _))

theorem abs_lastCoord_le (x : Jt J e e') : |lastCoord x| ≤ ‖x‖ := abs_apply_le x _

theorem norm_le_blocks_add (x : Jt J e e') : ‖x‖ ≤ ‖blocks x‖ + |lastCoord x| := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [norm_sq_eq x, add_sq, sq_abs]
  nlinarith [mul_nonneg (norm_nonneg (blocks x)) (abs_nonneg (lastCoord x))]

/-- the block part of the gradient of a monomial -/
theorem blocks_gradient_monomialAt (α : Ix J e e') (x : Jt J e e') :
    blocks (gradient (monomialAt α) x) = lastCoord x ^ hPart α • gradient (monomialAt (zPart α)) (blocks x) := by
  classical
  ext s
  change gradient (monomialAt α) x (Sum.inl s) = lastCoord x ^ hPart α * gradient (monomialAt (zPart α)) (blocks x) s
  rw [gradient_monomialAt_apply, gradient_monomialAt_apply, monomialAt_eq]
  have h1 : zPart (α - Finsupp.single (Sum.inl s) 1) = zPart α - Finsupp.single s 1 := by
    ext r
    simp [zPart_apply, Finsupp.single_apply]
  have h2 : hPart (α - Finsupp.single (Sum.inl s) 1) = hPart α := by simp [hPart]
  rw [h1, h2, zPart_apply]
  ring

end joint

end SGF.SlowText
