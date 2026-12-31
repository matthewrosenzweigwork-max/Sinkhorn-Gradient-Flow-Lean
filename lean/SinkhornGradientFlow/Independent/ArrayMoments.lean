module

public import SinkhornGradientFlow.Independent.ArrayExpand
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Probability.Distributions.Gaussian.Density

/-! # Lemma `ng:lem:code-array` (line 15969), step 7: prescribing the moments of the target

The densities `1 + Σ_β v_β y^β e^{-|y|²}` relative to `γ`, with `β` even of degree `≤ 32`; the Gram matrix of
these monomials is invertible, and all derivatives of the perturbation are bounded by `C|v|`. -/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory MvPolynomial Finset
open scoped ContDiff RealInnerProductSpace Nat Matrix

noncomputable section

namespace SGF.CodeArr

variable {ι : Type} [Fintype ι]

/-- the even multi-indices of degree at most `32` -/
def evenSet (ι : Type) [Fintype ι] : Finset (ι →₀ ℕ) := by
  classical exact (range 17).biUnion fun k => degs ι (2 * k)

lemma mem_evenSet {α : ι →₀ ℕ} : α ∈ evenSet ι ↔ α.degree ≤ 32 ∧ Even α.degree := by
  classical
  unfold evenSet
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_degs]
  constructor
  · rintro ⟨k, hk, e⟩
    exact ⟨by omega, ⟨k, by omega⟩⟩
  · rintro ⟨h, k, hk⟩
    exact ⟨k, by omega, by omega⟩

abbrev Idx (ι : Type) [Fintype ι] := {α : ι →₀ ℕ // α ∈ evenSet ι}

/-- the zero index -/
def idx0 : Idx ι := ⟨0, mem_evenSet.2 ⟨by simp, by simp⟩⟩

/-- `e^{-|y|²}` -/
def gw (y : EuclideanSpace ℝ ι) : ℝ := Real.exp (-‖y‖ ^ 2)

/-- `(Σ_β v_β y^β) e^{-|y|²}` -/
def gm (v : Idx ι → ℝ) (y : EuclideanSpace ℝ ι) : ℝ := (∑ β, v β * monomialAt β.1 y) * gw y

lemma monomialAt_neg (α : ι →₀ ℕ) (y : EuclideanSpace ℝ ι) :
    monomialAt α (-y) = (-1) ^ α.degree * monomialAt α y := by
  rw [monomialAt, monomialAt, Finsupp.degree_eq_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by rw [PiLp.neg_apply, neg_pow]

lemma monomialAt_neg_of_even {α : ι →₀ ℕ} (h : Even α.degree) (y : EuclideanSpace ℝ ι) :
    monomialAt α (-y) = monomialAt α y := by
  rw [monomialAt_neg, h.neg_one_pow, one_mul]

lemma gw_neg (y : EuclideanSpace ℝ ι) : gw (-y) = gw y := by simp [gw]

lemma gm_neg (v : Idx ι → ℝ) (y : EuclideanSpace ℝ ι) : gm v (-y) = gm v y := by
  rw [gm, gm, gw_neg]
  exact congrArg (· * gw y) (sum_congr rfl fun β _ => by
    rw [monomialAt_neg_of_even (mem_evenSet.1 β.2).2])

/-- odd moments of even weights vanish -/
lemma mom_odd {h : EuclideanSpace ℝ ι → ℝ} (ev : ∀ y, h (-y) = h y) {α : ι →₀ ℕ} (odd : Odd α.degree) :
    mom α h = 0 := by
  have inv : (stdGaussian (EuclideanSpace ℝ ι)).map (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ ι))
      = stdGaussian (EuclideanSpace ℝ ι) := stdGaussian_map _
  have key : mom α h = ∫ y, monomialAt α (-y) * h (-y) ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
    set e := (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ ι)).toHomeomorph.toMeasurableEquiv with he
    have h1 := integral_map_equiv e (μ := stdGaussian (EuclideanSpace ℝ ι))
      (fun y => monomialAt α y * h y)
    have h2 : (stdGaussian (EuclideanSpace ℝ ι)).map e = stdGaussian (EuclideanSpace ℝ ι) := inv
    rw [h2] at h1
    exact h1
  have : mom α h = -mom α h := by
    conv_lhs => rw [key]
    rw [mom, ← integral_neg]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only
    rw [monomialAt_neg, odd.neg_one_pow, ev]; ring
  linarith

lemma gw_le (y : EuclideanSpace ℝ ι) : gw y ≤ 1 := by
  change Real.exp (-‖y‖ ^ 2) ≤ 1
  rw [Real.exp_le_one_iff]; exact neg_nonpos.2 (sq_nonneg _)

/-- a polynomial times `e^{-|y|²}` is bounded -/
lemma bounded_pow_gw (k : ℕ) (y : EuclideanSpace ℝ ι) : ‖y‖ ^ k * gw y ≤ k ! * Real.exp 1 := by
  refine (mul_le_mul_of_nonneg_right (norm_pow_le_exp k y) (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Nat.cast_nonneg _)
  nlinarith [sq_nonneg (‖y‖ - 1 / 2)]

lemma bounded_ev_gw (P : MvPolynomial ι ℝ) : ∃ C : ℝ, ∀ y : EuclideanSpace ℝ ι, |ev P y * gw y| ≤ C := by
  classical
  refine ⟨∑ α ∈ P.support, |P.coeff α| * (α.degree ! * Real.exp 1), fun y => ?_⟩
  have e : ev P y = ∑ α ∈ P.support, P.coeff α * monomialAt α y := by
    rw [ev, eval_eq']
    rfl
  rw [e, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun α _ => ?_)
  rw [abs_mul, abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_of_pos (show 0 < gw y from Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_right (abs_monomialAt_le α y) (Real.exp_pos _).le).trans (bounded_pow_gw _ _)

lemma contDiff_ev (P : MvPolynomial ι ℝ) : ContDiff ℝ ω fun y : EuclideanSpace ℝ ι => ev P y := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa [ev] using contDiff_const
  | add p q hp hq => simpa [ev] using hp.add hq
  | mul_X p i hp =>
    have : ContDiff ℝ ω fun y : EuclideanSpace ℝ ι => y i :=
      (PiLp.proj 2 (fun _ : ι => ℝ) (𝕜 := ℝ) i).contDiff
    simpa [ev] using hp.mul this

lemma contDiff_gw : ContDiff ℝ ω (gw : EuclideanSpace ℝ ι → ℝ) :=
  Real.contDiff_exp.comp (contDiff_norm_sq ℝ).neg

lemma hasFDerivAt_ev [DecidableEq ι] (P : MvPolynomial ι ℝ) (y : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun y => ev P y) (∑ i, ev (pderiv i P) y • (EuclideanSpace.proj (𝕜 := ℝ) i)) y := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa [ev] using hasFDerivAt_const a y
  | add p q hp hq =>
    have := hp.add hq
    simp only [ev, map_add, add_smul, sum_add_distrib] at this ⊢
    exact this
  | mul_X p j hp =>
    have x : HasFDerivAt (fun y : EuclideanSpace ℝ ι => y j) (EuclideanSpace.proj (𝕜 := ℝ) j) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
    have := hp.mul x
    have e : (fun y => ev (p * X j) y) = fun y => ev p y * y j := by
      funext z; simp [ev]
    rw [e]
    refine this.congr_fderiv ?_
    have t : ∀ i, ev (pderiv i (p * X j)) y
        = ev (pderiv i p) y * y j + (if i = j then ev p y else 0) := by
      intro i
      rw [pderiv_mul, pderiv_X]
      by_cases h : i = j
      · subst h; simp [ev]
      · simp [ev, h, Pi.single_eq_of_ne (Ne.symm h)]
    simp only [t, add_smul, sum_add_distrib, ite_smul, zero_smul, sum_ite_eq', Finset.mem_univ, ite_true]
    rw [add_comm, smul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]

/-- all derivatives of `P(y) e^{-|y|²}` are bounded -/
lemma bounded_deriv_ev_gw (k : ℕ) : ∀ P : MvPolynomial ι ℝ, ∃ C : ℝ, ∀ y : EuclideanSpace ℝ ι,
    ‖iteratedFDeriv ℝ k (fun y => ev P y * gw y) y‖ ≤ C := by
  classical
  induction k with
  | zero =>
    intro P
    obtain ⟨C, h⟩ := bounded_ev_gw P
    exact ⟨C, fun y => by rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact h y⟩
  | succ k ih =>
    intro P
    set Q : ι → MvPolynomial ι ℝ := fun i => pderiv i P - C 2 * X i * P with hQ
    have d : fderiv ℝ (fun y : EuclideanSpace ℝ ι => ev P y * gw y)
        = fun y => ∑ i, (ev (Q i) y * gw y) • (EuclideanSpace.proj (𝕜 := ℝ) i) := by
      funext y
      have g : HasFDerivAt (gw : EuclideanSpace ℝ ι → ℝ)
          (gw y • -((2 : ℕ) • (innerSL ℝ y : EuclideanSpace ℝ ι →L[ℝ] ℝ))) y :=
        (hasStrictFDerivAt_norm_sq y).hasFDerivAt.neg.exp
      refine (((hasFDerivAt_ev P y).mul g).congr_fderiv ?_).fderiv
      refine ContinuousLinearMap.ext fun u => ?_
      have iu : ⟪y, u⟫ = ∑ i, y i * u i := by
        rw [PiLp.inner_apply]; exact sum_congr rfl fun i _ => by simp [mul_comm]
      have qv : ∀ i, ev (Q i) y = ev (pderiv i P) y - 2 * y i * ev P y := fun i => by
        simp [hQ, ev]
      have l : (∑ i, (ev (Q i) y * gw y) • (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ ι →L[ℝ] ℝ)) u
          = ∑ i, ev (Q i) y * gw y * u i := by
        simp
      have r : (∑ i, ev (pderiv i P) y • (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ ι →L[ℝ] ℝ)) u
          = ∑ i, ev (pderiv i P) y * u i := by
        simp
      have r2 : ∑ i, ev (Q i) y * gw y * u i
          = gw y * (∑ i, ev (pderiv i P) y * u i) - ev P y * gw y * (2 * ∑ i, y i * u i) := by
        rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by rw [qv]; ring
      rw [l, r2, ← iu, ← r]
      simp [innerSL_apply_apply]
      ring
    choose D hD using fun i => ih (Q i)
    refine ⟨∑ i, ‖(EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ ι →L[ℝ] ℝ)‖ * D i, fun y => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv, d]
    have sm : ∀ i, ContDiff ℝ k fun y : EuclideanSpace ℝ ι => ev (Q i) y * gw y := fun i =>
      ((contDiff_ev _).mul contDiff_gw).of_le le_top
    set c : ι → (EuclideanSpace ℝ ι →L[ℝ] ℝ) := fun i => EuclideanSpace.proj (𝕜 := ℝ) i with hc
    have sm' : ∀ i, ContDiff ℝ k fun y => (ev (Q i) y * gw y) • c i := fun i => (sm i).smul contDiff_const
    rw [iteratedFDeriv_sum fun i _ => sm' i]
    simp only [Finset.sum_apply]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    have e : (fun y => (ev (Q i) y * gw y) • c i)
        = (ContinuousLinearMap.toSpanSingleton ℝ (c i)) ∘ fun y => ev (Q i) y * gw y := by
      funext z; simp
    rw [e]
    refine ((ContinuousLinearMap.toSpanSingleton ℝ (c i)).norm_iteratedFDeriv_comp_left
      (sm i).contDiffAt le_rfl).trans ?_
    rw [ContinuousLinearMap.norm_toSpanSingleton]
    exact mul_le_mul_of_nonneg_left (hD i y) (norm_nonneg _)

lemma ev_monomial (β : ι →₀ ℕ) (y : EuclideanSpace ℝ ι) : ev (monomial β 1) y = monomialAt β y := by
  rw [ev, eval_monomial, one_mul, monomialAt, Finsupp.prod_fintype _ _ fun _ => pow_zero _]

lemma continuous_monomialAt (α : ι →₀ ℕ) : Continuous fun y : EuclideanSpace ℝ ι => monomialAt α y := by
  unfold monomialAt; fun_prop

lemma gm_eq_sum (v : Idx ι → ℝ) :
    gm v = fun y => ∑ β, v β • (ev (monomial β.1 1) y * gw y) := by
  funext y
  rw [gm, sum_mul]
  exact sum_congr rfl fun β _ => by rw [ev_monomial, smul_eq_mul, mul_assoc]

lemma contDiff_gm (v : Idx ι → ℝ) : ContDiff ℝ ω (gm v) := by
  rw [gm_eq_sum]
  exact ContDiff.sum fun β _ => ((contDiff_ev _).mul contDiff_gw).const_smul _

/-- every derivative of `gm v` is bounded by a multiple of `‖v‖` -/
lemma bounded_deriv_gm (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Idx ι → ℝ) (y : EuclideanSpace ℝ ι),
    ‖iteratedFDeriv ℝ k (gm v) y‖ ≤ C * ‖v‖ := by
  choose C hC using fun β : Idx ι => bounded_deriv_ev_gw k (monomial β.1 (1 : ℝ))
  refine ⟨∑ β, max (C β) 0, sum_nonneg fun _ _ => le_max_right _ _, fun v y => ?_⟩
  have sm : ∀ β : Idx ι, ContDiff ℝ k fun y : EuclideanSpace ℝ ι => ev (monomial β.1 1) y * gw y :=
    fun β => ((contDiff_ev _).mul contDiff_gw).of_le le_top
  have sm' : ∀ β : Idx ι, ContDiff ℝ k fun y : EuclideanSpace ℝ ι => v β • (ev (monomial β.1 1) y * gw y) :=
    fun β => (sm β).const_smul _
  rw [gm_eq_sum, iteratedFDeriv_sum fun β _ => sm' β]
  simp only [Finset.sum_apply]
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun β _ => ?_)
  rw [iteratedFDeriv_const_smul_apply' (sm β).contDiffAt, norm_smul, mul_comm (max _ _)]
  exact mul_le_mul (norm_le_pi_norm v β) ((hC β y).trans (le_max_left _ _)) (norm_nonneg _) (norm_nonneg _)

lemma expLe_gm (v : Idx ι → ℝ) : ExpLe (gm v) := by
  obtain ⟨C, -, h⟩ := bounded_deriv_gm (ι := ι) 0
  refine .of_bounded (contDiff_gm v).continuous.measurable (H := C * ‖v‖) fun y => ?_
  simpa [norm_iteratedFDeriv_zero] using h v y

/-- the Gram matrix of the even monomials for `e^{-|y|²} dγ` -/
def gram (ι : Type) [Fintype ι] : Matrix (Idx ι) (Idx ι) ℝ :=
  Matrix.of fun α β => mom α.1 fun y : EuclideanSpace ℝ ι => monomialAt β.1 y * gw y

lemma expLe_gw : ExpLe (gw : EuclideanSpace ℝ ι → ℝ) := by
  refine .of_bounded contDiff_gw.continuous.measurable (H := 1) fun y => ?_
  rw [abs_of_pos (show 0 < gw y from Real.exp_pos _)]; exact gw_le y

lemma mom_gm (v : Idx ι → ℝ) (α : ι →₀ ℕ) :
    mom α (gm v) = ∑ β, v β * mom α (fun y : EuclideanSpace ℝ ι => monomialAt β.1 y * gw y) := by
  have e : (fun y : EuclideanSpace ℝ ι => monomialAt α y * gm v y)
      = fun y => ∑ β, v β * (monomialAt α y * (monomialAt β.1 y * gw y)) := by
    funext y
    rw [gm, sum_mul, mul_sum]
    exact sum_congr rfl fun β _ => by ring
  rw [mom, e, integral_finsetSum]
  · exact sum_congr rfl fun β _ => by rw [integral_const_mul]; rfl
  · exact fun β _ => (((expLe_monomial α).mul ((expLe_monomial β.1).mul expLe_gw)).integrable).const_mul _

lemma gram_mulVec (v : Idx ι → ℝ) (α : Idx ι) : (gram ι *ᵥ v) α = mom α.1 (gm v) := by
  rw [mom_gm]
  exact sum_congr rfl fun β _ => mul_comm _ _

/-- a continuous function vanishing `γ`-almost everywhere vanishes -/
lemma eq_zero_of_ae_stdGaussian {f : EuclideanSpace ℝ ι → ℝ} (c : Continuous f)
    (h : f =ᵐ[stdGaussian (EuclideanSpace ℝ ι)] 0) : f = 0 := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity] at h
  have m : Measurable fun x : EuclideanSpace ℝ ι =>
      ENNReal.ofReal ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)) := by fun_prop
  have h' := (ae_withDensity_iff m).1 h
  have : f =ᵐ[volume] 0 := by
    refine h'.mono fun x hx => hx ?_
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  exact (c.ae_eq_iff_eq volume continuous_zero).1 this

lemma det_gram [DecidableEq ι] : (gram ι).det ≠ 0 := by
  intro h
  obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine v0 ?_
  set P : MvPolynomial ι ℝ := ∑ β : Idx ι, monomial β.1 (v β) with hP
  have evP : ∀ y : EuclideanSpace ℝ ι, ev P y = ∑ β : Idx ι, v β * monomialAt β.1 y := by
    intro y
    rw [ev, hP, map_sum]
    exact sum_congr rfl fun β _ => by
      rw [eval_monomial, monomialAt, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  have gmP : ∀ y : EuclideanSpace ℝ ι, gm v y = ev P y * gw y := fun y => by rw [evP]; rfl
  have zero : ∫ y, ev P y * gm v y ∂(stdGaussian (EuclideanSpace ℝ ι)) = 0 := by
    have e : (fun y : EuclideanSpace ℝ ι => ev P y * gm v y)
        = fun y => ∑ α : Idx ι, v α * (monomialAt α.1 y * gm v y) := by
      funext y
      rw [evP, sum_mul]
      exact sum_congr rfl fun α _ => by ring
    rw [e, integral_finsetSum]
    · refine sum_eq_zero fun α _ => ?_
      rw [integral_const_mul]
      have : mom α.1 (gm v) = 0 := by rw [← gram_mulVec, hv]; rfl
      rw [mom] at this
      rw [this, mul_zero]
    · exact fun α _ => (((expLe_monomial α.1).mul (expLe_gm v)).integrable).const_mul _
  have nn : ∀ y : EuclideanSpace ℝ ι, 0 ≤ ev P y * gm v y := fun y => by
    rw [gmP, ← mul_assoc]
    exact mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le
  have eP : ExpLe fun y : EuclideanSpace ℝ ι => ev P y := by
    have : (fun y : EuclideanSpace ℝ ι => ev P y)
        = fun y => ∑ β : Idx ι, v β * monomialAt β.1 y := funext evP
    rw [this]
    refine ⟨continuous_finsetSum _ (fun β _ => continuous_const.mul (continuous_monomialAt _)) |>.measurable,
      ∑ β : Idx ι, |v β| * β.1.degree !, 1, fun y => ?_⟩
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun β _ => ?_)
    rw [abs_mul, mul_assoc, one_mul]
    exact mul_le_mul_of_nonneg_left ((abs_monomialAt_le _ y).trans (norm_pow_le_exp _ y)) (abs_nonneg _)
  have ae := (integral_eq_zero_iff_of_nonneg nn (eP.mul (expLe_gm v)).integrable).1 zero
  have cont : Continuous fun y : EuclideanSpace ℝ ι => ev P y * gm v y :=
    (contDiff_ev P).continuous.mul (contDiff_gm v).continuous
  have all := eq_zero_of_ae_stdGaussian cont ae
  have P0 : P = 0 := by
    refine MvPolynomial.funext fun z => ?_
    have := congrFun all (WithLp.toLp 2 z)
    simp only [Pi.zero_apply, gmP] at this
    rw [← mul_assoc] at this
    have := (mul_eq_zero.1 this).resolve_right (Real.exp_pos _).ne'
    have := mul_self_eq_zero.1 this
    simpa [ev] using this
  funext β
  have := congrArg (fun Q : MvPolynomial ι ℝ => Q.coeff β.1) P0
  simp only [hP, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, coeff_monomial,
    AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at this
  rw [sum_eq_single β] at this
  · simpa using this
  · exact fun γ _ h => if_neg fun e : β.1 = γ.1 => h (Subtype.ext e.symm)
  · exact fun h => absurd (Finset.mem_univ β) h

/-- the perturbation with prescribed moments `m` -/
def hden [DecidableEq ι] (m : Idx ι → ℝ) : EuclideanSpace ℝ ι → ℝ := gm ((gram ι)⁻¹ *ᵥ m)

lemma mom_hden [DecidableEq ι] (m : Idx ι → ℝ) (α : Idx ι) : mom α.1 (hden m) = m α := by
  rw [hden, ← gram_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 det_gram),
    Matrix.one_mulVec]

end SGF.CodeArr
