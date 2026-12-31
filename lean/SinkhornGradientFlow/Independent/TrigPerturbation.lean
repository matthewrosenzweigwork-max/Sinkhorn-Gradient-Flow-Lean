module
public import SinkhornGradientFlow.Defs.Shared

/-!
# Trigonometric interpolation at displaced nodes

The perturbation step common to Lemmas 5.6, 5.7 and 5.8 (`lem:three`, `lem:dimfive`, `lem:nine`,
manuscript lines 6715–7058): `P_t = t⁻¹(P₀ + t P₁ + R_t)`, where `R_t` is a combination of fixed
correction polynomials obtained by inverting a system which is invertible at `t = 0`.
-/

@[expose] public section
open MeasureTheory Filter Topology Set Real
open scoped RealInnerProductSpace
noncomputable section
namespace SGF.Trig

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {κ : Type*} [Fintype κ]

/-- the real trigonometric polynomial with frequencies `l k` and coefficients `p k = (a_k, b_k)` -/
def tpoly (l : κ → V) (p : κ → ℝ × ℝ) (x : V) : ℝ :=
  ∑ k, ((p k).1 * cos ⟪l k, x⟫ + (p k).2 * sin ⟪l k, x⟫)

lemma contDiff_tpoly (l : κ → V) (p : κ → ℝ × ℝ) {n : ℕ∞} : ContDiff ℝ n (tpoly l p) := by
  unfold tpoly
  refine ContDiff.sum fun k _ => ?_
  have h : ContDiff ℝ n fun x : V => ⟪l k, x⟫ := (innerSL ℝ (l k)).contDiff
  exact (contDiff_const.mul h.cos).add (contDiff_const.mul h.sin)

/-- the derivative of a trigonometric polynomial -/
def dpoly (l : κ → V) (p : κ → ℝ × ℝ) (x : V) : V →L[ℝ] ℝ :=
  ∑ k, (-(p k).1 * sin ⟪l k, x⟫ + (p k).2 * cos ⟪l k, x⟫) • innerSL ℝ (l k)

lemma hasFDerivAt_tpoly (l : κ → V) (p : κ → ℝ × ℝ) (x : V) :
    HasFDerivAt (tpoly l p) (dpoly l p x) x := by
  unfold tpoly dpoly
  refine HasFDerivAt.fun_sum fun k _ => ?_
  have h : HasFDerivAt (fun x : V => ⟪l k, x⟫) (innerSL ℝ (l k)) x := (innerSL ℝ (l k)).hasFDerivAt
  refine ((h.cos.const_mul (p k).1).add (h.sin.const_mul (p k).2)).congr_fderiv ?_
  module

lemma gradient_tpoly (l : κ → V) (p : κ → ℝ × ℝ) (x : V)
    (h : ∑ k, (-(p k).1 * sin ⟪l k, x⟫ + (p k).2 * cos ⟪l k, x⟫) • l k = 0) :
    gradient (tpoly l p) x = 0 := by
  have hd : dpoly l p x = 0 := by
    ext v
    have := congrArg (fun z => ⟪z, v⟫) h
    simpa [dpoly, sum_inner, real_inner_smul_left] using this
  rw [gradient, (hasFDerivAt_tpoly l p x).fderiv, hd, map_zero]

lemma iteratedFDeriv_two_tpoly (l : κ → V) (p : κ → ℝ × ℝ) (x v : V) :
    iteratedFDeriv ℝ 2 (tpoly l p) x ![v, v]
      = -∑ k, ((p k).1 * cos ⟪l k, x⟫ + (p k).2 * sin ⟪l k, x⟫) * ⟪l k, v⟫ ^ 2 := by
  rw [iteratedFDeriv_two_apply]
  have e : fderiv ℝ (tpoly l p) = fun y => dpoly l p y :=
    funext fun y => (hasFDerivAt_tpoly l p y).fderiv
  have hd : HasFDerivAt (fun y => dpoly l p y)
      (∑ k, ((-(p k).1) • (cos ⟪l k, x⟫ • innerSL ℝ (l k))
        + (p k).2 • (-sin ⟪l k, x⟫ • innerSL ℝ (l k))).smulRight (innerSL ℝ (l k))) x := by
    unfold dpoly
    refine HasFDerivAt.fun_sum fun k _ => ?_
    have h : HasFDerivAt (fun x : V => ⟪l k, x⟫) (innerSL ℝ (l k)) x := (innerSL ℝ (l k)).hasFDerivAt
    exact ((h.sin.const_mul (-(p k).1)).add (h.cos.const_mul (p k).2)).smul_const (innerSL ℝ (l k))
  rw [e, hd.fderiv]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    innerSL_apply_apply, smul_eq_mul]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- a sum of cosines and sines is a trigonometric polynomial in the sense of `IsTrigPoly` -/
lemma isTrigPoly_tpoly (𝓛 : Submodule ℤ V) (n₀ S : ℝ) (l : κ → V) (p : κ → ℝ × ℝ)
    (hl : ∀ k, l k ∈ frequencies 𝓛 ∧ ‖l k‖ ^ 2 ≤ n₀) (hS : ∑ k, (|(p k).1| + |(p k).2|) ≤ S) :
    IsTrigPoly 𝓛 n₀ S (tpoly l p) := by
  classical
  have hneg : ∀ k, -l k ∈ frequencies 𝓛 ∧ ‖-l k‖ ^ 2 ≤ n₀ := fun k => by
    refine ⟨fun x hx => ?_, by rw [norm_neg]; exact (hl k).2⟩
    obtain ⟨j, hj⟩ := (hl k).1 x hx
    exact ⟨-j, by rw [inner_neg_left, hj]; push_cast; ring⟩
  -- frequencies `±l k` with their complex coefficients
  set freq : κ ⊕ κ → V := Sum.elim l (fun k => -l k) with hfreq
  set coef : κ ⊕ κ → ℂ := Sum.elim (fun k => (((p k).1 : ℂ) - (p k).2 * Complex.I) / 2)
    (fun k => (((p k).1 : ℂ) + (p k).2 * Complex.I) / 2) with hcoef
  refine ⟨Finset.univ.image freq, fun z => ∑ j with freq j = z, coef j, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
    rcases j with k | k
    · exact hl k
    · exact hneg k
  · have hmaps : ∀ j ∈ (Finset.univ : Finset (κ ⊕ κ)), freq j ∈ Finset.univ.image freq :=
      fun j _ => Finset.mem_image_of_mem _ (Finset.mem_univ _)
    refine (Finset.sum_le_sum fun z _ => norm_sum_le _ _).trans ?_
    rw [Finset.sum_fiberwise_of_maps_to hmaps fun j => ‖coef j‖, Fintype.sum_sum_type,
      ← Finset.sum_add_distrib]
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) hS
    have h1 : ‖coef (Sum.inl k)‖ ≤ (|(p k).1| + |(p k).2|) / 2 := by
      simp only [hcoef, Sum.elim_inl, norm_div, RCLike.norm_ofNat]
      gcongr
      refine (norm_sub_le _ _).trans ?_
      simp [norm_mul, Complex.norm_real]
    have h2 : ‖coef (Sum.inr k)‖ ≤ (|(p k).1| + |(p k).2|) / 2 := by
      simp only [hcoef, Sum.elim_inr, norm_div, RCLike.norm_ofNat]
      gcongr
      refine (norm_add_le _ _).trans ?_
      simp [norm_mul, Complex.norm_real]
    linarith
  · intro w
    have hmaps : ∀ j ∈ (Finset.univ : Finset (κ ⊕ κ)), freq j ∈ Finset.univ.image freq :=
      fun j _ => Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have e : ∑ z ∈ Finset.univ.image freq, (∑ j with freq j = z, coef j)
          * Complex.exp (Complex.I * (⟪z, w⟫ : ℝ))
        = ∑ j, coef j * Complex.exp (Complex.I * (⟪freq j, w⟫ : ℝ)) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]
    rw [e, Fintype.sum_sum_type, ← Finset.sum_add_distrib, tpoly, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hcoef, hfreq, Sum.elim_inl, Sum.elim_inr, inner_neg_left]
    have h1 : Complex.I * ((⟪l k, w⟫ : ℝ) : ℂ) = ((⟪l k, w⟫ : ℝ) : ℂ) * Complex.I := by ring
    have h2 : Complex.I * ((-⟪l k, w⟫ : ℝ) : ℂ) = (-((⟪l k, w⟫ : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    push_cast
    linear_combination (((p k).2 : ℂ) * Complex.sin (⟪l k, w⟫ : ℝ)) * Complex.I_sq

end SGF.Trig
