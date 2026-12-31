module

public import SinkhornGradientFlow.Independent.StartSplit
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # The perturbation `A(y)·m(v)`: the function `A` (line 17010) and the derivatives of `log(1+q)` -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.CodeArr
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace Nat

noncomputable section

namespace SGF.StartText

variable {ι : Type} [Fintype ι]

/-! ### the function `A` -/

lemma pertA_neg (y : EuclideanSpace ℝ ι) : pertA (-y) = -pertA y := by
  unfold pertA
  rw [norm_neg, smul_neg]

lemma contDiff_pertA : ContDiff ℝ ω (pertA : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) := by
  unfold pertA
  exact (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_norm_sq ℝ).neg)).smul contDiff_id

lemma continuous_pertA : Continuous (pertA : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :=
  contDiff_pertA.continuous

/-- the constant `c_D` -/
def cD (ι : Type) [Fintype ι] : ℝ := (3 : ℝ) ^ ((Fintype.card ι : ℝ) / 2 + 1)

lemma cD_pos : 0 < cD ι := Real.rpow_pos_of_pos (by norm_num) _

/-- a uniform bound for `A` and its first two derivatives -/
def cA (ι : Type) [Fintype ι] : ℝ := cD ι * (32 * Real.exp 3)

lemma cA_pos : 0 < cA ι := mul_pos cD_pos (by positivity)

lemma cube_gauss {r : ℝ} (r0 : 0 ≤ r) : (1 + r) ^ 3 * Real.exp (-r ^ 2) ≤ Real.exp 3 := by
  have a : (1 + r) ^ 3 ≤ Real.exp (3 * r) := by
    have := pow_le_pow_left₀ (add_nonneg zero_le_one r0) (by linarith [Real.add_one_le_exp r] : 1 + r ≤ Real.exp r) 3
    rwa [← Real.exp_natCast_mul] at this
  refine (mul_le_mul_of_nonneg_right a (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  push_cast
  nlinarith only [sq_nonneg (2 * r - 3)]

lemma norm_iteratedFDeriv_gaussExp (y : EuclideanSpace ℝ ι) (n : ℕ) (hn : n ≤ 2) :
    ‖iteratedFDeriv ℝ n (fun y : EuclideanSpace ℝ ι => Real.exp (-‖y‖ ^ 2)) y‖
      ≤ 8 * (1 + ‖y‖) ^ 2 * Real.exp (-‖y‖ ^ 2) := by
  set f : EuclideanSpace ℝ ι → ℝ := fun y => -‖y‖ ^ 2 with hf
  have cf : ContDiff ℝ 2 f := (contDiff_norm_sq ℝ).neg
  set D : ℝ := 2 * (1 + ‖y‖) with hD
  have D1 : 2 ≤ D := by
    have := norm_nonneg y
    linarith
  have fd : fderiv ℝ f = fun x => -((2 : ℝ) • innerSL ℝ x) := by
    funext x
    have a : HasFDerivAt f (-((2 : ℝ) • innerSL ℝ x)) x := by
      have b := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.neg
      refine b.congr_fderiv ?_
      rw [two_smul, two_smul]
    exact a.fderiv
  have h := norm_iteratedFDeriv_comp_le (g := Real.exp) (f := f) (n := n) (N := 2) Real.contDiff_exp cf
    (by exact_mod_cast hn) y (C := Real.exp (-‖y‖ ^ 2)) (D := D) (fun i _ => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
        Real.norm_of_nonneg (Real.exp_pos _).le]) (fun i i1 i2 => by
      have i3 : i ≤ 2 := i2.trans hn
      interval_cases i
      · rw [norm_iteratedFDeriv_one, fd, pow_one]
        dsimp only
        rw [norm_neg, norm_smul, Real.norm_two, innerSL_apply_norm, hD]
        linarith
      · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, fd]
        have a : HasFDerivAt (fun x : EuclideanSpace ℝ ι => -((2 : ℝ) • innerSL ℝ x))
            (-((2 : ℝ) • (innerSL ℝ : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ))) y :=
          (((innerSL ℝ : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ).hasFDerivAt).const_smul (2 : ℝ)).neg
        rw [a.fderiv, norm_neg, norm_smul, Real.norm_two]
        have b : ‖(innerSL ℝ : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ)‖ ≤ 1 := by
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
          rw [innerSL_apply_norm, one_mul]
        have c := pow_le_pow_left₀ zero_le_two D1 2
        linarith)
  change ‖iteratedFDeriv ℝ n (Real.exp ∘ f) y‖ ≤ _
  refine h.trans ?_
  have nf : ((n ! : ℕ) : ℝ) ≤ 2 := by
    interval_cases n <;> norm_num [Nat.factorial]
  have Dn : D ^ n ≤ D ^ 2 := pow_le_pow_right₀ (one_le_two.trans D1) hn
  have E0 := (Real.exp_pos (-‖y‖ ^ 2)).le
  refine (mul_le_mul (mul_le_mul_of_nonneg_right nf E0) Dn (pow_nonneg (zero_le_two.trans D1) _)
    (mul_nonneg zero_le_two E0)).trans_eq ?_
  rw [hD]
  ring

lemma norm_iteratedFDeriv_pertA (y : EuclideanSpace ℝ ι) (n : ℕ) (hn : n ≤ 2) :
    ‖iteratedFDeriv ℝ n (pertA : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) y‖ ≤ cA ι := by
  set G : EuclideanSpace ℝ ι → ℝ := fun y => Real.exp (-‖y‖ ^ 2) with hG
  have cG : ContDiff ℝ 2 G := Real.contDiff_exp.comp (contDiff_norm_sq ℝ).neg
  have ci : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ ι => y) := contDiff_id
  have e : (pertA : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) = cD ι • fun y => G y • y := by
    funext y
    simp only [pertA, cD, hG, Pi.smul_apply, mul_smul]
  have cs : ContDiff ℝ 2 fun y => G y • y := cG.smul ci
  rw [e, iteratedFDeriv_const_smul_apply ((cs.of_le (by exact_mod_cast hn)).contDiffAt), norm_smul,
    Real.norm_of_nonneg cD_pos.le, cA]
  refine mul_le_mul_of_nonneg_left ?_ cD_pos.le
  have h := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (N := (2 : WithTop ℕ∞)) cG ci y (n := n) (by exact_mod_cast hn)
  refine h.trans ?_
  set M : ℝ := 8 * (1 + ‖y‖) ^ 2 * Real.exp (-‖y‖ ^ 2) with hM
  have M0 : 0 ≤ M := by positivity
  have idb : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k (fun y : EuclideanSpace ℝ ι => y) y‖ ≤ 1 + ‖y‖ := by
    intro k hk
    have r0 := norm_nonneg y
    have f1 : fderiv ℝ (fun y : EuclideanSpace ℝ ι => y)
        = fun _ => ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) := funext fun x => fderiv_id
    interval_cases k
    · rw [norm_iteratedFDeriv_zero]
      linarith
    · rw [norm_iteratedFDeriv_one, f1]
      exact ContinuousLinearMap.norm_id_le.trans (le_add_of_nonneg_right r0)
    · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, f1, fderiv_fun_const]
      exact le_of_eq_of_le norm_zero (add_nonneg zero_le_one r0)
  have term : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i G y‖
      * ‖iteratedFDeriv ℝ (n - i) (fun y : EuclideanSpace ℝ ι => y) y‖ ≤ (n.choose i : ℝ) * (M * (1 + ‖y‖)) := by
    intro i hi
    have i2 : i ≤ 2 := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hn
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact mul_le_mul (norm_iteratedFDeriv_gaussExp y i i2) (idb _ (Nat.sub_le_of_le_add (by omega)))
      (norm_nonneg _) M0
  refine (Finset.sum_le_sum term).trans ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
  have p4 : ((2 ^ n : ℕ) : ℝ) ≤ 4 := by
    have := pow_le_pow_right₀ (one_le_two (α := ℝ)) hn
    push_cast
    linarith
  refine (mul_le_mul_of_nonneg_right p4 (mul_nonneg M0 (add_nonneg zero_le_one (norm_nonneg _)))).trans ?_
  have c := mul_le_mul_of_nonneg_left (cube_gauss (norm_nonneg y)) (by norm_num : (0 : ℝ) ≤ 32)
  refine le_trans (le_of_eq ?_) c
  rw [hM]
  ring

lemma norm_pertA_le (y : EuclideanSpace ℝ ι) : ‖pertA y‖ ≤ cA ι := by
  have := norm_iteratedFDeriv_pertA y 0 (Nat.zero_le _)
  rwa [norm_iteratedFDeriv_zero] at this

/-! ### Gaussian identities -/

lemma integrable_pertA : Integrable (pertA : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (stdGaussian (EuclideanSpace ℝ ι)) :=
  (integrable_const (cA ι)).mono' continuous_pertA.aestronglyMeasurable (.of_forall norm_pertA_le)

lemma integral_pertA : ∫ y, pertA y ∂stdGaussian (EuclideanSpace ℝ ι) = 0 := integral_odd pertA_neg

lemma integral_stdGaussian_eq (g : EuclideanSpace ℝ ι → ℝ) :
    ∫ y, g y ∂stdGaussian (EuclideanSpace ℝ ι) = ∫ y, gaussDensity y * g y := by
  rw [stdGaussian_eq_gaussDensity, integral_withDensity_eq_integral_toReal_smul
    (contDiff_gaussDensity (ι := ι)).continuous.measurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  change (ENNReal.ofReal (gaussDensity y)).toReal • g y = gaussDensity y * g y
  rw [ENNReal.toReal_ofReal (gaussDensity_pos y).le, smul_eq_mul]

lemma integral_inner_inner (u w : EuclideanSpace ℝ ι) :
    ∫ y, ⟪y, u⟫ * ⟪y, w⟫ ∂stdGaussian (EuclideanSpace ℝ ι) = ⟪u, w⟫ := by
  have m : MemLp id 2 (stdGaussian (EuclideanSpace ℝ ι)) := IsGaussian.memLp_two_id
  have h := covarianceBilin_apply m u w
  simp only [covarianceBilin_stdGaussian, innerSL_apply_apply, id_eq, integral_id_stdGaussian] at h
  change _ = (innerSL ℝ u) w
  rw [h]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [sub_zero, real_inner_comm u, real_inner_comm w]

/-- **l. 17010**: `E[y_u A_w] = δ_{uw}` -/
lemma integral_inner_pertA (u w : EuclideanSpace ℝ ι) :
    ∫ y, ⟪y, u⟫ * ⟪pertA y, w⟫ ∂stdGaussian (EuclideanSpace ℝ ι) = ⟪u, w⟫ := by
  set s : ℝ := √3 with hs
  have s0 : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have s2 : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set d : ℕ := Fintype.card ι with hd
  have gs : ∀ y : EuclideanSpace ℝ ι, gaussDensity (s • y) = gaussDensity y * Real.exp (-‖y‖ ^ 2) := fun y => by
    unfold gaussDensity
    rw [mul_assoc, ← Real.exp_add, norm_smul, Real.norm_of_nonneg s0.le, mul_pow, s2]
    congr 2
    ring
  set g : EuclideanSpace ℝ ι → ℝ := fun y => ⟪y, u⟫ * ⟪y, w⟫ with hg
  have e1 : ∫ y, ⟪y, u⟫ * ⟪pertA y, w⟫ ∂stdGaussian (EuclideanSpace ℝ ι)
      = cD ι * ∫ y, gaussDensity (s • y) * g y := by
    rw [integral_stdGaussian_eq, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [gs, hg, pertA, cD, real_inner_smul_left]
    ring
  have e2 : ∫ y, gaussDensity (s • y) * g y
      = (s ^ d)⁻¹ * ∫ x, gaussDensity x * g (s⁻¹ • x) := by
    have h := Measure.integral_comp_smul (μ := (volume : Measure (EuclideanSpace ℝ ι)))
      (fun x => gaussDensity x * g (s⁻¹ • x)) s
    simp only [inv_smul_smul₀ s0.ne', finrank_euclideanSpace, smul_eq_mul] at h
    rw [h, ← hd, abs_of_pos (inv_pos.2 (pow_pos s0 _))]
  have e3 : ∫ x, gaussDensity x * g (s⁻¹ • x) = ⟪u, w⟫ / 3 := by
    rw [← integral_stdGaussian_eq]
    have c : ∀ x : EuclideanSpace ℝ ι, g (s⁻¹ • x) = 3⁻¹ * (⟪x, u⟫ * ⟪x, w⟫) := fun x => by
      simp only [hg, real_inner_smul_left]
      rw [← s2, sq, mul_inv]
      ring
    simp only [c]
    rw [integral_const_mul, integral_inner_inner]
    ring
  have pw : cD ι = s ^ d * 3 := by
    unfold cD
    rw [Real.rpow_add_one (by norm_num : (3 : ℝ) ≠ 0), ← hd, hs, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 2
    ring
  rw [e1, e2, e3, pw]
  have := (pow_pos s0 d).ne'
  field_simp

/-! ### the derivatives of `log(1+q)` -/

lemma abs_log_one_add_le {x : ℝ} (h : |x| ≤ 1 / 2) : |Real.log (1 + x)| ≤ 2 * |x| := by
  have b := abs_le.1 h
  have p : 0 < 1 + x := by linarith
  rw [abs_le]
  constructor
  · have a := Real.one_sub_inv_le_log_of_pos p
    have c : -(2 * |x|) ≤ 1 - (1 + x)⁻¹ := by
      have e : 1 - (1 + x)⁻¹ = x / (1 + x) := by
        field_simp
        ring
      rw [e, le_div_iff₀ p]
      have q := neg_abs_le x
      have r := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 + x by linarith) (abs_nonneg x)
      linarith
    exact c.trans a
  · have a := Real.log_le_sub_one_of_pos p
    have c := le_abs_self x
    have d := abs_nonneg x
    linarith

lemma norm_iteratedFDeriv_log_le {x : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) (3 / 2)) (i : ℕ) (hi : i ≤ 2) :
    ‖iteratedFDeriv ℝ i Real.log x‖ ≤ 4 := by
  have p : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
  have ix : x⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ p two_pos, ← one_div]
    exact hx.1
  have i0 : 0 ≤ x⁻¹ := inv_nonneg.2 p.le
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate]
  interval_cases i
  · rw [Function.iterate_zero_apply, Real.norm_eq_abs]
    have h : |x - 1| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have a := abs_log_one_add_le h
    rw [add_sub_cancel] at a
    linarith
  · rw [Function.iterate_one, Real.deriv_log, Real.norm_of_nonneg i0]
    linarith
  · have e : deriv^[2] Real.log x = -(x ^ 2)⁻¹ := by
      rw [Function.iterate_succ_apply', Function.iterate_one, Real.deriv_log']
      exact (hasDerivAt_inv p.ne').deriv
    rw [e, norm_neg, Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg x)), ← inv_pow]
    have := pow_le_pow_left₀ i0 ix 2
    linarith

/-- the derivatives up to order two of `log(1+q)`, linear in the size `κ` of those of `q` -/
lemma norm_iteratedFDeriv_log_one_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : E → ℝ}
    (sq : ContDiff ℝ 2 q) {a : ℝ} (a0 : 0 ≤ a) (a2 : a ≤ 1 / 2) (h : ∀ k ≤ 2, ∀ z, ‖iteratedFDeriv ℝ k q z‖ ≤ a)
    (k : ℕ) (hk : k ≤ 2) (z : E) : ‖iteratedFDeriv ℝ k (fun z => Real.log (1 + q z)) z‖ ≤ 8 * a := by
  have qz : ∀ x, |q x| ≤ a := fun x => by
    have := h 0 (Nat.zero_le _) x
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  have rng : ∀ x, 1 + q x ∈ Icc (1 / 2 : ℝ) (3 / 2) := fun x => by
    have := abs_le.1 (qz x)
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  set f : E → ℝ := fun z => 1 + q z with hf
  have cf : ContDiff ℝ 2 f := contDiff_const.add sq
  have df : ∀ i, 1 ≤ i → i ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ a := by
    intro i i1 i2 x
    have e : iteratedFDeriv ℝ i f x = iteratedFDeriv ℝ i q x := by
      change iteratedFDeriv ℝ i ((fun _ : E => (1 : ℝ)) + q) x = _
      rw [iteratedFDeriv_add_apply contDiffAt_const ((sq.of_le (by exact_mod_cast i2)).contDiffAt),
        iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, zero_add]
    rw [e]
    exact h i i2 x
  have comp : ∀ (n : ℕ), n ≤ 2 → ∀ D : ℝ, (∀ i, 1 ≤ i → i ≤ n → a ≤ D ^ i) →
      ‖iteratedFDeriv ℝ n (Real.log ∘ f) z‖ ≤ n ! * 4 * D ^ n := by
    intro n hn D hD
    have t : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
    have st : MapsTo f univ (Ioi 0) := fun x _ => lt_of_lt_of_le (by norm_num) (rng x).1
    have b := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := Real.log) (f := f) (n := n) (N := 2)
      (s := univ) (t := Ioi 0) (x := z) (C := 4) (D := D)
      (Real.contDiffOn_log.mono fun x hx => (mem_Ioi.1 hx).ne') cf.contDiffOn (by exact_mod_cast hn)
      t.uniqueDiffOn uniqueDiffOn_univ st (mem_univ _) (fun i i1 => by
        rw [iteratedFDerivWithin_of_isOpen i t (st (mem_univ z))]
        exact norm_iteratedFDeriv_log_le (rng z) i (i1.trans hn)) (fun i i1 i2 => by
        rw [iteratedFDerivWithin_univ]
        exact (df i i1 (i2.trans hn) z).trans (hD i i1 i2))
    rwa [iteratedFDerivWithin_univ] at b
  change ‖iteratedFDeriv ℝ k (Real.log ∘ f) z‖ ≤ 8 * a
  interval_cases k
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    change |Real.log (1 + q z)| ≤ 8 * a
    have b := abs_log_one_add_le ((qz z).trans a2)
    have c := qz z
    linarith
  · refine (comp 1 one_le_two a fun i i1 i2 => ?_).trans ?_
    · obtain rfl : i = 1 := le_antisymm i2 i1
      rw [pow_one]
    · rw [Nat.factorial_one, pow_one, Nat.cast_one, one_mul]
      linarith
  · have r : (√a) ^ 2 = a := Real.sq_sqrt a0
    refine (comp 2 le_rfl (√a) fun i i1 i2 => ?_).trans_eq ?_
    · interval_cases i
      · rw [pow_one]
        refine (Real.sqrt_sq a0).symm.le.trans (Real.sqrt_le_sqrt ?_)
        have := mul_le_mul_of_nonneg_left (a2.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)) a0
        rw [mul_one, ← _root_.sq] at this
        exact this
      · rw [r]
    · rw [r, Nat.factorial_two]
      push_cast
      ring

end SGF.StartText
