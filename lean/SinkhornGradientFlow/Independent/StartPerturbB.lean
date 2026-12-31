module

public import SinkhornGradientFlow.Independent.StartPerturbA

/-! # Proof of Lemma C.10: the logarithm of the ratio of the perturbed target (line 17016) -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.CodeArr
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace Nat

noncomputable section

namespace SGF.StartText

variable {ι : Type} [Fintype ι]

/-- the block `y` of the coordinates -/
def fpL : EuclideanSpace ℝ (ι ⊕ Unit) →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := firstPart, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- the coordinate `v = h / B` -/
def lpL (B : ℝ) : EuclideanSpace ℝ (ι ⊕ Unit) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => B⁻¹ * lastPart z
      map_add' := fun a b => mul_add _ _ _
      map_smul' := fun c a => mul_left_comm _ _ _ }

lemma fpL_apply (z : EuclideanSpace ℝ (ι ⊕ Unit)) : fpL z = firstPart z := rfl

lemma lpL_apply {B : ℝ} (z : EuclideanSpace ℝ (ι ⊕ Unit)) : lpL B z = lastPart z / B := by
  change B⁻¹ * lastPart z = _
  rw [div_eq_inv_mul]

lemma norm_fpL_le : ‖(fpL : EuclideanSpace ℝ (ι ⊕ Unit) →L[ℝ] EuclideanSpace ℝ ι)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  rw [one_mul, fpL_apply]
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma norm_lpL_le {B : ℝ} (B0 : 0 < B) : ‖(lpL B : EuclideanSpace ℝ (ι ⊕ Unit) →L[ℝ] ℝ)‖ ≤ B⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 B0.le) fun z => ?_
  rw [lpL_apply, norm_div, Real.norm_of_nonneg B0.le, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le z (Sum.inr ())) (inv_nonneg.2 B0.le)

/-- the perturbation `A(y)·m(v)` as a function -/
lemma pert_eq (B : ℝ) (r : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ) (m : ℝ → EuclideanSpace ℝ ι)
    (z : EuclideanSpace ℝ (ι ⊕ Unit)) : pertRatio B r m z = r z + ⟪pertA (fpL z), m (lpL B z)⟫ := by
  rw [lpL_apply]
  rfl

/-- the derivatives of `A(y)·m(v)` -/
lemma norm_iteratedFDeriv_pert {B κ : ℝ} (B0 : 0 < B) {m : ℝ → EuclideanSpace ℝ ι} (hm : IsProfile m κ) (κ0 : 0 ≤ κ)
    (n : ℕ) (hn : n ≤ 2) (z : EuclideanSpace ℝ (ι ⊕ Unit)) :
    ‖iteratedFDeriv ℝ n (fun z => ⟪pertA (fpL z), m (lpL B z)⟫) z‖ ≤ 4 * cA ι * (max 1 B⁻¹) ^ 2 * κ := by
  set b : ℝ := max 1 B⁻¹ with hb
  have b1 : 1 ≤ b := le_max_left _ _
  have cm : ContDiff ℝ 2 m := by
    rw [contDiff_iff_contDiffAt]
    exact fun x => (hm.analytic x (mem_univ _)).contDiffAt
  have cA2 : ContDiff ℝ 2 (pertA : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) := contDiff_pertA.of_le (by
    exact_mod_cast le_top)
  have cf : ContDiff ℝ 2 fun z : EuclideanSpace ℝ (ι ⊕ Unit) => pertA (fpL z) := cA2.comp (fpL (ι := ι)).contDiff
  have cg : ContDiff ℝ 2 fun z : EuclideanSpace ℝ (ι ⊕ Unit) => m (lpL B z) := cm.comp (lpL (ι := ι) B).contDiff
  have df : ∀ i ≤ 2, ‖iteratedFDeriv ℝ i (fun z : EuclideanSpace ℝ (ι ⊕ Unit) => pertA (fpL z)) z‖ ≤ cA ι := by
    intro i hi
    have e := (fpL (ι := ι)).iteratedFDeriv_comp_right cA2 z (i := i) (by exact_mod_cast hi)
    change ‖iteratedFDeriv ℝ i (pertA ∘ fpL) z‖ ≤ _
    rw [e]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    refine (mul_le_mul (norm_iteratedFDeriv_pertA _ i hi)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => norm_fpL_le)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) cA_pos.le).trans_eq (mul_one _)
  have dg : ∀ i ≤ 2, ‖iteratedFDeriv ℝ i (fun z : EuclideanSpace ℝ (ι ⊕ Unit) => m (lpL B z)) z‖ ≤ κ * b ^ 2 := by
    intro i hi
    have e := (lpL (ι := ι) B).iteratedFDeriv_comp_right cm z (i := i) (by exact_mod_cast hi)
    change ‖iteratedFDeriv ℝ i (m ∘ lpL B) z‖ ≤ _
    rw [e]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    refine mul_le_mul (hm.bound i hi _) ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) κ0
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => (norm_lpL_le B0).trans (le_max_right 1 _)).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_right₀ b1 hi
  have h := (innerSL ℝ (E := EuclideanSpace ℝ ι)).norm_iteratedFDeriv_le_of_bilinear_of_le_one cf cg z (n := n)
    (by exact_mod_cast hn) (by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      rw [innerSL_apply_norm, one_mul])
  refine le_trans h ?_
  have term : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℝ)
      * ‖iteratedFDeriv ℝ i (fun z : EuclideanSpace ℝ (ι ⊕ Unit) => pertA (fpL z)) z‖
      * ‖iteratedFDeriv ℝ (n - i) (fun z : EuclideanSpace ℝ (ι ⊕ Unit) => m (lpL B z)) z‖
      ≤ (n.choose i : ℝ) * (cA ι * (κ * b ^ 2)) := by
    intro i hi
    have i2 : i ≤ 2 := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hn
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (df i i2) (dg _ (Nat.sub_le_of_le_add (by omega)))
      (norm_nonneg _) cA_pos.le) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum term).trans ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
  have p4 : ((2 ^ n : ℕ) : ℝ) ≤ 4 := by
    have := pow_le_pow_right₀ (one_le_two (α := ℝ)) hn
    push_cast
    linarith
  refine (mul_le_mul_of_nonneg_right p4 (mul_nonneg cA_pos.le (mul_nonneg κ0 (sq_nonneg b)))).trans_eq ?_
  ring

/-- the derivatives of `1/r` -/
lemma norm_iteratedFDeriv_inv_ratio {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : E → ℝ} {c₀ K₀ : ℝ}
    (hc₀ : 0 < c₀) (cr : ContDiff ℝ 2 r) (low : ∀ z, c₀ ≤ r z) (up : ∀ k ≤ 2, ∀ z, ‖iteratedFDeriv ℝ k r z‖ ≤ K₀)
    (n : ℕ) (hn : n ≤ 2) (z : E) :
    ‖iteratedFDeriv ℝ n (fun z => (r z)⁻¹) z‖
      ≤ 2 * max c₀⁻¹ (max (c₀⁻¹ ^ 2) (2 * c₀⁻¹ ^ 3)) * (max 1 K₀) ^ 2 := by
  set C : ℝ := max c₀⁻¹ (max (c₀⁻¹ ^ 2) (2 * c₀⁻¹ ^ 3)) with hC
  set D : ℝ := max 1 K₀ with hD
  have D1 : 1 ≤ D := le_max_left _ _
  have C0 : 0 ≤ C := (inv_nonneg.2 hc₀.le).trans (le_max_left _ _)
  have rp : ∀ x, 0 < r x := fun x => hc₀.trans_le (low x)
  have t : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
  have st : MapsTo r univ (Ioi 0) := fun x _ => rp x
  have ginv : ∀ i ≤ 2, ‖iteratedFDeriv ℝ i (Inv.inv : ℝ → ℝ) (r z)‖ ≤ C := by
    intro i hi
    have p := rp z
    have q : (r z)⁻¹ ≤ c₀⁻¹ := inv_anti₀ hc₀ (low z)
    have q0 : 0 ≤ (r z)⁻¹ := inv_nonneg.2 p.le
    have e : iteratedDeriv i (Inv.inv : ℝ → ℝ) (r z) = (-1) ^ i * (i ! : ℝ) * (r z) ^ (-1 - i : ℤ) := by
      rw [iteratedDeriv_eq_iterate]
      exact iter_deriv_inv i (r z)
    have z' : (r z) ^ (-1 - i : ℤ) = (r z)⁻¹ ^ (i + 1) := by
      rw [show (-1 - i : ℤ) = -((i + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, inv_pow]
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, e, z', norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, Real.norm_of_nonneg (pow_nonneg q0 _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have m := pow_le_pow_left₀ q0 q (i + 1)
    interval_cases i
    · rw [Nat.factorial_zero, Nat.cast_one, one_mul]
      exact (m.trans_eq (pow_one _)).trans (le_max_left _ _)
    · rw [Nat.factorial_one, Nat.cast_one, one_mul]
      exact m.trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [Nat.factorial_two]
      push_cast
      exact (mul_le_mul_of_nonneg_left m zero_le_two).trans ((le_max_right _ _).trans (le_max_right _ _))
  have b := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := (Inv.inv : ℝ → ℝ)) (f := r) (n := n) (N := 2)
    (s := univ) (t := Ioi 0) (x := z) (C := C) (D := D)
    ((contDiffOn_inv ℝ).mono fun x hx => (mem_Ioi.1 hx).ne') cr.contDiffOn (by exact_mod_cast hn)
    t.uniqueDiffOn uniqueDiffOn_univ st (mem_univ _) (fun i i1 => by
      rw [iteratedFDerivWithin_of_isOpen i t (st (mem_univ z))]
      exact ginv i (i1.trans hn)) (fun i i1 i2 => by
      rw [iteratedFDerivWithin_univ]
      exact (up i (i2.trans hn) z).trans ((le_max_right 1 K₀).trans
        ((pow_one D).symm.le.trans (pow_le_pow_right₀ D1 i1))))
  rw [iteratedFDerivWithin_univ] at b
  refine b.trans ?_
  have nf : ((n ! : ℕ) : ℝ) ≤ 2 := by
    interval_cases n <;> norm_num [Nat.factorial]
  exact mul_le_mul (mul_le_mul_of_nonneg_right nf C0) (pow_le_pow_right₀ D1 hn)
    (pow_nonneg (zero_le_one.trans D1) _) (mul_nonneg zero_le_two C0)

/-- the density of `N(0,I) ⊗ N(0,B²)` is smooth -/
lemma contDiff_splitDensity (B : ℝ) : ContDiff ℝ 2 (splitDensity B : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ) := by
  have a : ContDiff ℝ 2 fun z : EuclideanSpace ℝ (ι ⊕ Unit) => gaussDensity (firstPart z) :=
    ((contDiff_gaussDensity (ι := ι)).of_le (by exact_mod_cast le_top)).comp (fpL (ι := ι)).contDiff
  have l : ContDiff ℝ 2 fun z : EuclideanSpace ℝ (ι ⊕ Unit) => lastPart z := by
    have e : (fun z : EuclideanSpace ℝ (ι ⊕ Unit) => lastPart z) = lpL (ι := ι) 1 := by
      funext z
      rw [lpL_apply, div_one]
    rw [e]
    exact (lpL (ι := ι) 1).contDiff
  have b : ContDiff ℝ 2 fun x : ℝ => gaussianPDFReal 0 ⟨B ^ 2, sq_nonneg B⟩ x := by
    unfold gaussianPDFReal
    exact contDiff_const.mul (Real.contDiff_exp.comp
      ((((contDiff_id.sub contDiff_const).pow 2).neg).div_const _))
  exact a.mul (b.comp l)

/-- **the estimate of the log ratio**: the constants depend only on `B`, `c₀`, `K₀` and the dimension -/
lemma log_ratio_bound (ι : Type) [Fintype ι] {B c₀ K₀ : ℝ} (hB : 0 < B) (hc₀ : 0 < c₀) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧ ∀ (r : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ), ContDiff ℝ 2 r → (∀ z, c₀ ≤ r z) →
      (∀ k ≤ 2, ∀ z, ‖iteratedFDeriv ℝ k r z‖ ≤ K₀) → ∀ κ, 0 ≤ κ → κ ≤ κ₀ → ∀ m : ℝ → EuclideanSpace ℝ ι,
      IsProfile m κ →
        (∀ z, |⟪pertA (fpL z), m (lpL B z)⟫ * (r z)⁻¹| ≤ 1 / 2) ∧
        ContDiff ℝ 2 (fun z => Real.log (1 + ⟪pertA (fpL z), m (lpL B z)⟫ * (r z)⁻¹)) ∧
        (∀ z, pertRatio B r m z = r z * (1 + ⟪pertA (fpL z), m (lpL B z)⟫ * (r z)⁻¹)) ∧
        ∀ k ≤ 2, ∀ z, ‖iteratedFDeriv ℝ k (fun z => Real.log (1 + ⟪pertA (fpL z), m (lpL B z)⟫ * (r z)⁻¹)) z‖
          ≤ C * κ := by
  set Cf : ℝ := 4 * cA ι * (max 1 B⁻¹) ^ 2 with hCf
  set R : ℝ := 2 * max c₀⁻¹ (max (c₀⁻¹ ^ 2) (2 * c₀⁻¹ ^ 3)) * (max 1 K₀) ^ 2 with hR
  have Cf0 : 0 < Cf := by
    have : 0 < max 1 B⁻¹ := lt_of_lt_of_le one_pos (le_max_left _ _)
    have := cA_pos (ι := ι)
    positivity
  have R0 : 0 < R := by
    have a : 0 < max c₀⁻¹ (max (c₀⁻¹ ^ 2) (2 * c₀⁻¹ ^ 3)) := lt_of_lt_of_le (inv_pos.2 hc₀) (le_max_left _ _)
    have b : 0 < max 1 K₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
    positivity
  set Cq : ℝ := 4 * Cf * R with hCq
  have Cq0 : 0 < Cq := by positivity
  refine ⟨8 * Cq, (2 * Cq)⁻¹, by positivity, inv_pos.2 (by positivity), fun r cr low up κ κ0 κle m hm => ?_⟩
  set ff : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ := fun z => ⟪pertA (fpL z), m (lpL B z)⟫ with hff
  set w : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ := fun z => (r z)⁻¹ with hw
  set q : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ := fun z => ff z * w z with hq
  have rp : ∀ x, 0 < r x := fun x => hc₀.trans_le (low x)
  have cm : ContDiff ℝ 2 m := by
    rw [contDiff_iff_contDiffAt]
    exact fun x => (hm.analytic x (mem_univ _)).contDiffAt
  have cA2 : ContDiff ℝ 2 (pertA : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) := contDiff_pertA.of_le (by
    exact_mod_cast le_top)
  have cf1 : ContDiff ℝ 2 ff := (cA2.comp (fpL (ι := ι)).contDiff).inner ℝ (cm.comp (lpL (ι := ι) B).contDiff)
  have cw : ContDiff ℝ 2 w := cr.inv fun x => (rp x).ne'
  have cq : ContDiff ℝ 2 q := cf1.mul cw
  have qd : ∀ k ≤ 2, ∀ z, ‖iteratedFDeriv ℝ k q z‖ ≤ Cq * κ := by
    intro k hk z
    have h := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (A := ℝ) (N := (2 : WithTop ℕ∞)) cf1 cw z (n := k)
      (by exact_mod_cast hk)
    refine h.trans ?_
    have term : ∀ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i ff z‖
        * ‖iteratedFDeriv ℝ (k - i) w z‖ ≤ (k.choose i : ℝ) * (Cf * κ * R) := by
      intro i hi
      have i2 : i ≤ 2 := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hk
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_iteratedFDeriv_pert hB hm κ0 i i2 z)
        (norm_iteratedFDeriv_inv_ratio hc₀ cr low up _ (Nat.sub_le_of_le_add (by omega)) z)
        (norm_nonneg _) (mul_nonneg Cf0.le κ0)) (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum term).trans ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
    have p4 : ((2 ^ k : ℕ) : ℝ) ≤ 4 := by
      have := pow_le_pow_right₀ (one_le_two (α := ℝ)) hk
      push_cast
      linarith
    refine (mul_le_mul_of_nonneg_right p4 (mul_nonneg (mul_nonneg Cf0.le κ0) R0.le)).trans_eq ?_
    rw [hCq]
    ring
  have small : Cq * κ ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left κle Cq0.le).trans_eq ?_
    field_simp
  have qs : ∀ z, |q z| ≤ 1 / 2 := fun z => by
    have := qd 0 (Nat.zero_le _) z
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    exact this.trans small
  have pos : ∀ z, 0 < 1 + q z := fun z => by
    have := (abs_le.1 (qs z)).1
    linarith
  refine ⟨qs, (contDiff_const.add cq).log fun z => (pos z).ne', fun z => ?_, fun k hk z => ?_⟩
  · rw [pert_eq]
    change r z + ff z = r z * (1 + ff z * (r z)⁻¹)
    field_simp [(rp z).ne']
  · rw [mul_assoc]
    exact norm_iteratedFDeriv_log_one_add cq (mul_nonneg Cq0.le κ0) small qd k hk z

end SGF.StartText
