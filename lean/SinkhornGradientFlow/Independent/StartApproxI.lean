module

public import SinkhornGradientFlow.Independent.StartApproxL
public import SinkhornGradientFlow.Independent.StartScalar

/-! # The integrated residual of the approximate trajectory (lines 17351 to 17373) -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Polynomial SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.StartText

/-- the integral of the residual bound against `e^{(T-s)/0.91}` -/
lemma residual_integral {B t α T τs av bv κv Kw : ℝ} {w : ℝ → ℝ} (hB : 0 < B) (hB1 : 1 < B ^ 2) (t0 : 0 < t) (t1 : t ≤ 1)
    (α0 : 0 < α) (α1 : α ≤ 1) (T0 : 0 ≤ T) (Tτs : τs < T) (av0 : 0 ≤ av) (bv0 : 0 ≤ bv) (κv0 : 0 ≤ κv)
    (cw : Continuous w) (wm : ∀ τ, w τ ∈ Ioo 0 B) (hKw : ∀ τ ≤ 0, w τ ≤ Kw * Real.exp (B ^ 2 * τ))
    (small : (av + bv) * (B ^ 2 * (B ^ 2 + Kw ^ 2) * Real.exp (-4 * T) *
          (Real.exp ((0.91 : ℝ)⁻¹ * T) * (1 / (2 - (0.91 : ℝ)⁻¹) + T)) +
        κv * (Real.exp (((0.91 : ℝ)⁻¹ - 0.99 * 0.95) * T) * (1 / (0.9 - ((0.91 : ℝ)⁻¹ - 0.99 * 0.95)) + T))) +
      2 * bv * (α ^ (1.425 : ℝ) * (Real.exp (-((0.99 * 1.425 - (0.91 : ℝ)⁻¹) * (T - τs))) /
        (0.99 * 1.425 - (0.91 : ℝ)⁻¹))) ≤ α ^ (1.425 : ℝ)) :
    let R := fun τ => (if τs ≤ τ then av else bv) * (ell B α T τ ^ (1.95 : ℝ) +
      t⁻¹ * corrF (t * w τ * B) ^ 2 * Real.exp (-4 * T) + ell B α T τ ^ (1.425 : ℝ) + ell B α T τ ^ (0.95 : ℝ) * κv)
    IntegrableOn (fun s => Real.exp ((0.91 : ℝ)⁻¹ * (T - s)) * R s) (Iic T) ∧
      ∫ s in Iic T, Real.exp ((0.91 : ℝ)⁻¹ * (T - s)) * R s ≤
        (2 * av / (0.99 * 1.425 - (0.91 : ℝ)⁻¹) + 1) * α ^ (1.425 : ℝ) := by
  intro R
  have cco : Continuous fun s => corrF (t * w s * B) := continuous_corrF.comp ((continuous_const.mul cw).mul continuous_const)
  set L := (0.91 : ℝ)⁻¹ with hL
  have L1 : 1 ≤ L := by
    rw [hL]
    norm_num
  have L11 : L ≤ 1.099 := by
    rw [hL]
    norm_num
  set c1 := 0.99 * 1.425 - L with hc1
  have c10 : 0 < c1 := by
    rw [hc1]
    norm_num at L11 ⊢ <;> linarith
  set d := L - 0.99 * 0.95 with hd
  have d0 : 0 ≤ d := by
    rw [hd]
    norm_num at L1 ⊢ <;> linarith
  have d9 : d < 0.9 := by
    rw [hd]
    norm_num at L11 ⊢ <;> linarith
  set Mw := B ^ 2 + Kw ^ 2 with hMw
  set E1 := B ^ 2 * Mw * Real.exp (-4 * T) * (Real.exp (L * T) * (1 / (2 - L) + T)) with hE1
  set E2 := κv * (Real.exp (d * T) * (1 / (0.9 - d) + T)) with hE2
  set E4 := α ^ (1.425 : ℝ) * (Real.exp (-(c1 * (T - τs))) / c1) with hE4
  set G := fun τ => ell B α T τ ^ (1.95 : ℝ) + t⁻¹ * corrF (t * w τ * B) ^ 2 * Real.exp (-4 * T) +
    ell B α T τ ^ (1.425 : ℝ) + ell B α T τ ^ (0.95 : ℝ) * κv with hG
  have hR : R = fun τ => (if τs ≤ τ then av else bv) * G τ := rfl
  have G0 : ∀ τ, 0 ≤ G τ := fun τ => by
    have l0 : 0 ≤ ell B α T τ := ell_nonneg α0.le
    have a1 := Real.rpow_nonneg l0 (1.95 : ℝ)
    have a2 : 0 ≤ t⁻¹ * corrF (t * w τ * B) ^ 2 * Real.exp (-4 * T) :=
      mul_nonneg (mul_nonneg (inv_nonneg.2 t0.le) (sq_nonneg _)) (Real.exp_pos _).le
    have a3 := Real.rpow_nonneg l0 (1.425 : ℝ)
    have a4 := mul_nonneg (Real.rpow_nonneg l0 (0.95 : ℝ)) κv0
    positivity
  set f1 := fun s => Real.exp (-(c1 * (T - s))) with hf1
  set f2 := fun s => Real.exp (L * (T - s)) * min 1 (Real.exp (2 * s)) with hf2
  set f3 := fun s => Real.exp (d * (T - s)) * min 1 (Real.exp (0.9 * s)) with hf3
  set k1 := 2 * α ^ (1.425 : ℝ) with hk1
  set k2 := B ^ 2 * Mw * Real.exp (-4 * T) with hk2
  set k3 := κv with hk3
  set G' := fun s => k1 * f1 s + k2 * f2 s + k3 * f3 s with hG'
  have k10 : 0 ≤ k1 := mul_nonneg zero_le_two (Real.rpow_nonneg α0.le _)
  have k20 : 0 ≤ k2 := by
    have : 0 ≤ Mw := by positivity
    positivity
  have m0 : ∀ κ' s : ℝ, 0 ≤ min 1 (Real.exp (κ' * s)) := fun _ _ => le_min zero_le_one (Real.exp_pos _).le
  have G'0 : ∀ s, 0 ≤ G' s := fun s =>
    add_nonneg (add_nonneg (mul_nonneg k10 (Real.exp_pos _).le)
      (mul_nonneg k20 (mul_nonneg (Real.exp_pos _).le (m0 _ _))))
      (mul_nonneg κv0 (mul_nonneg (Real.exp_pos _).le (m0 _ _)))
  have L2 : L < 2 := L11.trans_lt (by norm_num)
  have L0 : 0 ≤ L := zero_le_one.trans L1
  have dom : ∀ s ≤ T, Real.exp (L * (T - s)) * G s ≤ G' s := by
    intro s sT
    have l0 : 0 ≤ ell B α T s := ell_nonneg α0.le
    have l1 : ell B α T s ≤ 1 := (ell_le α0.le sT).trans α1
    have e195 : ell B α T s ^ (1.95 : ℝ) ≤ ell B α T s ^ (1.425 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge' l0 l1 (by norm_num) (by norm_num)
    have mle : min 1 (Real.exp ((2 * B ^ 2 - 0.99) * s)) ≤ 1 := min_le_left _ _
    have mnn : 0 ≤ min 1 (Real.exp ((2 * B ^ 2 - 0.99) * s)) := m0 _ _
    have p1 : Real.exp (L * (T - s)) * ell B α T s ^ (1.425 : ℝ) ≤ α ^ (1.425 : ℝ) * f1 s := by
      have h := ell_rpow_le (B := B) (α := α) (T := T) (τ := s) (q := 1.425) α0.le
      have h' : ell B α T s ^ (1.425 : ℝ) ≤ α ^ (1.425 : ℝ) * Real.exp (-(0.99 * 1.425 * (T - s))) :=
        h.trans (mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg α0.le _) (Real.exp_pos _).le)
          (Real.rpow_le_one mnn mle (by norm_num)))
      refine (mul_le_mul_of_nonneg_left h' (Real.exp_pos _).le).trans_eq ?_
      have e : f1 s = Real.exp (L * (T - s)) * Real.exp (-(0.99 * 1.425 * (T - s))) := by
        rw [hf1, ← Real.exp_add]
        congr 1
        rw [hc1]
        ring
      rw [e]
      ring
    have wsq : w s ^ 2 ≤ Mw * min 1 (Real.exp (2 * s)) := by
      have ws := wm s
      rcases le_total s 0 with h | h
      · have e : min 1 (Real.exp (2 * s)) = Real.exp (2 * s) :=
          min_eq_right (Real.exp_le_one_iff.2 (by linarith))
        have h1 : w s ^ 2 ≤ (Kw * Real.exp (B ^ 2 * s)) ^ 2 := pow_le_pow_left₀ ws.1.le (hKw s h) 2
        have h2 : (Kw * Real.exp (B ^ 2 * s)) ^ 2 ≤ Kw ^ 2 * Real.exp (2 * s) := by
          rw [mul_pow]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [← Real.exp_natCast_mul]
          refine Real.exp_le_exp.2 ?_
          have := mul_le_mul_of_nonpos_right hB1.le h
          push_cast
          linarith
        rw [e]
        exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (Real.exp_pos _).le)
      · have e : min 1 (Real.exp (2 * s)) = 1 := min_eq_left (Real.one_le_exp (by linarith))
        rw [e, mul_one]
        exact (pow_le_pow_left₀ ws.1.le ws.2.le 2).trans (le_add_of_nonneg_right (sq_nonneg _))
    have cor : t⁻¹ * corrF (t * w s * B) ^ 2 ≤ B ^ 2 * (Mw * min 1 (Real.exp (2 * s))) := by
      have ws := wm s
      have a0 : 0 ≤ t * w s * B := mul_nonneg (mul_nonneg t0.le ws.1.le) hB.le
      have h1 : corrF (t * w s * B) ^ 2 ≤ (t * w s * B) ^ 2 :=
        pow_le_pow_left₀ (corrF_nonneg a0) (corrF_le a0) 2
      refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 t0.le)).trans ?_
      have e : t⁻¹ * (t * w s * B) ^ 2 = t * (B ^ 2 * w s ^ 2) := by
        have := t0.ne'
        field_simp
      rw [e]
      exact (mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) (sq_nonneg _)) t1).trans
        (mul_le_mul_of_nonneg_left wsq (sq_nonneg _))
    have p2 : Real.exp (L * (T - s)) * (t⁻¹ * corrF (t * w s * B) ^ 2 * Real.exp (-4 * T)) ≤ k2 * f2 s := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right cor (Real.exp_pos _).le)
        (Real.exp_pos _).le).trans_eq ?_
      simp only [hk2, hf2]
      ring
    have p3 : Real.exp (L * (T - s)) * (ell B α T s ^ (0.95 : ℝ) * κv) ≤ k3 * f3 s := by
      have h := ell_rpow_le (B := B) (α := α) (T := T) (τ := s) (q := 0.95) α0.le
      have mm : min 1 (Real.exp ((2 * B ^ 2 - 0.99) * s)) ^ (0.95 : ℝ) ≤ min 1 (Real.exp (0.9 * s)) := by
        refine le_min (Real.rpow_le_one mnn mle (by norm_num)) ?_
        rcases le_total s 0 with h | h
        · refine (Real.rpow_le_rpow mnn (min_le_right _ _) (by norm_num)).trans ?_
          rw [← Real.exp_mul]
          refine Real.exp_le_exp.2 ?_
          have : 0.9 ≤ (2 * B ^ 2 - 0.99) * 0.95 := by
            norm_num
            linarith
          have := mul_le_mul_of_nonpos_right this h
          linear_combination this
        · exact (Real.rpow_le_one mnn mle (by norm_num)).trans (Real.one_le_exp (mul_nonneg (by norm_num) h))
      have h' : ell B α T s ^ (0.95 : ℝ) ≤ Real.exp (-(0.99 * 0.95 * (T - s))) * min 1 (Real.exp (0.9 * s)) := by
        refine h.trans (mul_le_mul ?_ mm (Real.rpow_nonneg mnn _) (Real.exp_pos _).le)
        exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.rpow_le_one α0.le α1 (by norm_num))
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h' κv0) (Real.exp_pos _).le).trans_eq ?_
      have e : f3 s = Real.exp (L * (T - s)) * Real.exp (-(0.99 * 0.95 * (T - s))) * min 1 (Real.exp (0.9 * s)) := by
        rw [← Real.exp_add]
        simp only [hf3, hd]
        congr 2
        ring
      rw [e, hk3]
      ring
    have p0 : Real.exp (L * (T - s)) * ell B α T s ^ (1.95 : ℝ) ≤ α ^ (1.425 : ℝ) * f1 s :=
      (mul_le_mul_of_nonneg_left e195 (Real.exp_pos _).le).trans p1
    have e : Real.exp (L * (T - s)) * G s = Real.exp (L * (T - s)) * ell B α T s ^ (1.95 : ℝ)
        + Real.exp (L * (T - s)) * (t⁻¹ * corrF (t * w s * B) ^ 2 * Real.exp (-4 * T))
        + Real.exp (L * (T - s)) * ell B α T s ^ (1.425 : ℝ)
        + Real.exp (L * (T - s)) * (ell B α T s ^ (0.95 : ℝ) * κv) := by
      simp only [hG]
      ring
    have e' : G' s = α ^ (1.425 : ℝ) * f1 s + k2 * f2 s + α ^ (1.425 : ℝ) * f1 s + k3 * f3 s := by
      simp only [hG', hk1]
      ring
    rw [e, e']
    exact add_le_add (add_le_add (add_le_add p0 p2) p1) p3
  have h1 : ∀ A, IntegrableOn f1 (Iic A) := fun A => (integral_exp_sub (T := T) (a := A) c10).1
  have h2 := integral_min_exp (d := L) (κ := 2) (T := T) L0 L2 T0
  have h3 := integral_min_exp (d := d) (κ := 0.9) (T := T) d0 d9 T0
  have iG' : ∀ A ≤ T, IntegrableOn G' (Iic A) := fun A AT =>
    (((h1 A).const_mul k1).add ((h2.1.mono_set (Iic_subset_Iic.2 AT)).const_mul k2)).add
      ((h3.1.mono_set (Iic_subset_Iic.2 AT)).const_mul k3)
  have bG' : ∀ A ≤ T, ∫ s in Iic A, G' s ≤ k1 * (Real.exp (-(c1 * (T - A))) / c1) + E1 + E2 := by
    intro A AT
    have a1 : IntegrableOn (fun s => k1 * f1 s) (Iic A) := (h1 A).const_mul k1
    have a2 : IntegrableOn (fun s => k2 * f2 s) (Iic A) := (h2.1.mono_set (Iic_subset_Iic.2 AT)).const_mul k2
    have a3 : IntegrableOn (fun s => k3 * f3 s) (Iic A) := (h3.1.mono_set (Iic_subset_Iic.2 AT)).const_mul k3
    have a12 : IntegrableOn (fun s => k1 * f1 s + k2 * f2 s) (Iic A) := a1.add a2
    have sub : ∀ f : ℝ → ℝ, IntegrableOn f (Iic T) → (∀ s, 0 ≤ f s) → ∫ s in Iic A, f s ≤ ∫ s in Iic T, f s :=
      fun f hf f0 => setIntegral_mono_set hf (.of_forall f0) (.of_forall fun x (hx : x ≤ A) => hx.trans AT)
    have b2 : ∫ s in Iic A, f2 s ≤ Real.exp (L * T) * (1 / (2 - L) + T) :=
      (sub f2 h2.1 fun s => mul_nonneg (Real.exp_pos _).le (m0 _ _)).trans h2.2
    have b3 : ∫ s in Iic A, f3 s ≤ Real.exp (d * T) * (1 / (0.9 - d) + T) :=
      (sub f3 h3.1 fun s => mul_nonneg (Real.exp_pos _).le (m0 _ _)).trans h3.2
    have e : ∫ s in Iic A, G' s = k1 * (∫ s in Iic A, f1 s) + k2 * (∫ s in Iic A, f2 s)
        + k3 * ∫ s in Iic A, f3 s := by
      simp only [hG']
      rw [integral_add a12 a3, integral_add a1 a2, integral_const_mul, integral_const_mul, integral_const_mul]
    rw [e, (integral_exp_sub (T := T) (a := A) c10).2]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left b2 k20)) (mul_le_mul_of_nonneg_left b3 κv0)
  set H := fun s => av * G' s + (Iic τs).indicator (fun s => bv * G' s) s with hH
  have iH2 : IntegrableOn ((Iic τs).indicator fun s => bv * G' s) (Iic T) :=
    ((iG' T le_rfl).const_mul bv).indicator measurableSet_Iic
  have iH : IntegrableOn H (Iic T) := ((iG' T le_rfl).const_mul av).add iH2
  have cG : Continuous G := by
    have cl := continuous_ell B α T
    have rp : ∀ q : ℝ, 0 ≤ q → Continuous fun s => ell B α T s ^ q := fun q q0 => cl.rpow_const fun _ => Or.inr q0
    exact (((rp _ (by norm_num)).add ((continuous_const.mul (cco.pow 2)).mul continuous_const)).add
      (rp _ (by norm_num))).add ((rp _ (by norm_num)).mul continuous_const)
  have mR : AEStronglyMeasurable (fun s => Real.exp (L * (T - s)) * R s) (volume.restrict (Iic T)) := by
    have mi : Measurable fun s => if τs ≤ s then av else bv :=
      Measurable.ite measurableSet_Ici measurable_const measurable_const
    have ce : Continuous fun s => Real.exp (L * (T - s)) := by fun_prop
    exact (ce.measurable.mul (mi.mul cG.measurable)).aestronglyMeasurable
  have RH : ∀ s ≤ T, Real.exp (L * (T - s)) * R s ≤ H s := by
    intro s sT
    have c0 : 0 ≤ (if τs ≤ s then av else bv) := by
      split_ifs
      exacts [av0, bv0]
    have e : Real.exp (L * (T - s)) * R s = (if τs ≤ s then av else bv) * (Real.exp (L * (T - s)) * G s) := by
      simp only [hR]
      ring
    rw [e]
    refine (mul_le_mul_of_nonneg_left (dom s sT) c0).trans ?_
    by_cases h : s ≤ τs
    · have i : s ∈ Iic τs := h
      simp only [hH]
      rw [indicator_of_mem i, ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (G'0 s)
      split_ifs
      exacts [le_add_of_nonneg_right bv0, le_add_of_nonneg_left av0]
    · have i : s ∉ Iic τs := h
      simp only [hH]
      rw [indicator_of_notMem i, add_zero, ite_eq_left (le_of_not_ge h)]
  have R0 : ∀ s, 0 ≤ Real.exp (L * (T - s)) * R s := fun s => by
    refine mul_nonneg (Real.exp_pos _).le (mul_nonneg ?_ (G0 s))
    split_ifs
    exacts [av0, bv0]
  have iR : IntegrableOn (fun s => Real.exp (L * (T - s)) * R s) (Iic T) := by
    refine iH.mono' mR ?_
    refine (ae_restrict_iff' measurableSet_Iic).2 (.of_forall fun s hs => ?_)
    rw [Real.norm_of_nonneg (R0 s)]
    exact RH s hs
  have intR : ∫ s in Iic T, Real.exp (L * (T - s)) * R s ≤ (2 * av / c1 + 1) * α ^ (1.425 : ℝ) := by
    refine (setIntegral_mono_on iR iH measurableSet_Iic fun s hs => RH s hs).trans ?_
    have e : ∫ s in Iic T, H s = av * (∫ s in Iic T, G' s) + bv * ∫ s in Iic τs, G' s := by
      have i1 : IntegrableOn (fun s => av * G' s) (Iic T) := (iG' T le_rfl).const_mul av
      simp only [hH]
      rw [integral_add i1 iH2, integral_const_mul, setIntegral_indicator measurableSet_Iic,
        inter_eq_right.2 (Iic_subset_Iic.2 Tτs.le), integral_const_mul]
    rw [e]
    have b1 := bG' T le_rfl
    have b4 := bG' τs Tτs.le
    rw [sub_self, mul_zero, neg_zero, Real.exp_zero] at b1
    have e4 : k1 * (Real.exp (-(c1 * (T - τs))) / c1) = 2 * E4 := by
      simp only [hk1, hE4]
      ring
    rw [e4] at b4
    have e1 : k1 * (1 / c1) = 2 * α ^ (1.425 : ℝ) / c1 := by
      rw [hk1]
      ring
    rw [e1] at b1
    refine (add_le_add (mul_le_mul_of_nonneg_left b1 av0) (mul_le_mul_of_nonneg_left b4 bv0)).trans ?_
    have e2 : (2 * av / c1 + 1) * α ^ (1.425 : ℝ) = av * (2 * α ^ (1.425 : ℝ) / c1) + α ^ (1.425 : ℝ) := by
      ring
    rw [e2]
    linear_combination small
  exact ⟨iR, intR⟩

end SGF.StartText
