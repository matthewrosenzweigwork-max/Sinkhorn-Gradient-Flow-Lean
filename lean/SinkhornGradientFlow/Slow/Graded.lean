module

public import SinkhornGradientFlow.Slow.HessBounds
import SinkhornGradientFlow.Slow.SiteRank

/-! # Proposition C.11: the graded Hessian of `𝓑` in the new basis, (ng:eq:graded), l. 17764–17785 -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText

variable {J e e' : ℕ} [NeZero J]

namespace Data

variable {D : Data J e e'}

/-- the leading part of degree `|γ|` -/
@[expose] def lead (s : D.Selection) (γ γ' : Ix J e e') : ℝ := ∑ α ∈ ofOrder (Bx J e e' ⊕ Unit) (Finsupp.degree γ), s.chg α γ * s.chg α γ' / fact α

/-- the entry bounds of a graded matrix -/
@[expose] def IsGraded (s : D.Selection) (C t : ℝ) (K : Ix J e e' → Ix J e e' → ℝ) : Prop :=
  ∀ γ ∈ orders J e e' 1 48, ∀ γ' ∈ orders J e e' 1 48, K γ γ' = K γ' γ ∧ |K γ γ'| ≤ C * t ^ (max (Finsupp.degree γ) (Finsupp.degree γ') - 1) ∧
    (Finsupp.degree γ = Finsupp.degree γ' → |K γ γ' - t ^ (Finsupp.degree γ - 1) * lead s γ γ'| ≤ C * t ^ Finsupp.degree γ)

theorem chg_bounded (s : D.Selection) : ∃ A ≥ 0, ∀ α ∈ orders J e e' 1 48, ∀ γ ∈ orders J e e' 1 48, |s.chg α γ| ≤ A :=
  ⟨∑ α ∈ orders J e e' 1 48, ∑ γ ∈ orders J e e' 1 48, |s.chg α γ|, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun α hα _ hγ =>
    (Finset.single_le_sum (f := fun γ => |s.chg α γ|) (fun _ _ => abs_nonneg _) hγ).trans
      (Finset.single_le_sum (f := fun α => ∑ γ ∈ orders J e e' 1 48, |s.chg α γ|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hα)⟩

/-- the Hessian in the new basis is graded -/
theorem K_graded (s : D.Selection) (R : ℝ) : ∃ C ≥ 0, ∀ t ∈ Ioo 0 D.t₁, t ≤ 1 → ∀ m : Ix J e e' → ℝ, (∀ α ∈ orders J e e' 1 48, |m α| ≤ R) →
    IsGraded s C t (s.K t m) := by
  classical
  obtain ⟨C, C0, hC⟩ := D.hess_bounds R
  obtain ⟨A, A0, hA⟩ := chg_bounded s
  set I := orders J e e' 1 48 with hI
  refine ⟨∑ _α ∈ I, ∑ _α' ∈ I, A * A * C, by positivity, fun t ht t1 m hm γ hγ γ' hγ' => ⟨?_, ?_, fun hd => ?_⟩⟩
  · rw [K_eq, K_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => ?_
    rw [D.hess_symm t m α' α]
    ring
  · rw [K_eq, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α hα => ?_)
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α' hα' => ?_)
    by_cases h1 : s.chg α γ = 0
    · rw [h1, zero_mul, zero_mul, abs_zero]
      exact mul_nonneg (by positivity) (pow_nonneg ht.1.le _)
    by_cases h2 : s.chg α' γ' = 0
    · rw [h2, mul_zero, zero_mul, abs_zero]
      exact mul_nonneg (by positivity) (pow_nonneg ht.1.le _)
    rw [abs_mul, abs_mul, mul_assoc (A * A)]
    refine mul_le_mul (mul_le_mul (hA α hα γ hγ) (hA α' hα' γ' hγ') (abs_nonneg _) A0) ?_ (abs_nonneg _) (mul_nonneg A0 A0)
    refine (hC t ht t1 m hm α hα α' hα').1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.1.le t1 ?_) C0)
    exact Nat.sub_le_sub_right (max_le_max (s.degree_le_of_chg h1) (s.degree_le_of_chg h2)) 1
  · have hj := mem_orders.1 hγ
    have lead_eq : t ^ (Finsupp.degree γ - 1) * lead s γ γ' = ∑ α ∈ I, ∑ α' ∈ I, s.chg α γ * s.chg α' γ' *
        (if α = α' ∧ Finsupp.degree α = Finsupp.degree γ then t ^ (Finsupp.degree γ - 1) * (fact α)⁻¹ else 0) := by
      have e1 : ofOrder (Bx J e e' ⊕ Unit) (Finsupp.degree γ) = I.filter fun α => Finsupp.degree α = Finsupp.degree γ := by
        ext α
        rw [mem_ofOrder, Finset.mem_filter, hI, mem_orders]
        exact ⟨fun h => ⟨h ▸ hj, h⟩, fun h => h.2⟩
      rw [lead, e1, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun α hα => ?_
      rw [Finset.sum_eq_single_of_mem α hα fun α' _ ne => by rw [ite_eq_right fun h => ne h.1.symm, mul_zero]]
      split_ifs with h1 h2 h2
      · rw [div_eq_mul_inv]; ring
      · exact absurd ⟨rfl, h1⟩ h2
      · exact absurd h2.2 h1
      · rw [mul_zero]
    rw [K_eq, lead_eq, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α hα => ?_)
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α' hα' => ?_)
    rw [← mul_sub]
    by_cases h1 : s.chg α γ = 0
    · rw [h1, zero_mul, zero_mul, abs_zero]
      exact mul_nonneg (by positivity) (pow_nonneg ht.1.le _)
    by_cases h2 : s.chg α' γ' = 0
    · rw [h2, mul_zero, zero_mul, abs_zero]
      exact mul_nonneg (by positivity) (pow_nonneg ht.1.le _)
    rw [abs_mul, abs_mul, mul_assoc (A * A)]
    refine mul_le_mul (mul_le_mul (hA α hα γ hγ) (hA α' hα' γ' hγ') (abs_nonneg _) A0) ?_ (abs_nonneg _) (mul_nonneg A0 A0)
    have g1 := s.degree_le_of_chg h1
    have g2 := s.degree_le_of_chg h2
    have b := hC t ht t1 m hm α hα α' hα'
    by_cases h3 : Finsupp.degree α = Finsupp.degree γ ∧ Finsupp.degree α' = Finsupp.degree γ'
    · have b2 := b.2 (h3.1.trans (hd.trans h3.2.symm))
      rw [h3.1] at b2
      convert b2 using 3
      by_cases h4 : α = α'
      · rw [ite_eq_left ⟨h4, h3.1⟩, ite_eq_left h4]
      · rw [ite_eq_right fun h => h4 h.1, ite_eq_right h4, mul_zero]
    · have h4 : ¬(α = α' ∧ Finsupp.degree α = Finsupp.degree γ) := fun h => h3 ⟨h.2, by rw [← h.1, h.2, hd]⟩
      rw [ite_eq_right h4, sub_zero]
      refine b.1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.1.le t1 ?_) C0)
      have : Finsupp.degree γ + 1 ≤ max (Finsupp.degree α) (Finsupp.degree α') := by
        rcases not_and_or.1 h3 with h | h
        · exact le_max_of_le_left (Nat.lt_of_le_of_ne g1 (Ne.symm h))
        · exact le_max_of_le_right (hd ▸ Nat.lt_of_le_of_ne g2 (Ne.symm h))
      omega

/-- the averages of graded matrices are graded -/
theorem IsGraded.average {s : D.Selection} {C t : ℝ} {K : ℝ → Ix J e e' → Ix J e e' → ℝ} (h : ∀ r ∈ Icc (0 : ℝ) 1, IsGraded s C t (K r))
    (hc : ∀ γ γ', Continuous fun r => K r γ γ') : IsGraded s C t fun γ γ' => ∫ r in (0 : ℝ)..1, K r γ γ' := by
  have bd : ∀ {f : ℝ → ℝ} {B : ℝ}, (∀ r ∈ Icc (0 : ℝ) 1, |f r| ≤ B) → |∫ r in (0 : ℝ)..1, f r| ≤ B := fun {f B} hf => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (f := f) (C := B) fun r hr => by
      rw [uIoc_of_le zero_le_one] at hr
      exact hf r ⟨hr.1.le, hr.2⟩
    simpa using this
  refine fun γ hγ γ' hγ' => ⟨?_, bd fun r hr => (h r hr γ hγ γ' hγ').2.1, fun e => ?_⟩
  · refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le zero_le_one] at hr
    exact (h r hr γ hγ γ' hγ').1
  · have : (∫ r in (0 : ℝ)..1, K r γ γ') - t ^ (Finsupp.degree γ - 1) * lead s γ γ' = ∫ r in (0 : ℝ)..1, (K r γ γ' - t ^ (Finsupp.degree γ - 1) * lead s γ γ') := by
      rw [intervalIntegral.integral_sub ((hc γ γ').intervalIntegrable _ _) intervalIntegrable_const]
      simp
    change |(∫ r in (0 : ℝ)..1, K r γ γ') - _| ≤ _
    rw [this]
    exact bd fun r hr => (h r hr γ hγ γ' hγ').2.2 e

open Classical in
/-- the leading form -/
@[expose] def leadForm (s : D.Selection) (w : Ix J e e' → ℝ) : ℝ := ∑ γ ∈ orders J e e' 1 48, ∑ γ' ∈ orders J e e' 1 48,
  w γ * (if Finsupp.degree γ = Finsupp.degree γ' then lead s γ γ' else 0) * w γ'

theorem leadForm_eq (s : D.Selection) (w : Ix J e e' → ℝ) : leadForm s w = ∑ j ∈ Finset.Icc 1 48, ∑ α ∈ ofOrder (Bx J e e' ⊕ Unit) j,
    (∑ γ ∈ ofOrder (Bx J e e' ⊕ Unit) j, s.chg α γ * w γ) ^ 2 / fact α := by
  classical
  have h : ∀ f : Ix J e e' → ℝ, ∑ γ ∈ orders J e e' 1 48, f γ = ∑ j ∈ Finset.Icc 1 48, ∑ γ ∈ ofOrder (Bx J e e' ⊕ Unit) j, f γ := fun f => by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun γ : Ix J e e' => Finsupp.degree γ) (t := Finset.Icc 1 48) fun γ hγ => Finset.mem_Icc.2 (mem_orders.1 hγ)]
    refine Finset.sum_congr rfl fun j hj => Finset.sum_congr (Finset.ext fun γ => ?_) fun _ _ => rfl
    rw [Finset.mem_filter, mem_orders, mem_ofOrder]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ Finset.mem_Icc.1 hj, h⟩⟩
  rw [leadForm, h]
  refine Finset.sum_congr rfl fun j hj => ?_
  have e1 : ∀ γ ∈ ofOrder (Bx J e e' ⊕ Unit) j, ∑ γ' ∈ orders J e e' 1 48, w γ * (if Finsupp.degree γ = Finsupp.degree γ' then lead s γ γ' else 0) * w γ' =
      ∑ γ' ∈ ofOrder (Bx J e e' ⊕ Unit) j, w γ * lead s γ γ' * w γ' := fun γ hγ => by
    have hγ := mem_ofOrder.1 hγ
    rw [h, Finset.sum_eq_single_of_mem j hj fun i _ ne => Finset.sum_eq_zero fun γ' hγ' => ?_]
    · refine Finset.sum_congr rfl fun γ' hγ' => ?_
      rw [ite_eq_left (hγ.trans (mem_ofOrder.1 hγ').symm)]
    · rw [ite_eq_right fun c => ne ((mem_ofOrder.1 hγ').symm.trans (c.symm.trans hγ)), mul_zero, zero_mul]
  rw [Finset.sum_congr rfl e1]
  have e2 : ∀ γ ∈ ofOrder (Bx J e e' ⊕ Unit) j, ∀ γ', lead s γ γ' = ∑ α ∈ ofOrder (Bx J e e' ⊕ Unit) j, s.chg α γ * s.chg α γ' / fact α := fun γ hγ γ' => by
    rw [lead, mem_ofOrder.1 hγ]
  calc _ = ∑ γ ∈ ofOrder (Bx J e e' ⊕ Unit) j, ∑ γ' ∈ ofOrder (Bx J e e' ⊕ Unit) j, ∑ α ∈ ofOrder (Bx J e e' ⊕ Unit) j, s.chg α γ * w γ * (s.chg α γ' * w γ') / fact α := by
        refine Finset.sum_congr rfl fun γ hγ => Finset.sum_congr rfl fun γ' _ => ?_
        rw [e2 γ hγ, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun α _ => by ring
    _ = ∑ γ ∈ ofOrder (Bx J e e' ⊕ Unit) j, ∑ α ∈ ofOrder (Bx J e e' ⊕ Unit) j, ∑ γ' ∈ ofOrder (Bx J e e' ⊕ Unit) j, s.chg α γ * w γ * (s.chg α γ' * w γ') / fact α :=
        Finset.sum_congr rfl fun γ _ => Finset.sum_comm
    _ = ∑ α ∈ ofOrder (Bx J e e' ⊕ Unit) j, ∑ γ ∈ ofOrder (Bx J e e' ⊕ Unit) j, ∑ γ' ∈ ofOrder (Bx J e e' ⊕ Unit) j, s.chg α γ * w γ * (s.chg α γ' * w γ') / fact α := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [sq, Finset.sum_mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun γ _ => by rw [Finset.sum_div]

/-- a family on a finite set, extended by zero -/
def zext {A : Type*} (I : Finset A) (b : I → ℝ) (γ : A) : ℝ := by classical exact if h : γ ∈ I then b ⟨γ, h⟩ else 0

theorem zext_coe {A : Type*} (I : Finset A) (b : I → ℝ) (γ : I) : zext I b γ = b γ := by
  rw [zext, dite_eq_left γ.2]

theorem zext_smul {A : Type*} (I : Finset A) (r : ℝ) (b : I → ℝ) (γ : A) : zext I (r • b) γ = r * zext I b γ := by
  unfold zext
  split_ifs
  · rfl
  · rw [mul_zero]

theorem continuous_zext {A : Type*} (I : Finset A) (γ : A) : Continuous fun b : I → ℝ => zext I b γ := by
  unfold zext
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

/-- the leading form is positive -/
theorem leadForm_pos (s : D.Selection) (w : Ix J e e' → ℝ) : 0 ≤ leadForm s w ∧ (leadForm s w = 0 → ∀ γ ∈ orders J e e' 1 48, w γ = 0) := by
  have nn : ∀ j ∈ Finset.Icc 1 48, 0 ≤ ∑ α ∈ ofOrder (Bx J e e' ⊕ Unit) j, (∑ γ ∈ ofOrder (Bx J e e' ⊕ Unit) j, s.chg α γ * w γ) ^ 2 / fact α :=
    fun j _ => Finset.sum_nonneg fun α _ => div_nonneg (sq_nonneg _) (fact_pos α).le
  rw [leadForm_eq]
  refine ⟨Finset.sum_nonneg nn, fun hz γ hγ => ?_⟩
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg nn).1 hz
  have hj : Finsupp.degree γ ∈ Finset.Icc 1 48 := Finset.mem_Icc.2 (mem_orders.1 hγ)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun α _ => div_nonneg (sq_nonneg _) (fact_pos α).le).1 (h1 _ hj)
  refine (basis_change s).2.2 _ hj w (fun α hα => ?_) γ (mem_ofOrder.2 rfl)
  have h3 := h2 α hα
  rw [div_eq_zero_iff] at h3
  exact pow_eq_zero_iff two_ne_zero |>.1 (h3.resolve_right (fact_pos α).ne')

/-- a positive quadratic form on a finite index set is bounded below -/
theorem form_lower {A : Type*} (I : Finset A) (G : A → A → ℝ) (h0 : ∀ w : A → ℝ, 0 ≤ ∑ γ ∈ I, ∑ γ' ∈ I, w γ * G γ γ' * w γ')
    (h1 : ∀ w : A → ℝ, ∑ γ ∈ I, ∑ γ' ∈ I, w γ * G γ γ' * w γ' = 0 → ∀ γ ∈ I, w γ = 0) :
    ∃ c > 0, ∀ w : A → ℝ, c * ∑ γ ∈ I, w γ ^ 2 ≤ ∑ γ ∈ I, ∑ γ' ∈ I, w γ * G γ γ' * w γ' := by
  set q : Unit → (I → ℝ) → ℝ := fun _ b => ∑ γ ∈ I, ∑ γ' ∈ I, zext I b γ * G γ γ' * zext I b γ' with hq
  have hqc : Continuous (Function.uncurry q) := by
    refine continuous_finsetSum _ fun γ _ => continuous_finsetSum _ fun γ' _ => ?_
    exact (((continuous_zext I γ).comp continuous_snd).mul continuous_const).mul ((continuous_zext I γ').comp continuous_snd)
  have hqh : ∀ p r b, q p (r • b) = r ^ 2 * q p b := fun _ r b => by
    simp only [hq, zext_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun γ' _ => by ring
  have hqp : ∀ p ∈ (univ : Set Unit), ∀ b, b ≠ 0 → 0 < q p b := fun _ _ b hb => by
    refine lt_of_le_of_ne (h0 (zext I b)) fun hz => hb (funext fun γ => ?_)
    rw [← zext_coe I b γ]
    exact h1 (zext I b) hz.symm γ γ.2
  obtain ⟨c, c0, h⟩ := exists_form_lower (K := (univ : Set Unit)) isCompact_univ hqc hqh hqp
  refine ⟨c, c0, fun w => ?_⟩
  have h1 := h () (mem_univ _) fun γ => w γ
  have ew : ∀ γ ∈ I, zext I (fun γ : I => w γ) γ = w γ := fun γ hγ => zext_coe I (fun γ : I => w γ) ⟨γ, hγ⟩
  rw [Finset.sum_coe_sort I fun γ => w γ ^ 2] at h1
  refine h1.trans (le_of_eq ?_)
  simp only [hq]
  exact Finset.sum_congr rfl fun γ hγ => Finset.sum_congr rfl fun γ' hγ' => by rw [ew γ hγ, ew γ' hγ']

/-- the leading form is equivalent to the Euclidean one -/
theorem leadForm_bounds (s : D.Selection) : ∃ c > 0, ∃ C ≥ 0, ∀ w : Ix J e e' → ℝ,
    c * ∑ γ ∈ orders J e e' 1 48, w γ ^ 2 ≤ leadForm s w ∧ leadForm s w ≤ C * ∑ γ ∈ orders J e e' 1 48, w γ ^ 2 := by
  classical
  have sub : ∀ j ∈ Finset.Icc 1 48, ofOrder (Bx J e e' ⊕ Unit) j ⊆ orders J e e' 1 48 := fun j hj γ hγ => mem_orders.2 (mem_ofOrder.1 hγ ▸ Finset.mem_Icc.1 hj)
  obtain ⟨c, c0, h⟩ : ∃ c > 0, ∀ w : Ix J e e' → ℝ, c * ∑ γ ∈ orders J e e' 1 48, w γ ^ 2 ≤ leadForm s w := by
    unfold leadForm
    exact form_lower _ _ (fun w => (leadForm_pos s w).1) fun w => (leadForm_pos s w).2
  refine ⟨c, c0, ∑ j ∈ Finset.Icc 1 48, ∑ α ∈ ofOrder (Bx J e e' ⊕ Unit) j, (∑ γ ∈ ofOrder (Bx J e e' ⊕ Unit) j, s.chg α γ ^ 2) / fact α,
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun α _ => div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (fact_pos α).le, fun w => ⟨?_, ?_⟩⟩
  · exact h w
  · rw [leadForm_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (fact_pos α).le
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    exact Finset.sum_le_sum_of_subset_of_nonneg (sub j hj) fun _ _ _ => sq_nonneg _

end Data

end SGF.SlowText
