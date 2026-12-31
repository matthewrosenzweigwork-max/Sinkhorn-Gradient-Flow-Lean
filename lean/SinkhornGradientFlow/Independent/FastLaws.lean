module

public import SinkhornGradientFlow.Independent.FastUL
public import SinkhornGradientFlow.Independent.FastDual
public import SinkhornGradientFlow.Independent.TargetProps

/-! # Lemma `ng:lem:fast` (line 16775): the two laws and the field `F_t` -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set Finset SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.Fast

variable {J e : ℕ} [NeZero J] {S : SiteArray J e} {v : ZMod J → E (J - 1)} {η : ℝ}

/-! ### the law of a tuple -/

/-- `Z_i = U_i / √a_i` -/
def Zp (i : Fin S.n) : Tup S →L[ℝ] Blk J e := (√(S.a i))⁻¹ • PiLp.proj 2 (fun _ : Fin S.n => Blk J e) i

lemma Zp_apply (i : Fin S.n) (U : Tup S) : Zp i U = (√(S.a i))⁻¹ • U i := rfl

/-- `q_Z = Σ a_i δ_{Z_i}` -/
def qU (U : Tup S) : PTwo (Blk J e) := CodeArr.toPTwo (CodeArr.atomic (fun i => Zp i U) S.a)

/-- centred tuples, `Σ a_i Z_i = 0` -/
def Cen (U : Tup S) : Prop := ∑ i, √(S.a i) • U i = 0

variable (hS : S.IsCode v η)
include hS

lemma sqrt_pos (i : Fin S.n) : 0 < √(S.a i) := Real.sqrt_pos.2 (hS.pos i)

lemma Zp_opp (i : Fin S.n) (U : Odd S) : Zp (S.opp i) (U : Tup S) = -Zp i (U : Tup S) := by
  rw [Zp_apply, Zp_apply, odd_apply, sqrt_opp hS, smul_neg]

lemma Zp_site (i : Fin S.n) : Zp i (site hS : Tup S) = S.x i := by
  rw [Zp_apply, ← comp_apply, comp_site, inv_smul_smul₀ (sqrt_pos hS i).ne']

lemma cen_odd (U : Odd S) : Cen (U : Tup S) := by
  have h : ∑ i, √(S.a i) • (U : Tup S) i = -∑ i, √(S.a i) • (U : Tup S) i := by
    rw [← sum_neg_distrib]
    conv_lhs => rw [← Equiv.sum_comp S.opp]
    exact sum_congr rfl fun i _ => by rw [odd_apply, sqrt_opp hS, smul_neg]
  have h2 : (2 : ℝ) • ∑ i, √(S.a i) • (U : Tup S) i = 0 := by
    rw [two_smul]; nth_rewrite 2 [h]; rw [add_neg_cancel]
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

lemma prob_atomic (z : Fin S.n → Blk J e) : IsProbabilityMeasure (CodeArr.atomic z S.a) := by
  constructor
  have h := CodeArr.lintegral_atomic (x := z) (a := S.a) (f := fun _ => 1) measurable_const
  simp only [lintegral_const, one_mul, mul_one] at h
  rw [h, ← ENNReal.ofReal_sum_of_nonneg fun i _ => (hS.pos i).le, hS.sum_one, ENNReal.ofReal_one]

lemma memLp_atomic (z : Fin S.n → Blk J e) : MemLp id 2 (CodeArr.atomic z S.a) := by
  have := prob_atomic hS z
  refine MemLp.of_bound aestronglyMeasurable_id (∑ i, ‖z i‖) ?_
  have key : ∀ᵐ y ∂(CodeArr.atomic z S.a), y ∈ Set.range z := by
    have m : MeasurableSet (Set.range z)ᶜ := (Set.finite_range z).measurableSet.compl
    rw [ae_iff]
    change (CodeArr.atomic z S.a) (Set.range z)ᶜ = 0
    rw [CodeArr.atomic, Measure.finsetSum_apply]
    refine sum_eq_zero fun i _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply' _ m, Set.indicator_of_notMem (by simp), smul_zero]
  filter_upwards [key] with y hy
  obtain ⟨i, rfl⟩ := hy
  exact single_le_sum (f := fun i => ‖z i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

lemma qU_meas (U : Tup S) : (qU U).meas = CodeArr.atomic (fun i => Zp i U) S.a :=
  CodeArr.meas_toPTwo (prob_atomic hS _) (memLp_atomic hS _)

lemma integral_qU {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (U : Tup S)
    (f : Blk J e → F) : ∫ y, f y ∂(qU U).meas = ∑ i, S.a i • f (Zp i U) := by
  rw [qU_meas hS, CodeArr.integral_atomic fun i => (hS.pos i).le]

lemma qU_site : (qU (site hS : Tup S)).meas = S.law := by
  rw [qU_meas hS, SiteArray.law, CodeArr.atomic]
  exact sum_congr rfl fun i _ => by rw [Zp_site hS]

/-- the law of an odd tuple is symmetric -/
lemma qU_even (U : Odd S) : (qU (U : Tup S)).meas.map Neg.neg = (qU (U : Tup S)).meas := by
  rw [qU_meas hS, CodeArr.atomic]
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply measurable_neg hs, Measure.finsetSum_apply, Measure.finsetSum_apply]
  refine Fintype.sum_equiv S.opp _ _ fun i => ?_
  simp only [Measure.smul_apply, (hS.opposite i).2.2.1]
  rw [Measure.dirac_apply' _ (measurable_neg hs), Measure.dirac_apply' _ hs, Zp_opp hS]
  congr 1

lemma rawMoment_qU (U : Tup S) (β : (Fin (J - 1) ⊕ Fin e) →₀ ℕ) :
    rawMoment (qU U).meas β = ∑ i, S.a i * monomialAt β (Zp i U) := by
  rw [rawMoment, integral_qU hS]
  rfl

lemma integrable_qU (U : Tup S) (f : Blk J e → ℝ) (hf : Continuous f) : Integrable f (qU U).meas := by
  rw [qU_meas hS, CodeArr.atomic]
  refine integrable_finsetSum_measure.2 fun i _ => (integrable_dirac ?_).smul_measure ENNReal.ofReal_ne_top
  exact enorm_lt_top

lemma allMoments_qU (U : Tup S) : HasAllMoments (qU U).meas := fun _ =>
  integrable_qU hS U _ (by fun_prop)

/-- the first moments of a centred tuple vanish -/
lemma rawMoment_cen {U : Tup S} (hU : Cen U) {β : (Fin (J - 1) ⊕ Fin e) →₀ ℕ} (hβ : β.degree = 1) :
    rawMoment (qU U).meas β = 0 := by
  classical
  obtain ⟨s, rfl⟩ : ∃ s, β = Finsupp.single s 1 := by
    have h : β ≠ 0 := fun c => by rw [c, map_zero] at hβ; exact zero_ne_one hβ
    obtain ⟨s, hs⟩ := Finsupp.ne_iff.1 h
    refine ⟨s, ?_⟩
    have le : Finsupp.single s 1 ≤ β := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hs)
    have eq := add_tsub_cancel_of_le le
    have z : β - Finsupp.single s 1 = 0 := by
      rw [← Finsupp.degree_eq_zero_iff]
      have := congrArg Finsupp.degree eq
      rw [map_add, Finsupp.degree_single, hβ] at this
      omega
    rw [z, add_zero] at eq
    exact eq.symm
  have m : ∀ y : Blk J e, monomialAt (Finsupp.single s 1) y = y s := fun y => by
    unfold monomialAt
    rw [prod_eq_single s]
    · rw [Finsupp.single_eq_same, pow_one]
    · intro k _ hk
      rw [Finsupp.single_eq_of_ne hk, pow_zero]
    · exact fun h => absurd (Finset.mem_univ s) h
  have c := congrArg (fun w : Blk J e => w s) hU
  simp only [PiLp.zero_apply] at c
  rw [rawMoment_qU hS, ← c, show (∑ i, √(S.a i) • U i : Blk J e) s = ∑ i, (√(S.a i) • U i) s by
    rw [WithLp.ofLp_sum, Finset.sum_apply]]
  refine sum_congr rfl fun i _ => ?_
  rw [m, Zp_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  congr 1
  have p := (sqrt_pos hS i).ne'
  field_simp
  exact (Real.sq_sqrt (hS.pos i).le).symm

omit hS

/-! ### the field -/

include hS

lemma velocity_neg (ε : Coeff) (U : Odd S) {p : PTwo (Blk J e)} (ev : p.meas.map Neg.neg = p.meas)
    (x : Blk J e) : velocity ε (qU (U : Tup S)) p (-x) = -velocity ε (qU (U : Tup S)) p x := by
  have h := velocity_isometry (LinearIsometryEquiv.neg ℝ (E := Blk J e)) ε (q := qU (U : Tup S)) (p := p)
    (q' := qU (U : Tup S)) (p' := p) (qU_even hS U).symm ev.symm x
  simpa using h

omit hS

/-- `F_t(Z)_i = t⁻¹ (B_{q_Z,p}(Z_i) - B_{q_Z,q_Z}(Z_i))` in the variable `U`, for any tuple -/
def Ftup (p : PTwo (Blk J e)) (ε : Coeff) (U : Tup S) : Tup S :=
  WithLp.toLp 2 fun i => √(S.a i) • ε.1 • velocity ε (qU U) p (Zp i U)

/-- `(I - Σ(Z)) Z` for any tuple -/
def F0t (U : Tup S) : Tup S := WithLp.toLp 2 fun i => U i - ∑ j, ⟪U j, U i⟫ • U j

lemma F0t_coe (U : Odd S) : (F0 U : Tup S) = F0t (U : Tup S) := by
  refine PiLp.ext fun i => ?_
  rw [← comp_apply, comp_F0, Cr_apply]
  rfl

include hS

/-- **the field on odd tuples** -/
def Ft (p : PTwo (Blk J e)) (ev : p.meas.map Neg.neg = p.meas) (ε : Coeff) (U : Odd S) : Odd S :=
  ⟨Ftup p ε (U : Tup S), fun i => by
    change √(S.a (S.opp i)) • ε.1 • velocity ε (qU (U : Tup S)) p (Zp (S.opp i) (U : Tup S))
      = -(√(S.a i) • ε.1 • velocity ε (qU (U : Tup S)) p (Zp i (U : Tup S)))
    rw [sqrt_opp hS, Zp_opp hS, velocity_neg hS ε U ev, smul_neg, smul_neg]⟩

lemma comp_Ft (p : PTwo (Blk J e)) (ev : p.meas.map Neg.neg = p.meas) (ε : Coeff) (U : Odd S) (i : Fin S.n) :
    comp i (Ft hS p ev ε U) = √(S.a i) • ε.1 • velocity ε (qU (U : Tup S)) p (Zp i (U : Tup S)) := rfl

/-- the field vanishes at the zero tuple -/
lemma Ft_zero (p : PTwo (Blk J e)) (ev : p.meas.map Neg.neg = p.meas) (ε : Coeff) : Ft hS p ev ε 0 = 0 := by
  refine ext_comp fun i => ?_
  have h := velocity_neg hS ε (0 : Odd S) ev 0
  rw [neg_zero] at h
  have h0 : velocity ε (qU ((0 : Odd S) : Tup S)) p 0 = 0 := by
    have : (2 : ℝ) • velocity ε (qU ((0 : Odd S) : Tup S)) p 0 = 0 := by
      rw [two_smul]; nth_rewrite 2 [h]; rw [add_neg_cancel]
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  have z : Zp i ((0 : Odd S) : Tup S) = 0 := by rw [ZeroMemClass.coe_zero, map_zero]
  rw [comp_Ft, map_zero, z, h0, smul_zero, smul_zero]

/-- the sites are an exact equilibrium -/
lemma Ft_site {δ θ₀ t₁ c₀ t : ℝ} {Ck : ℕ → ℝ} {p : ℝ → PTwo (Blk J e)} {r : ℝ → Blk J e → ℝ}
    (hp : IsBlockFamily S δ θ₀ t₁ c₀ Ck p r) (ht : t ∈ Ioo 0 t₁) (ev : (p t).meas.map Neg.neg = (p t).meas)
    (ε : Coeff) (hε : ε.1 = t⁻¹) : Ft hS (p t) ev ε (site hS) = 0 := by
  refine ext_comp fun i => ?_
  have h := ((hp.stationary t ht ε (qU (site hS : Tup S)) hε (qU_site hS)).1 i).1
  rw [comp_Ft, map_zero, Zp_site hS, h, smul_zero, smul_zero]

end SGF.Fast
