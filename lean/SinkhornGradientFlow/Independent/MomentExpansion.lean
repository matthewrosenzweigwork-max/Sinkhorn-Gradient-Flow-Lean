module
public import Mathlib
public import SinkhornGradientFlow.DefsB.Rest4
public import SinkhornGradientFlow.Independent.FormalEnergy
public import SinkhornGradientFlow.Independent.FormalGrade
public import SinkhornGradientFlow.Independent.FormalNat

/-!
# Lemma `ng:lem:expansion` (line 15502): the coefficient identities
-/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF Finset
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace Nat
noncomputable section
namespace SGF.Mom
open SGF.Fml

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- the source moments as variables -/
def mU (ι : Type) [Fintype ι] (γ : ι →₀ ℕ) : MvPolynomial (MomentVar ι) ℝ := by
  classical exact if γ = 0 then 1 else MvPolynomial.X (.inl γ)

/-- the target moments as variables -/
def mU' (ι : Type) [Fintype ι] (γ : ι →₀ ℕ) : MvPolynomial (MomentVar ι) ℝ := by
  classical exact if γ = 0 then 1 else MvPolynomial.X (.inr γ)

lemma mU_zero : mU ι 0 = 1 := by simp [mU]
lemma mU'_zero : mU' ι 0 = 1 := by simp [mU']

/-- variables of order between `1` and `j` -/
def Rg (ι : Type) [Fintype ι] (j : ℕ) : Subalgebra ℚ (MvPolynomial (MomentVar ι) ℝ) :=
  (MvPolynomial.supported ℝ {v : MomentVar ι | 1 ≤ v.order ∧ v.order ≤ j}).restrictScalars ℚ

lemma mem_Rg {j : ℕ} {p : MvPolynomial (MomentVar ι) ℝ} :
    p ∈ Rg ι j ↔ ∀ v ∈ p.vars, 1 ≤ v.order ∧ v.order ≤ j := by
  change p ∈ MvPolynomial.supported ℝ _ ↔ _
  rw [MvPolynomial.mem_supported]
  rfl

lemma Rg_mono : Monotone (Rg ι) := by
  intro i j h p hp
  rw [mem_Rg] at hp ⊢
  exact fun v hv => ⟨(hp v hv).1, (hp v hv).2.trans h⟩

lemma X_mem {v : MomentVar ι} {j : ℕ} (h1 : 1 ≤ v.order) (h2 : v.order ≤ j) :
    MvPolynomial.X v ∈ Rg ι j := by
  change MvPolynomial.X v ∈ MvPolynomial.supported ℝ {w : MomentVar ι | 1 ≤ w.order ∧ w.order ≤ j}
  exact Algebra.subset_adjoin ⟨v, ⟨h1, h2⟩, rfl⟩

lemma one_le_degree {γ : ι →₀ ℕ} (h : γ ≠ 0) : 1 ≤ γ.degree :=
  Nat.one_le_iff_ne_zero.2 fun c => h ((Finsupp.degree_eq_zero_iff γ).1 c)

lemma mU_mem (γ : ι →₀ ℕ) : mU ι γ ∈ Rg ι γ.degree := by
  classical
  unfold mU
  split
  · exact one_mem _
  · exact X_mem (one_le_degree (by assumption)) le_rfl

lemma mU'_mem (γ : ι →₀ ℕ) : mU' ι γ ∈ Rg ι γ.degree := by
  classical
  unfold mU'
  split
  · exact one_mem _
  · exact X_mem (one_le_degree (by assumption)) le_rfl

/-- `E_n`, the coefficient of `b^n` in `A(q,q)/2 - A(q,p)` -/
def En (ι : Type) [Fintype ι] (n : ℕ) : MvPolynomial (MomentVar ι) ℝ :=
  PowerSeries.coeff n (Aval (mU ι) (mU ι)) * MvPolynomial.C (1 / 2)
    - PowerSeries.coeff n (Aval (mU ι) (mU' ι))

/-- `J_n` as a polynomial in `x`, over any coefficients -/
def Jpoly {A : Type*} [CommRing A] [Algebra ℚ A] (m m' : (ι →₀ ℕ) → A) (n : ℕ) :
    MvPolynomial ι A :=
  PowerSeries.coeff n (Wf m m) - PowerSeries.coeff n (Wf m m')

lemma mem_Aval {m m' : (ι →₀ ℕ) → MvPolynomial (MomentVar ι) ℝ}
    (hm : ∀ β, m β ∈ Rg ι β.degree) (hm' : ∀ β, m' β ∈ Rg ι β.degree) (hm0 : m 0 = 1)
    (hm0' : m' 0 = 1) (n : ℕ) : PowerSeries.coeff n (Aval m m') ∈ Rg ι n := by
  rw [Aval, map_add, coeff_Eser, coeff_Eser]
  have gW := gr_Wf (ι := ι) Rg_mono hm hm' hm0 hm0'
  have gS := gr_Sf (ι := ι) Rg_mono hm hm' hm0 hm0'
  exact add_mem (gr_Em Rg_mono hm (gW n))
    (gr_Em Rg_mono hm' (gr_logS (cc_Sf hm0 hm0') gS n))

lemma En_vars (n : ℕ) : ∀ v ∈ (En ι n).vars, 1 ≤ v.order ∧ v.order ≤ n := by
  rw [← mem_Rg]
  refine sub_mem (mul_mem (mem_Aval mU_mem mU_mem mU_zero mU_zero n) ?_)
    (mem_Aval mU_mem mU'_mem mU_zero mU'_zero n)
  rw [mem_Rg, MvPolynomial.vars_C]
  simp

/-- `∂E_n/∂m_α(q) = [x^α] J_n` -/
lemma pderiv_En (n : ℕ) {α : ι →₀ ℕ} (hα : α ≠ 0) :
    MvPolynomial.pderiv (Sum.inl α) (En ι n) = (Jpoly (mU ι) (mU' ι) n).coeff α := by
  classical
  set d : Derivation ℚ (MvPolynomial (MomentVar ι) ℝ) (MvPolynomial (MomentVar ι) ℝ) :=
    (MvPolynomial.pderiv (Sum.inl α : MomentVar ι)).restrictScalars ℚ with hd
  set e : (ι →₀ ℕ) → MvPolynomial (MomentVar ι) ℝ := fun γ => if γ = α then 1 else 0 with he
  have dm : ∀ γ, d (mU ι γ) = e γ := by
    intro γ
    change MvPolynomial.pderiv (Sum.inl α) (mU ι γ) = _
    unfold mU
    by_cases h : γ = 0
    · rw [ite_eq_left h, MvPolynomial.pderiv_one]
      exact (ite_eq_right (fun c => hα (c.symm.trans h))).symm
    · rw [ite_eq_right h, MvPolynomial.pderiv_X, Pi.single_apply]
      simp only [he, Sum.inl.injEq]
  have dm' : ∀ γ, d (mU' ι γ) = 0 := by
    intro γ
    change MvPolynomial.pderiv (Sum.inl α) (mU' ι γ) = _
    unfold mU'
    by_cases h : γ = 0
    · rw [ite_eq_left h, MvPolynomial.pderiv_one]
    · rw [ite_eq_right h, MvPolynomial.pderiv_X_of_ne]
      simp
  have e0 : e 0 = 0 := ite_eq_right fun c => hα c.symm
  have self := congrArg (PowerSeries.coeff n) (Da_self d dm (mU_zero) e0)
  have cross := congrArg (PowerSeries.coeff n) (Da_cross d dm dm' mU_zero mU'_zero e0)
  rw [map_add, coeff_Da, coeff_Eser] at self
  rw [coeff_Da, coeff_Eser] at cross
  have Ee : ∀ p : MvPolynomial ι (MvPolynomial (MomentVar ι) ℝ), Em e p = p.coeff α := by
    intro p
    rw [Em_eq_sum]
    simp only [he, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' p.support α]
    split
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 (by assumption)]
  rw [Ee] at self cross
  have half : (MvPolynomial.C (1 / 2) : MvPolynomial (MomentVar ι) ℝ) * 2 = 1 := by
    rw [show (2 : MvPolynomial (MomentVar ι) ℝ) = MvPolynomial.C 2 from
      (map_ofNat MvPolynomial.C 2).symm, ← map_mul]
    norm_num
  change d (En ι n) = _
  rw [En, map_sub, Derivation.leibniz, cross]
  have c0 : d (MvPolynomial.C (1 / 2)) = 0 := MvPolynomial.pderiv_C
  rw [c0, smul_zero, zero_add, self, Jpoly, MvPolynomial.coeff_sub, smul_eq_mul]
  linear_combination (PowerSeries.coeff n (Wf (mU ι) (mU ι))).coeff α * half

/-- `J_n` has degree at most `n` and vanishes at `0` -/
lemma Jpoly_coeff_eq_zero (n : ℕ) {α : ι →₀ ℕ} (h : α.degree ∉ Finset.Icc 1 n) :
    (Jpoly (mU ι) (mU' ι) n).coeff α = 0 := by
  have g1 := gr_Wf (ι := ι) Rg_mono mU_mem mU_mem mU_zero mU_zero
  have g2 := gr_Wf (ι := ι) Rg_mono mU_mem mU'_mem mU_zero mU'_zero
  rw [Finset.mem_Icc] at h
  rw [Jpoly, MvPolynomial.coeff_sub]
  rcases Nat.eq_zero_or_pos α.degree with c | c
  · rw [Finsupp.degree_eq_zero_iff] at c
    have z : ∀ m m' : (ι →₀ ℕ) → MvPolynomial (MomentVar ι) ℝ, m 0 = 1 → m' 0 = 1 →
        (PowerSeries.coeff n (Wf m m')).coeff 0 = 0 := by
      intro m m' h0 h0'
      have hn : nz (Wf (ι := ι) m m') = Wf m m' := by
        conv_rhs => rw [← Wf_eq h0 h0']
        conv_lhs => rw [← Wf_eq h0 h0']
        rw [Psi]
        set F := logS (Kop m' (expS (-Psi m (Wf (ι := ι) m m'))))
        have : atZero (nz F) = 0 := by
          refine PowerSeries.ext fun k => ?_
          simp [nz, atZero, cst]
        rw [nz, this, sub_zero]
      have := congrArg (fun F => (PowerSeries.coeff n F).coeff 0) hn
      have e : (PowerSeries.coeff n (nz (Wf (ι := ι) m m'))).coeff 0 = 0 := by
        rw [nz, map_sub, MvPolynomial.coeff_sub, atZero, cst, PowerSeries.coeff_map,
          PowerSeries.coeff_map, MvPolynomial.coeff_C, ite_eq_left rfl,
          MvPolynomial.constantCoeff_eq, sub_self]
      rw [e] at this
      exact this.symm
    rw [c, z _ _ mU_zero mU_zero, z _ _ mU_zero mU'_zero, sub_self]
  · rw [(g1 n).deg α (by omega), (g2 n).deg α (by omega), sub_zero]

/-! ### specialisation at the moments of two laws -/

def phi (q p : Measure (EuclideanSpace ℝ ι)) : MvPolynomial (MomentVar ι) ℝ →+* ℝ :=
  MvPolynomial.eval (momentPoint q p)

lemma rawMoment_zero (q : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q] :
    rawMoment q 0 = 1 := by
  simp [rawMoment, monomialAt]

lemma phi_mU (q p : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q] :
    phi q p ∘ mU ι = rawMoment q := by
  classical
  funext γ
  rw [Function.comp_apply]
  unfold mU phi
  by_cases h : γ = 0
  · rw [ite_eq_left h, map_one, h, rawMoment_zero]
  · rw [ite_eq_right h, MvPolynomial.eval_X]
    rfl

lemma phi_mU' (q p : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure p] :
    phi q p ∘ mU' ι = rawMoment p := by
  classical
  funext γ
  rw [Function.comp_apply]
  unfold mU' phi
  by_cases h : γ = 0
  · rw [ite_eq_left h, map_one, h, rawMoment_zero]
  · rw [ite_eq_right h, MvPolynomial.eval_X]
    rfl

lemma map_Jpoly (q p : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q]
    [IsProbabilityMeasure p] (n : ℕ) :
    MvPolynomial.map (phi q p) (Jpoly (mU ι) (mU' ι) n)
      = Jpoly (rawMoment q) (rawMoment p) n := by
  have h1 := map_Wf (ι := ι) (phi q p) mU_zero mU_zero
  have h2 := map_Wf (ι := ι) (phi q p) mU_zero mU'_zero
  rw [phi_mU q p] at h1 h2
  rw [phi_mU' q p] at h2
  rw [Jpoly, Jpoly, map_sub, ← h1, ← h2, mapS, PowerSeries.coeff_map, PowerSeries.coeff_map]

lemma eval_monomial_one (x : EuclideanSpace ℝ ι) (α : ι →₀ ℕ) :
    MvPolynomial.eval (fun i => x i) (MvPolynomial.monomial α (1 : ℝ)) = monomialAt α x := by
  rw [MvPolynomial.eval_monomial, one_mul, monomialAt]
  exact Finsupp.prod_fintype _ _ fun _ => pow_zero _

/-- `J_n(x)` is the value of the formal `J_n` at the moments -/
lemma momentJ_En (q p : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q]
    [IsProbabilityMeasure p] (n : ℕ) (x : EuclideanSpace ℝ ι) :
    momentJ (En ι n) n q p x
      = MvPolynomial.eval (fun i => x i) (Jpoly (rawMoment q) (rawMoment p) n) := by
  classical
  rw [← map_Jpoly q p n]
  set P := Jpoly (mU ι) (mU' ι) n with hP
  set B := (Finset.Icc 1 n).biUnion (ofOrder ι) with hB
  have disj : (↑(Finset.Icc 1 n) : Set ℕ).PairwiseDisjoint (ofOrder ι) := by
    intro a _ b _ ne
    refine Finset.disjoint_left.2 fun γ ha hb => ne ?_
    have h1 : γ.degree = a := mem_ordI.1 ha
    have h2 : γ.degree = b := mem_ordI.1 hb
    rw [← h1, ← h2]
  have mem : ∀ α, α ∈ B ↔ α.degree ∈ Finset.Icc 1 n := by
    intro α
    rw [hB, Finset.mem_biUnion]
    constructor
    · rintro ⟨k, hk, h⟩
      have e : α.degree = k := mem_ordI.1 h
      rwa [e]
    · exact fun h => ⟨_, h, mem_ordI.2 rfl⟩
  have sumP : P = ∑ α ∈ B, MvPolynomial.monomial α (P.coeff α) := by
    refine MvPolynomial.ext _ _ fun δ => ?_
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq B δ]
    split
    · rfl
    · rename_i h
      rw [mem] at h
      exact Jpoly_coeff_eq_zero n h
  rw [momentJ, ← Finset.sum_biUnion disj, ← hB]
  conv_rhs => rw [sumP, map_sum, map_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [mem, Finset.mem_Icc] at hα
  have α0 : α ≠ 0 := fun c => by rw [c, map_zero] at hα; omega
  rw [pderiv_En n α0, ← hP, MvPolynomial.map_monomial]
  have e : MvPolynomial.monomial α (phi q p (P.coeff α))
      = MvPolynomial.C (phi q p (P.coeff α)) * MvPolynomial.monomial α 1 := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [e, map_mul, MvPolynomial.eval_C, eval_monomial_one]
  rfl

/-! ### the remainder polynomial -/

/-- `J_n` minus its top-order part -/
def Dpoly (ι : Type) [Fintype ι] (n : ℕ) : MvPolynomial ι (MvPolynomial (MomentVar ι) ℝ) :=
  Jpoly (mU ι) (mU' ι) n - (topPoly (mU ι) (mU ι) n - topPoly (mU ι) (mU' ι) n)

lemma Dpoly_mem {n : ℕ} (hn : 1 ≤ n) (δ : ι →₀ ℕ) : (Dpoly ι n).coeff δ ∈ Rg ι (n - 1) := by
  have h1 := Wf_top (ι := ι) Rg_mono mU_mem mU_mem mU_zero mU_zero hn δ
  have h2 := Wf_top (ι := ι) Rg_mono mU_mem mU'_mem mU_zero mU'_zero hn δ
  have e : (Dpoly ι n).coeff δ
      = (PowerSeries.coeff n (Wf (mU ι) (mU ι)) - topPoly (mU ι) (mU ι) n).coeff δ
        - (PowerSeries.coeff n (Wf (mU ι) (mU' ι)) - topPoly (mU ι) (mU' ι) n).coeff δ := by
    simp only [Dpoly, Jpoly, MvPolynomial.coeff_sub]
    abel
  rw [e]
  exact sub_mem h1 h2

/-- a polynomial in `x` with moment coefficients as one polynomial in moments and `x` -/
def joinPoly (P : MvPolynomial ι (MvPolynomial (MomentVar ι) ℝ)) :
    MvPolynomial (MomentVar ι ⊕ ι) ℝ :=
  ∑ δ ∈ P.support, MvPolynomial.rename Sum.inl (P.coeff δ)
    * MvPolynomial.rename Sum.inr (MvPolynomial.monomial δ 1)

lemma eval_joinPoly (P : MvPolynomial ι (MvPolynomial (MomentVar ι) ℝ)) (a : MomentVar ι → ℝ)
    (x : ι → ℝ) : MvPolynomial.eval (Sum.elim a x) (joinPoly P)
      = MvPolynomial.eval x (MvPolynomial.map (MvPolynomial.eval a) P) := by
  conv_rhs => rw [P.as_sum]
  rw [joinPoly, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [map_mul, MvPolynomial.eval_rename, MvPolynomial.eval_rename, Sum.elim_comp_inl,
    Sum.elim_comp_inr, MvPolynomial.map_monomial]
  have e : MvPolynomial.monomial δ (MvPolynomial.eval a (P.coeff δ))
      = MvPolynomial.C (MvPolynomial.eval a (P.coeff δ)) * MvPolynomial.monomial δ 1 := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [e, map_mul, MvPolynomial.eval_C]

lemma vars_joinPoly {P : MvPolynomial ι (MvPolynomial (MomentVar ι) ℝ)} {v : MomentVar ι}
    (h : Sum.inl v ∈ (joinPoly P).vars) : ∃ δ, v ∈ (P.coeff δ).vars := by
  classical
  have h1 := MvPolynomial.vars_sum_subset _ _ h
  rw [Finset.mem_biUnion] at h1
  obtain ⟨δ, _, h2⟩ := h1
  have h3 := MvPolynomial.vars_mul _ _ h2
  rw [Finset.mem_union] at h3
  rcases h3 with h3 | h3
  · have h4 := MvPolynomial.vars_rename _ _ h3
    rw [Finset.mem_image] at h4
    obtain ⟨w, hw, e⟩ := h4
    exact ⟨δ, Sum.inl_injective e ▸ hw⟩
  · have h4 := MvPolynomial.vars_rename _ _ h3
    rw [Finset.mem_image] at h4
    obtain ⟨w, _, e⟩ := h4
    exact absurd e (by simp)

def Rl (ι : Type) [Fintype ι] (n : ℕ) : MvPolynomial (MomentVar ι ⊕ ι) ℝ := joinPoly (Dpoly ι n)

lemma Rl_vars {n : ℕ} (hn : 1 ≤ n) (v : MomentVar ι) (h : Sum.inl v ∈ (Rl ι n).vars) :
    v.order < n := by
  obtain ⟨δ, hδ⟩ := vars_joinPoly h
  have := (mem_Rg.1 (Dpoly_mem hn δ)) v hδ
  omega

/-! ### `A_α` at actual moments -/

lemma eval_Apoly (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ] (α : ι →₀ ℕ)
    (x : EuclideanSpace ℝ ι) :
    MvPolynomial.eval (fun i => x i) (Apoly (rawMoment μ) α) = genCoeff μ α x := by
  classical
  have cast : ∀ β : ι →₀ ℕ, algebraMap ℚ ℝ (ifact β) = (β.prod fun _ k => (k ! : ℝ))⁻¹ := by
    intro β
    rw [ifact, map_inv₀, map_natCast, Finsupp.prod, Finsupp.prod, Nat.cast_prod]
  set F : MvPowerSeries ι ℝ := fun β => monomialAt β x / β.prod fun _ k => (k ! : ℝ) with hF
  set M : MvPowerSeries ι ℝ := fun β => rawMoment μ β / β.prod fun _ k => (k ! : ℝ) with hM
  have gM : gser (rawMoment μ) = M := by
    funext β
    change rawMoment μ β * algebraMap ℚ ℝ (ifact β) = rawMoment μ β / _
    rw [cast, div_eq_mul_inv]
  have c0 : MvPowerSeries.constantCoeff M ≠ 0 := by
    change rawMoment μ 0 / _ ≠ 0
    rw [rawMoment_zero]
    simp
  have inv : M⁻¹ = hser (rawMoment μ) := by
    rw [MvPowerSeries.inv_eq_iff_mul_eq_one c0, mul_comm, ← gM,
      gser_mul_hser (rawMoment_zero μ)]
  change _ = MvPowerSeries.coeff α (F * M⁻¹)
  rw [inv, MvPowerSeries.coeff_mul, Apoly, map_sum]
  refine Finset.sum_congr (by congr; exact Subsingleton.elim _ _) fun y _ => ?_
  have e : MvPolynomial.monomial y.1 (algebraMap ℚ ℝ (ifact y.1)
        * MvPowerSeries.coeff y.2 (hser (rawMoment μ)))
      = MvPolynomial.C (algebraMap ℚ ℝ (ifact y.1)
          * MvPowerSeries.coeff y.2 (hser (rawMoment μ))) * MvPolynomial.monomial y.1 1 := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [e, map_mul, MvPolynomial.eval_C, eval_monomial_one, cast]
  change _ = monomialAt y.1 x / _ * _
  rw [div_eq_mul_inv]
  ring

lemma eval_topPoly (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    (m' : (ι →₀ ℕ) → ℝ) (n : ℕ) (x : EuclideanSpace ℝ ι) :
    MvPolynomial.eval (fun i => x i) (topPoly (rawMoment μ) m' n)
      = ∑ α ∈ ofOrder ι n, m' α * (genCoeff μ α x - genCoeff μ α 0) := by
  have z : ∀ α : ι →₀ ℕ, (Apoly (rawMoment μ) α).coeff 0 = genCoeff μ α 0 := by
    intro α
    rw [← eval_Apoly μ α 0]
    have : (fun i => (0 : EuclideanSpace ℝ ι) i) = (0 : ι → ℝ) := rfl
    rw [this, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  have e : ofOrder ι n = ordI ι n := by
    ext β
    exact Iff.rfl
  rw [topPoly, map_sum, e]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_C, eval_Apoly, z]

lemma map_topPoly {A A' : Type*} [CommRing A] [Algebra ℚ A] [CommRing A'] [Algebra ℚ A']
    (f : A →+* A') {m m' : (ι →₀ ℕ) → A} (hm : m 0 = 1) (n : ℕ) :
    MvPolynomial.map f (topPoly m m' n) = topPoly (f ∘ m) (f ∘ m') n := by
  classical
  have hm' : (f ∘ m) 0 = 1 := by simp [hm]
  have H : ∀ β, f (MvPowerSeries.coeff β (hser m)) = MvPowerSeries.coeff β (hser (f ∘ m)) := by
    have h1 : MvPowerSeries.map f (gser m) = gser (f ∘ m) := by
      refine MvPowerSeries.ext fun β => ?_
      rw [MvPowerSeries.coeff_map]
      change f (m β * _) = f (m β) * _
      rw [map_mul, RingHom.map_rat_algebraMap]
    have a := congrArg (MvPowerSeries.map f) (gser_mul_hser (ι := ι) hm)
    rw [map_mul, map_one, h1] at a
    have b := gser_mul_hser (ι := ι) hm'
    have c : MvPowerSeries.map f (hser m) = hser (f ∘ m) := by
      calc MvPowerSeries.map f (hser m)
          = MvPowerSeries.map f (hser m) * (gser (f ∘ m) * hser (f ∘ m)) := by rw [b, mul_one]
        _ = hser (f ∘ m) := by rw [← mul_assoc, mul_comm (MvPowerSeries.map f _), a, one_mul]
    intro β
    rw [← c, MvPowerSeries.coeff_map]
  have A : ∀ α, MvPolynomial.map f (Apoly m α) = Apoly (f ∘ m) α := by
    intro α
    rw [Apoly, Apoly, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [MvPolynomial.map_monomial, map_mul, H, RingHom.map_rat_algebraMap]
  rw [topPoly, topPoly, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_mul, map_sub, MvPolynomial.map_C, MvPolynomial.map_C, A, ← A,
    MvPolynomial.coeff_map]
  rfl

/-- part (c): the expansion of `J_n` in the top moments -/
lemma momentJ_top (q p : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q]
    [IsProbabilityMeasure p] (n : ℕ) (x : EuclideanSpace ℝ ι) :
    momentJ (En ι n) n q p x = ∑ α ∈ ofOrder ι n, (rawMoment q α - rawMoment p α)
        * (genCoeff q α x - genCoeff q α 0)
      + MvPolynomial.eval (Sum.elim (momentPoint q p) x) (Rl ι n) := by
  have T1 := map_topPoly (ι := ι) (phi q p) (m := mU ι) (m' := mU ι) mU_zero n
  have T2 := map_topPoly (ι := ι) (phi q p) (m := mU ι) (m' := mU' ι) mU_zero n
  rw [phi_mU q p] at T1 T2
  rw [phi_mU' q p] at T2
  have D : MvPolynomial.map (phi q p) (Dpoly ι n)
      = Jpoly (rawMoment q) (rawMoment p) n
        - (topPoly (rawMoment q) (rawMoment q) n - topPoly (rawMoment q) (rawMoment p) n) := by
    rw [Dpoly, map_sub, map_sub, map_Jpoly, T1, T2]
  rw [momentJ_En, Rl, eval_joinPoly]
  change _ = _ + MvPolynomial.eval (fun i => x i) (MvPolynomial.map (phi q p) (Dpoly ι n))
  rw [D, map_sub, map_sub, eval_topPoly, eval_topPoly]
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

/-! ### part (d): the second derivatives in the top moments -/

lemma top_coeff {n : ℕ} (m' : (ι →₀ ℕ) → MvPolynomial (MomentVar ι) ℝ) {β : ι →₀ ℕ}
    (hβ : β.degree = n) (hb : β ≠ 0) :
    (topPoly (mU ι) m' n).coeff β = m' β * algebraMap ℚ _ (ifact β) := by
  classical
  rw [coeff_topPoly, ite_eq_right hb, Finset.sum_eq_single β]
  · rw [coeff_Apoly, ite_eq_left le_rfl, tsub_self]
    have h0 : MvPowerSeries.coeff 0 (hser (mU ι)) = 1 := by
      rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hser,
        MvPowerSeries.constantCoeff_invOfUnit, inv_one, Units.val_one]
    rw [h0, mul_one]
  · intro α hα ne
    rw [mem_ordI] at hα
    rw [coeff_Apoly, ite_eq_right, mul_zero]
    intro c
    refine ne ?_
    have h := add_tsub_cancel_of_le c
    have d := congrArg Finsupp.degree h
    rw [map_add, hβ, hα] at d
    have z : α - β = 0 := (Finsupp.degree_eq_zero_iff _).1 (by omega)
    rw [← h, z, add_zero]
  · exact fun c => absurd (mem_ordI.2 hβ) c

lemma second {n : ℕ} (hn : 1 ≤ n) {α β : ι →₀ ℕ} (hα : α.degree = n) (hβ : β.degree = n)
    [Decidable (α = β)] :
    MvPolynomial.pderiv (Sum.inl α) (MvPolynomial.pderiv (Sum.inl β) (En ι n))
      = if α = β then MvPolynomial.C (α.prod fun _ k => (k ! : ℝ))⁻¹ else 0 := by
  classical
  have ne0 : ∀ γ : ι →₀ ℕ, γ.degree = n → γ ≠ 0 := fun γ h c => by
    rw [c, map_zero] at h; omega
  have J : (Jpoly (mU ι) (mU' ι) n).coeff β
      = (MvPolynomial.X (.inl β) - MvPolynomial.X (.inr β)) * algebraMap ℚ _ (ifact β)
        + (Dpoly ι n).coeff β := by
    have e : Jpoly (mU ι) (mU' ι) n
        = (topPoly (mU ι) (mU ι) n - topPoly (mU ι) (mU' ι) n) + Dpoly ι n := by
      rw [Dpoly]; ring
    rw [e, AddMonoidAlgebra.coeff_add, add_apply, MvPolynomial.coeff_sub,
      top_coeff _ hβ (ne0 β hβ), top_coeff _ hβ (ne0 β hβ)]
    unfold mU mU'
    rw [ite_eq_right (ne0 β hβ), ite_eq_right (ne0 β hβ), sub_mul]
  rw [pderiv_En n (ne0 β hβ), J, map_add]
  have D : MvPolynomial.pderiv (Sum.inl α) ((Dpoly ι n).coeff β) = 0 := by
    refine MvPolynomial.pderiv_eq_zero_of_notMem_vars fun h => ?_
    have := (mem_Rg.1 (Dpoly_mem hn β)) _ h
    change 1 ≤ α.degree ∧ α.degree ≤ n - 1 at this
    omega
  have r : algebraMap ℚ (MvPolynomial (MomentVar ι) ℝ) (ifact β)
      = MvPolynomial.C (β.prod fun _ k => (k ! : ℝ))⁻¹ := by
    have h : algebraMap ℚ ℝ (ifact β) = (β.prod fun _ k => (k ! : ℝ))⁻¹ := by
      rw [ifact, map_inv₀, map_natCast, Finsupp.prod, Finsupp.prod, Nat.cast_prod]
    rw [← h]
    exact IsScalarTower.algebraMap_apply ℚ ℝ (MvPolynomial (MomentVar ι) ℝ) (ifact β)
  rw [D, add_zero, r, mul_comm, MvPolynomial.pderiv_C_mul, map_sub, MvPolynomial.pderiv_X,
    MvPolynomial.pderiv_X_of_ne (by simp), sub_zero, Pi.single_apply]
  by_cases h : α = β
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl]
    simp [MvPolynomial.smul_eq_C_mul]
  · rw [ite_eq_right h, ite_eq_right (fun c => h (Sum.inl_injective c).symm), mul_zero]

/-! ### part 2: an independent common factor -/

section prod

variable {κ : Type} [Fintype κ] [DecidableEq κ]

lemma monomialAt_join (δ1 : ι →₀ ℕ) (δ2 : κ →₀ ℕ) (x : EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ κ) :
    monomialAt (pairE δ1 δ2) (joinE x y) = monomialAt δ1 x * monomialAt δ2 y := by
  simp only [monomialAt, Fintype.prod_sum_type, pairE_inl, pairE_inr]
  rfl

lemma measurable_joinE : Measurable fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ =>
    joinE z.1 z.2 := by
  refine (MeasurableEquiv.toLp 2 (ι ⊕ κ → ℝ)).measurable.comp (measurable_pi_iff.2 ?_)
  rintro (i | j)
  · exact ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).measurable).comp measurable_fst
  · exact ((PiLp.continuous_apply 2 (fun _ : κ => ℝ) j).measurable).comp measurable_snd

lemma rawMoment_prod (μ : Measure (EuclideanSpace ℝ ι)) (ν : Measure (EuclideanSpace ℝ κ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    rawMoment (prodLaw μ ν) = prodM (rawMoment μ) (rawMoment ν) := by
  funext δ
  obtain ⟨δ1, δ2, rfl⟩ := pairE_surj δ
  have c : Continuous (monomialAt (pairE δ1 δ2)) := by
    unfold monomialAt
    exact continuous_finsetProd _ fun i _ => (PiLp.continuous_apply 2 _ i).pow _
  rw [prodM_pairE, rawMoment, prodLaw,
    integral_map measurable_joinE.aemeasurable c.aestronglyMeasurable]
  simp only [monomialAt_join]
  exact integral_prod_mul (monomialAt δ1) (monomialAt δ2)

lemma isProb_prodLaw (μ : Measure (EuclideanSpace ℝ ι)) (ν : Measure (EuclideanSpace ℝ κ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : IsProbabilityMeasure (prodLaw μ ν) :=
  (Measure.isProbabilityMeasure_map_iff measurable_joinE.aemeasurable).2 inferInstance

lemma momentJ_prod (q p : Measure (EuclideanSpace ℝ ι)) (γ : Measure (EuclideanSpace ℝ κ))
    [IsProbabilityMeasure q] [IsProbabilityMeasure p] [IsProbabilityMeasure γ] (n : ℕ)
    (x : EuclideanSpace ℝ ι) (H : EuclideanSpace ℝ κ) :
    momentJ (En (ι ⊕ κ) n) n (prodLaw q γ) (prodLaw p γ) (joinE x H)
      = momentJ (En ι n) n q p x := by
  have := isProb_prodLaw q γ
  have := isProb_prodLaw p γ
  rw [momentJ_En, momentJ_En, rawMoment_prod, rawMoment_prod]
  have J : Jpoly (prodM (rawMoment q) (rawMoment γ)) (prodM (rawMoment p) (rawMoment γ)) n
      = ren1 (Jpoly (rawMoment q) (rawMoment p) n) := by
    rw [Jpoly, Jpoly, Wf_prod (rawMoment_zero q) (rawMoment_zero q) (rawMoment_zero γ),
      Wf_prod (rawMoment_zero q) (rawMoment_zero p) (rawMoment_zero γ), map_add, map_add,
      PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map, map_sub]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ring
  rw [J, ren1, MvPolynomial.eval_rename]
  rfl

end prod

end SGF.Mom
