module
public import Mathlib
public import SinkhornGradientFlow.Independent.FormalSinkhorn

/-!
# Naturality of the formal potentials, and invariance under independent factors (line 15772)
-/

@[expose] public section
open PowerSeries Finset
open MvPolynomial (basisMonomials coeff_sum rename)
open scoped Nat
noncomputable section
namespace SGF.Fml

variable {ι κ : Type} [Fintype ι] [Fintype κ] {A A' : Type*} [CommRing A] [Algebra ℚ A]
  [CommRing A'] [Algebra ℚ A']

/-! ### ring maps of the coefficients -/

lemma map_Em (fi : A →+* A') (m : (ι →₀ ℕ) → A) (p : MvPolynomial ι A) :
    fi (Em m p) = Em (fi ∘ m) (MvPolynomial.map fi p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial β c => rw [MvPolynomial.map_monomial, Em_monomial, Em_monomial, map_mul]; rfl
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]

lemma map_kr (fi : A →+* A') (m : (ι →₀ ℕ) → A) (k : ℕ) (f : MvPolynomial ι A) :
    MvPolynomial.map fi (kr m k f) = kr (fi ∘ m) k (MvPolynomial.map fi f) := by
  rw [kr, kr, map_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  have r : fi (algebraMap ℚ A (ifact β)) = algebraMap ℚ A' (ifact β) :=
    RingHom.map_rat_algebraMap fi _
  rw [MvPolynomial.map_monomial, map_mul fi, map_Em, map_mul (MvPolynomial.map fi),
    MvPolynomial.map_monomial, map_one, r]

/-- coefficient map on series -/
abbrev mapS (fi : A →+* A') : (MvPolynomial ι A)⟦X⟧ →+* (MvPolynomial ι A')⟦X⟧ :=
  PowerSeries.map (MvPolynomial.map fi)

lemma map_Kop (fi : A →+* A') (m : (ι →₀ ℕ) → A) (F : (MvPolynomial ι A)⟦X⟧) :
    mapS fi (Kop m F) = Kop (fi ∘ m) (mapS fi F) := by
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_map, coeff_Kop, coeff_Kop, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_kr, PowerSeries.coeff_map]

lemma map_atZero (fi : A →+* A') (F : (MvPolynomial ι A)⟦X⟧) :
    mapS fi (atZero F) = atZero (mapS fi F) := by
  refine PowerSeries.ext fun n => ?_
  simp only [mapS, atZero, cst, PowerSeries.coeff_map, MvPolynomial.map_C,
    MvPolynomial.constantCoeff_map]

lemma map_nz (fi : A →+* A') (F : (MvPolynomial ι A)⟦X⟧) : mapS fi (nz F) = nz (mapS fi F) := by
  rw [nz, nz, map_sub, map_atZero]

lemma map_Psi (fi : A →+* A') {m : (ι →₀ ℕ) → A} (hm : m 0 = 1) {v : (MvPolynomial ι A)⟦X⟧}
    (hv : PowerSeries.constantCoeff v = 0) : mapS fi (Psi m v) = Psi (fi ∘ m) (mapS fi v) := by
  have c : PowerSeries.constantCoeff (-v) = 0 := by rw [map_neg, hv, neg_zero]
  rw [Psi, Psi, map_nz]
  congr 1
  rw [mapS, map_logS _ (cc_S hm hv)]
  congr 1
  change mapS fi (Kop m (expS (-v))) = _
  rw [map_Kop, mapS, map_expS _ c, map_neg]

lemma map_Wf (fi : A →+* A') {m m' : (ι →₀ ℕ) → A} (hm : m 0 = 1) (hm' : m' 0 = 1) :
    mapS fi (Wf m m') = Wf (fi ∘ m) (fi ∘ m') := by
  have h1 : (fi ∘ m) 0 = 1 := by simp [hm]
  have h2 : (fi ∘ m') 0 = 1 := by simp [hm']
  have c := cc_Wf (ι := ι) hm hm'
  refine (gains_W h1 h2).eq_fix ?_ ?_
  · rw [mapS, constantCoeff_map', c, map_zero]
  · rw [Function.comp_apply, ← map_Psi fi hm c, ← map_Psi fi hm' (cc_Psi hm c), Wf_eq hm hm']

/-! ### independent factors -/

/-- the exponent `(a, b)` on `ι ⊕ κ` -/
def pairE (a : ι →₀ ℕ) (b : κ →₀ ℕ) : ι ⊕ κ →₀ ℕ := Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b)

lemma pairE_surj (δ : ι ⊕ κ →₀ ℕ) : ∃ a b, δ = pairE a b := by
  refine ⟨(Finsupp.sumFinsuppEquivProdFinsupp δ).1, (Finsupp.sumFinsuppEquivProdFinsupp δ).2, ?_⟩
  rw [pairE, Prod.mk.eta, Equiv.symm_apply_apply]

lemma pairE_inj {a a' : ι →₀ ℕ} {b b' : κ →₀ ℕ} : pairE a b = pairE a' b' ↔ a = a' ∧ b = b' := by
  rw [pairE, pairE, Equiv.apply_eq_iff_eq, Prod.mk.injEq]

@[simp] lemma pairE_inl (a : ι →₀ ℕ) (b : κ →₀ ℕ) (i : ι) : pairE a b (.inl i) = a i := by
  simp [pairE]

@[simp] lemma pairE_inr (a : ι →₀ ℕ) (b : κ →₀ ℕ) (j : κ) : pairE a b (.inr j) = b j := by
  simp [pairE]

lemma pairE_mapDomain (a : ι →₀ ℕ) (b : κ →₀ ℕ) :
    a.mapDomain Sum.inl + b.mapDomain Sum.inr = pairE a b := by
  ext (i | j)
  · rw [add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      Finsupp.mapDomain_notin_range _ _ (by simp), add_zero, pairE_inl]
  · rw [add_apply, Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
      Finsupp.mapDomain_notin_range _ _ (by simp), zero_add, pairE_inr]

lemma degree_pairE (a : ι →₀ ℕ) (b : κ →₀ ℕ) : (pairE a b).degree = a.degree + b.degree := by
  simp only [Finsupp.degree_eq_sum, Fintype.sum_sum_type, pairE_inl, pairE_inr]

lemma ifact_pairE (a : ι →₀ ℕ) (b : κ →₀ ℕ) : ifact (pairE a b) = ifact a * ifact b := by
  have h : ∀ {σ : Type} [Fintype σ] (c : σ →₀ ℕ), (c.prod fun _ k => k !) = ∏ i, (c i)! :=
    fun c => Finsupp.prod_fintype _ _ fun _ => Nat.factorial_zero
  rw [ifact, ifact, ifact, h, h, h, Fintype.prod_sum_type, Nat.cast_mul, mul_inv]
  simp only [pairE_inl, pairE_inr]

abbrev ren1 : MvPolynomial ι A →ₐ[A] MvPolynomial (ι ⊕ κ) A := rename Sum.inl
abbrev ren2 : MvPolynomial κ A →ₐ[A] MvPolynomial (ι ⊕ κ) A := rename Sum.inr

lemma ren_monomial (a : ι →₀ ℕ) (b : κ →₀ ℕ) (c c' : A) :
    ren1 (MvPolynomial.monomial a c) * ren2 (MvPolynomial.monomial b c')
      = MvPolynomial.monomial (pairE a b) (c * c') := by
  rw [ren1, ren2, MvPolynomial.rename_monomial, MvPolynomial.rename_monomial,
    MvPolynomial.monomial_mul, pairE_mapDomain]

lemma coeff_ren (p : MvPolynomial ι A) (q : MvPolynomial κ A) (a : ι →₀ ℕ) (b : κ →₀ ℕ) :
    (ren1 p * ren2 q).coeff (pairE a b) = p.coeff a * q.coeff b := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial β c =>
    induction q using MvPolynomial.induction_on' with
    | monomial γ c' =>
      rw [ren_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_monomial]
      simp only [pairE_inj, ite_and, mul_ite, ite_mul, zero_mul, mul_zero]
      split_ifs <;> rfl
    | add q q' hq hq' =>
      rw [map_add, mul_add, AddMonoidAlgebra.coeff_add, add_apply, hq, hq',
        AddMonoidAlgebra.coeff_add, add_apply, mul_add]
  | add p p' hp hp' =>
    rw [map_add, add_mul, AddMonoidAlgebra.coeff_add, add_apply, hp, hp',
      AddMonoidAlgebra.coeff_add, add_apply, add_mul]

/-- the moments of an independent pair -/
def prodM (m : (ι →₀ ℕ) → A) (g : (κ →₀ ℕ) → A) (δ : ι ⊕ κ →₀ ℕ) : A :=
  m (Finsupp.sumFinsuppEquivProdFinsupp δ).1 * g (Finsupp.sumFinsuppEquivProdFinsupp δ).2

lemma prodM_pairE (m : (ι →₀ ℕ) → A) (g : (κ →₀ ℕ) → A) (a : ι →₀ ℕ) (b : κ →₀ ℕ) :
    prodM m g (pairE a b) = m a * g b := by
  rw [prodM, pairE, Equiv.apply_symm_apply]

lemma prodM_zero {m : (ι →₀ ℕ) → A} {g : (κ →₀ ℕ) → A} (hm : m 0 = 1) (hg : g 0 = 1) :
    prodM m g 0 = 1 := by
  have e : (0 : ι ⊕ κ →₀ ℕ) = pairE 0 0 := by ext (i | j) <;> simp
  rw [e, prodM_pairE, hm, hg, one_mul]

lemma Em_prodM (m : (ι →₀ ℕ) → A) (g : (κ →₀ ℕ) → A) (p : MvPolynomial ι A)
    (q : MvPolynomial κ A) : Em (prodM m g) (ren1 p * ren2 q) = Em m p * Em g q := by
  induction p using MvPolynomial.induction_on' with
  | monomial β c =>
    induction q using MvPolynomial.induction_on' with
    | monomial γ c' =>
      rw [ren_monomial, Em_monomial, Em_monomial, Em_monomial, prodM_pairE]; ring
    | add q q' hq hq' => rw [map_add, mul_add, map_add, hq, hq', map_add, mul_add]
  | add p p' hp hp' => rw [map_add, add_mul, map_add, hp, hp', map_add, add_mul]

lemma coeff_kr (m : (ι →₀ ℕ) → A) (k : ℕ) (f : MvPolynomial ι A) (γ : ι →₀ ℕ) :
    (kr m k f).coeff γ
      = if γ.degree = k then Em m (MvPolynomial.monomial γ 1 * f) * algebraMap ℚ A (ifact γ)
        else 0 := by
  classical
  rw [kr, coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq (ordI ι k) γ]
  simp only [mem_ordI]

lemma kr_prod (m : (ι →₀ ℕ) → A) (g : (κ →₀ ℕ) → A) (n : ℕ) (f : MvPolynomial ι A)
    (h : MvPolynomial κ A) : kr (prodM m g) n (ren1 f * ren2 h)
      = ∑ x ∈ antidiagonal n, ren1 (kr m x.1 f) * ren2 (kr g x.2 h) := by
  classical
  refine MvPolynomial.ext _ _ fun δ => ?_
  obtain ⟨a, b, rfl⟩ := pairE_surj δ
  have e : MvPolynomial.monomial (pairE a b) (1 : A) * (ren1 f * ren2 h)
      = ren1 (MvPolynomial.monomial a 1 * f) * ren2 (MvPolynomial.monomial b 1 * h) := by
    have := ren_monomial a b (1 : A) 1
    rw [mul_one] at this
    rw [← this, map_mul, map_mul]
    ring
  rw [coeff_sum]
  simp only [coeff_ren, coeff_kr]
  rw [e, Em_prodM, ifact_pairE, degree_pairE, map_mul (algebraMap ℚ A)]
  split
  · rename_i hd
    rw [Finset.sum_eq_single (a.degree, b.degree)]
    · simp only [ite_true]; ring
    · intro x _ ne
      by_cases h1 : a.degree = x.1
      · have h2 : ¬b.degree = x.2 := fun h2 => ne (Prod.ext h1.symm h2.symm)
        rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    · exact fun c => absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 hd) c
  · rename_i hd
    refine (Finset.sum_eq_zero fun x hx => ?_).symm
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    by_cases h1 : a.degree = x.1
    · have h2 : ¬b.degree = x.2 := fun h2 => hd (by omega)
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

abbrev ren1S : (MvPolynomial ι A)⟦X⟧ →+* (MvPolynomial (ι ⊕ κ) A)⟦X⟧ :=
  PowerSeries.map (ren1 (ι := ι) (κ := κ) (A := A)).toRingHom
abbrev ren2S : (MvPolynomial κ A)⟦X⟧ →+* (MvPolynomial (ι ⊕ κ) A)⟦X⟧ :=
  PowerSeries.map (ren2 (ι := ι) (κ := κ) (A := A)).toRingHom

lemma Kop_prod (m : (ι →₀ ℕ) → A) (g : (κ →₀ ℕ) → A) (F : (MvPolynomial ι A)⟦X⟧)
    (H : (MvPolynomial κ A)⟦X⟧) :
    Kop (prodM m g) (ren1S F * ren2S H) = ren1S (Kop m F) * ren2S (Kop g H) := by
  refine PowerSeries.ext fun n => ?_
  -- truncate to polynomials in `b`
  have key : ∀ (a b c d' : ℕ → MvPolynomial (ι ⊕ κ) A) (_ : True), True := fun _ _ _ _ _ => trivial
  have L : PowerSeries.coeff n (Kop (prodM m g) (ren1S F * ren2S H))
      = ∑ x ∈ antidiagonal n, ∑ z ∈ antidiagonal x.1, ∑ w ∈ antidiagonal x.2,
          ren1 (kr m z.1 (PowerSeries.coeff w.1 F))
            * ren2 (kr g z.2 (PowerSeries.coeff w.2 H)) := by
    rw [coeff_Kop]
    refine Finset.sum_congr rfl fun x _ => ?_
    have s : ∀ k (t : Finset (ℕ × ℕ)) (f : ℕ × ℕ → MvPolynomial (ι ⊕ κ) A),
        kr (prodM m g) k (∑ w ∈ t, f w) = ∑ w ∈ t, kr (prodM m g) k (f w) := by
      intro k t f
      exact map_sum (AddMonoidHom.mk' (kr (prodM m g) k) (kr_add _ k)) f t
    rw [PowerSeries.coeff_mul, s, Finset.sum_comm (s := antidiagonal x.1)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
    exact kr_prod m g x.1 _ _
  have R : PowerSeries.coeff n (ren1S (Kop m F) * ren2S (Kop g H))
      = ∑ y ∈ antidiagonal n, ∑ u ∈ antidiagonal y.1, ∑ v ∈ antidiagonal y.2,
          ren1 (kr m u.1 (PowerSeries.coeff u.2 F))
            * ren2 (kr g v.1 (PowerSeries.coeff v.2 H)) := by
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, coeff_Kop, coeff_Kop, map_sum, map_sum,
      Finset.sum_mul_sum]
    rfl
  rw [L, R]
  simp only [← Finset.sum_product']
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun p => ⟨(p.2.1.1 + p.2.2.1, p.2.1.2 + p.2.2.2), ((p.2.1.1, p.2.2.1), (p.2.1.2, p.2.2.2))⟩)
    (fun p => ⟨(p.2.1.1 + p.2.2.1, p.2.1.2 + p.2.2.2), ((p.2.1.1, p.2.2.1), (p.2.1.2, p.2.2.2))⟩)
    ?_ ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨⟨x1, x2⟩, ⟨⟨z1, z2⟩, ⟨w1, w2⟩⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal,
      Finset.mem_coe] at h ⊢
  · exact ⟨by omega, trivial, trivial⟩
  · exact ⟨by omega, trivial, trivial⟩
  · simp only [h.2.1, h.2.2]
  · simp only [h.2.1, h.2.2]

lemma ren_nz_logS_Kop {m : (ι →₀ ℕ) → A} {g : (κ →₀ ℕ) → A} (hm : m 0 = 1) (hg : g 0 = 1)
    {v : (MvPolynomial ι A)⟦X⟧} {z : (MvPolynomial κ A)⟦X⟧} (hv : PowerSeries.constantCoeff v = 0)
    (hz : PowerSeries.constantCoeff z = 0) :
    Psi (prodM m g) (ren1S v + ren2S z) = ren1S (Psi m v) + ren2S (Psi g z) := by
  have cv : PowerSeries.constantCoeff (-v) = 0 := by rw [map_neg, hv, neg_zero]
  have cz : PowerSeries.constantCoeff (-z) = 0 := by rw [map_neg, hz, neg_zero]
  have c1 : PowerSeries.constantCoeff (ren1S (κ := κ) (-v)) = 0 := by
    rw [ren1S, constantCoeff_map', cv, map_zero]
  have c2 : PowerSeries.constantCoeff (ren2S (ι := ι) (-z)) = 0 := by
    rw [ren2S, constantCoeff_map', cz, map_zero]
  have E : expS (-(ren1S v + ren2S z)) = ren1S (expS (-v)) * ren2S (expS (-z)) := by
    rw [neg_add, ← map_neg ren1S, ← map_neg ren2S, expS_add c1 c2, ren1S, ren2S, map_expS _ cv,
      map_expS _ cz]
  have S1 := cc_S (ι := ι) hm hv
  have S2 := cc_S (ι := κ) hg hz
  have d1 : PowerSeries.constantCoeff (ren1S (κ := κ) (Kop m (expS (-v)))) = 1 := by
    rw [ren1S, constantCoeff_map', S1, map_one]
  have d2 : PowerSeries.constantCoeff (ren2S (ι := ι) (Kop g (expS (-z)))) = 1 := by
    rw [ren2S, constantCoeff_map', S2, map_one]
  have r1 : ∀ F : (MvPolynomial ι A)⟦X⟧, ren1S (κ := κ) (nz F) = nz (ren1S F) := by
    intro F
    refine PowerSeries.ext fun n => ?_
    simp only [nz, atZero, cst, ren1S, map_sub, PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.rename_C, MvPolynomial.constantCoeff_rename]
  have r2 : ∀ F : (MvPolynomial κ A)⟦X⟧, ren2S (ι := ι) (nz F) = nz (ren2S F) := by
    intro F
    refine PowerSeries.ext fun n => ?_
    simp only [nz, atZero, cst, ren2S, map_sub, PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.rename_C, MvPolynomial.constantCoeff_rename]
  rw [Psi, Psi, Psi, E, Kop_prod, logS_mul d1 d2, nz_add, r1, r2, ren1S, ren2S, map_logS _ S1,
    map_logS _ S2]

/-- an independent factor adds its self potential -/
lemma Wf_prod {m m' : (ι →₀ ℕ) → A} {g : (κ →₀ ℕ) → A} (hm : m 0 = 1) (hm' : m' 0 = 1)
    (hg : g 0 = 1) :
    Wf (prodM m g) (prodM m' g) = ren1S (Wf m m') + ren2S (Wf g g) := by
  have c1 := cc_Wf (ι := ι) hm hm'
  have c2 := cc_Wf (ι := κ) hg hg
  have c : PowerSeries.constantCoeff (ren1S (κ := κ) (Wf m m') + ren2S (Wf g g)) = 0 := by
    rw [map_add, ren1S, ren2S, constantCoeff_map', constantCoeff_map', c1, c2, map_zero,
      map_zero, add_zero]
  refine ((gains_W (prodM_zero hm hg) (prodM_zero hm' hg)).eq_fix c ?_).symm
  rw [Function.comp_apply, ren_nz_logS_Kop hm hg c1 c2,
    ren_nz_logS_Kop hm' hg (cc_Psi hm c1) (cc_Psi hg c2), Wf_eq hm hm', Wf_self hg, Wf_self hg]

end SGF.Fml
