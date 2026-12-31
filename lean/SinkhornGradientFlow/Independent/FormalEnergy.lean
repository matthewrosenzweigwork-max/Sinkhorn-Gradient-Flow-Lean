module
public import Mathlib
public import SinkhornGradientFlow.Independent.FormalSinkhorn

/-!
# The energy coefficients: derivative of `A(q,q)/2 - A(q,p)` in the source moments (lines 15737-15770)
-/

@[expose] public section
open PowerSeries Finset
open MvPolynomial (basisMonomials coeff_sum)
open scoped Nat
noncomputable section
namespace SGF.Fml

variable {ι : Type} [Fintype ι] {A : Type*} [CommRing A] [Algebra ℚ A] (d : Derivation ℚ A A)

/-- differentiate the coefficients -/
def Dp (p : MvPolynomial ι A) : MvPolynomial ι A :=
  ∑ β ∈ p.support, MvPolynomial.monomial β (d (p.coeff β))

lemma coeff_Dp (p : MvPolynomial ι A) (γ : ι →₀ ℕ) : (Dp d p).coeff γ = d (p.coeff γ) := by
  classical
  rw [Dp, coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq p.support γ fun β => d (p.coeff β)]
  split
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 (by assumption), map_zero]

lemma Dp_add (p q : MvPolynomial ι A) : Dp d (p + q) = Dp d p + Dp d q := by
  ext γ; simp [coeff_Dp, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

lemma Dp_zero : Dp d (0 : MvPolynomial ι A) = 0 := by
  ext γ; simp [coeff_Dp]

lemma Dp_sum {κ : Type*} (s : Finset κ) (f : κ → MvPolynomial ι A) :
    Dp d (∑ i ∈ s, f i) = ∑ i ∈ s, Dp d (f i) := by
  ext γ; simp [coeff_Dp, coeff_sum]

lemma Dp_mul (p q : MvPolynomial ι A) : Dp d (p * q) = Dp d p * q + p * Dp d q := by
  classical
  ext γ
  simp only [coeff_Dp, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_mul, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

lemma Dp_monomial (β : ι →₀ ℕ) (c : A) :
    Dp d (MvPolynomial.monomial β c) = MvPolynomial.monomial β (d c) := by
  classical
  ext γ
  rw [coeff_Dp, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split
  · rfl
  · rw [map_zero]

/-- coefficientwise derivative of a series in `b` -/
def Ds (F : (MvPolynomial ι A)⟦X⟧) : (MvPolynomial ι A)⟦X⟧ :=
  PowerSeries.mk fun n => Dp d (PowerSeries.coeff n F)

/-- the same for series constant in `x` -/
def Da (F : A⟦X⟧) : A⟦X⟧ := PowerSeries.mk fun n => d (PowerSeries.coeff n F)

lemma coeff_Ds (F : (MvPolynomial ι A)⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (Ds d F) = Dp d (PowerSeries.coeff n F) := coeff_mk _ _

lemma coeff_Da (F : A⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (Da d F) = d (PowerSeries.coeff n F) := coeff_mk _ _

lemma Ds_add (F G : (MvPolynomial ι A)⟦X⟧) : Ds d (F + G) = Ds d F + Ds d G := by
  refine PowerSeries.ext fun n => ?_
  simp only [map_add, coeff_Ds, Dp_add]

lemma Ds_neg (F : (MvPolynomial ι A)⟦X⟧) : Ds d (-F) = -Ds d F := by
  have h := Ds_add d F (-F)
  rw [add_neg_cancel] at h
  have z : Ds d (0 : (MvPolynomial ι A)⟦X⟧) = 0 := by
    refine PowerSeries.ext fun n => ?_
    simp only [coeff_Ds, map_zero, Dp_zero]
  rw [z] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma Ds_mul (F G : (MvPolynomial ι A)⟦X⟧) : Ds d (F * G) = Ds d F * G + F * Ds d G := by
  refine PowerSeries.ext fun n => ?_
  simp only [map_add, coeff_Ds, PowerSeries.coeff_mul, Dp_sum, Dp_mul, Finset.sum_add_distrib]

lemma Ds_one : Ds d (1 : (MvPolynomial ι A)⟦X⟧) = 0 := by
  have h := Ds_mul d (1 : (MvPolynomial ι A)⟦X⟧) 1
  simp only [mul_one, one_mul] at h
  exact left_eq_add.1 h

lemma derivative_Ds (F : (MvPolynomial ι A)⟦X⟧) : d⁄dX (Ds d F) = Ds d (d⁄dX F) := by
  refine PowerSeries.ext fun n => ?_
  have c : Dp d (n + 1 : MvPolynomial ι A) = 0 := by
    have e : (n + 1 : MvPolynomial ι A) = MvPolynomial.monomial 0 ((n : A) + 1) := by
      rw [show (MvPolynomial.monomial 0 ((n : A) + 1) : MvPolynomial ι A)
        = MvPolynomial.C ((n : A) + 1) from rfl, map_add, map_natCast, map_one]
    rw [e, Dp_monomial, map_add, Derivation.map_natCast, Derivation.map_one_eq_zero, add_zero,
      map_zero]
  rw [coeff_derivative, coeff_Ds, coeff_Ds, coeff_derivative, Dp_mul, c, mul_zero, add_zero]

lemma Ds_logS {F : (MvPolynomial ι A)⟦X⟧} (hF : PowerSeries.constantCoeff F = 1) :
    Ds d (logS F) = Ds d F * invS F := by
  have c1 := constantCoeff_logS hF
  have FI := mul_invS hF
  have I' : d⁄dX (logS F) = d⁄dX F * invS F := by
    have h := congrArg (· * invS F) (derivative_logS_mul hF)
    simp only [mul_assoc, FI, mul_one] at h
    exact h
  refine eq_of_derivative_eq ?_ ?_
  · rw [map_mul, ← coeff_zero_eq_constantCoeff_apply, coeff_Ds, coeff_zero_eq_constantCoeff_apply,
      c1, Dp_zero, ← coeff_zero_eq_constantCoeff_apply (Ds d F), coeff_Ds,
      coeff_zero_eq_constantCoeff_apply, hF]
    have : Dp d (1 : MvPolynomial ι A) = 0 := by
      rw [show (1 : MvPolynomial ι A) = MvPolynomial.monomial 0 1 from rfl, Dp_monomial,
        Derivation.map_one_eq_zero, map_zero]
    rw [this, zero_mul]
  · have h0 := congrArg (Ds d) FI
    rw [Ds_mul, Ds_one] at h0
    have h1 := congrArg d⁄dX FI
    rw [Derivation.leibniz, Derivation.map_one_eq_zero] at h1
    simp only [smul_eq_mul] at h1
    have DI : Ds d (invS F) = -(invS F) ^ 2 * Ds d F := by
      linear_combination (invS F) * h0 - (Ds d (invS F)) * FI
    have dI : d⁄dX (invS F) = -(invS F) ^ 2 * d⁄dX F := by
      linear_combination (invS F) * h1 - (d⁄dX (invS F)) * FI
    rw [derivative_Ds, I', Ds_mul, Derivation.leibniz, derivative_Ds, DI, dI]
    simp only [smul_eq_mul]
    ring

lemma Ds_expS {f : (MvPolynomial ι A)⟦X⟧} (hf : PowerSeries.constantCoeff f = 0) :
    Ds d (expS f) = expS f * Ds d f := by
  have c := constantCoeff_expS hf
  have h := Ds_logS d c
  rw [logS_expS hf] at h
  rw [h, mul_left_comm, mul_invS c, mul_one]

lemma Da_add (F G : A⟦X⟧) : Da d (F + G) = Da d F + Da d G := by
  refine PowerSeries.ext fun n => ?_
  simp only [map_add, coeff_Da]

/-! ### derivative of the expectation and of the kernel -/

variable {m m' e : (ι →₀ ℕ) → A}

lemma d_Em (he : ∀ γ, d (m γ) = e γ) (p : MvPolynomial ι A) :
    d (Em m p) = Em e p + Em m (Dp d p) := by
  classical
  have sub : (Dp d p).support ⊆ p.support := fun γ hγ => by
    rw [MvPolynomial.mem_support_iff, coeff_Dp] at hγ
    rw [MvPolynomial.mem_support_iff]
    exact fun h => hγ (by rw [h, map_zero])
  have E2 : Em m (Dp d p) = ∑ γ ∈ p.support, d (p.coeff γ) * m γ := by
    rw [Em_eq_sum]
    simp only [coeff_Dp]
    refine Finset.sum_subset sub fun γ _ hγ => ?_
    rw [MvPolynomial.notMem_support_iff, coeff_Dp] at hγ
    rw [hγ, zero_mul]
  rw [E2, Em_eq_sum m, Em_eq_sum e, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Derivation.leibniz, he]
  simp only [smul_eq_mul]
  ring

lemma Da_Eser (he : ∀ γ, d (m γ) = e γ) (F : (MvPolynomial ι A)⟦X⟧) :
    Da d (Eser m F) = Eser e F + Eser m (Ds d F) := by
  refine PowerSeries.ext fun n => ?_
  simp only [map_add, coeff_Da, coeff_Eser, coeff_Ds, d_Em d he]

lemma Dp_kr (he : ∀ γ, d (m γ) = e γ) (k : ℕ) (f : MvPolynomial ι A) :
    Dp d (kr m k f) = kr e k f + kr m k (Dp d f) := by
  rw [kr, kr, kr, Dp_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  have r : d (algebraMap ℚ A (ifact β)) = 0 := d.map_algebraMap _
  have x : Dp d (MvPolynomial.monomial β 1 * f) = MvPolynomial.monomial β 1 * Dp d f := by
    rw [Dp_mul, Dp_monomial, Derivation.map_one_eq_zero, map_zero, zero_mul, zero_add]
  rw [Dp_monomial, ← map_add, Derivation.leibniz, r, smul_zero, zero_add, d_Em d he, x]
  congr 1
  rw [smul_eq_mul]
  ring

lemma Ds_Kop (he : ∀ γ, d (m γ) = e γ) (F : (MvPolynomial ι A)⟦X⟧) :
    Ds d (Kop m F) = Kop e F + Kop m (Ds d F) := by
  refine PowerSeries.ext fun n => ?_
  simp only [map_add, coeff_Ds, coeff_Kop, Dp_sum, Dp_kr d he, Finset.sum_add_distrib]

/-! ### the two values and their derivative -/

/-- `A(q,ν) = ∫ w dq + ∫ log S dν` -/
def Aval (m m' : (ι →₀ ℕ) → A) : A⟦X⟧ := Eser m (Wf m m') + Eser m' (logS (Sf m m'))

lemma Ds_Sf (he : ∀ γ, d (m γ) = e γ) (hm : m 0 = 1) (hm' : m' 0 = 1) :
    Ds d (Sf m m') = Kop e (expS (-Wf m m'))
      - Kop m (expS (-Wf m m') * Ds d (Wf m m')) := by
  have c : PowerSeries.constantCoeff (-Wf m m' : (MvPolynomial ι A)⟦X⟧) = 0 := by
    rw [map_neg, cc_Wf hm hm', neg_zero]
  rw [Sf, Ds_Kop d he, Ds_expS d c, Ds_neg, mul_neg, sub_eq_add_neg]
  congr 1
  rw [show -(expS (-Wf m m') * Ds d (Wf m m'))
      = cst (-1) * (expS (-Wf m m') * Ds d (Wf m m')) by rw [map_neg, map_one, neg_one_mul],
    Kop_cst_mul, map_neg, map_one, neg_one_mul]

/-- `∫ (δS / S) dν = -∫ δW dm` -/
lemma Eser_dS (he : ∀ γ, d (m γ) = e γ) (hm : m 0 = 1) (hm' : m' 0 = 1) (e0 : e 0 = 0) :
    Eser m' (Ds d (Sf m m') * invS (Sf m m')) = -Eser m (Ds d (Wf m m')) := by
  have E1 : (expS (-Wf m m')) * Kop m' (invS (Sf m m')) = 1 := expS_neg_Wf_mul_Uf hm hm'
  rw [Ds_Sf d he hm hm', sub_mul, sub_eq_add_neg, Eser_add, Eser_neg, pairing, pairing, E1,
    mul_right_comm, E1, one_mul]
  have z : Eser e (1 : (MvPolynomial ι A)⟦X⟧) = 0 := by
    refine PowerSeries.ext fun n => ?_
    rw [coeff_Eser, PowerSeries.coeff_one, map_zero]
    split
    · rw [Em_one, e0]
    · rw [map_zero]
  rw [z, zero_add]

/-- **the gradient of the cross value**: `δ A(q,p) = δ`-term of `W` -/
lemma Da_cross (he : ∀ γ, d (m γ) = e γ) (he' : ∀ γ, d (m' γ) = 0) (hm : m 0 = 1) (hm' : m' 0 = 1)
    (e0 : e 0 = 0) : Da d (Aval m m') = Eser e (Wf m m') := by
  have z : ∀ F : (MvPolynomial ι A)⟦X⟧, Eser (0 : (ι →₀ ℕ) → A) F = 0 := by
    intro F
    refine PowerSeries.ext fun n => ?_
    rw [coeff_Eser, map_zero, Em_eq_sum]
    exact Finset.sum_eq_zero fun _ _ => mul_zero _
  rw [Aval, Da_add, Da_Eser d he, Da_Eser d (e := 0) he', z, zero_add,
    Ds_logS d (cc_Sf hm hm'), Eser_dS d he hm hm' e0]
  abel

/-- **the gradient of the self value**: twice that of `W` -/
lemma Da_self (he : ∀ γ, d (m γ) = e γ) (hm : m 0 = 1) (e0 : e 0 = 0) :
    Da d (Aval m m) = Eser e (Wf m m) + Eser e (Wf m m) := by
  have W : Eser e (logS (Sf m m)) = Eser e (Wf (ι := ι) m m) := by
    have h : nz (logS (Sf m m)) = Wf (ι := ι) m m := Wf_self hm
    rw [nz, sub_eq_iff_eq_add] at h
    have z : Eser e (atZero (logS (Sf (ι := ι) m m))) = 0 := by
      rw [atZero, ← mul_one (cst _), Eser_cst_mul]
      have : Eser e (1 : (MvPolynomial ι A)⟦X⟧) = 0 := by
        refine PowerSeries.ext fun n => ?_
        rw [coeff_Eser, PowerSeries.coeff_one, map_zero]
        split
        · rw [Em_one, e0]
        · rw [map_zero]
      rw [this, mul_zero]
    rw [h, Eser_add, z, add_zero]
  rw [Aval, Da_add, Da_Eser d he, Da_Eser d he, Ds_logS d (cc_Sf hm hm),
    Eser_dS d he hm hm e0, W]
  abel

end SGF.Fml
