module
public import Mathlib
public import SinkhornGradientFlow.Independent.FormalSeries

/-!
# The formal Sinkhorn recursion in the inverse coefficient `b`

Potentials are power series in `b` with polynomial coefficients; measures enter only through their
moments `m`, over any commutative `ℚ`-algebra (lines 15562-15600, 15690-15735).
-/

@[expose] public section
open PowerSeries Finset
open MvPolynomial (basisMonomials coe_basisMonomials smul_monomial C_mul' C_mul_monomial)
open scoped Nat
noncomputable section
namespace SGF.Fml

variable {ι : Type} [Fintype ι] {A : Type*} [CommRing A] [Algebra ℚ A]

/-- multi-indices of order `k` -/
def ordI (ι : Type) [Fintype ι] (k : ℕ) : Finset (ι →₀ ℕ) := by
  classical exact Finset.finsuppAntidiag Finset.univ k

lemma mem_ordI {β : ι →₀ ℕ} {k : ℕ} : β ∈ ordI ι k ↔ β.degree = k := by
  classical
  rw [ordI, Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  simp

lemma ordI_zero : ordI ι 0 = {0} := by
  ext β
  rw [mem_ordI, Finset.mem_singleton, Finsupp.degree_eq_zero_iff]

/-- `β!⁻¹` -/
def ifact (β : ι →₀ ℕ) : ℚ := ((β.prod fun _ k => k ! : ℕ) : ℚ)⁻¹

/-- expectation: `x^γ ↦ m γ` -/
def Em (m : (ι →₀ ℕ) → A) : MvPolynomial ι A →ₗ[A] A := (basisMonomials ι A).constr A m

lemma Em_monomial (m : (ι →₀ ℕ) → A) (β : ι →₀ ℕ) (c : A) : Em m (MvPolynomial.monomial β c) = c * m β := by
  have h : MvPolynomial.monomial β c = c • (basisMonomials ι A) β := by
    simp [coe_basisMonomials, smul_monomial]
  rw [h, map_smul, Em, Module.Basis.constr_basis, smul_eq_mul]

lemma Em_eq_sum (m : (ι →₀ ℕ) → A) (p : MvPolynomial ι A) :
    Em m p = ∑ γ ∈ p.support, p.coeff γ * m γ := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun γ _ => Em_monomial m γ _

lemma Em_one (m : (ι →₀ ℕ) → A) : Em m 1 = m 0 := by
  rw [show (1 : MvPolynomial ι A) = MvPolynomial.monomial 0 1 from rfl, Em_monomial, one_mul]

lemma Em_C_mul (m : (ι →₀ ℕ) → A) (a : A) (p : MvPolynomial ι A) : Em m (MvPolynomial.C a * p) = a * Em m p := by
  rw [C_mul', map_smul, smul_eq_mul]

/-- the order-`k` part of `∫ e^{x·y} f(x) dm(x)`, a polynomial in `y` -/
def kr (m : (ι →₀ ℕ) → A) (k : ℕ) (f : MvPolynomial ι A) : MvPolynomial ι A :=
  ∑ β ∈ ordI ι k, MvPolynomial.monomial β (Em m (MvPolynomial.monomial β 1 * f) * algebraMap ℚ A (ifact β))

lemma kr_zero (m : (ι →₀ ℕ) → A) (f : MvPolynomial ι A) : kr m 0 f = MvPolynomial.C (Em m f) := by
  have h : (MvPolynomial.monomial (0 : ι →₀ ℕ) (1 : A)) = 1 := rfl
  have h' : ifact (0 : ι →₀ ℕ) = 1 := by simp [ifact]
  rw [kr, ordI_zero, Finset.sum_singleton, h, h', one_mul, map_one, mul_one]
  rfl

lemma kr_add (m : (ι →₀ ℕ) → A) (k : ℕ) (f g : MvPolynomial ι A) :
    kr m k (f + g) = kr m k f + kr m k g := by
  simp only [kr, mul_add, map_add, add_mul, Finset.sum_add_distrib]

/-- `∫ e^{b x·y} F(x) dm(x)` -/
def Kop (m : (ι →₀ ℕ) → A) (F : (MvPolynomial ι A)⟦X⟧) : (MvPolynomial ι A)⟦X⟧ :=
  PowerSeries.mk fun n => ∑ x ∈ antidiagonal n, kr m x.1 (PowerSeries.coeff x.2 F)

lemma coeff_Kop (m : (ι →₀ ℕ) → A) (F : (MvPolynomial ι A)⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (Kop m F) = ∑ x ∈ antidiagonal n, kr m x.1 (PowerSeries.coeff x.2 F) :=
  coeff_mk _ _

lemma Kop_add (m : (ι →₀ ℕ) → A) (F G : (MvPolynomial ι A)⟦X⟧) :
    Kop m (F + G) = Kop m F + Kop m G := by
  ext1 n
  simp only [map_add, coeff_Kop, kr_add, Finset.sum_add_distrib]

lemma Kop_sub (m : (ι →₀ ℕ) → A) (F G : (MvPolynomial ι A)⟦X⟧) :
    Kop m (F - G) = Kop m F - Kop m G := by
  rw [eq_sub_iff_add_eq, ← Kop_add, sub_add_cancel]

lemma Kop_low (m : (ι →₀ ℕ) → A) {F : (MvPolynomial ι A)⟦X⟧} {n : ℕ}
    (h : ∀ j < n, PowerSeries.coeff j F = 0) :
    (∀ j < n, PowerSeries.coeff j (Kop m F) = 0) ∧
      PowerSeries.coeff n (Kop m F) = MvPolynomial.C (Em m (PowerSeries.coeff n F)) := by
  have k0 : ∀ k, kr m k (0 : MvPolynomial ι A) = 0 := fun k => by simp [kr]
  constructor
  · intro j hj
    rw [coeff_Kop]
    refine Finset.sum_eq_zero fun x hx => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    rw [h x.2 (by omega), k0]
  · rw [coeff_Kop, Finset.sum_eq_single (0, n)]
    · exact kr_zero _ _
    · intro x hx ne
      have e := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      have : x.2 < n := by
        rcases Nat.lt_or_ge x.2 n with c | c
        · exact c
        · exact absurd (Prod.ext (by change x.1 = 0; omega) (by change x.2 = n; omega)) ne
      rw [h x.2 this, k0]
    · intro c
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add n)) c

/-! ### series constant in `x`, and coefficientwise expectation -/

/-- a series in `b` with coefficients constant in `x` -/
abbrev cst : A⟦X⟧ →+* (MvPolynomial ι A)⟦X⟧ := PowerSeries.map (MvPolynomial.C : A →+* MvPolynomial ι A)

/-- coefficientwise expectation -/
def Eser (m : (ι →₀ ℕ) → A) (F : (MvPolynomial ι A)⟦X⟧) : A⟦X⟧ :=
  PowerSeries.mk fun n => Em m (PowerSeries.coeff n F)

lemma coeff_Eser (m : (ι →₀ ℕ) → A) (F : (MvPolynomial ι A)⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (Eser m F) = Em m (PowerSeries.coeff n F) := coeff_mk _ _

lemma Eser_add (m : (ι →₀ ℕ) → A) (F G : (MvPolynomial ι A)⟦X⟧) :
    Eser m (F + G) = Eser m F + Eser m G := by
  ext1 n
  simp only [map_add, coeff_Eser]

lemma Eser_neg (m : (ι →₀ ℕ) → A) (F : (MvPolynomial ι A)⟦X⟧) : Eser m (-F) = -Eser m F := by
  ext1 n
  simp only [map_neg, coeff_Eser]

lemma Eser_sum {κ : Type*} (m : (ι →₀ ℕ) → A) (s : Finset κ) (F : κ → (MvPolynomial ι A)⟦X⟧) :
    Eser m (∑ i ∈ s, F i) = ∑ i ∈ s, Eser m (F i) := by
  ext1 n
  simp only [map_sum, coeff_Eser]

lemma Eser_cst_mul (m : (ι →₀ ℕ) → A) (c : A⟦X⟧) (F : (MvPolynomial ι A)⟦X⟧) :
    Eser m (cst c * F) = c * Eser m F := by
  ext1 n
  simp only [coeff_Eser, PowerSeries.coeff_mul, map_sum, cst, PowerSeries.coeff_map, Em_C_mul]

lemma Eser_X_pow_mul (m : (ι →₀ ℕ) → A) (k : ℕ) (F : (MvPolynomial ι A)⟦X⟧) :
    Eser m (PowerSeries.X ^ k * F) = PowerSeries.X ^ k * Eser m F := by
  ext1 n
  rw [coeff_Eser, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  split
  · rw [coeff_Eser]
  · rw [map_zero]

lemma Eser_one {m : (ι →₀ ℕ) → A} (h : m 0 = 1) : Eser m (1 : (MvPolynomial ι A)⟦X⟧) = 1 := by
  ext1 n
  rw [coeff_Eser, PowerSeries.coeff_one, PowerSeries.coeff_one]
  split
  · rw [Em_one, h]
  · rw [map_zero]

/-! ### truncated representation of `Kop` and the pairing symmetry -/

/-- multi-indices of order at most `N` -/
def boxI (ι : Type) [Fintype ι] (N : ℕ) : Finset (ι →₀ ℕ) := by
  classical exact (Finset.range (N + 1)).biUnion (ordI ι)

def KopT (N : ℕ) (m : (ι →₀ ℕ) → A) (F : (MvPolynomial ι A)⟦X⟧) : (MvPolynomial ι A)⟦X⟧ :=
  ∑ β ∈ boxI ι N, PowerSeries.X ^ β.degree *
    (cst (Eser m (PowerSeries.C (MvPolynomial.monomial β 1) * F)) *
      PowerSeries.C (MvPolynomial.monomial β (algebraMap ℚ A (ifact β))))

lemma coeff_KopT {N n : ℕ} (hn : n ≤ N) (m : (ι →₀ ℕ) → A) (F : (MvPolynomial ι A)⟦X⟧) :
    PowerSeries.coeff n (KopT N m F) = PowerSeries.coeff n (Kop m F) := by
  classical
  have term : ∀ β : ι →₀ ℕ, PowerSeries.coeff n (PowerSeries.X ^ β.degree *
      (cst (Eser m (PowerSeries.C (MvPolynomial.monomial β 1) * F)) *
        PowerSeries.C (MvPolynomial.monomial β (algebraMap ℚ A (ifact β)))))
      = if β.degree ≤ n then MvPolynomial.monomial β (Em m (MvPolynomial.monomial β 1 * PowerSeries.coeff (n - β.degree) F)
          * algebraMap ℚ A (ifact β)) else 0 := by
    intro β
    rw [PowerSeries.coeff_X_pow_mul']
    split
    · rw [PowerSeries.coeff_mul_C]
      simp only [cst, PowerSeries.coeff_map, coeff_Eser, PowerSeries.coeff_C_mul, C_mul_monomial]
    · rfl
  rw [KopT, map_sum, coeff_Kop, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [term]
  rw [boxI, Finset.sum_biUnion]
  swap
  · intro a _ b _ ne
    refine Finset.disjoint_left.2 fun β ha hb => ne ?_
    rw [mem_ordI] at ha hb
    rw [← ha, ← hb]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn))]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [kr]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [mem_ordI] at hβ
    rw [if_pos (by rw [hβ]; exact Nat.le_of_lt_succ (Finset.mem_range.1 hk)), hβ]
  · intro k _ hk
    refine Finset.sum_eq_zero fun β hβ => if_neg ?_
    rw [mem_ordI] at hβ
    rw [Finset.mem_range] at hk
    omega

lemma Kop_cst_mul (m : (ι →₀ ℕ) → A) (c : A⟦X⟧) (F : (MvPolynomial ι A)⟦X⟧) :
    Kop m (cst c * F) = cst c * Kop m F := by
  ext1 n
  have e : KopT n m (cst c * F) = cst c * KopT n m F := by
    rw [KopT, KopT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [mul_left_comm (PowerSeries.C (MvPolynomial.monomial β 1)), Eser_cst_mul, map_mul]
    ring
  rw [← coeff_KopT le_rfl, e, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  rw [coeff_KopT (by omega)]

/-- the symmetric form of the truncated double integral -/
def pairT (N : ℕ) (m m' : (ι →₀ ℕ) → A) (f g : (MvPolynomial ι A)⟦X⟧) : A⟦X⟧ :=
  ∑ β ∈ boxI ι N, PowerSeries.X ^ β.degree * (PowerSeries.C (algebraMap ℚ A (ifact β)) *
    (Eser m (PowerSeries.C (MvPolynomial.monomial β 1) * f)
      * Eser m' (PowerSeries.C (MvPolynomial.monomial β 1) * g)))

lemma pairT_comm (N : ℕ) (m m' : (ι →₀ ℕ) → A) (f g : (MvPolynomial ι A)⟦X⟧) :
    pairT N m m' f g = pairT N m' m g f :=
  Finset.sum_congr rfl fun β _ => by
    rw [mul_comm (Eser m (PowerSeries.C (MvPolynomial.monomial β 1) * f))]

lemma Eser_KopT_mul (N : ℕ) (m m' : (ι →₀ ℕ) → A) (f g : (MvPolynomial ι A)⟦X⟧) :
    Eser m' (KopT N m f * g) = pairT N m m' f g := by
  rw [KopT, Finset.sum_mul, Eser_sum, pairT]
  refine Finset.sum_congr rfl fun β _ => ?_
  have e2 : (PowerSeries.C (MvPolynomial.monomial β (algebraMap ℚ A (ifact β)))
        : (MvPolynomial ι A)⟦X⟧)
      = cst (PowerSeries.C (algebraMap ℚ A (ifact β)))
        * PowerSeries.C (MvPolynomial.monomial β (1 : A)) := by
    rw [cst, PowerSeries.map_C, ← map_mul, C_mul_monomial, mul_one]
  have e3 : ∀ a b c d : (MvPolynomial ι A)⟦X⟧, a * (b * (c * d)) * g = a * (b * (c * (d * g))) :=
    fun a b c d => by ring
  rw [e2, e3, Eser_X_pow_mul, Eser_cst_mul, Eser_cst_mul]
  ring

lemma coeff_Eser_Kop_mul (n : ℕ) (m m' : (ι →₀ ℕ) → A) (f g : (MvPolynomial ι A)⟦X⟧) :
    PowerSeries.coeff n (Eser m' (Kop m f * g)) = PowerSeries.coeff n (pairT n m m' f g) := by
  rw [← Eser_KopT_mul, coeff_Eser, coeff_Eser, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine congrArg _ (Finset.sum_congr rfl fun x hx => ?_)
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  rw [coeff_KopT (show x.1 ≤ n by omega)]

/-- **Fubini**: both sides are the double integral of `e^{b x·y} f(x) g(y)` -/
lemma pairing (m m' : (ι →₀ ℕ) → A) (f g : (MvPolynomial ι A)⟦X⟧) :
    Eser m' (Kop m f * g) = Eser m (f * Kop m' g) := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_Eser_Kop_mul, pairT_comm, ← coeff_Eser_Kop_mul,
    mul_comm (Kop (ι := ι) m' g) f]

/-! ### the potential map and its fixed points -/

/-- the value at `x = 0`, as a series constant in `x` -/
def atZero (F : (MvPolynomial ι A)⟦X⟧) : (MvPolynomial ι A)⟦X⟧ :=
  cst (PowerSeries.map (MvPolynomial.constantCoeff : MvPolynomial ι A →+* A) F)

/-- normalisation at `x = 0` -/
def nz (F : (MvPolynomial ι A)⟦X⟧) : (MvPolynomial ι A)⟦X⟧ := F - atZero F

lemma map_constantCoeff_cst (c : A⟦X⟧) :
    PowerSeries.map (MvPolynomial.constantCoeff : MvPolynomial ι A →+* A) (cst c) = c := by
  ext1 n
  simp [cst]

lemma atZero_cst (c : A⟦X⟧) : atZero (cst c : (MvPolynomial ι A)⟦X⟧) = cst c := by
  rw [atZero, map_constantCoeff_cst]

lemma nz_add (F G : (MvPolynomial ι A)⟦X⟧) : nz (F + G) = nz F + nz G := by
  simp only [nz, atZero, map_add]; ring

lemma nz_sub (F G : (MvPolynomial ι A)⟦X⟧) : nz (F - G) = nz F - nz G := by
  simp only [nz, atZero, map_sub]; ring

lemma nz_cst (c : A⟦X⟧) : nz (cst c : (MvPolynomial ι A)⟦X⟧) = 0 := by
  rw [nz, atZero_cst, sub_self]

lemma nz_dvd {F : (MvPolynomial ι A)⟦X⟧} {n : ℕ} (h : PowerSeries.X ^ n ∣ F) :
    (PowerSeries.X : (MvPolynomial ι A)⟦X⟧) ^ n ∣ nz F := by
  refine dvd_sub h ?_
  have := map_dvd ((cst (ι := ι)).comp
    (PowerSeries.map (MvPolynomial.constantCoeff : MvPolynomial ι A →+* A))) h
  rw [map_pow] at this
  have e : ((cst (ι := ι)).comp
      (PowerSeries.map (MvPolynomial.constantCoeff : MvPolynomial ι A →+* A)))
        (PowerSeries.X : (MvPolynomial ι A)⟦X⟧) = PowerSeries.X := by
    simp [cst]
  rwa [e] at this

/-- the next half step of the Sinkhorn recursion -/
def Psi (m : (ι →₀ ℕ) → A) (v : (MvPolynomial ι A)⟦X⟧) : (MvPolynomial ι A)⟦X⟧ :=
  nz (logS (Kop m (expS (-v))))

variable {m m' : (ι →₀ ℕ) → A} {v : (MvPolynomial ι A)⟦X⟧}

lemma cc_Kop (m : (ι →₀ ℕ) → A) (F : (MvPolynomial ι A)⟦X⟧) :
    PowerSeries.constantCoeff (Kop m F) = MvPolynomial.C (Em m (PowerSeries.constantCoeff F)) := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
    (Kop_low m (n := 0) (fun j hj => absurd hj (Nat.not_lt_zero j))).2]

lemma cc_Kop_one (hm : m 0 = 1) {F : (MvPolynomial ι A)⟦X⟧} (hF : PowerSeries.constantCoeff F = 1) :
    PowerSeries.constantCoeff (Kop m F) = 1 := by
  rw [cc_Kop, hF, Em_one, hm, map_one]

lemma cc_expS_neg (hv : PowerSeries.constantCoeff v = 0) :
    PowerSeries.constantCoeff (expS (-v)) = 1 :=
  constantCoeff_expS (by rw [map_neg, hv, neg_zero])

lemma cc_S (hm : m 0 = 1) (hv : PowerSeries.constantCoeff v = 0) :
    PowerSeries.constantCoeff (Kop m (expS (-v))) = 1 := cc_Kop_one hm (cc_expS_neg hv)

lemma cc_atZero (F : (MvPolynomial ι A)⟦X⟧) :
    PowerSeries.constantCoeff (atZero F)
      = MvPolynomial.C (MvPolynomial.constantCoeff (PowerSeries.constantCoeff F)) := by
  rw [atZero, cst, constantCoeff_map', constantCoeff_map']

lemma cc_nz {F : (MvPolynomial ι A)⟦X⟧} (hF : PowerSeries.constantCoeff F = 0) :
    PowerSeries.constantCoeff (nz F) = 0 := by
  rw [nz, map_sub, cc_atZero, hF, map_zero, map_zero, sub_zero]

lemma cc_Psi (hm : m 0 = 1) (hv : PowerSeries.constantCoeff v = 0) :
    PowerSeries.constantCoeff (Psi m v) = 0 :=
  cc_nz (constantCoeff_logS (cc_S hm hv))

lemma gains_Psi (hm : m 0 = 1) : Gains (Psi (ι := ι) m) where
  const v hv := cc_Psi hm hv
  gain n v w hv hw h := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [zero_add, pow_one, PowerSeries.X_dvd_iff, map_sub, cc_Psi hm hv, cc_Psi hm hw, sub_zero]
    have hv' : PowerSeries.constantCoeff (-v) = 0 := by rw [map_neg, hv, neg_zero]
    have hw' : PowerSeries.constantCoeff (-w) = 0 := by rw [map_neg, hw, neg_zero]
    have hd : PowerSeries.X ^ n ∣ (-v) - (-w) := by
      rw [show (-v) - (-w) = -(v - w) by ring]; exact h.neg_right
    have hE := expS_sub_expS_dvd hv' hw' hd
    set E := expS (-v) - expS (-w) with hEd
    have Elow : PowerSeries.X ^ n ∣ E := by
      have := (pow_dvd_pow PowerSeries.X (by omega : n ≤ n + 1)).trans hE
      simpa using dvd_add this hd
    have E0 : ∀ j < n, PowerSeries.coeff j E = 0 := PowerSeries.X_pow_dvd_iff.1 Elow
    obtain ⟨T0, Tn⟩ := Kop_low m E0
    set Sv := Kop m (expS (-v)) with hSv
    set Sw := Kop m (expS (-w)) with hSw
    set T := Kop m E with hT
    have Sdiff : Sv = Sw + T := by rw [hT, hEd, Kop_sub, ← hSv, ← hSw]; ring
    have cv : PowerSeries.constantCoeff Sv = 1 := cc_S hm hv
    have cw : PowerSeries.constantCoeff Sw = 1 := cc_S hm hw
    have Tdvd : PowerSeries.X ^ n ∣ T := PowerSeries.X_pow_dvd_iff.2 T0
    set u := T * invS Sw with hu
    have udvd : PowerSeries.X ^ n ∣ u := Tdvd.mul_right _
    have u0 : PowerSeries.constantCoeff u = 0 := by
      exact PowerSeries.X_dvd_iff.1 ((dvd_pow_self _ (by omega : n ≠ 0)).trans udvd)
    have u1 : PowerSeries.constantCoeff (1 + u) = 1 := by rw [map_add, map_one, u0, add_zero]
    have split : Sv = Sw * (1 + u) := by
      rw [Sdiff, hu, mul_add, mul_one, mul_left_comm, mul_invS cw, mul_one]
    have llog : PowerSeries.X ^ n ∣ logS (1 + u) := by
      have hs : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' u0
      have : PowerSeries.X ∣ PowerSeries.log (MvPolynomial ι A) :=
        PowerSeries.X_dvd_iff.2 constantCoeff_log
      obtain ⟨g, hg⟩ := this
      have h' := congrArg (substAlgHom hs) hg
      rw [map_mul, coe_substAlgHom, subst_X hs] at h'
      rw [logS, logOf_eq, add_sub_cancel_left, h']
      exact udvd.mul_right _
    have lu : PowerSeries.X ^ (n + 1) ∣ logS (1 + u) - u := by
      have h1 := expS_sub_dvd hn llog
      rw [expS_logS u1] at h1
      have h2 := h1.neg_right
      have e : -(1 + u - 1 - logS (1 + u)) = logS (1 + u) - u := by ring
      rwa [e] at h2
    have uT : PowerSeries.X ^ (n + 1) ∣ u - T := by
      have : PowerSeries.X ∣ invS Sw - 1 := by
        rw [PowerSeries.X_dvd_iff, map_sub, constantCoeff_invS cw, map_one, sub_self]
      have := dvd_mul_sub Tdvd this
      rwa [mul_one] at this
    have NT : PowerSeries.X ^ (n + 1) ∣ nz T := by
      refine PowerSeries.X_pow_dvd_iff.2 fun j hj => ?_
      rcases Nat.lt_or_ge j n with c | c
      · exact PowerSeries.X_pow_dvd_iff.1 (nz_dvd Tdvd) j c
      · have e : j = n := by omega
        rw [e, nz, atZero, map_sub, cst, PowerSeries.coeff_map, PowerSeries.coeff_map, Tn,
          MvPolynomial.constantCoeff_C, sub_self]
    have final : Psi m v - Psi m w = nz (logS (1 + u) - u) + nz (u - T) + nz T := by
      rw [Psi, Psi, ← hSv, ← hSw, split, logS_mul cw u1, nz_add, nz_sub, nz_sub]
      ring
    rw [final]
    exact dvd_add (dvd_add (nz_dvd lu) (nz_dvd uT)) NT

/-- the potential `w_{m,m'}` -/
def Wf (m m' : (ι →₀ ℕ) → A) : (MvPolynomial ι A)⟦X⟧ := fixS (Psi m' ∘ Psi m)

lemma gains_W (hm : m 0 = 1) (hm' : m' 0 = 1) : Gains (Psi (ι := ι) m' ∘ Psi m) :=
  (gains_Psi hm').comp (gains_Psi hm)

lemma cc_Wf (hm : m 0 = 1) (hm' : m' 0 = 1) : PowerSeries.constantCoeff (Wf m m') = 0 :=
  (gains_W hm hm').fix_const

lemma Wf_eq (hm : m 0 = 1) (hm' : m' 0 = 1) : Psi m' (Psi m (Wf m m')) = Wf m m' :=
  (gains_W hm hm').fix_eq

/-- the self potential solves the one-step equation -/
lemma Wf_self (hm : m 0 = 1) : Psi m (Wf m m) = Wf m m := by
  have g := gains_Psi (ι := ι) hm
  have e : fixS (Psi m) = Wf m m :=
    (gains_W hm hm).eq_fix g.fix_const (by simp only [Function.comp_apply, g.fix_eq])
  rw [← e]
  exact g.fix_eq

def Sf (m m' : (ι →₀ ℕ) → A) : (MvPolynomial ι A)⟦X⟧ := Kop m (expS (-Wf m m'))
def Uf (m m' : (ι →₀ ℕ) → A) : (MvPolynomial ι A)⟦X⟧ := Kop m' (invS (Sf m m'))

lemma cc_Sf (hm : m 0 = 1) (hm' : m' 0 = 1) : PowerSeries.constantCoeff (Sf m m') = 1 :=
  cc_S hm (cc_Wf hm hm')

lemma cc_Uf (hm : m 0 = 1) (hm' : m' 0 = 1) : PowerSeries.constantCoeff (Uf m m') = 1 :=
  cc_Kop_one hm' (constantCoeff_invS (cc_Sf hm hm'))

lemma atZero_expS {f : (MvPolynomial ι A)⟦X⟧} (hf : PowerSeries.constantCoeff f = 0) :
    expS (atZero f) = atZero (expS f) := by
  have h1 : PowerSeries.constantCoeff
      (PowerSeries.map (MvPolynomial.constantCoeff : MvPolynomial ι A →+* A) f) = 0 := by
    rw [constantCoeff_map', hf, map_zero]
  rw [atZero, atZero, map_expS _ hf, cst, map_expS MvPolynomial.C h1]

lemma atZero_logS {F : (MvPolynomial ι A)⟦X⟧} (hF : PowerSeries.constantCoeff F = 1) :
    logS (atZero F) = atZero (logS F) := by
  have h1 : PowerSeries.constantCoeff
      (PowerSeries.map (MvPolynomial.constantCoeff : MvPolynomial ι A →+* A) F) = 1 := by
    rw [constantCoeff_map', hF, map_one]
  rw [atZero, atZero, map_logS _ hF, cst, map_logS MvPolynomial.C h1]

lemma expS_neg_nz_logS {F : (MvPolynomial ι A)⟦X⟧} (hF : PowerSeries.constantCoeff F = 1) :
    expS (-nz (logS F)) = atZero F * invS F := by
  have a := constantCoeff_logS hF
  have b : PowerSeries.constantCoeff (atZero (logS F)) = 0 := by
    rw [cc_atZero, a, map_zero, map_zero]
  have e : -nz (logS F) = atZero (logS F) + -logS F := by rw [nz]; ring
  rw [e, expS_add b (by rw [map_neg, a, neg_zero]), atZero_expS a, expS_logS hF]
  rfl

/-- `W = log U` and `U(0) = 1` -/
lemma Wf_log (hm : m 0 = 1) (hm' : m' 0 = 1) :
    atZero (Uf (ι := ι) m m') = 1 ∧ Wf m m' = logS (Uf m m') := by
  have cS := cc_Sf (ι := ι) hm hm'
  have cU := cc_Uf (ι := ι) hm hm'
  have s0 : PowerSeries.constantCoeff (atZero (Sf (ι := ι) m m')) = 1 := by
    rw [cc_atZero, cS, map_one, map_one]
  have h1 : Wf m m' = nz (logS (Uf (ι := ι) m m')) := by
    conv_lhs => rw [← Wf_eq hm hm']
    rw [Psi, Psi]
    change nz (logS (Kop m' (expS (-nz (logS (Sf m m')))))) = _
    rw [expS_neg_nz_logS cS, atZero, Kop_cst_mul]
    change nz (logS (atZero (Sf m m') * Uf m m')) = _
    rw [logS_mul s0 cU, nz_add, atZero_logS cS, atZero, nz_cst, zero_add]
  have h2 : expS (-Wf m m') * Uf (ι := ι) m m' = atZero (Uf m m') := by
    conv_lhs => enter [1]; rw [h1]
    rw [expS_neg_nz_logS cU, mul_assoc, mul_comm (invS _), mul_invS cU, mul_one]
  have h3 : Eser m (expS (-Wf m m') * Uf (ι := ι) m m') = 1 := by
    rw [Uf, ← pairing]
    change Eser m' (Sf m m' * invS (Sf m m')) = 1
    rw [mul_invS cS, Eser_one hm']
  have h4 : atZero (Uf (ι := ι) m m') = 1 := by
    rw [h2, atZero, ← mul_one (cst _), Eser_cst_mul, Eser_one hm, mul_one] at h3
    rw [atZero, h3, map_one]
  refine ⟨h4, h1.trans ?_⟩
  rw [nz, ← atZero_logS cU, h4]
  have : logS (1 : (MvPolynomial ι A)⟦X⟧) = 0 := by
    rw [← expS_zero (R := MvPolynomial ι A), logS_expS (map_zero _)]
  rw [this, sub_zero]

lemma expS_neg_Wf_mul_Uf (hm : m 0 = 1) (hm' : m' 0 = 1) :
    expS (-Wf m m') * Uf (ι := ι) m m' = 1 := by
  have cU := cc_Uf (ι := ι) hm hm'
  have e : expS (-Wf (ι := ι) m m') = invS (Uf m m') := by rw [invS, ← (Wf_log hm hm').2]
  rw [e, mul_comm, mul_invS cU]

end SGF.Fml
