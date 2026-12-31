module
public import Mathlib
public import SinkhornGradientFlow.Independent.FormalSinkhorn

/-!
# Degrees of the formal potentials and their top-order part (lines 15690-15735)
-/

@[expose] public section
open PowerSeries Finset
open MvPolynomial (coeff_sum homogeneousComponent)
open scoped Nat
noncomputable section
namespace SGF.Fml

variable {ι : Type} [Fintype ι] {A : Type*} [CommRing A] [Algebra ℚ A]

/-- coefficients in `R j`, degree in `x` at most `j` -/
structure Gr (R : ℕ → Subalgebra ℚ A) (j : ℕ) (p : MvPolynomial ι A) : Prop where
  mem : ∀ β, p.coeff β ∈ R j
  deg : ∀ β, j < β.degree → p.coeff β = 0

variable {R : ℕ → Subalgebra ℚ A}

lemma Gr_zero (j : ℕ) : Gr R j (0 : MvPolynomial ι A) :=
  ⟨fun β => (R j).zero_mem, fun _ _ => rfl⟩

lemma Gr_add {j : ℕ} {p q : MvPolynomial ι A} (hp : Gr R j p) (hq : Gr R j q) : Gr R j (p + q) :=
  ⟨fun β => by rw [AddMonoidAlgebra.coeff_add, add_apply]; exact add_mem (hp.mem β) (hq.mem β),
    fun β h => by
      rw [AddMonoidAlgebra.coeff_add, add_apply, hp.deg β h, hq.deg β h, add_zero]⟩

lemma Gr_neg {j : ℕ} {p : MvPolynomial ι A} (hp : Gr R j p) : Gr R j (-p) :=
  ⟨fun β => by rw [MvPolynomial.coeff_neg]; exact neg_mem (hp.mem β),
    fun β h => by rw [MvPolynomial.coeff_neg, hp.deg β h, neg_zero]⟩

lemma Gr_sum {κ : Type*} {j : ℕ} (s : Finset κ) (f : κ → MvPolynomial ι A)
    (h : ∀ i ∈ s, Gr R j (f i)) : Gr R j (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Gr_zero j
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Gr_add (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma Gr_monomial {j : ℕ} {β : ι →₀ ℕ} {c : A} (hβ : β.degree ≤ j) (hc : c ∈ R j) :
    Gr R j (MvPolynomial.monomial β c) := by
  classical
  refine ⟨fun γ => ?_, fun γ h => ?_⟩
  · rw [MvPolynomial.coeff_monomial]
    split
    · exact hc
    · exact zero_mem _
  · rw [MvPolynomial.coeff_monomial, ite_eq_right]
    rintro rfl
    omega

lemma Gr_mono (hR : Monotone R) {i j : ℕ} (h : i ≤ j) {p : MvPolynomial ι A} (hp : Gr R i p) :
    Gr R j p :=
  ⟨fun β => hR h (hp.mem β), fun β hβ => hp.deg β (by omega)⟩

lemma Gr_mul (hR : Monotone R) {i j : ℕ} {p q : MvPolynomial ι A} (hp : Gr R i p)
    (hq : Gr R j q) : Gr R (i + j) (p * q) := by
  classical
  constructor
  · intro β
    rw [MvPolynomial.coeff_mul]
    exact sum_mem fun x _ => mul_mem (hR (Nat.le_add_right i j) (hp.mem _))
      (hR (Nat.le_add_left j i) (hq.mem _))
  · intro β hβ
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have e := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    have d : x.1.degree + x.2.degree = β.degree := by rw [← map_add, e]
    by_cases h : i < x.1.degree
    · rw [hp.deg _ h, zero_mul]
    · rw [hq.deg x.2 (by omega), mul_zero]

/-- the graded series -/
def grS (hR : Monotone R) : Subring ((MvPolynomial ι A)⟦X⟧) where
  carrier := {F | ∀ n, Gr R n (PowerSeries.coeff n F)}
  zero_mem' n := by rw [map_zero]; exact Gr_zero n
  one_mem' n := by
    rw [PowerSeries.coeff_one]
    split
    · exact Gr_monomial (β := 0) (by simp) (one_mem _)
    · exact Gr_zero n
  add_mem' h k n := by rw [map_add]; exact Gr_add (h n) (k n)
  neg_mem' h n := by rw [map_neg]; exact Gr_neg (h n)
  mul_mem' h k n := by
    rw [PowerSeries.coeff_mul]
    refine Gr_sum _ _ fun x hx => ?_
    have e := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    exact e ▸ Gr_mul hR (h _) (k _)

variable {hR : Monotone R} {F G : (MvPolynomial ι A)⟦X⟧}

lemma coeff_subst_range {f g : (MvPolynomial ι A)⟦X⟧} (hg : PowerSeries.constantCoeff g = 0)
    (n : ℕ) : PowerSeries.coeff n (f.subst g)
      = ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff d f * PowerSeries.coeff n (g ^ d) := by
  have hs : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  rw [PowerSeries.coeff_subst' hs, finsum_eq_sum_of_support_subset (s := Finset.range (n + 1))]
  · simp only [smul_eq_mul]
  · intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra c
    refine hd ?_
    have : PowerSeries.X ^ d ∣ g ^ d := pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2 hg) d
    rw [PowerSeries.X_pow_dvd_iff.1 this n (by omega), smul_zero]

lemma gr_subst {f g : (MvPolynomial ι A)⟦X⟧} (hf : ∀ d, ∃ q : ℚ,
      PowerSeries.coeff d f = algebraMap ℚ (MvPolynomial ι A) q)
    (hg0 : PowerSeries.constantCoeff g = 0) (hg : g ∈ grS hR) : f.subst g ∈ grS hR := by
  intro n
  rw [coeff_subst_range hg0]
  refine Gr_sum _ _ fun d _ => ?_
  obtain ⟨q, hq⟩ := hf d
  have c : Gr R 0 (algebraMap ℚ (MvPolynomial ι A) q) :=
    Gr_monomial (β := 0) (by simp) ((R 0).algebraMap_mem q)
  have p : Gr R n (PowerSeries.coeff n (g ^ d)) := (pow_mem hg d) n
  have h := Gr_mul hR c p
  rw [Nat.zero_add] at h
  rwa [hq]

lemma gr_expS (h0 : PowerSeries.constantCoeff F = 0) (hF : F ∈ grS hR) : expS F ∈ grS hR :=
  gr_subst (fun d => ⟨_, PowerSeries.coeff_exp d⟩) h0 hF

lemma gr_logS (h1 : PowerSeries.constantCoeff F = 1) (hF : F ∈ grS hR) : logS F ∈ grS hR := by
  refine gr_subst (f := PowerSeries.log _) (fun d => ?_) (by rw [map_sub, map_one, h1, sub_self])
    (sub_mem hF (one_mem _))
  rw [PowerSeries.coeff_log]
  split
  · exact ⟨0, (map_zero _).symm⟩
  · exact ⟨_, rfl⟩

lemma gr_invS (h1 : PowerSeries.constantCoeff F = 1) (hF : F ∈ grS hR) : invS F ∈ grS hR := by
  refine gr_expS ?_ (neg_mem (gr_logS h1 hF))
  rw [map_neg, constantCoeff_logS h1, neg_zero]

lemma gr_atZero (hF : F ∈ grS hR) : atZero F ∈ grS hR := by
  classical
  intro n
  have e : PowerSeries.coeff n (atZero F)
      = MvPolynomial.monomial 0 ((PowerSeries.coeff n F).coeff 0) := by
    rw [atZero, cst, PowerSeries.coeff_map, PowerSeries.coeff_map,
      MvPolynomial.constantCoeff_eq]
    rfl
  rw [e]
  exact Gr_monomial (by simp) ((hF n).mem 0)

lemma gr_nz (hF : F ∈ grS hR) : nz F ∈ grS hR := sub_mem hF (gr_atZero hF)

variable {m m' : (ι →₀ ℕ) → A}

lemma gr_Kop (hm : ∀ β, m β ∈ R β.degree) (hF : F ∈ grS hR) : Kop m F ∈ grS hR := by
  intro n
  rw [coeff_Kop]
  refine Gr_sum _ _ fun x hx => ?_
  have e := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  rw [kr]
  refine Gr_sum _ _ fun β hβ => ?_
  rw [mem_ordI] at hβ
  refine Gr_monomial (by omega) (mul_mem ?_ ((R n).algebraMap_mem _))
  rw [Em_eq_sum]
  refine sum_mem fun γ hγ => ?_
  have g := (hF x.2).mem
  have gd : ∀ γ : ι →₀ ℕ, x.2 < γ.degree → (PowerSeries.coeff x.2 F).coeff γ = 0 := (hF x.2).deg
  have mon : Gr R (x.1 + x.2) (MvPolynomial.monomial β (1 : A) * PowerSeries.coeff x.2 F) :=
    Gr_mul hR (Gr_monomial (by omega) (one_mem _)) (hF x.2)
  rw [e] at mon
  have dg : γ.degree ≤ n := by
    by_contra c
    rw [MvPolynomial.mem_support_iff] at hγ
    exact hγ (mon.deg γ (by omega))
  exact mul_mem (mon.mem γ) (hR dg (hm γ))

lemma gr_Psi (hm : ∀ β, m β ∈ R β.degree) (hm0 : m 0 = 1) (h0 : PowerSeries.constantCoeff F = 0)
    (hF : F ∈ grS hR) : Psi m F ∈ grS hR := by
  refine gr_nz (gr_logS (cc_S hm0 h0) (gr_Kop hm (gr_expS ?_ (neg_mem hF))))
  rw [map_neg, h0, neg_zero]

lemma gr_Wf (hR : Monotone R) (hm : ∀ β, m β ∈ R β.degree) (hm' : ∀ β, m' β ∈ R β.degree)
    (hm0 : m 0 = 1) (hm0' : m' 0 = 1) : Wf m m' ∈ grS (ι := ι) hR := by
  have g := gains_W (ι := ι) hm0 hm0'
  have it : ∀ k, (Psi (ι := ι) m' ∘ Psi m)^[k] 0 ∈ grS hR := by
    intro k
    induction k with
    | zero => exact zero_mem _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have c := g.iterate_const k
      exact gr_Psi hm' hm0' (cc_Psi hm0 c) (gr_Psi hm hm0 c ih)
  intro n
  rw [Wf, fixS, PowerSeries.coeff_mk]
  exact it (n + 1) n

lemma gr_Sf (hR : Monotone R) (hm : ∀ β, m β ∈ R β.degree) (hm' : ∀ β, m' β ∈ R β.degree)
    (hm0 : m 0 = 1) (hm0' : m' 0 = 1) : Sf m m' ∈ grS (ι := ι) hR := by
  refine gr_Kop hm (gr_expS ?_ (neg_mem (gr_Wf hR hm hm' hm0 hm0')))
  rw [map_neg, cc_Wf hm0 hm0', neg_zero]

lemma gr_Em (hR : Monotone R) (hm : ∀ β, m β ∈ R β.degree) {n : ℕ} {p : MvPolynomial ι A}
    (hp : Gr R n p) : Em m p ∈ R n := by
  rw [Em_eq_sum]
  refine sum_mem fun γ hγ => ?_
  have dg : γ.degree ≤ n := by
    by_contra c
    rw [MvPolynomial.mem_support_iff] at hγ
    exact hγ (hp.deg γ (by omega))
  exact mul_mem (hp.mem γ) (hR dg (hm γ))

/-! ### the top-order part -/

/-- the homogeneous part of degree `n` of the coefficient of `b^n` -/
def topS (F : (MvPolynomial ι A)⟦X⟧) : (MvPolynomial ι A)⟦X⟧ :=
  PowerSeries.mk fun n => homogeneousComponent n (PowerSeries.coeff n F)

lemma coeff_topS (F : (MvPolynomial ι A)⟦X⟧) (n : ℕ) (β : ι →₀ ℕ) :
    (PowerSeries.coeff n (topS F)).coeff β
      = if β.degree = n then (PowerSeries.coeff n F).coeff β else 0 := by
  rw [topS, PowerSeries.coeff_mk, MvPolynomial.coeff_homogeneousComponent]

/-- the grading map from power series in `x` to series in `b` -/
def Gm (f : MvPowerSeries ι A) : (MvPolynomial ι A)⟦X⟧ :=
  PowerSeries.mk fun n => ∑ β ∈ ordI ι n, MvPolynomial.monomial β (MvPowerSeries.coeff β f)

lemma coeff_Gm (f : MvPowerSeries ι A) (n : ℕ) (β : ι →₀ ℕ) :
    (PowerSeries.coeff n (Gm f)).coeff β
      = if β.degree = n then MvPowerSeries.coeff β f else 0 := by
  classical
  rw [Gm, PowerSeries.coeff_mk, coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq (ordI ι n) β]
  simp only [mem_ordI]

lemma Gm_one : Gm (1 : MvPowerSeries ι A) = 1 := by
  classical
  refine PowerSeries.ext fun n => MvPolynomial.ext _ _ fun β => ?_
  rw [coeff_Gm, MvPowerSeries.coeff_one, PowerSeries.coeff_one]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [ite_eq_left rfl]
    change _ = (MvPolynomial.monomial 0 (1 : A)).coeff β
    rw [MvPolynomial.coeff_monomial]
    rcases eq_or_ne β 0 with rfl | hb
    · simp
    · simp [hb, Ne.symm hb, Finsupp.degree_eq_zero_iff]
  · rw [ite_eq_right hn]
    change _ = (0 : A)
    split
    · rw [ite_eq_right]
      rintro rfl
      exact hn (by simp_all)
    · rfl

lemma Gm_mul (f g : MvPowerSeries ι A) : Gm (f * g) = Gm f * Gm g := by
  classical
  refine PowerSeries.ext fun n => MvPolynomial.ext _ _ fun β => ?_
  rw [coeff_Gm, PowerSeries.coeff_mul, coeff_sum]
  simp only [MvPolynomial.coeff_mul, coeff_Gm]
  rw [Finset.sum_comm]
  split
  · rename_i h
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun y hy => ?_
    have e := Finset.HasAntidiagonal.mem_antidiagonal.1 hy
    have d : y.1.degree + y.2.degree = n := by rw [← map_add, e, h]
    rw [Finset.sum_eq_single (y.1.degree, y.2.degree)]
    · rw [ite_eq_left rfl, ite_eq_left rfl]
    · intro x _ ne
      by_cases h1 : y.1.degree = x.1
      · have h2 : ¬y.2.degree = x.2 := fun h2 => ne (Prod.ext h1.symm h2.symm)
        rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    · exact fun c => absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 d) c
  · rename_i h
    refine (Finset.sum_eq_zero fun y hy => Finset.sum_eq_zero fun x hx => ?_).symm
    have e := Finset.HasAntidiagonal.mem_antidiagonal.1 hy
    have ex := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    have d : y.1.degree + y.2.degree = β.degree := by rw [← map_add, e]
    by_cases h1 : y.1.degree = x.1
    · have h2 : ¬y.2.degree = x.2 := fun h2 => h (by omega)
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

lemma topS_one : topS (1 : (MvPolynomial ι A)⟦X⟧) = 1 := by
  classical
  refine PowerSeries.ext fun n => MvPolynomial.ext _ _ fun β => ?_
  rw [coeff_topS, PowerSeries.coeff_one]
  split
  · rfl
  · rename_i h
    split
    · rename_i hn
      change _ = (MvPolynomial.monomial 0 (1 : A)).coeff β
      rw [MvPolynomial.coeff_monomial, ite_eq_right]
      rintro rfl
      exact h (by simp [hn])
    · rfl

lemma topS_mul (hF : F ∈ grS hR) (hG : G ∈ grS hR) : topS (F * G) = topS F * topS G := by
  classical
  refine PowerSeries.ext fun n => MvPolynomial.ext _ _ fun β => ?_
  rw [coeff_topS, PowerSeries.coeff_mul, PowerSeries.coeff_mul, coeff_sum, coeff_sum]
  have key : ∀ x ∈ antidiagonal n, (PowerSeries.coeff x.1 (topS F)
      * PowerSeries.coeff x.2 (topS G)).coeff β
      = if β.degree = n then (PowerSeries.coeff x.1 F * PowerSeries.coeff x.2 G).coeff β
        else 0 := by
    intro x hx
    have ex := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    simp only [coeff_topS]
    split
    · rename_i h
      refine Finset.sum_congr rfl fun y hy => ?_
      have e := Finset.HasAntidiagonal.mem_antidiagonal.1 hy
      have d : y.1.degree + y.2.degree = n := by rw [← map_add, e, h]
      by_cases h1 : y.1.degree = x.1
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1, zero_mul]
        rcases Nat.lt_or_ge y.1.degree x.1 with c | c
        · rw [(hG x.2).deg y.2 (by omega), mul_zero]
        · rw [(hF x.1).deg y.1 (by omega), zero_mul]
    · rename_i h
      refine Finset.sum_eq_zero fun y hy => ?_
      have e := Finset.HasAntidiagonal.mem_antidiagonal.1 hy
      have d : y.1.degree + y.2.degree = β.degree := by rw [← map_add, e]
      by_cases h1 : y.1.degree = x.1
      · have h2 : ¬y.2.degree = x.2 := fun h2 => h (by omega)
        rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  rw [Finset.sum_congr rfl key]
  split
  · rfl
  · rw [Finset.sum_const_zero]

/-- the series `x^β m β / β!` -/
def gser (m : (ι →₀ ℕ) → A) : MvPowerSeries ι A := fun β => m β * algebraMap ℚ A (ifact β)

/-- its inverse -/
def hser (m : (ι →₀ ℕ) → A) : MvPowerSeries ι A := MvPowerSeries.invOfUnit (gser m) 1

lemma gser_mul_hser (hm0 : m 0 = 1) : gser m * hser m = 1 := by
  refine MvPowerSeries.mul_invOfUnit _ _ ?_
  change m 0 * algebraMap ℚ A (ifact 0) = 1
  rw [hm0, one_mul]
  simp [ifact]

lemma topS_Sf (hR : Monotone R) (hm : ∀ β, m β ∈ R β.degree) (hm' : ∀ β, m' β ∈ R β.degree)
    (hm0 : m 0 = 1) (hm0' : m' 0 = 1) : topS (Sf m m') = Gm (gser (ι := ι) m) := by
  classical
  set E := expS (-Wf (ι := ι) m m') with hE
  have c : PowerSeries.constantCoeff (-Wf (ι := ι) m m') = 0 := by
    rw [map_neg, cc_Wf hm0 hm0', neg_zero]
  have gE : E ∈ grS hR := gr_expS c (neg_mem (gr_Wf hR hm hm' hm0 hm0'))
  have E0 : PowerSeries.coeff 0 E = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hE, constantCoeff_expS c]
  refine PowerSeries.ext fun n => MvPolynomial.ext _ _ fun β => ?_
  rw [coeff_topS, coeff_Gm]
  split
  · rename_i h
    rw [Sf, ← hE, coeff_Kop, coeff_sum, Finset.sum_eq_single (n, 0)]
    · rw [E0, kr, coeff_sum]
      simp only [MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq (ordI ι n) β, ite_eq_left (mem_ordI.2 h), mul_one, Em_monomial,
        one_mul]
      rfl
    · intro x hx ne
      have e := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      have lt : x.1 ≠ n := fun c => ne (Prod.ext c (by change x.2 = 0; omega))
      rw [kr, coeff_sum]
      refine Finset.sum_eq_zero fun γ hγ => ?_
      rw [mem_ordI] at hγ
      rw [MvPolynomial.coeff_monomial, ite_eq_right]
      rintro rfl
      omega
    · exact fun c => absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero n)) c
  · rfl

/-- the top part of `S⁻¹` is the inverse of the moment series -/
lemma topS_invS (hR : Monotone R) (hm : ∀ β, m β ∈ R β.degree) (hm' : ∀ β, m' β ∈ R β.degree)
    (hm0 : m 0 = 1) (hm0' : m' 0 = 1) : topS (invS (Sf m m')) = Gm (hser (ι := ι) m) := by
  have c := cc_Sf (ι := ι) hm0 hm0'
  have gS : Sf m m' ∈ grS (ι := ι) hR := gr_Sf hR hm hm' hm0 hm0'
  have h1 : Gm (gser (ι := ι) m) * topS (invS (Sf m m')) = 1 := by
    rw [← topS_Sf hR hm hm' hm0 hm0', ← topS_mul gS (gr_invS c gS), mul_invS c, topS_one]
  have h2 : Gm (gser (ι := ι) m) * Gm (hser m) = 1 := by
    rw [← Gm_mul, gser_mul_hser hm0, Gm_one]
  calc topS (invS (Sf m m'))
      = topS (invS (Sf m m')) * (Gm (gser m) * Gm (hser m)) := by rw [h2, mul_one]
    _ = Gm (hser m) := by rw [← mul_assoc, mul_comm (topS _), h1, one_mul]

/-- `A_α(x)` -/
def Apoly (m : (ι →₀ ℕ) → A) (α : ι →₀ ℕ) : MvPolynomial ι A := by
  classical
  exact ∑ x ∈ antidiagonal α,
    MvPolynomial.monomial x.1 (algebraMap ℚ A (ifact x.1) * MvPowerSeries.coeff x.2 (hser m))

lemma coeff_Apoly (m : (ι →₀ ℕ) → A) (α δ : ι →₀ ℕ) :
    (Apoly m α).coeff δ = if δ ≤ α then
      algebraMap ℚ A (ifact δ) * MvPowerSeries.coeff (α - δ) (hser m) else 0 := by
  classical
  rw [Apoly, coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  split
  · rename_i h
    rw [Finset.sum_eq_single (δ, α - δ)]
    · rw [ite_eq_left rfl]
    · intro x hx ne
      rw [ite_eq_right]
      intro c
      have e := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      refine ne (Prod.ext c.symm ?_)
      change x.2 = α - δ
      rw [← e, ← c, add_tsub_cancel_left]
    · exact fun c => absurd (Finset.HasAntidiagonal.mem_antidiagonal.2
        (add_tsub_cancel_of_le h)) c
  · rename_i h
    refine Finset.sum_eq_zero fun x hx => ite_eq_right ?_
    rintro rfl
    exact h (le_of_le_of_eq le_self_add (Finset.HasAntidiagonal.mem_antidiagonal.1 hx))

/-- `Σ_{|α| = n} m'_α (A_α(x) - A_α(0))` -/
def topPoly (m m' : (ι →₀ ℕ) → A) (n : ℕ) : MvPolynomial ι A :=
  ∑ α ∈ ordI ι n, MvPolynomial.C (m' α) *
    (Apoly m α - MvPolynomial.C ((Apoly m α).coeff 0))

lemma coeff_topPoly (m m' : (ι →₀ ℕ) → A) (n : ℕ) (δ : ι →₀ ℕ) :
    (topPoly m m' n).coeff δ = if δ = 0 then 0 else
      ∑ α ∈ ordI ι n, m' α * (Apoly m α).coeff δ := by
  classical
  rw [topPoly, coeff_sum]
  have e : ∀ α, (MvPolynomial.C (m' α)
      * (Apoly m α - MvPolynomial.C ((Apoly m α).coeff 0))).coeff δ
      = if δ = 0 then 0 else m' α * (Apoly m α).coeff δ := by
    intro α
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sub, MvPolynomial.coeff_C]
    by_cases h : δ = 0
    · simp [h]
    · simp [h, Ne.symm h]
  simp only [e]
  split
  · rw [Finset.sum_const_zero]
  · rfl

/-- **the top order**: modulo lower moments, `w_n = Σ_{|α| = n} m'_α (A_α(x) - A_α(0))` -/
lemma Wf_top (hR : Monotone R) (hm : ∀ β, m β ∈ R β.degree) (hm' : ∀ β, m' β ∈ R β.degree)
    (hm0 : m 0 = 1) (hm0' : m' 0 = 1) {n : ℕ} (hn : 1 ≤ n) (δ : ι →₀ ℕ) :
    (PowerSeries.coeff n (Wf m m') - topPoly m m' n).coeff δ ∈ R (n - 1) := by
  classical
  have cS := cc_Sf (ι := ι) hm0 hm0'
  have cU := cc_Uf (ι := ι) hm0 hm0'
  have gS : Sf m m' ∈ grS (ι := ι) hR := gr_Sf hR hm hm' hm0 hm0'
  have gI := gr_invS cS gS
  have gU : Uf m m' ∈ grS (ι := ι) hR := gr_Kop hm' gI
  obtain ⟨U0, WU⟩ := Wf_log (ι := ι) hm0 hm0'
  set U := Uf (ι := ι) m m' with hU
  set I := invS (Sf (ι := ι) m m') with hI
  -- `w_n` agrees with `U_n` up to lower moments
  have low : ∀ β, (PowerSeries.coeff n (logS U) - PowerSeries.coeff n U).coeff β ∈ R (n - 1) := by
    intro β
    set g := U - 1 with hg
    have g0 : PowerSeries.constantCoeff g = 0 := by rw [hg, map_sub, cU, map_one, sub_self]
    have gg : g ∈ grS hR := sub_mem gU (one_mem _)
    have gi : ∀ j, j ≤ n - 1 → ∀ γ, (PowerSeries.coeff j g).coeff γ ∈ R (n - 1) :=
      fun j hj γ => hR hj ((gg j).mem γ)
    -- coefficients of `g^d` of index below `n`, and of index `n` when `d ≥ 2`
    have lowpow : ∀ d j, j < n → ∀ γ, (PowerSeries.coeff j (g ^ d)).coeff γ ∈ R (n - 1) :=
      fun d j hj γ => hR (by omega : j ≤ n - 1) ((pow_mem gg d j).mem γ)
    have hi : ∀ d, 2 ≤ d → ∀ γ, (PowerSeries.coeff n (g ^ d)).coeff γ ∈ R (n - 1) := by
      intro d hd γ
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      rw [pow_succ, PowerSeries.coeff_mul, coeff_sum]
      refine sum_mem fun x hx => ?_
      have ex := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      rcases Nat.eq_zero_or_pos x.2 with h2 | h2
      · rw [h2, PowerSeries.coeff_zero_eq_constantCoeff_apply g, g0, mul_zero]
        exact zero_mem _
      rcases Nat.eq_zero_or_pos x.1 with h1 | h1
      · have : PowerSeries.coeff x.1 (g ^ e) = 0 := by
          rw [h1, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, g0,
            zero_pow (by omega)]
        rw [this, zero_mul]
        exact zero_mem _
      rw [MvPolynomial.coeff_mul]
      exact sum_mem fun y _ => mul_mem (lowpow e x.1 (by omega) _) (gi x.2 (by omega) _)
    have e : PowerSeries.coeff n (logS U) - PowerSeries.coeff n U
        = ∑ d ∈ Finset.Ico 2 (n + 1),
          PowerSeries.coeff d (PowerSeries.log (MvPolynomial ι A)) * PowerSeries.coeff n (g ^ d) := by
      rw [logS, PowerSeries.logOf_eq, ← hg, coeff_subst_range g0]
      rw [← Finset.sum_range_add_sum_Ico _ (show 2 ≤ n + 1 by omega)]
      have z : PowerSeries.coeff 0 (PowerSeries.log (MvPolynomial ι A)) = 0 := by
        rw [PowerSeries.coeff_log, ite_eq_left rfl]
      have o : PowerSeries.coeff n g = PowerSeries.coeff n U := by
        rw [hg, map_sub, PowerSeries.coeff_one, ite_eq_right (by omega), sub_zero]
      rw [Finset.sum_range_succ, Finset.sum_range_one, z, zero_mul, zero_add,
        PowerSeries.coeff_one_log, one_mul, pow_one, o]
      abel
    rw [e, coeff_sum]
    refine sum_mem fun d hd => ?_
    rw [Finset.mem_Ico] at hd
    have c : Gr (ι := ι) R 0 (PowerSeries.coeff d (PowerSeries.log (MvPolynomial ι A))) := by
      rw [PowerSeries.coeff_log, ite_eq_right (by omega)]
      exact Gr_monomial (β := 0) (by simp) ((R 0).algebraMap_mem _)
    rw [MvPolynomial.coeff_mul]
    exact sum_mem fun y _ => mul_mem (hR (Nat.zero_le _) (c.mem _)) (hi d hd.1 _)
  -- `U_n`
  have Un : PowerSeries.coeff n U = ∑ x ∈ antidiagonal n, kr m' x.1 (PowerSeries.coeff x.2 I) := by
    rw [hU, Uf, coeff_Kop]
  have U00 : (PowerSeries.coeff n U).coeff 0 = 0 := by
    have h := congrArg (fun F => (PowerSeries.coeff n F).coeff 0) U0
    have e : PowerSeries.coeff n (atZero U)
        = MvPolynomial.monomial 0 ((PowerSeries.coeff n U).coeff 0) := by
      rw [atZero, cst, PowerSeries.coeff_map, PowerSeries.coeff_map,
        MvPolynomial.constantCoeff_eq]
      rfl
    simp only [e, MvPolynomial.coeff_monomial, ite_true] at h
    rw [h, PowerSeries.coeff_one, ite_eq_right (by omega)]
    rfl
  have coeffU : ∀ β, (PowerSeries.coeff n U).coeff β
      = if β.degree ∈ Finset.Icc 1 n then
          Em m' (MvPolynomial.monomial β 1 * PowerSeries.coeff (n - β.degree) I)
            * algebraMap ℚ A (ifact β)
        else (PowerSeries.coeff n U).coeff β := by
    intro β
    split
    · rename_i h
      rw [Finset.mem_Icc] at h
      rw [Un, coeff_sum, Finset.sum_eq_single (β.degree, n - β.degree)]
      · rw [kr, coeff_sum]
        simp only [MvPolynomial.coeff_monomial]
        rw [Finset.sum_ite_eq (ordI ι β.degree) β, ite_eq_left (mem_ordI.2 rfl)]
      · intro x hx ne
        have e := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
        rw [kr, coeff_sum]
        refine Finset.sum_eq_zero fun γ hγ => ?_
        rw [mem_ordI] at hγ
        rw [MvPolynomial.coeff_monomial, ite_eq_right]
        intro c
        rw [← c] at hγ
        exact ne (Prod.ext hγ.symm (by change x.2 = n - β.degree; omega))
      · refine fun c => absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 ?_) c
        change β.degree + (n - β.degree) = n
        omega
    · rfl
  have zeroU : ∀ β : ι →₀ ℕ, β.degree ∉ Finset.Icc 1 n → (PowerSeries.coeff n U).coeff β = 0 := by
    intro β h
    rw [Finset.mem_Icc] at h
    rcases Nat.eq_zero_or_pos β.degree with c | c
    · rw [Finsupp.degree_eq_zero_iff] at c
      rw [c, U00]
    · exact (gU n).deg β (by omega)
  have topU : ∀ β, (PowerSeries.coeff n U).coeff β - (topPoly m m' n).coeff β ∈ R (n - 1) := by
    intro β
    rcases eq_or_ne β 0 with rfl | hb
    · rw [U00, coeff_topPoly, ite_eq_left rfl, sub_zero]
      exact zero_mem _
    have deg1 : 1 ≤ β.degree :=
      Nat.one_le_iff_ne_zero.2 fun c => hb ((Finsupp.degree_eq_zero_iff β).1 c)
    rw [coeff_topPoly, ite_eq_right hb]
    by_cases hbn : β.degree ≤ n
    swap
    · have z : ∑ α ∈ ordI ι n, m' α * (Apoly m α).coeff β = 0 := by
        refine Finset.sum_eq_zero fun α hα => ?_
        rw [mem_ordI] at hα
        rw [coeff_Apoly, ite_eq_right, mul_zero]
        intro c
        exact hbn (hα ▸ Finsupp.degree_mono c)
      rw [z, zeroU β (by rw [Finset.mem_Icc]; omega), sub_zero]
      exact zero_mem _
    -- reindex the top sum by `γ = α - β`
    set l := n - β.degree with hl
    have top : ∑ α ∈ ordI ι n, m' α * (Apoly m α).coeff β
        = ∑ γ ∈ ordI ι l, m' (β + γ) * (algebraMap ℚ A (ifact β)
            * MvPowerSeries.coeff γ (hser m)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (ordI ι n) (fun α => β ≤ α)]
      have z : ∑ α ∈ (ordI ι n).filter (fun α => ¬β ≤ α), m' α * (Apoly m α).coeff β = 0 := by
        refine Finset.sum_eq_zero fun α hα => ?_
        rw [Finset.mem_filter] at hα
        rw [coeff_Apoly, ite_eq_right hα.2, mul_zero]
      rw [z, add_zero]
      refine Finset.sum_nbij' (fun α => α - β) (fun γ => β + γ) ?_ ?_ ?_ ?_ ?_
      · intro α hα
        rw [Finset.mem_filter, mem_ordI] at hα
        rw [mem_ordI]
        have h := congrArg Finsupp.degree (add_tsub_cancel_of_le hα.2)
        rw [map_add] at h
        omega
      · intro γ hγ
        rw [mem_ordI] at hγ
        rw [Finset.mem_filter, mem_ordI, map_add]
        exact ⟨by omega, le_self_add⟩
      · intro α hα
        rw [Finset.mem_filter] at hα
        exact add_tsub_cancel_of_le hα.2
      · intro γ _
        exact add_tsub_cancel_left β γ
      · intro α hα
        rw [Finset.mem_filter] at hα
        rw [coeff_Apoly, ite_eq_left hα.2, add_tsub_cancel_of_le hα.2]
    have Il : PowerSeries.coeff l I ∈ Set.univ := Set.mem_univ _
    have gIl := gI l
    have topI : ∀ γ : ι →₀ ℕ, γ.degree = l →
        (PowerSeries.coeff l I).coeff γ = MvPowerSeries.coeff γ (hser m) := by
      intro γ hγ
      have h := congrArg (fun F => (PowerSeries.coeff l F).coeff γ)
        (topS_invS hR hm hm' hm0 hm0')
      simp only [coeff_topS, coeff_Gm, ite_eq_left hγ] at h
      exact h
    have lt : l ≤ n - 1 := by omega
    -- expand the expectation
    have exp : Em m' (MvPolynomial.monomial β 1 * PowerSeries.coeff l I)
        - ∑ γ ∈ ordI ι l, m' (β + γ) * MvPowerSeries.coeff γ (hser m) ∈ R (n - 1) := by
      set p := PowerSeries.coeff l I with hp
      have split : p = ∑ γ ∈ ordI ι l, MvPolynomial.monomial γ (p.coeff γ)
          + ∑ γ ∈ p.support.filter (fun γ => γ.degree < l),
              MvPolynomial.monomial γ (p.coeff γ) := by
        refine MvPolynomial.ext _ _ fun δ => ?_
        rw [AddMonoidAlgebra.coeff_add, add_apply, coeff_sum, coeff_sum]
        simp only [MvPolynomial.coeff_monomial]
        rw [Finset.sum_ite_eq (ordI ι l) δ, Finset.sum_ite_eq (p.support.filter _) δ]
        simp only [mem_ordI, Finset.mem_filter, MvPolynomial.mem_support_iff]
        rcases lt_trichotomy δ.degree l with c | c | c
        · rw [ite_eq_right (by omega), zero_add]
          by_cases h0 : p.coeff δ = 0
          · rw [ite_eq_right (fun h => h.1 h0), h0]
          · rw [ite_eq_left ⟨h0, c⟩]
        · rw [ite_eq_left c, ite_eq_right (fun h => by omega), add_zero]
        · rw [ite_eq_right (by omega), ite_eq_right (fun h => by omega), add_zero,
            gIl.deg δ c]
      have mon : ∀ (γ : ι →₀ ℕ) (c : A), Em m' (MvPolynomial.monomial β 1
          * MvPolynomial.monomial γ c) = c * m' (β + γ) := by
        intro γ c
        rw [MvPolynomial.monomial_mul_monomial, one_mul, Em_monomial]
      have e : Em m' (MvPolynomial.monomial β 1 * p)
          = ∑ γ ∈ ordI ι l, p.coeff γ * m' (β + γ)
            + ∑ γ ∈ p.support.filter (fun γ => γ.degree < l), p.coeff γ * m' (β + γ) := by
        conv_lhs => rw [split]
        rw [mul_add, map_add, Finset.mul_sum, Finset.mul_sum, map_sum, map_sum]
        simp only [mon]
      have e' : ∑ γ ∈ ordI ι l, p.coeff γ * m' (β + γ)
          = ∑ γ ∈ ordI ι l, m' (β + γ) * MvPowerSeries.coeff γ (hser m) := by
        refine Finset.sum_congr rfl fun γ hγ => ?_
        rw [topI γ (mem_ordI.1 hγ), mul_comm]
      rw [e, e', add_sub_cancel_left]
      refine sum_mem fun γ hγ => ?_
      rw [Finset.mem_filter] at hγ
      refine mul_mem (hR lt (gIl.mem γ)) (hR ?_ (hm' _))
      rw [map_add]
      omega
    rw [coeffU β, ite_eq_left (Finset.mem_Icc.2 ⟨deg1, hbn⟩), top, ← hl]
    have e : ∑ γ ∈ ordI ι l, m' (β + γ) * (algebraMap ℚ A (ifact β)
          * MvPowerSeries.coeff γ (hser m))
        = (∑ γ ∈ ordI ι l, m' (β + γ) * MvPowerSeries.coeff γ (hser m))
          * algebraMap ℚ A (ifact β) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun γ _ => by ring
    rw [e, ← sub_mul]
    exact mul_mem exp ((R (n - 1)).algebraMap_mem _)
  have W : PowerSeries.coeff n (Wf m m') = PowerSeries.coeff n (logS U) := by rw [← WU]
  rw [W]
  have h1 := low δ
  have h2 := topU δ
  have := add_mem h1 h2
  rw [MvPolynomial.coeff_sub] at h1 ⊢
  rw [MvPolynomial.coeff_sub] at this
  convert this using 1
  abel

end SGF.Fml
