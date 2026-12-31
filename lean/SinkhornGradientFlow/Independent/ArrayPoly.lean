module

public import SinkhornGradientFlow.Independent.ArrayKernel
public import SinkhornGradientFlow.DefsB.Rest4
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Data.Nat.Choose.Multinomial

/-! # Lemma `ng:lem:code-array` (line 15969), step 7: the Taylor polynomials of the self-scaled kernel

`d_k(t,z;y)`, the part of `K_t` of degree `k` in `y`, defined by `Σ_{m≤k} h_m d_{k-m} = (z·y)^k/k!` where
`h_m` is the degree-`m` part of `G_t`. -/

@[expose] public section

open Set Filter Topology MvPolynomial Finset
open scoped ContDiff RealInnerProductSpace Nat

noncomputable section

namespace SGF.CodeArr

variable {ι : Type} [Fintype ι] {n : ℕ}

/-- the linear form `y ↦ u·y` -/
def lin (u : EuclideanSpace ℝ ι) : MvPolynomial ι ℝ := ∑ i, C (u i) * X i

/-- the degree-`m` part of `G_t` -/
def hm (s : ℝ → Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ ι) (t : ℝ) (m : ℕ) : MvPolynomial ι ℝ :=
  ∑ j, C (s t j / m !) * lin (x j) ^ m

/-- `G_t(0)` -/
def h0 (s : ℝ → Fin n → ℝ) (t : ℝ) : ℝ := ∑ j, s t j

/-- the degree-`k` part of `K_t(z,·)` -/
def dk (s : ℝ → Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ ι) (p : ℝ × EuclideanSpace ℝ ι) :
    ℕ → MvPolynomial ι ℝ
  | k => C (h0 s p.1)⁻¹ * (C (k ! : ℝ)⁻¹ * lin p.2 ^ k
      - ∑ m : Fin k, hm s x p.1 (m + 1) * dk s x p (k - (m + 1)))
  termination_by k => k
  decreasing_by omega

variable (s : ℝ → Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ ι) (p : ℝ × EuclideanSpace ℝ ι)

lemma dk_eq (k : ℕ) : dk s x p k = C (h0 s p.1)⁻¹ * (C (k ! : ℝ)⁻¹ * lin p.2 ^ k
    - ∑ m ∈ range k, hm s x p.1 (m + 1) * dk s x p (k - (m + 1))) := by
  have := Fin.sum_univ_eq_sum_range (fun m => hm s x p.1 (m + 1) * dk s x p (k - (m + 1))) k
  rw [dk]
  exact congrArg (fun z => C (h0 s p.1)⁻¹ * (C (k ! : ℝ)⁻¹ * lin p.2 ^ k - z)) this

lemma hm_zero (t : ℝ) : hm s x t 0 = C (h0 s t) := by
  simp [hm, h0, map_sum]

lemma conv_identity (h : h0 s p.1 ≠ 0) (k : ℕ) :
    ∑ m ∈ range (k + 1), hm s x p.1 m * dk s x p (k - m) = C (k ! : ℝ)⁻¹ * lin p.2 ^ k := by
  rw [sum_range_succ', hm_zero, Nat.sub_zero, dk_eq s x p k, ← mul_assoc, ← C_mul,
    mul_inv_cancel₀ h, C_1, one_mul]
  ring

lemma lin_homogeneous (u : EuclideanSpace ℝ ι) : (lin u).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => by
    simpa using (isHomogeneous_C _ (u i)).mul (isHomogeneous_X ℝ i)

lemma hm_homogeneous (t : ℝ) (m : ℕ) : (hm s x t m).IsHomogeneous m :=
  IsHomogeneous.sum _ _ _ fun j _ => by
    simpa using (isHomogeneous_C _ (s t j / m !)).mul ((lin_homogeneous (x j)).pow m)

lemma dk_homogeneous (k : ℕ) : (dk s x p k).IsHomogeneous k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [dk_eq]
    have a : (C (k ! : ℝ)⁻¹ * lin p.2 ^ k).IsHomogeneous k := by
      simpa using (isHomogeneous_C _ (k ! : ℝ)⁻¹).mul ((lin_homogeneous p.2).pow k)
    have b : (∑ m ∈ range k, hm s x p.1 (m + 1) * dk s x p (k - (m + 1))).IsHomogeneous k :=
      IsHomogeneous.sum _ _ _ fun m hm' => by
        have mk : m < k := mem_range.1 hm'
        have := (hm_homogeneous s x p.1 (m + 1)).mul (ih (k - (m + 1)) (by omega))
        rwa [show m + 1 + (k - (m + 1)) = k by omega] at this
    have := (isHomogeneous_C ι (h0 s p.1)⁻¹).mul (Submodule.sub_mem (homogeneousSubmodule ι ℝ k) a b)
    rwa [zero_add] at this

/-! ### smooth coefficients -/

/-- every coefficient depends smoothly on the parameter -/
def Smco {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (U : Set P) (f : P → MvPolynomial ι ℝ) : Prop :=
  ∀ α : ι →₀ ℕ, ContDiffOn ℝ ∞ (fun p => (f p).coeff α) U

section smco

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} {f g : P → MvPolynomial ι ℝ}

lemma Smco.C {c : P → ℝ} (h : ContDiffOn ℝ ∞ c U) : Smco (ι := ι) U fun p => MvPolynomial.C (c p) := by
  classical
  intro α
  simp only [coeff_C]
  split_ifs
  exacts [h, contDiffOn_const]

lemma Smco.const (a : MvPolynomial ι ℝ) : Smco U fun _ : P => a := by
  intro α; exact contDiffOn_const

lemma Smco.add (hf : Smco U f) (hg : Smco U g) : Smco U fun p => f p + g p := fun α => by
  simpa using (hf α).add (hg α)

lemma Smco.sub (hf : Smco U f) (hg : Smco U g) : Smco U fun p => f p - g p := fun α => by
  simpa using (hf α).sub (hg α)

lemma Smco.mul (hf : Smco U f) (hg : Smco U g) : Smco U fun p => f p * g p := fun α => by
  classical
  simp only [coeff_mul]
  exact ContDiffOn.sum fun a _ => (hf a.1).mul (hg a.2)

lemma Smco.sum {κ : Type} (s : Finset κ) {f : κ → P → MvPolynomial ι ℝ} (h : ∀ i ∈ s, Smco U (f i)) :
    Smco U fun p => ∑ i ∈ s, f i p := fun α => by
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  exact ContDiffOn.sum fun i hi => h i hi α

lemma Smco.pow (hf : Smco U f) (k : ℕ) : Smco U fun p => f p ^ k := by
  induction k with
  | zero => simpa using Smco.const (P := P) (U := U) (1 : MvPolynomial ι ℝ)
  | succ k ih => simpa only [pow_succ] using ih.mul hf

end smco

lemma smco_lin : Smco (ι := ι) (univ : Set (EuclideanSpace ℝ ι)) lin :=
  Smco.sum _ fun i _ => Smco.mul (Smco.C (by fun_prop)) (Smco.const _)

variable {s x} {τ : ℝ}

lemma smco_dk (S : Scal s τ) (k : ℕ) : Smco (dom (ι := ι) τ) fun p => dk s x p k := by
  have := S.ne
  have sj : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ ι => s p.1 j) (dom τ) := fun j =>
    ((contDiffOn_pi.1 S.smooth) j).comp contDiffOn_fst fun p hp => hp.1
  have z : Smco (dom (ι := ι) τ) fun p => lin p.2 := fun α =>
    (smco_lin α).comp contDiffOn_snd fun _ _ => mem_univ _
  have inv : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ ι => (h0 s p.1)⁻¹) (dom τ) := by
    refine ContDiffOn.inv (ContDiffOn.sum fun j _ => sj j) fun p hp => ?_
    exact (sum_pos (fun j _ => S.pos _ hp.1 j) univ_nonempty).ne'
  have H : ∀ m, Smco (dom (ι := ι) τ) fun p => hm s x p.1 m := fun m =>
    Smco.sum _ fun j _ => Smco.mul (Smco.C ((sj j).div_const _)) (Smco.const _)
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have e : (fun p => dk s x p k) = fun p : ℝ × EuclideanSpace ℝ ι =>
        C (h0 s p.1)⁻¹ * (C (k ! : ℝ)⁻¹ * lin p.2 ^ k
          - ∑ m ∈ range k, hm s x p.1 (m + 1) * dk s x p (k - (m + 1))) := funext fun p => dk_eq s x p k
    rw [e]
    refine Smco.mul (Smco.C inv) (Smco.sub (Smco.mul (Smco.const _) (z.pow k)) (Smco.sum _ fun m hm' => ?_))
    have mk : m < k := mem_range.1 hm'
    exact (H (m + 1)).mul (ih _ (by omega))

/-! ### evaluation -/

/-- the value of a polynomial at a point -/
def ev (P : MvPolynomial ι ℝ) (y : EuclideanSpace ℝ ι) : ℝ := MvPolynomial.eval (fun i => y i) P

lemma ev_lin (u y : EuclideanSpace ℝ ι) : ev (lin u) y = ⟪u, y⟫ := by
  simp [ev, lin, PiLp.inner_apply, mul_comm]

lemma ev_hm (t : ℝ) (m : ℕ) (y : EuclideanSpace ℝ ι) :
    ev (hm s x t m) y = ∑ j, s t j / m ! * ⟪x j, y⟫ ^ m := by
  simp only [ev, hm, map_sum, map_mul, map_pow, eval_C]
  exact sum_congr rfl fun j _ => by rw [← ev_lin]; rfl

lemma ev_conv (h : h0 s p.1 ≠ 0) (k : ℕ) (y : EuclideanSpace ℝ ι) :
    ∑ m ∈ range (k + 1), ev (hm s x p.1 m) y * ev (dk s x p (k - m)) y = ⟪p.2, y⟫ ^ k / k ! := by
  have := congrArg (fun P => ev P y) (conv_identity s x p h k)
  simp only [ev, map_sum, map_mul, map_pow, eval_C] at this ⊢
  rw [this, inv_mul_eq_div, ← ev_lin p.2 y, ev]

/-- the multi-indices of degree `k` -/
def degs (ι : Type) [Fintype ι] (k : ℕ) : Finset (ι →₀ ℕ) := by
  classical exact (univ : Finset ι).finsuppAntidiag k

lemma mem_degs {k : ℕ} {α : ι →₀ ℕ} : α ∈ degs ι k ↔ α.degree = k := by
  classical
  have : α.degree = ∑ i, α i := Finsupp.degree_eq_sum α
  simp [degs, mem_finsuppAntidiag, this]

lemma ev_homogeneous {P : MvPolynomial ι ℝ} {k : ℕ} (h : P.IsHomogeneous k) (y : EuclideanSpace ℝ ι) :
    ev P y = ∑ α ∈ degs ι k, P.coeff α * monomialAt α y := by
  classical
  have sub : P.support ⊆ degs ι k := fun α hα => by
    rw [mem_degs, Finsupp.degree_eq_weight_one]
    exact h (mem_support_iff.1 hα)
  rw [ev, eval_eq']
  exact sum_subset sub fun α _ hα => by rw [notMem_support_iff.1 hα, zero_mul]

lemma abs_monomialAt_le (α : ι →₀ ℕ) (y : EuclideanSpace ℝ ι) : |monomialAt α y| ≤ ‖y‖ ^ α.degree := by
  rw [monomialAt, abs_prod, Finsupp.degree_eq_sum, ← prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le y i) _

lemma abs_ev_le {P : MvPolynomial ι ℝ} {k : ℕ} (h : P.IsHomogeneous k) (y : EuclideanSpace ℝ ι) :
    |ev P y| ≤ (∑ α ∈ degs ι k, |P.coeff α|) * ‖y‖ ^ k := by
  rw [ev_homogeneous h, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun α hα => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have := abs_monomialAt_le α y
  rwa [mem_degs.1 hα] at this

/-! ### the remainder -/

lemma exp_tail (u : ℝ) (N : ℕ) : |Real.exp u - ∑ m ∈ range N, u ^ m / m !| ≤ |u| ^ N * Real.exp |u| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (u : ℂ) N
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  have e : Complex.exp (u : ℂ) - ∑ m ∈ range N, (u : ℂ) ^ m / m !
      = ((Real.exp u - ∑ m ∈ range N, u ^ m / m ! : ℝ) : ℂ) := by
    push_cast; ring
  rwa [e, Complex.norm_real, Real.norm_eq_abs] at h

/-- `e^{t b} - H(t) T(t)` written through exponential tails -/
lemma remainder_identity {κ : Type} [Fintype κ] (σ a : κ → ℝ) (δ h : ℕ → ℝ) (t b : ℝ) (N : ℕ)
    (hh : ∀ m, h m = ∑ j, σ j / m ! * a j ^ m)
    (conv : ∀ k, ∑ m ∈ range (k + 1), h m * δ (k - m) = b ^ k / k !) :
    Real.exp (t * b) - (∑ j, σ j * Real.exp (t * a j)) * ∑ k ∈ range (N + 1), δ k * t ^ k
      = (Real.exp (t * b) - ∑ k ∈ range (N + 1), (t * b) ^ k / k !)
        - ∑ k ∈ range (N + 1), δ k * t ^ k
            * ∑ j, σ j * (Real.exp (t * a j) - ∑ m ∈ range (N + 1 - k), (t * a j) ^ m / m !) := by
  have e1 : ∑ k ∈ range (N + 1), (t * b) ^ k / k !
      = ∑ k ∈ range (N + 1), δ k * t ^ k * ∑ m ∈ range (N + 1 - k), h m * t ^ m := by
    have : ∀ k ∈ range (N + 1), (t * b) ^ k / k !
        = ∑ m ∈ range (k + 1), (h m * t ^ m) * (δ (k - m) * t ^ (k - m)) := by
      intro k _
      rw [mul_pow, mul_div_assoc, ← conv k, mul_sum]
      refine sum_congr rfl fun m hm' => ?_
      have : m ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hm')
      rw [← pow_mul_pow_sub t this]
      ring
    rw [sum_congr rfl this, sum_range_diag_flip (N + 1) fun m k => (h m * t ^ m) * (δ k * t ^ k),
      sum_comm' (s' := fun k => range (N + 1 - k)) (t' := range (N + 1))]
    · exact sum_congr rfl fun k _ => by
        rw [mul_sum]; exact sum_congr rfl fun m _ => by ring
    · intro m k; simp only [Finset.mem_range]; omega
  have e2 : ∀ k, ∑ j, σ j * (Real.exp (t * a j) - ∑ m ∈ range (N + 1 - k), (t * a j) ^ m / m !)
      = (∑ j, σ j * Real.exp (t * a j)) - ∑ m ∈ range (N + 1 - k), h m * t ^ m := by
    intro k
    simp only [mul_sub, sum_sub_distrib, mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [hh, sum_mul]
    exact sum_congr rfl fun j _ => by rw [mul_pow]; ring
  have e3 : ∑ k ∈ range (N + 1), δ k * t ^ k
        * ((∑ j, σ j * Real.exp (t * a j)) - ∑ m ∈ range (N + 1 - k), h m * t ^ m)
      = (∑ j, σ j * Real.exp (t * a j)) * (∑ k ∈ range (N + 1), δ k * t ^ k)
        - ∑ k ∈ range (N + 1), δ k * t ^ k * ∑ m ∈ range (N + 1 - k), h m * t ^ m := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [sum_congr rfl fun k (_ : k ∈ range (N + 1)) => congrArg (δ k * t ^ k * ·) (e2 k), e3, e1]
  ring

end SGF.CodeArr
