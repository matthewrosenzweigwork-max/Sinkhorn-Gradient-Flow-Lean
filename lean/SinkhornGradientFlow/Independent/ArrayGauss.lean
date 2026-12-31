module

public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.Probability.Distributions.Gaussian.Moments

/-! # Lemma `ng:lem:code-array` (line 15969): the special coordinates

Gaussian moments on the line, orthogonality of `He_24`, the `24` roots of `He_24 - w` for `|w| < 1`,
and the weights of the quadrature at these roots. -/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory Polynomial Finset
open scoped Nat NNReal

noncomputable section

namespace SGF.CodeArr

/-- the `n`-th moment of the standard Gaussian -/
def gmom (n : ℕ) : ℝ := ∫ x, x ^ n ∂(gaussianReal 0 1)

lemma integrable_pow_gauss (n : ℕ) : Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) n).integrable_norm_pow'
  refine h.mono' (measurable_id.pow_const n).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [norm_pow]; rfl

lemma gmom_even (n : ℕ) : gmom (2 * n) = (2 * n - 1 : ℕ)‼ := by
  have h := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 n
  unfold gmom
  simpa only [sub_zero, NNReal.coe_one, one_pow, one_mul] using h

lemma gmom_odd (n : ℕ) : gmom (2 * n + 1) = 0 := by
  have h := TauCeti.Probability.integral_sub_pow_two_mul_add_one_gaussianReal 0 1 n
  unfold gmom
  simpa only [sub_zero] using h

lemma gmom_of_odd {n : ℕ} (h : Odd n) : gmom n = 0 := by
  obtain ⟨k, rfl⟩ := h; exact gmom_odd k

lemma gmom_zero : gmom 0 = 1 := by simp [gmom]

lemma gmom_succ (n : ℕ) : gmom (n + 1) = n * gmom (n - 1) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [gmom_odd]
    rcases k with _ | k
    · simp
    · rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, gmom_odd, mul_zero]
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, Nat.add_sub_cancel, gmom_even, gmom_even,
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    rcases k with _ | k
    · simp
    · rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
        show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, Nat.doubleFactorial_add_two]
      push_cast; ring

/-- the Gaussian functional on polynomials -/
def gL : ℝ[X] →ₗ[ℝ] ℝ where
  toFun P := ∫ x, P.eval x ∂(gaussianReal 0 1)
  map_add' P Q := by
    have i : ∀ R : ℝ[X], Integrable (fun x => R.eval x) (gaussianReal 0 1) := fun R => by
      simp only [eval_eq_sum_range]
      exact integrable_finsetSum _ fun n _ => (integrable_pow_gauss n).const_mul _
    simp only [eval_add]
    exact integral_add (i P) (i Q)
  map_smul' c P := by
    simp only [eval_smul, smul_eq_mul, RingHom.id_apply]
    exact integral_const_mul _ _

lemma integrable_eval (P : ℝ[X]) : Integrable (fun x => P.eval x) (gaussianReal 0 1) := by
  simp only [eval_eq_sum_range]
  exact integrable_finsetSum _ fun n _ => (integrable_pow_gauss n).const_mul _

lemma gL_apply (P : ℝ[X]) : gL P = ∫ x, P.eval x ∂(gaussianReal 0 1) := rfl

lemma gL_X_pow (n : ℕ) : gL (X ^ n) = gmom n := by simp [gL_apply, gmom]

lemma gL_C_mul_X_pow (c : ℝ) (n : ℕ) : gL (C c * X ^ n) = c * gmom n := by
  rw [← smul_eq_C_mul, map_smul, gL_X_pow, smul_eq_mul]

/-- integration by parts for polynomials -/
lemma gL_X_mul (P : ℝ[X]) : gL (X * P) = gL (derivative P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [mul_add, map_add, derivative_add, map_add, hP, hQ]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, derivative_C_mul_X_pow,
      show X * (C c * X ^ n) = C c * X ^ (n + 1) by ring, gL_C_mul_X_pow, gL_C_mul_X_pow, gmom_succ]
    ring

lemma derivative_hermite_succ (n : ℕ) :
    derivative (hermite (n + 1)) = (n + 1 : ℕ) * hermite n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hermite_succ (n + 1), derivative_sub, derivative_mul, derivative_X, one_mul, ih,
      derivative_mul, derivative_natCast, zero_mul, zero_add, hermite_succ n]
    push_cast
    ring

/-- `He_n` over the reals -/
def He (n : ℕ) : ℝ[X] := (hermite n).map (Int.castRingHom ℝ)

lemma He_succ (n : ℕ) : He (n + 1) = X * He n - derivative (He n) := by
  rw [He, He, hermite_succ, Polynomial.map_sub, Polynomial.map_mul, map_X, derivative_map]

lemma He_monic (n : ℕ) : (He n).Monic := (hermite_monic n).map _

lemma He_natDegree (n : ℕ) : (He n).natDegree = n := by
  rw [He, (hermite_monic n).natDegree_map, natDegree_hermite]

/-- `He_n` is orthogonal to the polynomials of smaller degree -/
lemma gL_He_mul (n : ℕ) (P : ℝ[X]) (h : P.natDegree < n) : gL (He n * P) = 0 := by
  have key : ∀ n (P : ℝ[X]), gL (He n * P) = gL (derivative^[n] P) := by
    intro n
    induction n with
    | zero => intro P; simp [He]
    | succ n ih =>
      intro P
      have : He (n + 1) * P = X * (He n * P) - derivative (He n) * P := by rw [He_succ]; ring
      rw [this, map_sub, gL_X_mul, derivative_mul, map_add, add_sub_cancel_left, ih,
        Function.iterate_succ_apply]
  rw [key, iterate_derivative_eq_zero h, map_zero]

/-- `2^n He_n(q/2)` -/
def hpair (q : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, q)
  | n + 1 => ((hpair q n).2, q * (hpair q n).2 - 4 * (n + 1) * (hpair q n).1)

lemma eval_He_rec (n : ℕ) (x : ℝ) :
    (He (n + 2)).eval x = x * (He (n + 1)).eval x - (n + 1) * (He n).eval x := by
  rw [He_succ (n + 1), eval_sub, eval_mul, eval_X]
  congr 1
  rw [He, He, derivative_map, derivative_hermite_succ, Polynomial.map_mul, Polynomial.map_natCast, eval_mul,
    eval_natCast]
  push_cast; ring

lemma eval_He_half (q : ℤ) (n : ℕ) :
    2 ^ n * (He n).eval ((q : ℝ) / 2) = (hpair q n).1 ∧
      2 ^ (n + 1) * (He (n + 1)).eval ((q : ℝ) / 2) = (hpair q n).2 := by
  induction n with
  | zero =>
    refine ⟨by simp [He, hpair], ?_⟩
    have : He (0 + 1) = X := by simp [He]
    rw [this]; simp [hpair]; ring
  | succ n ih =>
    refine ⟨by rw [ih.2]; rfl, ?_⟩
    have e : (hpair q (n + 1)).2 = q * (hpair q n).2 - 4 * (n + 1) * (hpair q n).1 := rfl
    rw [eval_He_rec, e]
    push_cast
    rw [← ih.1, ← ih.2]
    ring

/-- twice the separating points -/
def qpt : Fin 25 → ℤ :=
  ![-18, -15, -14, -12, -10, -9, -8, -6, -5, -4, -2, -1, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 15, 18]

def pt (k : Fin 25) : ℝ := (qpt k : ℝ) / 2

lemma qpt_strictMono : StrictMono qpt := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  revert i; decide

lemma pt_strictMono : StrictMono pt := fun i j h => by
  have : (qpt i : ℝ) < qpt j := by exact_mod_cast qpt_strictMono h
  unfold pt; linarith

lemma qpt_sign : ∀ k : Fin 25, 2 ^ 24 < (-1) ^ (k : ℕ) * (hpair (qpt k) 24).1 := by decide

lemma He_sign (k : Fin 25) : 1 < (-1) ^ (k : ℕ) * (He 24).eval (pt k) := by
  have h : (2 : ℝ) ^ 24 < (-1) ^ (k : ℕ) * ((hpair (qpt k) 24).1 : ℝ) := by exact_mod_cast qpt_sign k
  rw [← (eval_He_half (qpt k) 24).1] at h
  unfold pt
  have h2 : (0 : ℝ) < 2 ^ 24 := by positivity
  refine lt_of_mul_lt_mul_left ?_ h2.le
  rw [mul_one]
  exact h.trans_eq (by ring)

lemma exists_root {w : ℝ} (hw : |w| < 1) (k : Fin 24) :
    ∃ r ∈ Ioo (pt k.castSucc) (pt k.succ), (He 24).eval r = w := by
  have lt : pt k.castSucc < pt k.succ := pt_strictMono k.castSucc_lt_succ
  have c : ContinuousOn (fun x => (He 24).eval x) (Icc (pt k.castSucc) (pt k.succ)) :=
    (He 24).continuous.continuousOn
  have w' := abs_lt.1 hw
  have s0 := He_sign k.castSucc
  have s1 := He_sign k.succ
  rw [Fin.val_castSucc] at s0
  rw [Fin.val_succ, pow_succ] at s1
  rcases Nat.even_or_odd (k : ℕ) with h | h
  · rw [h.neg_one_pow] at s0 s1
    have a : w < (He 24).eval (pt k.castSucc) := by linarith
    have b : (He 24).eval (pt k.succ) < w := by linarith
    obtain ⟨r, hr, e⟩ := intermediate_value_Ioo' lt.le c ⟨b, a⟩
    exact ⟨r, hr, e⟩
  · rw [h.neg_one_pow] at s0 s1
    have a : (He 24).eval (pt k.castSucc) < w := by linarith
    have b : w < (He 24).eval (pt k.succ) := by linarith
    obtain ⟨r, hr, e⟩ := intermediate_value_Ioo lt.le c ⟨a, b⟩
    exact ⟨r, hr, e⟩

/-- the `k`-th root of `He_24 - w` -/
def gr (w : ℝ) (k : Fin 24) : ℝ := by
  classical exact if h : |w| < 1 then Classical.choose (exists_root h k) else 0

lemma gr_spec {w : ℝ} (hw : |w| < 1) (k : Fin 24) :
    gr w k ∈ Ioo (pt k.castSucc) (pt k.succ) ∧ (He 24).eval (gr w k) = w := by
  have e : gr w k = Classical.choose (exists_root hw k) := by rw [gr, dif_pos hw]
  rw [e]; exact Classical.choose_spec (exists_root hw k)

lemma gr_strictMono {w : ℝ} (hw : |w| < 1) : StrictMono (gr w) := fun i j h => by
  refine (gr_spec hw i).1.2.trans_le (le_trans (pt_strictMono.monotone ?_) (gr_spec hw j).1.1.le)
  exact Fin.succ_le_castSucc_iff.2 h

lemma He_sub_eq_prod {w : ℝ} (hw : |w| < 1) : He 24 - C w = ∏ k, (X - C (gr w k)) := by
  have m1 : (He 24 - C w).Monic := by
    refine (He_monic 24).sub_of_left ?_
    refine degree_C_le.trans_lt ?_
    rw [degree_eq_natDegree (He_monic 24).ne_zero, He_natDegree]
    exact_mod_cast Nat.zero_lt_succ 23
  have m2 : (∏ k, (X - C (gr w k))).Monic := monic_prod_X_sub_C _ _
  have d1 : (He 24 - C w).natDegree = 24 := by rw [natDegree_sub_C, He_natDegree]
  have dvd : (∏ k, (X - C (gr w k))) ∣ He 24 - C w := by
    refine Finset.prod_dvd_of_coprime ?_ fun k _ => ?_
    · exact (pairwise_coprime_X_sub_C (gr_strictMono hw).injective).set_pairwise _
    · rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_C, (gr_spec hw k).2, sub_self]
  refine eq_of_monic_of_dvd_of_natDegree_le m2 m1 dvd ?_
  rw [d1, natDegree_prod_of_monic _ _ fun k _ => monic_X_sub_C _]
  simp only [natDegree_X_sub_C, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, le_refl]

lemma eq_gr {w z : ℝ} (hw : |w| < 1) (h : (He 24).eval z = w) : ∃ k, z = gr w k := by
  have e := congrArg (eval z) (He_sub_eq_prod hw)
  rw [eval_sub, eval_C, h, sub_self, eval_prod] at e
  obtain ⟨k, -, hk⟩ := prod_eq_zero_iff.1 e.symm
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hk
  exact ⟨k, hk⟩

lemma gr_rev {w : ℝ} (hw : |w| < 1) (k : Fin 24) : gr w k.rev = -gr w k := by
  have even : ∀ z : ℝ, (He 24).eval (-z) = (He 24).eval z := by
    intro z
    have c : (He 24).comp (-X) = He 24 := by
      rw [He]
      refine Polynomial.ext fun n => ?_
      rw [show (-X : ℝ[X]) = C (-1) * X by simp, comp_C_mul_X_coeff, coeff_map, coeff_hermite]
      split_ifs with h
      · have : Even n := by
          rcases Nat.even_add.1 h with q
          exact q.1 (by decide)
        rw [this.neg_one_pow, mul_one]
      · simp
    have := congrArg (eval z) c
    rwa [eval_comp, eval_neg, eval_X] at this
  obtain ⟨j, hj⟩ := eq_gr hw (z := -gr w k) (by rw [even, (gr_spec hw k).2])
  have mem := (gr_spec hw k).1
  have neg : ∀ i : Fin 25, pt i.rev = -pt i := by
    have q : ∀ i : Fin 25, qpt i.rev = -qpt i := by decide
    intro i; unfold pt; rw [q]; push_cast; ring
  have mem' : -gr w k ∈ Ioo (pt k.rev.castSucc) (pt k.rev.succ) := by
    rw [← Fin.rev_succ, ← Fin.rev_castSucc, neg, neg]
    exact ⟨neg_lt_neg mem.2, neg_lt_neg mem.1⟩
  have : j = k.rev := by
    have mj := (gr_spec hw j).1
    rw [← hj] at mj
    have h1 := pt_strictMono.lt_iff_lt.1 (mj.1.trans mem'.2)
    have h2 := pt_strictMono.lt_iff_lt.1 (mem'.1.trans mj.2)
    rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2
    exact Fin.ext (by omega)
  rw [← this, ← hj]

/-- the quadrature weights at the roots of `He_24 - w` -/
def gw' (w : ℝ) (k : Fin 24) : ℝ := gL (Lagrange.basis Finset.univ (gr w) k)

/-- `Σ_k a_k(w) r_k(w)^j` -/
def gM (w : ℝ) (j : ℕ) : ℝ := ∑ k, gw' w k * gr w k ^ j

/-- the quadrature is exact up to degree `23` -/
lemma gw_exact {w : ℝ} (hw : |w| < 1) (P : ℝ[X]) (h : P.degree < 24) :
    ∑ k, gw' w k * P.eval (gr w k) = gL P := by
  have inj : Set.InjOn (gr w) ↑(Finset.univ : Finset (Fin 24)) := (gr_strictMono hw).injective.injOn
  have e := Lagrange.eq_interpolate (s := Finset.univ) (f := P) inj (by simpa using h)
  conv_rhs => rw [e]
  rw [Lagrange.interpolate_apply, map_sum]
  exact sum_congr rfl fun k _ => by rw [← smul_eq_C_mul, map_smul, smul_eq_mul, mul_comm]; rfl

lemma gM_low {w : ℝ} (hw : |w| < 1) {j : ℕ} (h : j ≤ 23) : gM w j = gmom j := by
  have := gw_exact hw (X ^ j) (by rw [degree_X_pow]; exact_mod_cast Nat.lt_succ_of_le h)
  unfold gM
  simpa only [eval_pow, eval_X, gL_X_pow] using this

lemma gM_24 {w : ℝ} (hw : |w| < 1) : gM w 24 = w + gmom 24 := by
  set R : ℝ[X] := X ^ 24 - He 24 with hR
  have dR : R.degree < 24 := by
    have := degree_sub_lt_left (p := (X : ℝ[X]) ^ 24) (q := He 24)
      (by rw [degree_X_pow, degree_eq_natDegree (He_monic 24).ne_zero, He_natDegree])
      (monic_X_pow 24).ne_zero (by rw [(monic_X_pow 24).leadingCoeff, (He_monic 24).leadingCoeff])
    rwa [degree_X_pow] at this
  have e : ∀ k, gr w k ^ 24 = w + R.eval (gr w k) := fun k => by
    rw [hR, eval_sub, eval_pow, eval_X, (gr_spec hw k).2]; ring
  have one : ∑ k, gw' w k = 1 := by
    have := gM_low hw (j := 0) (by norm_num)
    simpa [gM, gmom_zero] using this
  have H0 : gL (He 24) = 0 := by
    have := gL_He_mul 24 1 (by simp)
    rwa [mul_one] at this
  rw [gM, sum_congr rfl fun k _ => by rw [e, mul_add], sum_add_distrib, ← sum_mul, one, one_mul,
    gw_exact hw R dR, hR, map_sub, H0, sub_zero, gL_X_pow]

lemma gw_rev {w : ℝ} (hw : |w| < 1) (k : Fin 24) : gw' w k.rev = gw' w k := by
  have inj : Set.InjOn (gr w) ↑(Finset.univ : Finset (Fin 24)) := (gr_strictMono hw).injective.injOn
  have sym : (Lagrange.basis Finset.univ (gr w) k).comp (-X) = Lagrange.basis Finset.univ (gr w) k.rev := by
    set B := Lagrange.basis Finset.univ (gr w) k with hB
    have dB : B.natDegree = 23 := by
      rw [hB, Lagrange.natDegree_basis inj (Finset.mem_univ _)]; simp
    refine eq_of_degrees_lt_of_eval_index_eq Finset.univ inj ?_ ?_ fun j _ => ?_
    · refine degree_le_natDegree.trans_lt ?_
      rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one, dB, card_univ, Fintype.card_fin]
      exact_mod_cast (by norm_num : (23 : ℕ) < 24)
    · rw [Lagrange.degree_basis inj (Finset.mem_univ _), card_univ, Fintype.card_fin]
      exact_mod_cast (by norm_num : (23 : ℕ) < 24)
    · rw [eval_comp, eval_neg, eval_X, show -gr w j = gr w j.rev from (gr_rev hw j).symm]
      by_cases h : j = k.rev
      · subst h
        rw [Fin.rev_rev, hB, Lagrange.eval_basis_self inj (Finset.mem_univ _),
          Lagrange.eval_basis_self inj (Finset.mem_univ _)]
      · have h' : k ≠ j.rev := fun e => h (by rw [e, Fin.rev_rev])
        rw [hB, Lagrange.eval_basis_of_ne h' (Finset.mem_univ _),
          Lagrange.eval_basis_of_ne (Ne.symm h) (Finset.mem_univ _)]
  have neg : ∀ P : ℝ[X], gL (P.comp (-X)) = gL P := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [add_comp, map_add, map_add, hP, hQ]
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, neg_pow,
        show C c * ((-1) ^ n * X ^ n) = C (c * (-1) ^ n) * X ^ n by rw [C_mul, C_pow, C_neg, C_1]; ring,
        gL_C_mul_X_pow, gL_C_mul_X_pow]
      rcases Nat.even_or_odd n with h | h
      · rw [h.neg_one_pow, mul_one]
      · rw [gmom_of_odd h, mul_zero, mul_zero]
  rw [gw', ← sym, neg]
  rfl

lemma gr_tendsto (k : Fin 24) : Tendsto (fun w => gr w k) (𝓝 0) (𝓝 (gr 0 k)) := by
  have h0 : |(0 : ℝ)| < 1 := by simp
  have near : ∀ᶠ w in 𝓝 (0 : ℝ), |w| < 1 := by
    have : ContinuousAt (fun w : ℝ => |w|) 0 := continuous_abs.continuousAt
    exact this.eventually_lt_const h0
  refine (isCompact_Icc (a := pt k.castSucc) (b := pt k.succ)).tendsto_nhds_of_unique_mapClusterPt ?_ ?_
  · filter_upwards [near] with w hw
    exact Ioo_subset_Icc_self (gr_spec hw k).1
  · intro y hy cl
    have ev : (He 24).eval y = 0 := by
      have c1 : MapClusterPt ((He 24).eval y) (𝓝 (0 : ℝ)) fun w => (He 24).eval (gr w k) :=
        cl.continuousAt_comp (He 24).continuous.continuousAt
      have c2 : Tendsto (fun w => (He 24).eval (gr w k)) (𝓝 0) (𝓝 0) := by
        refine Tendsto.congr' ?_ tendsto_id
        filter_upwards [near] with w hw
        exact (gr_spec hw k).2.symm
      exact eq_of_nhds_neBot (c1.neBot.mono (inf_le_inf_left _ c2))
    obtain ⟨j, hj⟩ := eq_gr h0 ev
    have mj := (gr_spec h0 j).1
    rw [← hj] at mj
    have h1 := pt_strictMono.lt_iff_lt.1 (mj.1.trans_le hy.2)
    have h2 := pt_strictMono.lt_iff_lt.1 (hy.1.trans_lt mj.2)
    rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2
    rw [hj]
    exact congrArg _ (Fin.ext (by omega))

/-- the coefficients of a product of linear factors depend continuously on the roots -/
lemma tendsto_coeff_prod {α : Type*} {l : Filter α} {r : α → Fin 24 → ℝ} {r0 : Fin 24 → ℝ}
    (h : ∀ j, Tendsto (fun a => r a j) l (𝓝 (r0 j))) (s : Finset (Fin 24)) (n : ℕ) :
    Tendsto (fun a => (∏ j ∈ s, (X - C (r a j))).coeff n) l (𝓝 ((∏ j ∈ s, (X - C (r0 j))).coeff n)) := by
  induction s using Finset.induction_on generalizing n with
  | empty => exact tendsto_const_nhds
  | insert b s hb ih =>
    simp only [prod_insert hb, sub_mul, coeff_sub, coeff_C_mul]
    refine Tendsto.sub ?_ ((h b).mul (ih n))
    rcases n with _ | n
    · simp only [coeff_X_mul_zero]; exact tendsto_const_nhds
    · simp only [coeff_X_mul]
      exact ih n

lemma gw_tendsto (k : Fin 24) : Tendsto (fun w => gw' w k) (𝓝 0) (𝓝 (gw' 0 k)) := by
  have h0 : |(0 : ℝ)| < 1 := by simp
  have near : ∀ᶠ w in 𝓝 (0 : ℝ), |w| < 1 := by
    have : ContinuousAt (fun w : ℝ => |w|) 0 := continuous_abs.continuousAt
    exact this.eventually_lt_const h0
  have form : ∀ w, |w| < 1 → gw' w k = (∏ j ∈ Finset.univ.erase k, (gr w k - gr w j)⁻¹)
      * ∑ n ∈ range 24, (∏ j ∈ Finset.univ.erase k, (X - C (gr w j))).coeff n * gmom n := by
    intro w hw
    have e : Lagrange.basis Finset.univ (gr w) k
        = C (∏ j ∈ Finset.univ.erase k, (gr w k - gr w j)⁻¹) * ∏ j ∈ Finset.univ.erase k, (X - C (gr w j)) := by
      rw [Lagrange.basis, map_prod, ← prod_mul_distrib]
      rfl
    have d : (∏ j ∈ Finset.univ.erase k, (X - C (gr w j))).natDegree < 24 := by
      rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _]
      simp
    rw [gw', e, ← smul_eq_C_mul, map_smul, smul_eq_mul]
    congr 1
    conv_lhs => rw [as_sum_range' _ 24 d]
    rw [map_sum]
    exact sum_congr rfl fun n _ => by
      rw [← C_mul_X_pow_eq_monomial, gL_C_mul_X_pow]
  have lim : Tendsto (fun w => (∏ j ∈ Finset.univ.erase k, (gr w k - gr w j)⁻¹)
      * ∑ n ∈ range 24, (∏ j ∈ Finset.univ.erase k, (X - C (gr w j))).coeff n * gmom n) (𝓝 0)
      (𝓝 ((∏ j ∈ Finset.univ.erase k, (gr 0 k - gr 0 j)⁻¹)
      * ∑ n ∈ range 24, (∏ j ∈ Finset.univ.erase k, (X - C (gr 0 j))).coeff n * gmom n)) := by
    refine Tendsto.mul (tendsto_finsetProd _ fun j hj => ?_) (tendsto_finsetSum _ fun n _ => ?_)
    · refine ((gr_tendsto k).sub (gr_tendsto j)).inv₀ (sub_ne_zero.2 fun e => ?_)
      exact (mem_erase.1 hj).1 ((gr_strictMono h0).injective e).symm
    · exact (tendsto_coeff_prod gr_tendsto _ n).mul_const _
  rw [form 0 h0]
  refine lim.congr' ?_
  filter_upwards [near] with w hw
  exact (form w hw).symm

lemma gw_pos_zero (k : Fin 24) : 0 < gw' 0 k := by
  have h0 : |(0 : ℝ)| < 1 := by simp
  have inj : Set.InjOn (gr 0) ↑(Finset.univ : Finset (Fin 24)) := (gr_strictMono h0).injective.injOn
  set B := Lagrange.basis Finset.univ (gr 0) k with hB
  have dB : B.natDegree = 23 := by
    rw [hB, Lagrange.natDegree_basis inj (Finset.mem_univ _)]; simp
  have dvd : He 24 ∣ B ^ 2 - B := by
    have e := He_sub_eq_prod h0
    rw [C_0, sub_zero] at e
    rw [e]
    refine Finset.prod_dvd_of_coprime ?_ fun j _ => ?_
    · exact (pairwise_coprime_X_sub_C (gr_strictMono h0).injective).set_pairwise _
    · rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_pow]
      by_cases h : k = j
      · rw [hB, h, Lagrange.eval_basis_self inj (Finset.mem_univ _)]; ring
      · rw [hB, Lagrange.eval_basis_of_ne h (Finset.mem_univ _)]; ring
  obtain ⟨Q, hQ⟩ := dvd
  have dQ : Q.natDegree < 24 := by
    rcases eq_or_ne Q 0 with rfl | q0
    · simp
    have h1 := congrArg natDegree hQ
    rw [(He_monic 24).natDegree_mul' q0, He_natDegree] at h1
    have h2 : (B ^ 2 - B).natDegree ≤ 46 := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ (by omega))
      exact (natDegree_pow_le).trans (by omega)
    omega
  have eq : gw' 0 k = gL (B ^ 2) := by
    have : gL (B ^ 2) - gL B = 0 := by rw [← map_sub, hQ, gL_He_mul 24 Q dQ]
    change gL B = gL (B ^ 2)
    linarith
  rw [eq, gL_apply]
  have vol : (volume : Measure ℝ) ≪ gaussianReal 0 1 := gaussianReal_absolutelyContinuous' 0 one_ne_zero
  refine (integral_pos_iff_support_of_nonneg (fun x => by rw [eval_pow]; positivity)
    (integrable_eval _)).2 (pos_iff_ne_zero.2 fun hz => ?_)
  have open' : IsOpen (Function.support fun x => (B ^ 2).eval x) :=
    (B ^ 2).continuous.isOpen_support
  have ne : (Function.support fun x => (B ^ 2).eval x).Nonempty := by
    refine ⟨gr 0 k, ?_⟩
    rw [Function.mem_support, eval_pow, hB, Lagrange.eval_basis_self inj (Finset.mem_univ _)]
    norm_num
  exact (open'.measure_pos volume ne).ne' (vol hz)

lemma gM_tendsto (j : ℕ) : Tendsto (fun w => gM w j) (𝓝 0) (𝓝 (gM 0 j)) :=
  tendsto_finsetSum _ fun k _ => (gw_tendsto k).mul ((gr_tendsto k).pow j)

lemma gM_zero {j : ℕ} (h : j ≤ 47) : gM 0 j = gmom j := by
  have h0 : |(0 : ℝ)| < 1 := by simp
  set P : ℝ[X] := X ^ j with hP
  have split := modByMonic_add_div P (He 24)
  have root : ∀ k, (He 24).eval (gr 0 k) = 0 := fun k => (gr_spec h0 k).2
  have dR : (P %ₘ He 24).degree < 24 := by
    have := degree_modByMonic_lt P (He_monic 24)
    rwa [degree_eq_natDegree (He_monic 24).ne_zero, He_natDegree] at this
  have dQ : (P /ₘ He 24).natDegree < 24 := by
    rw [natDegree_divByMonic P (He_monic 24), He_natDegree, hP, natDegree_X_pow]
    omega
  have e : ∀ k, gr 0 k ^ j = (P %ₘ He 24).eval (gr 0 k) := fun k => by
    have := congrArg (eval (gr 0 k)) split
    rw [eval_add, eval_mul, root, zero_mul, add_zero, hP, eval_pow, eval_X] at this
    rw [hP]; exact this.symm
  rw [gM, sum_congr rfl fun k _ => by rw [e], gw_exact h0 _ dR, ← gL_X_pow, ← hP]
  conv_rhs => rw [← split]
  rw [map_add, gL_He_mul 24 _ dQ, add_zero]

/-- the weights are positive for small `w` -/
lemma exists_gw_pos : ∃ μ > (0 : ℝ), μ ≤ 1 ∧ ∀ w : ℝ, |w| < μ → ∀ k, 0 < gw' w k := by
  have : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ k, 0 < gw' w k :=
    eventually_all.2 fun k => (gw_tendsto k).eventually_const_lt (gw_pos_zero k)
  obtain ⟨μ, μ0, h⟩ := Metric.eventually_nhds_iff.1 this
  refine ⟨min μ 1, lt_min μ0 one_pos, min_le_right _ _, fun w hw => h ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact hw.trans_le (min_le_left _ _)

end SGF.CodeArr
