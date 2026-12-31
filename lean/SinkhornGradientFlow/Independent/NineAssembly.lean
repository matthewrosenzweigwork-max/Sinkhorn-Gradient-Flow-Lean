module
public import SinkhornGradientFlow.Independent.CubatureNineMain

/-! # Lemma 5.8 (`lem:nine`, manuscript line 7000): cubature in dimensions nine and higher -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped RealInnerProductSpace
noncomputable section
namespace SGF.Nine
open SGF.Trig

lemma lsum_eq_sum (f : Row → ℤ) : lsum f = ∑ r : K0, f rows[r] := by
  rw [lsum, ← Fin.sum_univ_fun_getElem]
  rfl

/-- the sign classes checked by the kernel: each class or its reversal has `ξ = 1` -/
lemma cls_cases (c : Cls) : c 0 = 0 ∨ flip c 0 = 0 := by
  have : ∀ u : Fin 2, u = 0 ∨ u + 1 = 0 := by decide
  exact this _

def Bm (i j : ℕ) : ℤ := bv i * bv j + cv i * cv j

def Xv (c : Cls) (j : ℕ) : ℤ := sgn1 (c 1 : ℕ) * bv j + sgn1 (c 2 : ℕ) * cv j

lemma cl_getD (c : Cls) (j : Fin 3) : (cl c).getD j 0 = (c j : ℕ) := by
  fin_cases j <;> simp [cl]

lemma lowZ (c : Cls) :
    (∀ j : Fin 9, ∑ r : K0, sig (cl c) rows[r] * rows[r].b0 * rows[r].at j = -2 * Xv c j) ∧
    (∀ j : Fin 9, ∑ r : K0, sig (cl c) rows[r] * rows[r].b1 * rows[r].at j = 20 * Xv c j) ∧
    (∑ r : K0, sig (cl c) rows[r] * rows[r].a0 = 0) ∧
    (∑ r : K0, sig (cl c) rows[r] * rows[r].a1 = 0) := by
  have main : ∀ c : Cls, _ := fun c => low_ok (cl c) (ofFn_mem_allNodes c)
  simp only [checkLow, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    lsum_eq_sum] at main
  obtain ⟨⟨hg, ha0⟩, ha1⟩ := main c
  have h1 : (cl c).getD 1 0 = (c 1 : ℕ) := cl_getD c 1
  have h2 : (cl c).getD 2 0 = (c 2 : ℕ) := cl_getD c 2
  refine ⟨fun j => ?_, fun j => ?_, ha0, ha1⟩
  · have := (hg j j.2).1
    rw [h1, h2] at this
    unfold Xv; linarith
  · have := (hg j j.2).2
    rw [h1, h2] at this
    unfold Xv; linarith

lemma dot_flip (c : Cls) (r : Row) : dot (cl (flip c)) r = -dot (cl c) r := by
  simp only [dot, nsum_eq, tau_flip, mul_neg, Finset.sum_neg_distrib]

def W0 (c : Cls) (r : Row) : ℤ := sig (cl c) r * (r.b0 * dot (cl c) r + r.a0)

def W1 (c : Cls) (r : Row) : ℤ := sig (cl c) r * (r.b1 * dot (cl c) r + r.a1)

lemma W_flip (c : Cls) (r : K0) :
    W0 (flip c) rows[r] = W0 c rows[r] ∧ W1 (flip c) rows[r] = W1 c rows[r] := by
  obtain ⟨-, -, -, hodd, heven⟩ := row_facts r
  unfold W0 W1
  rw [dot_flip]
  by_cases h : odd rows[r]
  · rw [sig_flip_odd c h, (hodd h).1, (hodd h).2]
    constructor <;> ring
  · rw [sig_flip_even c h, (heven h).1, (heven h).2]
    constructor <;> ring

lemma hessZ (c : Cls) (i j : Fin 9) :
    (∑ r : K0, W0 c rows[r] * (rows[r].at i * rows[r].at j) = diag0 i j - 4 * Bm i j) ∧
    (∑ r : K0, W1 c rows[r] * (rows[r].at i * rows[r].at j) = diag1 i j + 40 * Bm i j) := by
  have low : ∀ c : Cls, c 0 = 0 →
      (∑ r : K0, W0 c rows[r] * (rows[r].at i * rows[r].at j) = diag0 i j - 4 * Bm i j) ∧
      (∑ r : K0, W1 c rows[r] * (rows[r].at i * rows[r].at j) = diag1 i j + 40 * Bm i j) := by
    intro c hc
    have hcl : cl c = [0, (c 1 : ℕ), (c 2 : ℕ)] := by
      simp [cl, List.ofFn_succ, hc]
    have key : (∀ i ∈ List.range 9, checkHess0 (cl c) i = true)
        ∧ (∀ i ∈ List.range 9, checkHess1 (cl c) i = true) := by
      rw [hcl]
      have : ∀ u v : Fin 2, (u = 0 ∨ u = 1) ∧ (v = 0 ∨ v = 1) := by decide
      obtain ⟨h1 | h1, h2 | h2⟩ := this (c 1) (c 2) <;> rw [h1, h2]
      exacts [⟨hess0_00, hess1_00⟩, ⟨hess0_01, hess1_01⟩, ⟨hess0_10, hess1_10⟩,
        ⟨hess0_11, hess1_11⟩]
    have k0 := key.1 i (List.mem_range.2 i.2)
    have k1 := key.2 i (List.mem_range.2 i.2)
    simp only [checkHess0, checkHess1, List.all_eq_true, List.mem_range, beq_iff_eq,
      lsum_eq_sum] at k0 k1
    have k0' := k0 j j.2
    have k1' := k1 j j.2
    unfold W0 W1 Bm
    constructor <;> linarith
  rcases cls_cases c with h | h
  · exact low c h
  · have := low (flip c) h
    simp only [(W_flip c _).1, (W_flip c _).2] at this
    exact this

/-! ### the gradient at `t = 0` -/

lemma e_alpha (e : ℕ) : (e : ℝ) * alpha e = 1 / 10 - alpha e := by
  have : ((e : ℝ) + 1) ≠ 0 := by positivity
  unfold alpha
  field_simp
  ring

lemma alpha_pos (e : ℕ) : 0 < alpha e := by unfold alpha; positivity

lemma alpha_le (e : ℕ) : alpha e ≤ 1 / 10 := by
  unfold alpha
  have : (0 : ℝ) ≤ e := e.cast_nonneg
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

lemma h0 (e : ℕ) : jet (chi e) (phi e) (uvec e) 1 0 (p0 e) = 0 := by
  funext c
  refine Prod.ext ?_ (funext fun j => ?_)
  · rw [jet_fst]
    refine Finset.sum_eq_zero fun κ _ => ?_
    have : (p0 e κ).1 = 0 := by rcases κ with r | k <;> rfl
    simp [this]
  show (jet (chi e) (phi e) (uvec e) 1 0 (p0 e) c).2 j = 0
  have hp : ∀ κ, (p0 e κ).1 = 0 := fun κ => by rcases κ with r | k <;> rfl
  rw [jet_snd]
  simp only [hp, neg_zero, zero_mul, sin_zero, cos_zero, mul_one, zero_add]
  rw [Fintype.sum_sum_type]
  simp only [p0, Sum.elim_inl, Sum.elim_inr, chi]
  refine Fin.addCases (fun i => ?_) (fun k => ?_) j
  · have h1 : ∑ r : K0, (sig (cl c) rows[r] : ℝ) * (((rows[r].b0 : ℝ) + alpha e * rows[r].b1) / 160)
          * (freqN e (.inl r) (Fin.castAdd e i) : ℝ)
        = ((∑ r : K0, ((sig (cl c) rows[r] * rows[r].b0 * rows[r].at i : ℤ) : ℝ))
          + alpha e * ∑ r : K0, ((sig (cl c) rows[r] * rows[r].b1 * rows[r].at i : ℤ) : ℝ)) / 160 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [freqN, Fin.append_left]
      push_cast; ring
    have h2 : ∑ x : Fin e × Fin 2 × Fin 2, (sgn1 (c x.2.1.succ : ℕ) : ℝ) * (alpha e / 16)
          * (freqN e (.inr x) (Fin.castAdd e i) : ℝ)
        = (e : ℝ) * alpha e / 8 * (Xv c i : ℝ) := by
      have : ∀ x : Fin e × Fin 2 × Fin 2, (freqN e (.inr x) (Fin.castAdd e i)) = pairv x.2.1 i := by
        rintro ⟨k, q, s⟩
        simp [freqN]
      simp only [this, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      simp only [Xv, pairv, if_true, one_ne_zero, if_false, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two]
      push_cast
      ring
    rw [h1, h2, ← Int.cast_sum, ← Int.cast_sum, (lowZ c).1 i, (lowZ c).2.1 i, e_alpha]
    push_cast
    ring
  · have h1 : ∀ r : K0, freqN e (.inl r) (Fin.natAdd 9 k) = 0 := fun r => by simp [freqN]
    simp only [h1, Int.cast_zero, mul_zero, Finset.sum_const_zero, zero_add, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun q _ => ?_
    rw [Fin.sum_univ_two]
    have hf : freqN e (.inr (k', q, 1)) (Fin.natAdd 9 k) = -freqN e (.inr (k', q, 0)) (Fin.natAdd 9 k) := by
      simp only [freqN, Fin.append_right]
      rcases eq_or_ne k k' with h | h
      · subst h; simp [two]
      · simp [h]
    rw [hf, Int.cast_neg]
    ring

lemma h1 (e : ℕ) : jet (chi e) (phi e) (uvec e) 1 0 (p1 e) = 0 := by
  have hp : ∀ κ, (p1 e κ).2 = 0 := fun κ => by rcases κ with r | k <;> rfl
  funext c
  refine Prod.ext ?_ (funext fun j => ?_)
  · rw [jet_fst]
    simp only [hp, zero_mul, sin_zero, cos_zero, mul_one, add_zero]
    rw [Fintype.sum_sum_type]
    simp only [p1, Sum.elim_inl, Sum.elim_inr, chi, Pi.zero_apply, Prod.fst_zero, mul_zero,
      Finset.sum_const_zero, add_zero]
    have e1 : ∑ r : K0, (sig (cl c) rows[r] : ℝ) * (((rows[r].a0 : ℝ) + alpha e * rows[r].a1) / 160)
        = ((∑ r : K0, ((sig (cl c) rows[r] * rows[r].a0 : ℤ) : ℝ))
          + alpha e * ∑ r : K0, ((sig (cl c) rows[r] * rows[r].a1 : ℤ) : ℝ)) / 160 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => ?_
      push_cast; ring
    rw [e1, ← Int.cast_sum, ← Int.cast_sum, (lowZ c).2.2.1, (lowZ c).2.2.2]
    simp
  · show (jet (chi e) (phi e) (uvec e) 1 0 (p1 e) c).2 j = 0
    rw [jet_snd]
    exact Finset.sum_eq_zero fun κ _ => by simp [hp]

/-! ### the Hessian -/

lemma sum_diag (f : Fin 9 → Fin 9 → ℝ) (h : ∀ i j, i ≠ j → f i j = 0) :
    ∑ i, ∑ j, f i j = ∑ i, f i i :=
  Finset.sum_congr rfl fun i _ =>
    Finset.sum_eq_single i (fun j _ hj => h i j hj.symm) (by simp)

lemma core_quad (e : ℕ) (c : Cls) (V : Fin 9 → ℝ) :
    ∑ r : K0, (sig (cl c) rows[r] : ℝ)
        * (((rows[r].b0 : ℝ) + alpha e * rows[r].b1) / 160 * (dot (cl c) rows[r] : ℝ)
          + ((rows[r].a0 : ℝ) + alpha e * rows[r].a1) / 160)
        * (∑ i : Fin 9, (rows[r].at i : ℝ) * V i) ^ 2
      = (32 * (V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2 + V 3 ^ 2 + V 4 ^ 2 + V 5 ^ 2 + V 6 ^ 2)
          + 64 * V 7 ^ 2 + 320 * alpha e * V 8 ^ 2
          + (40 * alpha e - 4) * ((V 3 - V 4) ^ 2 + (V 5 - V 6) ^ 2)) / 160 := by
  have e1 : ∀ r : K0, (sig (cl c) rows[r] : ℝ)
        * (((rows[r].b0 : ℝ) + alpha e * rows[r].b1) / 160 * (dot (cl c) rows[r] : ℝ)
          + ((rows[r].a0 : ℝ) + alpha e * rows[r].a1) / 160)
        * (∑ i : Fin 9, (rows[r].at i : ℝ) * V i) ^ 2
      = (∑ i : Fin 9, ∑ j : Fin 9, (((W0 c rows[r] * (rows[r].at i * rows[r].at j) : ℤ) : ℝ)
          + alpha e * ((W1 c rows[r] * (rows[r].at i * rows[r].at j) : ℤ) : ℝ)) * (V i * V j)) / 160 := by
    intro r
    have : ∑ i : Fin 9, ∑ j : Fin 9, (((W0 c rows[r] * (rows[r].at i * rows[r].at j) : ℤ) : ℝ)
          + alpha e * ((W1 c rows[r] * (rows[r].at i * rows[r].at j) : ℤ) : ℝ)) * (V i * V j)
        = ((W0 c rows[r] : ℝ) + alpha e * (W1 c rows[r] : ℝ))
          * (∑ i : Fin 9, (rows[r].at i : ℝ) * V i) ^ 2 := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by push_cast; ring
    rw [this]
    simp only [W0, W1]
    push_cast; ring
  rw [Finset.sum_congr rfl fun r _ => e1 r, ← Finset.sum_div]
  congr 1
  have e2 : ∑ r : K0, ∑ i : Fin 9, ∑ j : Fin 9, (((W0 c rows[r] * (rows[r].at i * rows[r].at j) : ℤ) : ℝ)
          + alpha e * ((W1 c rows[r] * (rows[r].at i * rows[r].at j) : ℤ) : ℝ)) * (V i * V j)
      = ∑ i : Fin 9, ∑ j : Fin 9, (((diag0 i j : ℝ) + alpha e * (diag1 i j : ℝ))
          + (40 * alpha e - 4) * (Bm i j : ℝ)) * (V i * V j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Int.cast_sum, ← Int.cast_sum,
      (hessZ c i j).1, (hessZ c i j).2]
    push_cast; ring
  rw [e2]
  have hD : ∑ i : Fin 9, ∑ j : Fin 9, ((diag0 i j : ℝ) + alpha e * (diag1 i j : ℝ)) * (V i * V j)
      = 32 * (V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2 + V 3 ^ 2 + V 4 ^ 2 + V 5 ^ 2 + V 6 ^ 2)
        + 64 * V 7 ^ 2 + 320 * alpha e * V 8 ^ 2 := by
    rw [sum_diag]
    · simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, diag0, diag1]
      simp [show (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))))) : Fin 9) = 8 from rfl,
        show (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))))) : Fin 9) = 7 from rfl,
        show (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))) : Fin 9) = 6 from rfl,
        show (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))) : Fin 9) = 5 from rfl,
        show (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))) : Fin 9) = 4 from rfl,
        show (Fin.succ (Fin.succ (Fin.succ 0)) : Fin 9) = 3 from rfl,
        show (Fin.succ (Fin.succ 0) : Fin 9) = 2 from rfl]
      ring
    · intro i j hij
      have h' : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
      have h'' : ¬((i : ℕ) = 8 ∧ (j : ℕ) = 8) := fun h => h' (h.1.trans h.2.symm)
      simp [diag0, diag1, h', h'']
  have hB : ∑ i : Fin 9, ∑ j : Fin 9, (Bm i j : ℝ) * (V i * V j) = (V 3 - V 4) ^ 2 + (V 5 - V 6) ^ 2 := by
    have hb : ∑ i : Fin 9, (bv i : ℝ) * V i = V 3 - V 4 := by
      simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, bv]
      simp [show (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))) : Fin 9) = 4 from rfl,
        show (Fin.succ (Fin.succ (Fin.succ 0)) : Fin 9) = 3 from rfl]
      ring
    have hc : ∑ i : Fin 9, (cv i : ℝ) * V i = V 5 - V 6 := by
      simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, cv]
      simp [show (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))) : Fin 9) = 6 from rfl,
        show (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))) : Fin 9) = 5 from rfl]
      ring
    rw [← hb, ← hc, sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [Bm]; push_cast; ring
  rw [← hD, ← hB, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma hess (e : ℕ) (c : Cls) (v : E (9 + e)) :
    2 * alpha e * ‖v‖ ^ 2 ≤ ∑ κ, chi e κ c * ((p0 e κ).2 * phi e κ c + (p1 e κ).1)
      * ⟪ivec (freqN e κ), v⟫ ^ 2 := by
  set V : Fin 9 → ℝ := fun i => v (Fin.castAdd e i) with hV
  set U : Fin e → ℝ := fun k => v (Fin.natAdd 9 k) with hU
  set P : Fin 2 → ℝ := fun q => ∑ i : Fin 9, (pairv q i : ℝ) * V i with hP
  have hnorm : ‖v‖ ^ 2 = ∑ i : Fin 9, V i ^ 2 + ∑ k, U k ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
  have hcore : ∑ r : K0, chi e (.inl r) c * ((p0 e (.inl r)).2 * phi e (.inl r) c + (p1 e (.inl r)).1)
        * ⟪ivec (freqN e (.inl r)), v⟫ ^ 2
      = (32 * (V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2 + V 3 ^ 2 + V 4 ^ 2 + V 5 ^ 2 + V 6 ^ 2)
          + 64 * V 7 ^ 2 + 320 * alpha e * V 8 ^ 2
          + (40 * alpha e - 4) * ((V 3 - V 4) ^ 2 + (V 5 - V 6) ^ 2)) / 160 := by
    rw [← core_quad e c V]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hphi : phi e (.inl r) c = (dot (cl c) rows[r] : ℝ) := by
      rw [phi, inner_ivec, freqN_inl, dot, nsum_eq, Int.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [tauE]
    rw [hphi, inner_ivec, freqN_inl]
    rfl
  have hext : ∀ (k : Fin e) (q s : Fin 2),
      chi e (.inr (k, q, s)) c * ((p0 e (.inr (k, q, s))).2 * phi e (.inr (k, q, s)) c
        + (p1 e (.inr (k, q, s))).1) * ⟪ivec (freqN e (.inr (k, q, s))), v⟫ ^ 2
      = alpha e / 8 * (P q + (two s : ℝ) * U k) ^ 2 := by
    intro k q s
    have hphi : phi e (.inr (k, q, s)) c = 2 * (sgn1 (c q.succ : ℕ) : ℝ) := by
      rw [phi, inner_ivec, freqN_inr]
      have h0 : tauE e c (Fin.natAdd 9 k) = 0 := by simp [tauE]
      have h1 : ∀ i : Fin 9, tauE e c (Fin.castAdd e i) = (tau (cl c) i : ℝ) := fun i => by
        simp [tauE]
      have h2 : ∑ i : Fin 9, pairv q i * tau (cl c) i = 2 * sgn1 (c q.succ : ℕ) := by
        have a : (cl c).getD 0 0 = (c 0 : ℕ) := cl_getD c 0
        have b : (cl c).getD 1 0 = (c 1 : ℕ) := cl_getD c 1
        have d : (cl c).getD 2 0 = (c 2 : ℕ) := cl_getD c 2
        have key : ∀ (x y z : ℤ) (q : Fin 2), ∑ i : Fin 9, pairv q i
            * ((if (i : ℕ) = 8 then x else 0) + y * bv i + z * cv i)
              = 2 * (if q = 0 then y else z) := by
          intro x y z q
          fin_cases q <;>
          · simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, pairv, bv, cv]
            simp
            ring
        simp only [tau, a, b, d]
        rw [key]
        fin_cases q <;> rfl
      rw [h0, mul_zero, add_zero]
      simp only [h1]
      exact_mod_cast h2
    have hsq : (sgn1 (c q.succ : ℕ) : ℝ) * sgn1 (c q.succ : ℕ) = 1 := by
      have : ∀ u : Fin 2, sgn1 (u : ℕ) * sgn1 (u : ℕ) = 1 := by decide
      exact_mod_cast this _
    rw [hphi, inner_ivec, freqN_inr]
    simp only [chi, p0, p1, Sum.elim_inr, Pi.zero_apply, Prod.fst_zero, add_zero]
    have : ∀ a b : ℝ, a * a = 1 → a * (alpha e / 16 * (2 * a)) * b = alpha e / 8 * b := by
      intro a b ha
      calc a * (alpha e / 16 * (2 * a)) * b = alpha e / 8 * (a * a) * b := by ring
        _ = alpha e / 8 * b := by rw [ha, mul_one]
    exact this _ _ hsq
  have hsum : ∑ x : Fin e × Fin 2 × Fin 2, chi e (.inr x) c * ((p0 e (.inr x)).2 * phi e (.inr x) c
        + (p1 e (.inr x)).1) * ⟪ivec (freqN e (.inr x)), v⟫ ^ 2
      = (e : ℝ) * alpha e / 4 * (P 0 ^ 2 + P 1 ^ 2) + 2 * alpha e * ∑ k, U k ^ 2 := by
    rw [Fintype.sum_prod_type]
    have : ∀ k : Fin e, ∑ y : Fin 2 × Fin 2, chi e (.inr (k, y)) c
          * ((p0 e (.inr (k, y))).2 * phi e (.inr (k, y)) c + (p1 e (.inr (k, y))).1)
          * ⟪ivec (freqN e (.inr (k, y))), v⟫ ^ 2
        = alpha e / 4 * (P 0 ^ 2 + P 1 ^ 2) + 2 * alpha e * U k ^ 2 := by
      intro k
      rw [Fintype.sum_prod_type]
      simp only [hext, Fin.sum_univ_two, two, if_true, one_ne_zero, if_false]
      push_cast
      ring
    rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_add_distrib,
      ← Finset.mul_sum Finset.univ (fun k => U k ^ 2)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hP0 : P 0 = V 3 - V 4 := by
    simp only [hP, pairv, if_true, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, bv]
    simp [show (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))) : Fin 9) = 4 from rfl,
      show (Fin.succ (Fin.succ (Fin.succ 0)) : Fin 9) = 3 from rfl]
    ring
  have hP1 : P 1 = V 5 - V 6 := by
    simp only [hP, pairv, one_ne_zero, if_false, Fin.sum_univ_succ, Finset.univ_eq_empty,
      Finset.sum_empty, cv]
    simp [show (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))) : Fin 9) = 6 from rfl,
      show (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))) : Fin 9) = 5 from rfl]
    ring
  have hV9 : ∑ i : Fin 9, V i ^ 2 = V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2 + V 3 ^ 2 + V 4 ^ 2 + V 5 ^ 2
      + V 6 ^ 2 + V 7 ^ 2 + V 8 ^ 2 := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    simp only [show (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))))) : Fin 9) = 8 from rfl,
      show (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))))) : Fin 9) = 7 from rfl,
      show (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))) : Fin 9) = 6 from rfl,
      show (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))) : Fin 9) = 5 from rfl,
      show (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))) : Fin 9) = 4 from rfl,
      show (Fin.succ (Fin.succ (Fin.succ 0)) : Fin 9) = 3 from rfl,
      show (Fin.succ (Fin.succ 0) : Fin 9) = 2 from rfl,
      show (Fin.succ 0 : Fin 9) = 1 from rfl]
    ring
  rw [Fintype.sum_sum_type, hcore, hsum, hP0, hP1, e_alpha, hnorm, hV9]
  have hα := (alpha_pos e).le
  have hα' := alpha_le e
  have hsmall : ∀ x : ℝ, 2 * alpha e * x ^ 2 ≤ 1 / 5 * x ^ 2 := fun x =>
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg x)
  have := hsmall (V 0)
  have := hsmall (V 1)
  have := hsmall (V 2)
  have := hsmall (V 3)
  have := hsmall (V 4)
  have := hsmall (V 5)
  have := hsmall (V 6)
  have := hsmall (V 7)
  nlinarith [sq_nonneg (V 7)]

/-- tables on the sign classes, pulled back to the nodes, stay in the span -/
lemma pull (e : ℕ) (J : Cls → ℝ × (Fin (9 + e) → ℝ))
    (hJ : J ∈ Submodule.span ℝ (range fun b => jet (chi e) (phi e) (uvec e) 1 0 (corr e b))) :
    (fun x : Node e => J (cls x)) ∈ Submodule.span ℝ (range fun b =>
      (fun x : Node e => jet (chi e) (phi e) (uvec e) 1 0 (corr e b) (cls x))) := by
  have h := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℝ (ℝ × (Fin (9 + e) → ℝ)) (cls (e := e))) hJ
  rw [Submodule.map_span, ← range_comp] at h
  exact h

end SGF.Nine

open SGF SGF.Trig SGF.Nine in
theorem SGF.cubature_nine {d : ℕ} (hd : 9 ≤ d) : HasInterpolatedCubature (standardPeriods d) 8 6 1 True := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hd
  refine hasInterpolatedCubature_of_fintype (ι := Node e) _ _ _ _ _ (nodeW e) (nodeW_distinct e)
    (fun l hl hl0 h8 => ?_) ?_
  · obtain ⟨n, rfl⟩ := exists_ivec_of_mem_frequencies hl
    refine node_cancel e n (fun h => hl0 ?_) ?_
    · ext i; simp [ivec, h]
    · rw [norm_sq_ivec] at h8
      exact_mod_cast h8
  set χ' : Idx e → Node e → ℝ := fun κ x => chi e κ (cls x) with hχ
  refine exists_interpolants (standardPeriods (9 + e)) 6 True (fun κ => ivec (freqN e κ))
    (fun κ => ⟨ivec_mem_frequencies _, ?_⟩) (nodeW e) (fun x => tauE e (cls x)) χ'
    (fun κ x => ?_) (fun κ x => ?_) (uvec e) (WithLp.linearEquiv 2 ℝ (Fin (9 + e) → ℝ)).toLinearMap
    (LinearEquiv.injective _) (fun κ => ?_) (p0 e) (p1 e) (corr e) 1 (fun _ => rfl) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [norm_sq_ivec]
    exact_mod_cast freqN_norm e κ
  · obtain ⟨N, h1, h2⟩ := phase κ x
    rw [h1, Real.cos_int_mul_pi, h2]
  · obtain ⟨N, h1, -⟩ := phase κ x
    rw [h1, Real.sin_int_mul_pi]
  · funext i
    simp [uvec, ivec]
  · exact funext fun x => congrFun (h0 e) (cls x)
  · exact funext fun x => congrFun (h1 e) (cls x)
  · intro x v
    exact Finset.sum_eq_zero fun κ _ => by
      have : (p0 e κ).1 = 0 := by rcases κ with r | k <;> rfl
      simp [this]
  · exact ⟨2 * alpha e, by have := alpha_pos e; positivity, fun x v => hess e (cls x) v⟩
  · intro t
    have hpar : Par e (p0 e + t • p1 e) := by
      rintro (r | ⟨k, q, s⟩)
      · obtain ⟨-, -, -, hodd, heven⟩ := row_facts r
        constructor
        · intro h
          have h' := hodd h
          simp only [Fin.getElem_fin] at h'
          simp [p0, p1, h'.1, h'.2]
        · intro h
          have h' := heven h
          simp only [Fin.getElem_fin] at h'
          simp [p0, p1, h'.1, h'.2]
      · exact ⟨fun _ => by simp [p0, p1], fun h => absurd trivial h⟩
    have hsym : Sym e (p0 e + t • p1 e) := fun k q => rfl
    exact pull e _ (good_mem_span e _ (good_jet e t _ hpar hsym))
  · intro t b
    have hpar : Par e (corr e b) := by
      rintro (r | ⟨k, q, s⟩)
      · rcases eq_or_ne r b with h | h
        · subst h
          have e1 : corr e r (.inl r) = if odd rows[r] then (0, 1) else (1, 0) := by simp [corr]
          rw [e1]
          constructor
          · intro h
            have h' : odd rows[r] := h
            rw [ite_eq_left h']
          · intro h
            have h' : ¬odd rows[r] := h
            rw [ite_eq_right h']
        · have e1 : corr e b (.inl r) = 0 := by simp [corr, h]
          simp [e1]
      · have e1 : corr e b (.inr (k, q, s)) = 0 := by simp [corr]
        simp [e1]
    have hsym : Sym e (corr e b) := fun k q => by simp [corr]
    exact pull e _ (good_mem_span e _ (good_jet e t _ hpar hsym))
