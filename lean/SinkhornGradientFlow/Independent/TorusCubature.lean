module
public import SinkhornGradientFlow.Independent.NineNodes

/-!
# Lemma 5.9 (`lem:cubature`, manuscript line 7213): cubature on `𝕋^d` with `O(d^k)` nodes

Nodes `w_i = 2π b₀/(2k+2) + (2π/Q) ∑_j b_j a_i^j` with a prime `d < Q ≤ 2d` and Newton's identities.
-/

public section
open MeasureTheory Filter Topology Set Real Polynomial
open scoped RealInnerProductSpace
namespace SGF.TorusCub
open SGF.Trig SGF.Nine

/-- two short families with the same first `k` power sums have the same values -/
lemma map_eq_of_psum {K : Type*} [Field K] {σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq K] (k : ℕ)
    (f g : σ → K) (hk : ∀ j, 1 ≤ j → j ≤ k → (j : K) ≠ 0)
    (hf : (Finset.univ.filter fun s => f s ≠ 0).card ≤ k)
    (hg : (Finset.univ.filter fun s => g s ≠ 0).card ≤ k)
    (h : ∀ j, 1 ≤ j → j ≤ k → ∑ s, f s ^ j = ∑ s, g s ^ j) :
    Finset.univ.val.map f = Finset.univ.val.map g := by
  set e := fun (f : σ → K) j => MvPolynomial.aeval f (MvPolynomial.esymm σ K j) with he
  have newton : ∀ (f : σ → K) (j : ℕ), (j : K) * e f j = (-1) ^ (j + 1) *
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal j with a.1 < j, (-1) ^ a.1 * e f a.1 * ∑ s, f s ^ a.2 := by
    intro f j
    have := congrArg (MvPolynomial.aeval f) (MvPolynomial.mul_esymm_eq_sum σ K j)
    simpa [he, MvPolynomial.psum, map_sum, map_mul, map_pow] using this
  have low : ∀ j, j ≤ k → e f j = e g j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp [he]
      refine mul_left_cancel₀ (hk j hj0 hj) ?_
      rw [newton, newton]
      congr 1
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at ha
      rw [ih a.1 ha.2 (by omega), h a.2 (by omega) (by omega)]
  have high : ∀ (f : σ → K), (Finset.univ.filter fun s => f s ≠ 0).card ≤ k →
      ∀ j, k < j → e f j = 0 := by
    intro f hf j hj
    simp only [he, MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.aeval_X]
    refine Finset.sum_eq_zero fun t ht => ?_
    rw [Finset.mem_powersetCard] at ht
    by_contra hne
    have : t ⊆ Finset.univ.filter fun s => f s ≠ 0 := fun s hs =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h0 => hne (Finset.prod_eq_zero hs h0)⟩
    have := Finset.card_le_card this
    omega
  have all : ∀ j, e f j = e g j := fun j => by
    rcases le_or_gt j k with hj | hj
    · exact low j hj
    · rw [high f hf j hj, high g hg j hj]
  have poly : ((Finset.univ.val.map f).map fun r => X + C r).prod
      = ((Finset.univ.val.map g).map fun r => X + C r).prod := by
    rw [Multiset.prod_X_add_C_eq_sum_esymm, Multiset.prod_X_add_C_eq_sum_esymm]
    simp only [Multiset.card_map]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← MvPolynomial.aeval_esymm_eq_multiset_esymm σ K, ← MvPolynomial.aeval_esymm_eq_multiset_esymm σ K]
    exact congrArg (fun z => C z * X ^ _) (all j)
  have neg : ∀ s : Multiset K, (s.map fun r => X + C r) = (s.map Neg.neg).map fun a => X - C a := by
    intro s
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun r _ => by simp
  rw [neg, neg] at poly
  have := congrArg Polynomial.roots poly
  rw [roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at this
  exact Multiset.map_injective neg_injective this

/-- an integer vector with `∑ n = 0`, `∑ |n| ≤ 2k+1` and vanishing moments mod `Q` is zero -/
lemma eq_zero_of_moments {d k Q : ℕ} [Fact Q.Prime] (hdQ : d < Q) (hkQ : k < Q) (n : Fin d → ℤ)
    (h1 : ∑ i, |n i| ≤ 2 * k + 1) (h0 : ∑ i, n i = 0)
    (hm : ∀ j : Fin k, ∑ i, (n i : ZMod Q) * ((i : ℕ) + 1 : ZMod Q) ^ ((j : ℕ) + 1) = 0) : n = 0 := by
  classical
  set a : Fin d → ZMod Q := fun i => ((i : ℕ) + 1 : ℕ) with ha
  have ha0 : ∀ i, a i ≠ 0 := by
    intro i h
    rw [ha, ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd (Nat.succ_pos _) h
    have h2 : (i : ℕ) + 1 = Q := by have := i.isLt; omega
    have := i.isLt
    omega
  have hainj : Function.Injective a := by
    intro i j h
    rw [ha, ZMod.natCast_eq_natCast_iff] at h
    have := i.isLt
    have := j.isLt
    have := Nat.ModEq.eq_of_lt_of_lt h (by omega) (by omega)
    exact Fin.ext (by omega)
  -- positive and negative parts
  set P : Fin d → ℕ := fun i => (n i).toNat with hP
  set M : Fin d → ℕ := fun i => (-n i).toNat with hM
  have hPM : ∀ i, (n i) = (P i : ℤ) - (M i : ℤ) := fun i => by simp only [hP, hM]; omega
  have hsumP : ∑ i, (P i : ℤ) = ∑ i, (M i : ℤ) := by
    have : ∑ i, n i = ∑ i, (P i : ℤ) - ∑ i, (M i : ℤ) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => hPM i
    omega
  have habs : ∑ i, |n i| = ∑ i, (P i : ℤ) + ∑ i, (M i : ℤ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [hP, hM]
      rcases abs_cases (n i) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega
  have hPk : ∑ i, P i ≤ k := by
    have : ∑ i, (P i : ℤ) ≤ k := by omega
    exact_mod_cast this
  have hMk : ∑ i, M i ≤ k := by
    have : ∑ i, (M i : ℤ) ≤ k := by omega
    exact_mod_cast this
  have hPK : ∀ i, P i ≤ k := fun i =>
    (Finset.single_le_sum (f := P) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hPk
  have hMK : ∀ i, M i ≤ k := fun i =>
    (Finset.single_le_sum (f := M) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hMk
  set F : (Fin d → ℕ) → Fin d × Fin k → ZMod Q := fun P s => if (s.2 : ℕ) < P s.1 then a s.1 else 0
    with hF
  have count : ∀ (R : Fin d → ℕ), (∀ i, R i ≤ k) → ∀ (g : ZMod Q → ZMod Q), g 0 = 0 →
      ∑ s, g (F R s) = ∑ i, (R i : ZMod Q) * g (a i) := by
    intro R hR g hg
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hF, apply_ite g, hg]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    congr 2
    rw [show (Finset.univ.filter fun l : Fin k => (l : ℕ) < R i)
        = Finset.univ.map (Fin.castLEEmb (hR i)) from ?_]
    · simp
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun h => ⟨⟨l, h⟩, rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.isLt⟩
  have supp : ∀ (R : Fin d → ℕ), (∀ i, R i ≤ k) → ∑ i, R i ≤ k →
      (Finset.univ.filter fun s => F R s ≠ 0).card ≤ k := by
    intro R hR hRk
    have h : (Finset.univ.filter fun s => F R s ≠ 0).card = ∑ i, R i := by
      have e : (Finset.univ.filter fun s => F R s ≠ 0)
          = Finset.univ.filter fun s : Fin d × Fin k => (s.2 : ℕ) < R s.1 := by
        refine Finset.filter_congr fun s _ => ?_
        simp only [hF, ne_eq, ite_eq_right_iff, Classical.not_imp]
        exact ⟨fun h => h.1, fun h => ⟨h, ha0 _⟩⟩
      rw [e, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.card_filter, show (Finset.univ.filter fun l : Fin k => (l : ℕ) < R i)
          = Finset.univ.map (Fin.castLEEmb (hR i)) from ?_]
      · simp
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
      exact ⟨fun h => ⟨⟨l, h⟩, rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.isLt⟩
    omega
  have key : Finset.univ.val.map (F P) = Finset.univ.val.map (F M) := by
    refine map_eq_of_psum k _ _ (fun j hj hjk h => ?_) (supp P hPK hPk) (supp M hMK hMk)
      fun j hj hjk => ?_
    · rw [ZMod.natCast_eq_zero_iff] at h
      have := Nat.le_of_dvd hj h
      omega
    rw [count P hPK (· ^ j) (zero_pow (by omega)), count M hMK (· ^ j) (zero_pow (by omega))]
    have h := hm ⟨j - 1, by omega⟩
    have ej : j - 1 + 1 = j := by omega
    simp only [ej] at h
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (n i : ZMod Q) = (P i : ZMod Q) - (M i : ZMod Q) := by
      conv_lhs => rw [hPM i]
      push_cast; ring
    rw [this, ha]
    push_cast; ring
  funext i
  have h := congrArg (fun s => (s.map fun x => if x = a i then (1 : ZMod Q) else 0).sum) key
  simp only [Multiset.map_map] at h
  change ∑ s, (fun x => if x = a i then (1 : ZMod Q) else 0) (F P s)
    = ∑ s, (fun x => if x = a i then (1 : ZMod Q) else 0) (F M s) at h
  have h0i : (0 : ZMod Q) ≠ a i := fun h => ha0 i h.symm
  rw [count P hPK (fun x => if x = a i then 1 else 0) (ite_eq_right h0i),
    count M hMK (fun x => if x = a i then 1 else 0) (ite_eq_right h0i)] at h
  simp only [hainj.eq_iff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h
  rw [ZMod.natCast_eq_natCast_iff] at h
  have := Nat.ModEq.eq_of_lt_of_lt h (lt_of_le_of_lt (hPK i) hkQ) (lt_of_le_of_lt (hMK i) hkQ)
  have := hPM i
  simp only [Pi.zero_apply]
  omega

/-- the nodes -/
noncomputable def tnode (d k Q : ℕ) (b : ZMod (2 * k + 2) × (Fin k → ZMod Q)) : E d :=
  WithLp.toLp 2 fun i => 2 * π * ((b.1.val : ℝ) / (2 * k + 2 : ℕ)
    + ∑ j : Fin k, ((b.2 j).val : ℝ) * (((i : ℕ) + 1) ^ ((j : ℕ) + 1) : ℕ) / Q)

lemma exp_tnode {d k Q : ℕ} [NeZero Q] (n : Fin d → ℤ) (b : ZMod (2 * k + 2) × (Fin k → ZMod Q)) :
    Complex.exp (Complex.I * (⟪ivec n, tnode d k Q b⟫ : ℝ))
      = ZMod.stdAddChar (b.1 * ((∑ i, n i : ℤ) : ZMod (2 * k + 2)))
        * ∏ j : Fin k, ZMod.stdAddChar (b.2 j
          * ∑ i, (n i : ZMod Q) * ((i : ℕ) + 1 : ZMod Q) ^ ((j : ℕ) + 1)) := by
  have h0 : b.1 * ((∑ i, n i : ℤ) : ZMod (2 * k + 2))
      = (((b.1.val : ℤ) * ∑ i, n i : ℤ) : ZMod (2 * k + 2)) := by
    push_cast [ZMod.natCast_val, ZMod.cast_id]; rfl
  have h1 : ∀ j : Fin k, b.2 j * ∑ i, (n i : ZMod Q) * ((i : ℕ) + 1 : ZMod Q) ^ ((j : ℕ) + 1)
      = ((((b.2 j).val : ℤ) * ∑ i, n i * (((i : ℕ) : ℤ) + 1) ^ ((j : ℕ) + 1) : ℤ) : ZMod Q) := by
    intro j
    push_cast [ZMod.natCast_val, ZMod.cast_id]; rfl
  simp_rw [h0, h1, ZMod.stdAddChar_coe]
  rw [← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  rw [inner_ivec]
  simp only [tnode, Int.cast_mul, Int.cast_sum, Int.cast_natCast]
  push_cast
  have e : ∀ i : Fin d, (n i : ℂ) * (2 * π * ((b.1.val : ℂ) / (2 * k + 2)
        + ∑ j : Fin k, ((b.2 j).val : ℂ) * (((i : ℕ) : ℂ) + 1) ^ ((j : ℕ) + 1) / Q))
      = 2 * π * (b.1.val : ℂ) / (2 * k + 2) * n i
        + ∑ j : Fin k, 2 * π * ((b.2 j).val : ℂ) / Q * (n i * (((i : ℕ) : ℂ) + 1) ^ ((j : ℕ) + 1)) := by
    intro i
    rw [mul_add (2 * (π : ℂ)), mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_comm,
    ← Finset.mul_sum, mul_add, Finset.mul_sum (a := Complex.I)]
  congr 1
  · ring
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  ring

end SGF.TorusCub

open SGF SGF.Trig SGF.Nine SGF.TorusCub in
theorem SGF.torus_cubature (k : ℕ) (hk : 1 ≤ k) : ∃ C : ℝ, ∀ᶠ d : ℕ in atTop,
    ∃ (N : ℕ) (w : Fin N → E d) (om : Fin N → ℝ), (N : ℝ) ≤ C * (d : ℝ) ^ k ∧
      IsCubature (standardPeriods d) (2 * k + 2) w om := by
  refine ⟨(2 * k + 2) * 2 ^ k, eventually_atTop.2 ⟨2 * k + 3, fun d hd => ?_⟩⟩
  obtain ⟨Q, hQ, hdQ, hQd⟩ := Nat.exists_prime_lt_and_le_two_mul d (by omega)
  have : Fact Q.Prime := ⟨hQ⟩
  have hdist : ∀ b b' : ZMod (2 * k + 2) × (Fin k → ZMod Q), b ≠ b' →
      tnode d k Q b - tnode d k Q b' ∉ standardPeriods d := by
    intro b b' hne hmem
    apply hne
    set D0 : ℤ := (b.1.val : ℤ) - b'.1.val with hD0
    set D : Fin k → ℤ := fun j => ((b.2 j).val : ℤ) - (b'.2 j).val with hD
    have hco : ∀ i : Fin d, ∃ m : ℤ, D0 * Q
        + (2 * k + 2 : ℕ) * ∑ j, D j * (((i : ℕ) : ℤ) + 1) ^ ((j : ℕ) + 1)
          = m * ((2 * k + 2 : ℕ) * Q) := by
      intro i
      obtain ⟨m, hm⟩ := coord_mem_standardPeriods hmem i
      refine ⟨m, ?_⟩
      have hQ0 : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne_zero
      have hK0 : ((2 * k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have e : (tnode d k Q b - tnode d k Q b') i = 2 * π * ((D0 : ℝ) / (2 * k + 2 : ℕ)
          + (∑ j, (D j : ℝ) * (((i : ℕ) : ℝ) + 1) ^ ((j : ℕ) + 1)) / Q) := by
        have es : ∑ j, (D j : ℝ) * (((i : ℕ) : ℝ) + 1) ^ ((j : ℕ) + 1) / Q
            = ∑ j : Fin k, ((b.2 j).val : ℝ) * (((i : ℕ) + 1) ^ ((j : ℕ) + 1) : ℕ) / Q
              - ∑ j : Fin k, ((b'.2 j).val : ℝ) * (((i : ℕ) + 1) ^ ((j : ℕ) + 1) : ℕ) / Q := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [hD, Int.cast_sub, Int.cast_natCast, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
          ring
        rw [Finset.sum_div, es]
        simp only [tnode, PiLp.sub_apply, hD0, Int.cast_sub, Int.cast_natCast]
        ring
      rw [e] at hm
      have h2 := mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) hm
      field_simp at h2
      have h3 : (D0 : ℝ) * Q + (2 * k + 2 : ℕ) * ∑ j, (D j : ℝ) * (((i : ℕ) : ℝ) + 1) ^ ((j : ℕ) + 1)
          = m * ((2 * k + 2 : ℕ) * Q) := by
        push_cast
        push_cast at h2
        linear_combination h2
      exact_mod_cast h3
    have hcop : IsCoprime ((2 * k + 2 : ℕ) : ℤ) (Q : ℤ) := by
      rw [Nat.isCoprime_iff_coprime, Nat.coprime_comm, hQ.coprime_iff_not_dvd]
      intro h
      have := Nat.le_of_dvd (by omega) h
      omega
    have hD00 : D0 = 0 := by
      obtain ⟨m, hm⟩ := hco ⟨0, by omega⟩
      have h : ((2 * k + 2 : ℕ) : ℤ) ∣ D0 * Q := by
        refine ⟨m * Q - ∑ j, D j * (((0 : ℕ) : ℤ) + 1) ^ ((j : ℕ) + 1), ?_⟩
        linear_combination hm
      have h' := hcop.dvd_of_dvd_mul_right h
      refine Int.eq_zero_of_abs_lt_dvd h' ?_
      have := ZMod.val_lt b.1
      have := ZMod.val_lt b'.1
      rw [abs_lt]; omega
    have hsum : ∀ i : Fin d, ∑ j, (D j : ZMod Q) * ((i : ℕ) + 1 : ZMod Q) ^ ((j : ℕ) + 1) = 0 := by
      intro i
      obtain ⟨m, hm⟩ := hco i
      rw [hD00, zero_mul, zero_add] at hm
      have h : ∑ j, D j * (((i : ℕ) : ℤ) + 1) ^ ((j : ℕ) + 1) = m * Q := by
        have h0 : ((2 * k + 2 : ℕ) : ℤ) ≠ 0 := by positivity
        exact mul_left_cancel₀ h0 (by rw [hm]; ring)
      have := congrArg (fun z : ℤ => (z : ZMod Q)) h
      simpa using this
    have hpoly : (∑ j : Fin k, C (D j : ZMod Q) * X ^ ((j : ℕ) + 1)) = 0 := by
      set p := ∑ j : Fin k, C (D j : ZMod Q) * X ^ ((j : ℕ) + 1) with hp
      refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
        (f := fun i : Fin d => (((i : ℕ) + 1 : ℕ) : ZMod Q)) ?_ (fun i => ?_) ?_
      · intro i j h
        simp only [ZMod.natCast_eq_natCast_iff] at h
        have := i.isLt
        have := j.isLt
        have := Nat.ModEq.eq_of_lt_of_lt h (by omega) (by omega)
        exact Fin.ext (by omega)
      · simp only [hp, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Nat.cast_add,
          Nat.cast_one]
        exact hsum i
      · have : p.natDegree ≤ k := by
          refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
          exact (natDegree_C_mul_X_pow_le _ _).trans (by have := j.isLt; omega)
        rw [Fintype.card_fin]; omega
    have hDj : ∀ j, b.2 j = b'.2 j := by
      intro j
      have h := congrArg (fun p => p.coeff ((j : ℕ) + 1)) hpoly
      simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at h
      rw [Finset.sum_eq_single j (fun l _ hl => ?_) (by simp)] at h
      · simp only [if_true, mul_one, hD, Int.cast_sub, Int.cast_natCast, ZMod.natCast_val,
          ZMod.cast_id, sub_eq_zero] at h
        rwa [ZMod.intCast_zmod_cast, ZMod.intCast_zmod_cast] at h
      · rw [if_neg (fun h => hl (Fin.ext (by omega))), mul_zero]
    refine Prod.ext (ZMod.val_injective _ ?_) (funext hDj)
    omega
  refine ⟨_, _, _, ?_, isCubature_of_fintype (ι := ZMod (2 * k + 2) × (Fin k → ZMod Q))
    (standardPeriods d) _ (tnode d k Q) hdist fun l hl hl0 hlM => ?_⟩
  · have h : Fintype.card (ZMod (2 * k + 2) × (Fin k → ZMod Q)) = (2 * k + 2) * Q ^ k := by
      rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, ZMod.card, Fintype.card_fin]
    rw [h]
    have : (Q : ℝ) ≤ 2 * d := by exact_mod_cast hQd
    have h' : (Q : ℝ) ^ k ≤ (2 * d) ^ k := pow_le_pow_left₀ (by positivity) this k
    push_cast
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left h' (by positivity)
  obtain ⟨n, rfl⟩ := exists_ivec_of_mem_frequencies hl
  rw [norm_sq_ivec] at hlM
  have hn2 : ∑ i, n i ^ 2 < 2 * k + 2 := by exact_mod_cast hlM
  have habs : ∑ i, |n i| ≤ 2 * k + 1 := by
    have : ∑ i, |n i| ≤ ∑ i, n i ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← sq_abs, sq]
      rcases eq_or_lt_of_le (abs_nonneg (n i)) with h | h
      · rw [← h]; simp
      · exact le_mul_of_one_le_left (abs_nonneg _) (by omega)
    omega
  rw [Finset.sum_congr rfl fun b _ => exp_tnode n b, Fintype.sum_prod_type]
  simp only
  rw [← Finset.sum_mul_sum, ← Fintype.prod_sum (fun (j : Fin k) (x : ZMod Q) => ZMod.stdAddChar
      (x * ∑ i, (n i : ZMod Q) * ((i : ℕ) + 1 : ZMod Q) ^ ((j : ℕ) + 1))),
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _)]
  simp only [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _)]
  split_ifs with h
  swap
  · simp
  by_cases hm : ∀ j : Fin k, ∑ i, (n i : ZMod Q) * ((i : ℕ) + 1 : ZMod Q) ^ ((j : ℕ) + 1) = 0
  swap
  · obtain ⟨j, hj⟩ := not_forall.1 hm
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), mul_zero]
  refine absurd ?_ hl0
  have h0 : ∑ i, n i = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    refine Int.eq_zero_of_abs_lt_dvd h ?_
    have := Finset.abs_sum_le_sum_abs n Finset.univ
    push_cast
    omega
  have := eq_zero_of_moments (by omega) (by omega) n habs h0 hm
  ext i
  simp [ivec, this]
