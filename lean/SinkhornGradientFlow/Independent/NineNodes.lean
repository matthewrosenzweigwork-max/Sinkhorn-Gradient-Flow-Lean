module
public import SinkhornGradientFlow.Independent.CubatureSetup

/-!
# The cubature of Lemma 5.8 (`lem:nine`, manuscript line 7016)

The nodes are `(π/2)(p𝟏 + 2b)` with `p ∈ ℤ/2` and `b ∈ (ℤ/2)^d` of even weight on the first eight
coordinates. Here `d = 9 + e`.
-/

@[expose] public section
open MeasureTheory Filter Topology Set Real
open scoped RealInnerProductSpace
noncomputable section
namespace SGF.Nine
open SGF.Trig

variable (e : ℕ)

/-- weight of `b` on the first eight coordinates -/
def wt8 (b : Fin (9 + e) → Fin 2) : ℕ := ∑ i : Fin 8, (b (Fin.castAdd e i.castSucc) : ℕ)

abbrev Node := {x : Fin 2 × (Fin (9 + e) → Fin 2) // Even (wt8 e x.2)}

instance : Nonempty (Node e) := ⟨⟨(0, 0), by simp [wt8]⟩⟩

def nodeW (x : Node e) : E (9 + e) :=
  WithLp.toLp 2 fun i => π / 2 * ((x.1.1 : ℕ) + 2 * (x.1.2 i : ℕ))

/-- the integer vector `n` as a point of `E` -/
def ivec {d : ℕ} (n : Fin d → ℤ) : E d := WithLp.toLp 2 fun i => (n i : ℝ)

lemma inner_ivec {d : ℕ} (n : Fin d → ℤ) (v : E d) : ⟪ivec n, v⟫ = ∑ i, (n i : ℝ) * v i := by
  simp [ivec, PiLp.inner_apply, mul_comm]

lemma norm_sq_ivec {d : ℕ} (n : Fin d → ℤ) : ‖ivec n‖ ^ 2 = ((∑ i, n i ^ 2 : ℤ) : ℝ) := by
  simp [ivec, PiLp.norm_sq_eq_of_L2]

lemma inner_ivec_nodeW (n : Fin (9 + e) → ℤ) (x : Node e) :
    ⟪ivec n, nodeW e x⟫
      = π / 2 * ((((x.1.1 : ℕ) : ℤ) * (∑ i, n i) + 2 * ∑ i, n i * ((x.1.2 i : ℕ) : ℤ) : ℤ) : ℝ) := by
  rw [inner_ivec]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [nodeW]; ring

lemma coord_mem_standardPeriods {d : ℕ} {x : E d} (hx : x ∈ standardPeriods d) (i : Fin d) :
    ∃ k : ℤ, x i = 2 * π * k := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    refine ⟨if i = j then 1 else 0, ?_⟩
    split_ifs with h <;> simp [h]
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨k, hk⟩ := hy
    obtain ⟨l, hl⟩ := hz
    exact ⟨k + l, by simp [hk, hl]; ring⟩
  | smul a y _ hy =>
    obtain ⟨k, hk⟩ := hy
    exact ⟨a * k, by simp [hk]; ring⟩

lemma ivec_mem_frequencies {d : ℕ} (n : Fin d → ℤ) : ivec n ∈ frequencies (standardPeriods d) := by
  intro x hx
  choose k hk using coord_mem_standardPeriods hx
  refine ⟨∑ i, n i * k i, ?_⟩
  rw [inner_ivec]
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hk i]; ring

lemma exists_ivec_of_mem_frequencies {d : ℕ} {l : E d} (hl : l ∈ frequencies (standardPeriods d)) :
    ∃ n : Fin d → ℤ, l = ivec n := by
  have h : ∀ i, ∃ k : ℤ, l i = k := by
    intro i
    have hm : (2 * π) • EuclideanSpace.single i (1 : ℝ) ∈ standardPeriods d :=
      Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨k, hk⟩ := hl _ hm
    rw [real_inner_smul_right, EuclideanSpace.inner_single_right] at hk
    simp only [one_mul, conj_trivial] at hk
    exact ⟨k, mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) hk⟩
  choose n hn using h
  exact ⟨n, by ext i; simp [ivec, hn i]⟩

lemma nodeW_distinct (x y : Node e) (h : x ≠ y) : nodeW e x - nodeW e y ∉ standardPeriods (9 + e) := by
  intro hm
  have key : ∀ i : Fin (9 + e), ((x.1.1 : ℕ) : ℤ) + 2 * (x.1.2 i : ℕ)
      = ((y.1.1 : ℕ) : ℤ) + 2 * (y.1.2 i : ℕ) := by
    intro i
    obtain ⟨k, hk⟩ := coord_mem_standardPeriods hm i
    have : (((x.1.1 : ℕ) : ℤ) + 2 * (x.1.2 i : ℕ)) - (((y.1.1 : ℕ) : ℤ) + 2 * (y.1.2 i : ℕ))
        = 4 * k := by
      have h2 : π / 2 * ((((x.1.1 : ℕ) : ℝ) + 2 * (x.1.2 i : ℕ))
          - (((y.1.1 : ℕ) : ℝ) + 2 * (y.1.2 i : ℕ))) = π / 2 * (4 * k) := by
        have : (nodeW e x - nodeW e y) i = π / 2 * (((x.1.1 : ℕ) : ℝ) + 2 * (x.1.2 i : ℕ))
            - π / 2 * (((y.1.1 : ℕ) : ℝ) + 2 * (y.1.2 i : ℕ)) := by simp [nodeW]
        rw [mul_sub, ← this, hk]; ring
      have := mul_left_cancel₀ (by positivity : (π / 2 : ℝ) ≠ 0) h2
      exact_mod_cast this
    have := (x.1.1).isLt
    have := (y.1.1).isLt
    have := (x.1.2 i).isLt
    have := (y.1.2 i).isLt
    omega
  refine h (Subtype.ext (Prod.ext ?_ (funext fun i => ?_)))
  · have := key 0
    have := (x.1.1).isLt
    have := (y.1.1).isLt
    have := (x.1.2 0).isLt
    have := (y.1.2 0).isLt
    exact Fin.ext (by omega)
  · have := key i
    have := (x.1.1).isLt
    have := (y.1.1).isLt
    have := (x.1.2 i).isLt
    have := (y.1.2 i).isLt
    exact Fin.ext (by omega)

/-- a sum over a finite set vanishes if an involution negates every term -/
lemma sum_eq_zero_of_flip {ι : Type*} [Fintype ι] (σ : ι → ι) (hσ : Function.Involutive σ)
    (f : ι → ℂ) (h : ∀ x, f (σ x) = -f x) : ∑ x, f x = 0 := by
  have h1 : ∑ x, f (σ x) = ∑ x, f x := Equiv.sum_comp (Function.Involutive.toPerm σ hσ) f
  simp_rw [h, Finset.sum_neg_distrib] at h1
  exact self_eq_neg.1 h1.symm

lemma exp_pi_half_odd (a : ℤ) (k : ℤ) (hk : Odd k) :
    Complex.exp (Complex.I * ((π / 2 * ((a + 2 * k : ℤ) : ℝ) : ℝ)))
      = -Complex.exp (Complex.I * ((π / 2 * (a : ℝ) : ℝ))) := by
  obtain ⟨j, rfl⟩ := hk
  have e : Complex.I * ((π / 2 * ((a + 2 * (2 * j + 1) : ℤ) : ℝ) : ℝ))
      = Complex.I * ((π / 2 * (a : ℝ) : ℝ)) + π * Complex.I + j * (2 * π * Complex.I) := by
    push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I]
  ring

/-- translation by an even-weight `b'` -/
def shift (b' : Fin (9 + e) → Fin 2) (hb : Even (wt8 e b')) (x : Node e) : Node e :=
  ⟨(x.1.1, x.1.2 + b'), by
    have h : ∀ u v : Fin 2, ((u + v : Fin 2) : ℕ) + 2 * ((u : ℕ) * v) = u + v := by decide
    have : wt8 e (x.1.2 + b') + 2 * (∑ i : Fin 8, (x.1.2 (Fin.castAdd e i.castSucc) : ℕ)
        * (b' (Fin.castAdd e i.castSucc) : ℕ)) = wt8 e x.1.2 + wt8 e b' := by
      simp only [wt8, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => h _ _
    have h1 := x.2
    show Even (wt8 e (x.1.2 + b'))
    rw [Nat.even_iff] at h1 hb ⊢
    omega⟩

lemma shift_involutive (b' : Fin (9 + e) → Fin 2) (hb : Even (wt8 e b')) :
    Function.Involutive (shift e b' hb) := by
  intro x
  refine Subtype.ext (Prod.ext rfl (funext fun i => ?_))
  have : ∀ u v : Fin 2, u + v + v = u := by decide
  exact this _ _

lemma cancel_of_shift (n : Fin (9 + e) → ℤ) (b' : Fin (9 + e) → Fin 2) (hb : Even (wt8 e b'))
    (hodd : Odd (∑ i, n i * ((b' i : ℕ) : ℤ))) :
    ∑ x : Node e, Complex.exp (Complex.I * (⟪ivec n, nodeW e x⟫ : ℝ)) = 0 := by
  refine sum_eq_zero_of_flip _ (shift_involutive e b' hb) _ fun x => ?_
  have h : ∀ u v : Fin 2, (((u + v : Fin 2) : ℕ) : ℤ) = u + v - 2 * ((u : ℕ) * (v : ℕ)) := by decide
  rw [inner_ivec_nodeW, inner_ivec_nodeW]
  set A := ((x.1.1 : ℕ) : ℤ) * (∑ i, n i) + 2 * ∑ i, n i * ((x.1.2 i : ℕ) : ℤ) with hA
  set k := ∑ i, n i * ((b' i : ℕ) : ℤ) - 2 * ∑ i, n i * ((x.1.2 i : ℕ) : ℤ) * ((b' i : ℕ) : ℤ) with hk
  have e1 : (((shift e b' hb x).1.1 : ℕ) : ℤ) * (∑ i, n i)
      + 2 * ∑ i, n i * (((shift e b' hb x).1.2 i : ℕ) : ℤ) = A + 2 * k := by
    have : ∑ i, n i * (((shift e b' hb x).1.2 i : ℕ) : ℤ)
        = ∑ i, n i * ((x.1.2 i : ℕ) : ℤ) + k := by
      rw [hk, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [shift, Pi.add_apply, h]
      ring
    rw [this, hA]
    simp only [shift]
    ring
  rw [e1]
  refine exp_pi_half_odd A k ?_
  rw [hk]
  exact hodd.sub_even (even_two_mul _)

/-- the characters with `0 < |n|² < 8` average to zero -/
lemma node_cancel (n : Fin (9 + e) → ℤ) (h0 : n ≠ 0) (h8 : ∑ i, n i ^ 2 < 8) :
    ∑ x : Node e, Complex.exp (Complex.I * (⟪ivec n, nodeW e x⟫ : ℝ)) = 0 := by
  classical
  have hsingle : ∀ j : Fin (9 + e), ∑ i, n i * (((Pi.single j 1 : Fin (9 + e) → Fin 2) i : ℕ) : ℤ)
      = n j := by
    intro j
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  have hw : ∀ j : Fin (9 + e), wt8 e (Pi.single j 1)
      = ∑ i : Fin 8, if Fin.castAdd e i.castSucc = j then 1 else 0 := by
    intro j
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.single_apply]
    split_ifs <;> rfl
  -- coordinates outside the first eight
  by_cases hA : ∃ j : Fin (9 + e), 8 ≤ (j : ℕ) ∧ Odd (n j)
  · obtain ⟨j, hj, ho⟩ := hA
    refine cancel_of_shift e n (Pi.single j 1) ?_ (by rwa [hsingle])
    rw [hw, Finset.sum_eq_zero]
    · exact Even.zero
    intro i _
    refine if_neg fun h => ?_
    have := congrArg (fun x : Fin (9 + e) => (x : ℕ)) h
    simp only [Fin.val_castAdd, Fin.val_castSucc] at this
    omega
  -- different parities inside the first eight
  by_cases hB : ∃ i : Fin 8, ¬ Even (n (Fin.castAdd e i.castSucc) - n 0)
  · obtain ⟨i, hi⟩ := hB
    set j : Fin (9 + e) := Fin.castAdd e i.castSucc with hj
    have hj0 : j ≠ 0 := by
      intro h; rw [h] at hi; simp at hi
    have hb : ∀ k, (((Pi.single j 1 + Pi.single 0 1 : Fin (9 + e) → Fin 2) k : ℕ) : ℤ)
        = ((Pi.single j 1 : Fin (9 + e) → Fin 2) k : ℕ) + ((Pi.single 0 1 : Fin (9 + e) → Fin 2) k : ℕ) := by
      intro k
      by_cases hk : k = j
      · subst hk; simp [hj0]
      · simp [hk]
    have hbn : ∀ k, ((Pi.single j 1 + Pi.single 0 1 : Fin (9 + e) → Fin 2) k : ℕ)
        = ((Pi.single j 1 : Fin (9 + e) → Fin 2) k : ℕ) + ((Pi.single 0 1 : Fin (9 + e) → Fin 2) k : ℕ) :=
      fun k => by exact_mod_cast hb k
    refine cancel_of_shift e n (Pi.single j 1 + Pi.single 0 1) ?_ ?_
    · have : wt8 e (Pi.single j 1 + Pi.single 0 1) = wt8 e (Pi.single j 1) + wt8 e (Pi.single 0 1) := by
        simp only [wt8, hbn, Finset.sum_add_distrib]
      have h1 : ∀ k : Fin 8, wt8 e (Pi.single (Fin.castAdd e k.castSucc) 1) = 1 := by
        intro k
        rw [hw, Finset.sum_eq_single k]
        · simp
        · intro i' _ h
          exact if_neg fun hc => h (Fin.castSucc_injective _ (Fin.castAdd_injective _ _ hc))
        · simp
      have h10 : wt8 e (Pi.single 0 1) = 1 := h1 0
      rw [this, hj, h1 i, h10]
      exact even_two
    · simp_rw [hb, mul_add, Finset.sum_add_distrib, hsingle]
      rw [Int.odd_iff]
      rw [Int.even_iff] at hi
      omega
  -- now all of the first eight have the parity of `n 0`, the others are even
  push Not at hA hB
  have hsq : ∀ i, 0 ≤ n i ^ 2 := fun i => sq_nonneg _
  have h0e : Even (n 0) := by
    by_contra hodd
    rw [Int.not_even_iff_odd] at hodd
    have h1 : ∀ i : Fin 8, (1 : ℤ) ≤ n (Fin.castAdd e i.castSucc) ^ 2 := by
      intro i
      have : n (Fin.castAdd e i.castSucc) ≠ 0 := by
        intro h
        have := hB i
        rw [h, zero_sub, even_neg] at this
        exact Int.not_even_iff_odd.2 hodd this
      have := pow_two_pos_of_ne_zero this
      omega
    have h2 : (8 : ℤ) ≤ ∑ i : Fin 8, n (Fin.castAdd e i.castSucc) ^ 2 := by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => h1 i
    have h3 : ∑ i : Fin 8, n (Fin.castAdd e i.castSucc) ^ 2 ≤ ∑ i, n i ^ 2 := by
      have := Finset.sum_le_sum_of_subset_of_nonneg
        (s := Finset.univ.map ((Fin.castSuccEmb (n := 8)).trans (Fin.castAddEmb e)))
        (t := Finset.univ) (f := fun i => n i ^ 2) (Finset.subset_univ _) fun i _ _ => hsq i
      rwa [Finset.sum_map] at this
    omega
  have heven : ∀ i, Even (n i) := by
    intro i
    by_cases hi : (i : ℕ) < 8
    · have h := hB ⟨i, hi⟩
      have e' : Fin.castAdd e (⟨(i : ℕ), hi⟩ : Fin 8).castSucc = i := Fin.ext rfl
      rw [e'] at h
      simpa using h.add h0e
    · exact hA i (by omega)
  choose m hm using fun i => even_iff_two_dvd.1 (heven i)
  have hm2 : ∑ i, m i ^ 2 = 1 := by
    have h4 : ∑ i, n i ^ 2 = 4 * ∑ i, m i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hm i]; ring
    have hpos : 0 < ∑ i, m i ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
      have hmi : m i ≠ 0 := by
        intro h; apply hi; rw [hm i, h]; rfl
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, pow_two_pos_of_ne_zero hmi⟩
    omega
  have hmodd : Odd (∑ i, m i) := by
    have h1 : Even (∑ i, m i ^ 2 - ∑ i, m i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.even_sum _ fun i _ => ?_
      have : m i ^ 2 - m i = m i * (m i - 1) := by ring
      rw [this]
      exact Int.even_mul_pred_self _
    rw [hm2] at h1
    rw [Int.odd_iff]
    rw [Int.even_iff] at h1
    omega
  let σ : Node e → Node e := fun x => ⟨(x.1.1 + 1, x.1.2), x.2⟩
  have hσ : Function.Involutive σ := by
    intro x
    refine Subtype.ext (Prod.ext ?_ rfl)
    have : ∀ u : Fin 2, u + 1 + 1 = u := by decide
    exact this _
  refine sum_eq_zero_of_flip σ hσ _ fun x => ?_
  have hsum : ∑ i, n i = 2 * ∑ i, m i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => hm i
  have hp : ∀ u : Fin 2, ∃ s : ℤ, Odd s ∧ (((u + 1 : Fin 2) : ℕ) : ℤ) = (u : ℕ) + s := by
    intro u
    fin_cases u
    · exact ⟨1, odd_one, rfl⟩
    · exact ⟨-1, odd_one.neg, rfl⟩
  obtain ⟨s, hs, hu⟩ := hp x.1.1
  rw [inner_ivec_nodeW, inner_ivec_nodeW]
  set A := ((x.1.1 : ℕ) : ℤ) * (∑ i, n i) + 2 * ∑ i, n i * ((x.1.2 i : ℕ) : ℤ) with hA'
  have e1 : (((σ x).1.1 : ℕ) : ℤ) * (∑ i, n i) + 2 * ∑ i, n i * (((σ x).1.2 i : ℕ) : ℤ)
      = A + 2 * (s * ∑ i, m i) := by
    simp only [σ, hu, hA', hsum]
    ring
  rw [e1]
  exact exp_pi_half_odd A _ (hs.mul hmodd)

end SGF.Nine
