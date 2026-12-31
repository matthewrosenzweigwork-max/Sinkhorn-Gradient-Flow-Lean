module
public import SinkhornGradientFlow.Independent.NineNodes
public import SinkhornGradientFlow.Independent.NineHessA
public import SinkhornGradientFlow.Independent.NineHessB

/-!
# Lemma 5.8 (`lem:nine`, manuscript line 7000): cubature in dimensions nine and higher

All characters involved are products of three characters `ξ, η, ζ`, so the Hessian, value and
gradient identities live on the eight sign classes. The frequencies on the first nine coordinates are
integer data checked by the kernel; the frequencies `b ± 2e_k`, `k > 9`, are treated directly.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped RealInnerProductSpace
noncomputable section
namespace SGF.Nine
open SGF.Trig

abbrev Cls := Fin 3 → Fin 2

def cl (c : Cls) : List ℕ := List.ofFn fun i => (c i : ℕ)

def flip (c : Cls) : Cls := fun i => c i + 1

/-- index of the rows on the first nine coordinates -/
abbrev K0 := Fin rows.length

/-- all frequencies: the table, and `b ± 2e_{10+k}`, `c ± 2e_{10+k}` -/
abbrev Idx (e : ℕ) := K0 ⊕ (Fin e × Fin 2 × Fin 2)

def odd (r : Row) : Prop := (r.x + r.y + r.z) % 2 = 1

instance (r : Row) : Decidable (odd r) := by unfold odd; infer_instance

def pairv (q : Fin 2) (j : ℕ) : ℤ := if q = 0 then bv j else cv j

def two (s : Fin 2) : ℤ := if s = 0 then 2 else -2

def freqN (e : ℕ) : Idx e → Fin (9 + e) → ℤ
  | .inl r => Fin.append (fun i : Fin 9 => rows[r].at i) 0
  | .inr (k, q, s) => Fin.append (fun i : Fin 9 => pairv q i) (Pi.single k (two s))

def tauE (e : ℕ) (c : Cls) : E (9 + e) :=
  WithLp.toLp 2 (Fin.append (fun i : Fin 9 => (tau (cl c) i : ℝ)) 0)

def cls {e : ℕ} (x : Node e) : Cls :=
  let B : Fin 9 → ℕ := fun i => (x.1.2 (Fin.castAdd e i) : ℕ)
  ![Fin.ofNat 2 (B 0 + B 1 + B 2 + B 8), Fin.ofNat 2 ((x.1.1 : ℕ) + B 3 + B 4),
    Fin.ofNat 2 ((x.1.1 : ℕ) + B 5 + B 6)]

/-- the value of a frequency's character on the sign classes -/
def chi (e : ℕ) : Idx e → Cls → ℝ
  | .inl r, c => (sig (cl c) rows[r] : ℝ)
  | .inr (_, q, _), c => (sgn1 (c q.succ : ℕ) : ℝ)

lemma rows_length (r : K0) : rows[r].m.length = 9 := by
  have h := rows_ok rows[r] (List.getElem_mem _)
  simp only [checkRow, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1

/-- the parity facts of a row -/
lemma row_facts (r : K0) :
    (∀ i : Fin 9, ((rows[r].at i : ℤ) : ZMod 2)
      = rows[r].x * (if (i : ℕ) < 3 ∨ (i : ℕ) = 8 then 1 else 0)
        + rows[r].y * (if (i : ℕ) = 3 ∨ (i : ℕ) = 4 then 1 else 0)
        + rows[r].z * (if (i : ℕ) = 5 ∨ (i : ℕ) = 6 then 1 else 0)
        + rows[r].κ * (if (i : ℕ) < 8 then 1 else 0)) ∧
    (∃ h : ℤ, ∑ i : Fin 9, rows[r].at i = 2 * h ∧ (h : ZMod 2) = rows[r].y + rows[r].z) ∧
    (∑ i : Fin 9, rows[r].at i ^ 2 ≤ 6) ∧
    (odd rows[r] → rows[r].a0 = 0 ∧ rows[r].a1 = 0) ∧
    (¬odd rows[r] → rows[r].b0 = 0 ∧ rows[r].b1 = 0) := by
  have h := rows_ok rows[r] (List.getElem_mem _)
  simp only [checkRow, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hlen, hpar⟩, hm2⟩, hh⟩, hn⟩, hab⟩ := h
  have hsum : ∀ f : ℤ → ℤ, ∑ i : Fin 9, f (rows[r].at i) = (rows[r].m.map f).sum := by
    intro f
    have e9 : ∀ l : List ℤ, l.length = 9 → ∑ i : Fin 9, f (l.getD i 0) = (l.map f).sum := by
      intro l hl
      match l, hl with
      | [a, b, c, d, g, h, i, j, k], _ => simp [Fin.sum_univ_succ]
    exact e9 _ hlen
  have cast0 : ∀ a b : ℤ, (a - b) % 2 = 0 → (a : ZMod 2) = b := by
    intro a b hab
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    omega
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_⟩
  · have := cast0 _ _ (hpar i i.2)
    push_cast at this
    exact this
  · have hs : ∑ i : Fin 9, rows[r].at i = rows[r].m.sum := by
      simpa using hsum id
    refine ⟨rows[r].m.sum / 2, by rw [hs]; omega, ?_⟩
    have := cast0 _ _ hh
    push_cast at this
    exact this
  · rwa [nsum_eq] at hn
  · intro ho
    unfold odd at ho
    rw [if_pos ho] at hab
    simpa using hab
  · intro ho
    unfold odd at ho
    rw [if_neg ho] at hab
    simpa using hab

lemma freqN_inl {e : ℕ} (r : K0) (f : Fin (9 + e) → ℝ) :
    ∑ i, (freqN e (.inl r) i : ℝ) * f i = ∑ i : Fin 9, (rows[r].at i : ℝ) * f (Fin.castAdd e i) := by
  rw [Fin.sum_univ_add]
  simp [freqN]

lemma freqN_inr {e : ℕ} (k : Fin e) (q s : Fin 2) (f : Fin (9 + e) → ℝ) :
    ∑ i, (freqN e (.inr (k, q, s)) i : ℝ) * f i
      = ∑ i : Fin 9, (pairv q i : ℝ) * f (Fin.castAdd e i) + (two s : ℝ) * f (Fin.natAdd 9 k) := by
  rw [Fin.sum_univ_add]
  simp only [freqN, Fin.append_left, Fin.append_right]
  congr 1
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
  simp

lemma freqN_sum_inl {e : ℕ} (r : K0) :
    ∑ i, freqN e (.inl r) i = ∑ i : Fin 9, rows[r].at i := by
  rw [Fin.sum_univ_add]
  simp [freqN]

lemma freqN_sum_inr {e : ℕ} (k : Fin e) (q s : Fin 2) :
    ∑ i, freqN e (.inr (k, q, s)) i = two s := by
  have h : ∀ q : Fin 2, ∑ i : Fin 9, pairv q i = 0 := by decide
  rw [Fin.sum_univ_add]
  simp only [freqN, Fin.append_left, Fin.append_right, h q, zero_add]
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
  simp

lemma freqN_norm (e : ℕ) (κ : Idx e) : ∑ i, freqN e κ i ^ 2 ≤ 6 := by
  rcases κ with r | ⟨k, q, s⟩
  · rw [Fin.sum_univ_add]
    simp only [freqN, Fin.append_left, Fin.append_right, Pi.zero_apply]
    simpa using (row_facts r).2.2.1
  · have h : ∀ q : Fin 2, ∑ i : Fin 9, pairv q i ^ 2 = 2 := by decide
    have h2 : two s ^ 2 = 4 := by
      revert s; decide
    rw [Fin.sum_univ_add]
    simp only [freqN, Fin.append_left, Fin.append_right, h q]
    rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
    simp [h2]

lemma two_half (s : Fin 2) : ∃ h : ℤ, two s = 2 * h ∧ (h : ZMod 2) = 1 := by
  fin_cases s
  · exact ⟨1, rfl, by simp⟩
  · exact ⟨-1, rfl, by decide⟩

/-- the phase of a node at a frequency is `π N` with `(-1)^N` the character of its class -/
lemma phase {e : ℕ} (κ : Idx e) (x : Node e) :
    ∃ N : ℤ, ⟪ivec (freqN e κ), nodeW e x⟫ = N * π ∧ (-1 : ℝ) ^ N = chi e κ (cls x) := by
  set p : ℤ := ((x.1.1 : ℕ) : ℤ) with hp
  set B : Fin 9 → ℤ := fun i => ((x.1.2 (Fin.castAdd e i) : ℕ) : ℤ) with hB
  have h8 : ((B 0 + B 1 + B 2 + B 3 + B 4 + B 5 + B 6 + B 7 : ℤ) : ZMod 2) = 0 := by
    have h := x.2
    rw [wt8, Nat.even_iff] at h
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty] at h
    have h' : (B 0 + B 1 + B 2 + B 3 + B 4 + B 5 + B 6 + B 7) % 2 = 0 := by
      have e0 : ∀ i : Fin 8, ((x.1.2 (Fin.castAdd e i.castSucc) : ℕ) : ℤ) = B i.castSucc := fun _ => rfl
      have h2 : ((∑ i : Fin 8, (x.1.2 (Fin.castAdd e i.castSucc) : ℕ) : ℕ) : ℤ)
          = B 0 + B 1 + B 2 + B 3 + B 4 + B 5 + B 6 + B 7 := by
        rw [Nat.cast_sum]
        simp only [e0, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
        simp only [add_assoc]
        rfl
      have h3 : (∑ i : Fin 8, (x.1.2 (Fin.castAdd e i.castSucc) : ℕ)) % 2 = 0 := by
        have h4 := x.2
        rwa [wt8, Nat.even_iff] at h4
      omega
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    omega
  have hcls : ∀ (q : Fin 3), (-1 : ℝ) ^ ((cls x q : ℕ))
      = (-1 : ℝ) ^ (![B 0 + B 1 + B 2 + B 8, p + B 3 + B 4, p + B 5 + B 6] q) := by
    intro q
    have h : ∀ n : ℕ, (-1 : ℝ) ^ ((Fin.ofNat 2 n : Fin 2) : ℕ) = (-1 : ℝ) ^ (n : ℤ) := by
      intro n
      rw [Fin.val_ofNat, zpow_natCast, ← neg_one_pow_eq_pow_mod_two]
    fin_cases q <;> exact h _
  have neg1 : ∀ a b : ℤ, (a : ZMod 2) = b → (-1 : ℝ) ^ a = (-1) ^ b := by
    intro a b hab
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hab
    have : a = b + -(b - a) := by ring
    rw [this, zpow_add₀ (by norm_num), Even.neg_one_zpow (even_neg.2 (even_iff_two_dvd.2 (by simpa using hab))),
      mul_one]
  have key : ∀ (h N : ℤ), ∑ i, freqN e κ i = 2 * h →
      N = p * h + ∑ i, freqN e κ i * ((x.1.2 i : ℕ) : ℤ) →
      ⟪ivec (freqN e κ), nodeW e x⟫ = N * π := by
    intro h N hs hN
    rw [inner_ivec_nodeW, hs, hN, ← hp]
    push_cast
    ring
  have two0 : (2 : ZMod 2) = 0 := by decide
  rcases κ with r | ⟨k, q, s⟩
  · obtain ⟨hpar, ⟨h, hs, hh⟩, -⟩ := row_facts r
    refine ⟨p * h + ∑ i : Fin 9, rows[r].at i * B i, key h _ (by rw [freqN_sum_inl, hs]) ?_, ?_⟩
    · congr 1
      rw [Fin.sum_univ_add]
      simp [freqN, hB]
    have hN : ((p * h + ∑ i : Fin 9, rows[r].at i * B i : ℤ) : ZMod 2)
        = ((rows[r].x * (B 0 + B 1 + B 2 + B 8) + rows[r].y * (p + B 3 + B 4)
          + rows[r].z * (p + B 5 + B 6) : ℤ) : ZMod 2) := by
      have h8' := h8
      push_cast at h8' ⊢
      simp only [hpar, hh, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
      simp [show (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))))) : Fin 9) = 8 from rfl,
        show (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))))) : Fin 9) = 7 from rfl,
        show (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))) : Fin 9) = 6 from rfl,
        show (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))) : Fin 9) = 5 from rfl,
        show (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))) : Fin 9) = 4 from rfl,
        show (Fin.succ (Fin.succ (Fin.succ 0)) : Fin 9) = 3 from rfl,
        show (Fin.succ (Fin.succ 0) : Fin 9) = 2 from rfl]
      linear_combination (rows[r].κ : ZMod 2) * h8'
    rw [neg1 _ _ hN]
    simp only [chi, sig, cl, List.ofFn_succ, List.ofFn_zero, List.getD_cons_zero, List.getD_cons_succ,
      Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [pow_add, pow_add, mul_comm rows[r].x, mul_comm rows[r].y, mul_comm rows[r].z, pow_mul, pow_mul,
      pow_mul]
    have h1 := hcls 0
    have h2 := hcls 1
    have h3 := hcls 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3
    rw [show (Fin.succ 0 : Fin 3) = 1 from rfl, show (Fin.succ (Fin.succ 0) : Fin 3) = 2 from rfl,
      h1, h2, h3, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), mul_comm (rows[r].x : ℤ),
      mul_comm (rows[r].y : ℤ), mul_comm (rows[r].z : ℤ), zpow_mul, zpow_mul, zpow_mul]
    simp only [zpow_natCast]
  · have hs := two_half s
    obtain ⟨h, hs, hh⟩ := hs
    refine ⟨p * h + (∑ i : Fin 9, pairv q i * B i + two s * ((x.1.2 (Fin.natAdd 9 k) : ℕ) : ℤ)),
      key h _ (by rw [freqN_sum_inr, hs]) ?_, ?_⟩
    · congr 1
      rw [Fin.sum_univ_add]
      simp only [freqN, Fin.append_left, Fin.append_right, hB]
      rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp), Pi.single_eq_same]
    have hN : ((p * h + (∑ i : Fin 9, pairv q i * B i + two s * ((x.1.2 (Fin.natAdd 9 k) : ℕ) : ℤ)) : ℤ)
        : ZMod 2) = ((![p + B 3 + B 4, p + B 5 + B 6] q : ℤ) : ZMod 2) := by
      have neg : (-1 : ZMod 2) = 1 := by decide
      rw [hs]
      push_cast
      rw [hh, two0]
      fin_cases q <;>
        simp [Fin.sum_univ_succ, pairv, bv, cv, neg,
          show (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))) : Fin 9) = 6 from rfl,
          show (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))) : Fin 9) = 5 from rfl,
          show (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))) : Fin 9) = 4 from rfl,
          show (Fin.succ (Fin.succ (Fin.succ 0)) : Fin 9) = 3 from rfl] <;> ring
    rw [neg1 _ _ hN]
    simp only [chi, sgn1, Int.cast_pow, Int.cast_neg, Int.cast_one, hcls]
    fin_cases q <;> rfl


