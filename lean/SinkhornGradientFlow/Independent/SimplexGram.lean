module
public import SinkhornGradientFlow.Independent.CubatureCertificate

/-!
# The frequency lattice `½ ∑ ℤ v_i` of Lemmas 5.6 and 5.7 (manuscript line 6730)

With `n = d + 1` and `v_i` the projections of the unit vectors onto the zero-sum hyperplane, the
vectors `v_i / 2`, `i < n`, have Gram matrix `(δ_ij - 1/n)/4`.
-/

@[expose] public section
open MeasureTheory Filter Topology Set Real
open scoped RealInnerProductSpace
noncomputable section
namespace SGF.Trig

def simplexGram (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => ((if i = j then 1 else 0) - 1 / (d + 1)) / 4

lemma simplexGram_form (d : ℕ) (x y : Fin d → ℝ) :
    ∑ i, ∑ j, x i * simplexGram d i j * y j
      = ((∑ i, x i * y i) - (∑ i, x i) * (∑ i, y i) / (d + 1)) / 4 := by
  have h : ∀ i, ∑ j, x i * simplexGram d i j * y j
      = (x i * y i - x i * (∑ j, y j) / (d + 1)) / 4 := by
    intro i
    have e : ∀ j, x i * simplexGram d i j * y j
        = ((if i = j then x i * y j else 0) - x i * y j / (d + 1)) / 4 := by
      intro j
      simp only [simplexGram, Matrix.of_apply]
      split_ifs <;> ring
    simp_rw [e]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_ite_eq, ← Finset.sum_div,
      ← Finset.mul_sum]
    simp
  simp_rw [h]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul]

lemma simplexGram_posDef (d : ℕ) : (simplexGram d).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp [simplexGram, eq_comm]
  have e : star x ⬝ᵥ (simplexGram d).mulVec x = ∑ i, ∑ j, x i * simplexGram d i j * x j := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, mul_assoc]
  rw [e, simplexGram_form]
  have h1 : (∑ i, x i) ^ 2 ≤ d * ∑ i, x i ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
  have h2 : 0 < ∑ i, x i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by
      have : x i ≠ 0 := hi
      positivity⟩
  have h3 : (∑ i, x i) * (∑ i, x i) / (d + 1) < ∑ i, x i * x i := by
    rw [div_lt_iff₀ (by positivity)]
    simp only [← sq]
    nlinarith
  exact div_pos (sub_pos.2 h3) (by norm_num)

/-- `(d+1) |z|² - (∑ z)² ≥ d` for a nonzero integer vector -/
lemma int_gap {d : ℕ} (z : Fin d → ℤ) (hz : z ≠ 0) :
    (d : ℤ) ≤ (d + 1) * ∑ i, z i ^ 2 - (∑ i, z i) ^ 2 := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, z k ≠ 0 := Function.ne_iff.1 hz
  have hd : 0 < d := Fin.pos k
  set w : Fin d → ℤ := fun i => z i - z k with hw
  have hwk : w k = 0 := by simp [hw]
  -- translation invariance of `d |z|² - (∑ z)²`
  have htr : (d : ℤ) * ∑ i, z i ^ 2 - (∑ i, z i) ^ 2
      = (d : ℤ) * ∑ i, w i ^ 2 - (∑ i, w i) ^ 2 := by
    have e1 : ∑ i, w i = ∑ i, z i - d * z k := by
      simp [hw, Finset.sum_sub_distrib]
    have e2 : ∑ i, w i ^ 2 = ∑ i, z i ^ 2 - 2 * z k * ∑ i, z i + d * z k ^ 2 := by
      have : ∀ i, w i ^ 2 = z i ^ 2 - 2 * z k * z i + z k ^ 2 := fun i => by simp only [hw]; ring
      simp_rw [this]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp
    rw [e1, e2]; ring
  have hcs : (∑ i, w i) ^ 2 ≤ ((d : ℤ) - 1) * ∑ i, w i ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase k) (f := w)
    rw [Finset.sum_erase _ hwk, Finset.sum_erase _ (by simp [hwk]),
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (Nat.succ_le_of_lt hd)] at h
    simpa using h
  have hsum : (d : ℤ) ≤ ∑ i, z i ^ 2 + ∑ i, w i ^ 2 := by
    rw [← Finset.sum_add_distrib]
    have h : ∀ i ∈ (Finset.univ : Finset (Fin d)), (1 : ℤ) ≤ z i ^ 2 + w i ^ 2 := by
      intro i _
      rcases eq_or_ne (z i) 0 with h | h
      · have : w i ≠ 0 := by simp [hw, h, hk]
        have := pow_two_pos_of_ne_zero this
        have := sq_nonneg (z i)
        omega
      · have := pow_two_pos_of_ne_zero h
        have := sq_nonneg (w i)
        omega
    have := Finset.sum_le_sum h
    simpa using this
  have e : (d + 1) * ∑ i, z i ^ 2 - (∑ i, z i) ^ 2
      = ∑ i, z i ^ 2 + ((d : ℤ) * ∑ i, z i ^ 2 - (∑ i, z i) ^ 2) := by ring
  rw [e, htr]
  linarith

lemma simplexGram_gap (d : ℕ) (z : Fin d → ℤ) (hz : z ≠ 0) :
    (d : ℝ) / (d + 1) ≤ ∑ i, ∑ j, (2 * (z i : ℝ)) * simplexGram d i j * (2 * z j) := by
  rw [simplexGram_form]
  have h : (d : ℝ) ≤ (d + 1) * ∑ i, (z i : ℝ) ^ 2 - (∑ i, (z i : ℝ)) ^ 2 := by
    exact_mod_cast int_gap z hz
  have e : ((∑ i, (2 * (z i : ℝ)) * (2 * z i))
        - (∑ i, 2 * (z i : ℝ)) * (∑ i, 2 * (z i : ℝ)) / (d + 1)) / 4
      = ((d + 1) * ∑ i, (z i : ℝ) ^ 2 - (∑ i, (z i : ℝ)) ^ 2) / (d + 1) := by
    have e1 : ∑ i, (2 * (z i : ℝ)) * (2 * z i) = 4 * ∑ i, (z i : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, ← Finset.mul_sum]
    have : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [e]
  gcongr

/-- the norm bound from an integer check -/
lemma simplexGram_norm_le (d : ℕ) (a : Fin d → ℤ) (B : ℤ) (n₀ : ℝ)
    (h : (d + 1) * ∑ i, a i ^ 2 - (∑ i, a i) ^ 2 ≤ B) (hB : (B : ℝ) / (4 * (d + 1)) ≤ n₀) :
    ∑ i, ∑ j, (a i : ℝ) * simplexGram d i j * a j ≤ n₀ := by
  refine le_trans ?_ hB
  rw [simplexGram_form]
  have h' : ((d : ℝ) + 1) * ∑ i, (a i : ℝ) ^ 2 - (∑ i, (a i : ℝ)) ^ 2 ≤ B := by exact_mod_cast h
  have e : ((∑ i, (a i : ℝ) * a i) - (∑ i, (a i : ℝ)) * (∑ i, (a i : ℝ)) / (d + 1)) / 4
      = (((d : ℝ) + 1) * ∑ i, (a i : ℝ) ^ 2 - (∑ i, (a i : ℝ)) ^ 2) / (4 * (d + 1)) := by
    have : (d : ℝ) + 1 ≠ 0 := by positivity
    simp only [← sq]
    field_simp
  rw [e]
  gcongr

end SGF.Trig
