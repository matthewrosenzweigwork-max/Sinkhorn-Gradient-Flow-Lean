module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # Proposition C.11: elimination in a graded matrix (l. 17849–17876), linear algebra -/

public section

open Set Matrix

namespace SGF.SlowText

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- solutions of a graded system with a graded right side are bounded, one degree after the other -/
theorem bounded_solution (d : κ → ℕ) (h1 : ∀ i, 1 ≤ d i) {c : ℝ} (c0 : 0 < c) (C C₀ : ℝ) (N : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ K : κ → κ → ℝ,
    (∀ i j, |K i j| ≤ C * t ^ (max (d i) (d j) - 1)) → (∀ b : κ → ℝ, c * ∑ i, t ^ (d i - 1) * b i ^ 2 ≤ ∑ i, b i * ∑ j, K i j * b j) →
      ∀ r y : κ → ℝ, (∀ i, ∑ j, K i j * y j = r i) → (∀ i, |r i| ≤ C₀ * t ^ (d i - 1)) → ∀ i, d i ≤ N → |y i| ≤ M := by
  classical
  induction N with
  | zero => exact ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ _ i hi => absurd (h1 i) (by omega)⟩
  | succ N ih =>
    obtain ⟨M, M0, ih⟩ := ih
    set n : ℝ := (Fintype.card κ : ℝ) with hn
    have n0 : 0 ≤ n := Nat.cast_nonneg _
    set E := |C₀| + n * (|C| * M) with hE
    have E0 : 0 ≤ E := by positivity
    refine ⟨max M (√n * E / c), le_max_of_le_left M0, fun t ht K hK low r y hy hr i hi => ?_⟩
    have hM := ih t ht K hK low r y hy hr
    rcases Nat.lt_or_ge N (d i) with hi' | hi'
    swap
    · exact (hM i hi').trans (le_max_left _ _)
    have di : d i = N + 1 := by omega
    set b : κ → ℝ := fun j => if N < d j then y j else 0 with hb
    have rhs : ∀ j, N < d j → |∑ k, K j k * b k| ≤ E * t ^ (d j - 1) := fun j hj => by
      have p : 0 ≤ t ^ (d j - 1) := pow_nonneg ht.1.le _
      have e : ∑ k, K j k * b k = r j - ∑ k, K j k * (y k - b k) := by
        rw [← hy j, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      have g : ∀ k, |K j k * (y k - b k)| ≤ |C| * M * t ^ (d j - 1) := fun k => by
        by_cases hk : N < d k
        · simp only [hb, ite_eq_left hk, sub_self, mul_zero, abs_zero]; positivity
        · simp only [hb, ite_eq_right hk, sub_zero, abs_mul]
          have h2 : max (d j) (d k) = d j := max_eq_left (by omega)
          have h3 := hK j k
          rw [h2] at h3
          calc _ ≤ (|C| * t ^ (d j - 1)) * M := mul_le_mul (h3.trans (mul_le_mul_of_nonneg_right (le_abs_self _) p)) (hM k (by omega)) (abs_nonneg _) (by positivity)
            _ = _ := by ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      have s := (Finset.abs_sum_le_sum_abs (fun k => K j k * (y k - b k)) Finset.univ).trans (Finset.sum_le_sum fun k _ => g k)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at s
      have s2 := (hr j).trans (mul_le_mul_of_nonneg_right (le_abs_self C₀) p)
      calc _ ≤ |C₀| * t ^ (d j - 1) + n * (|C| * M * t ^ (d j - 1)) := add_le_add s2 s
        _ = _ := by rw [hE]; ring
    have term : ∀ j, b j * ∑ k, K j k * b k ≤ c / 2 * (t ^ (d j - 1) * b j ^ 2) + E ^ 2 / (2 * c) * t ^ N := fun j => by
      by_cases hj : N < d j
      · have p : 0 ≤ t ^ (d j - 1) := pow_nonneg ht.1.le _
        have p2 : t ^ (d j - 1) ≤ t ^ N := pow_le_pow_of_le_one ht.1.le ht.2 (by omega)
        have h2 : b j * ∑ k, K j k * b k ≤ |b j| * (E * t ^ (d j - 1)) := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (rhs j hj) (abs_nonneg _))
        have h3 : |b j| * E ≤ c / 2 * b j ^ 2 + E ^ 2 / (2 * c) := by
          have e : c / 2 * b j ^ 2 + E ^ 2 / (2 * c) - |b j| * E = (c * |b j| - E) ^ 2 / (2 * c) := by
            rw [← sq_abs (b j)]; field_simp; ring
          have : 0 ≤ (c * |b j| - E) ^ 2 / (2 * c) := by positivity
          linarith
        have h4 := mul_le_mul_of_nonneg_right h3 p
        have h5 := mul_le_mul_of_nonneg_left p2 (show 0 ≤ E ^ 2 / (2 * c) by positivity)
        linarith
      · have e : b j = 0 := by simp only [hb, ite_eq_right hj]
        rw [e]
        have : 0 ≤ E ^ 2 / (2 * c) * t ^ N := mul_nonneg (by positivity) (pow_nonneg ht.1.le _)
        simpa using this
    have total := (low b).trans (Finset.sum_le_sum fun j _ => term j)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at total
    have single : t ^ N * y i ^ 2 ≤ ∑ j, t ^ (d j - 1) * b j ^ 2 := by
      have := Finset.single_le_sum (f := fun j => t ^ (d j - 1) * b j ^ 2) (fun j _ => mul_nonneg (pow_nonneg ht.1.le _) (sq_nonneg _)) (Finset.mem_univ i)
      simpa only [di, hb, Nat.add_sub_cancel, ite_eq_left (Nat.lt_succ_self N)] using this
    have pN := pow_pos ht.1 N
    have h6 : y i ^ 2 ≤ n * E ^ 2 / c ^ 2 := by
      refine le_of_mul_le_mul_left ?_ pN
      have h7 : c / 2 * (t ^ N * y i ^ 2) ≤ n * (E ^ 2 / (2 * c) * t ^ N) := (mul_le_mul_of_nonneg_left single (by positivity)).trans (by linarith)
      have h8 : t ^ N * y i ^ 2 ≤ 2 / c * (n * (E ^ 2 / (2 * c) * t ^ N)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ c0]; linarith
      refine h8.trans (le_of_eq ?_)
      field_simp
    refine (abs_le_of_sq_le_sq ?_ (by positivity)).trans (le_max_right _ _)
    rw [div_pow, mul_pow, Real.sq_sqrt n0]
    exact h6

/-- the Cauchy–Schwarz inequality for a symmetric nonnegative form -/
theorem form_cs {K : Matrix ι ι ℝ} (sym : Kᵀ = K) (pos : ∀ b : ι → ℝ, 0 ≤ b ⬝ᵥ K *ᵥ b) (x y : ι → ℝ) : (x ⬝ᵥ K *ᵥ y) ^ 2 ≤ (x ⬝ᵥ K *ᵥ x) * (y ⬝ᵥ K *ᵥ y) := by
  have e : y ⬝ᵥ K *ᵥ x = x ⬝ᵥ K *ᵥ y := by
    conv_lhs => rw [← sym]
    rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, dotProduct_comm]
  have h := discrim_le_zero (a := y ⬝ᵥ K *ᵥ y) (b := 2 * (x ⬝ᵥ K *ᵥ y)) (c := x ⬝ᵥ K *ᵥ x) fun r => by
    have := pos (x + r • y)
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, e] at this
    simp only [smul_eq_mul] at this
    linarith
  rw [discrim] at h
  linarith

/-- the elimination of the second group of variables -/
theorem schur_alg (d : ι → ℕ) (d' : κ → ℕ) (h1 : ∀ i, 1 ≤ d' i) (h2 : ∀ i, d' i ≤ 48) {c : ℝ} (c0 : 0 < c) (C : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
    ∀ (KK : Matrix ι ι ℝ) (KR : Matrix ι κ ℝ) (RR : Matrix κ κ ℝ), KKᵀ = KK → RRᵀ = RR → (∀ i j, |RR i j| ≤ C * t ^ (max (d' i) (d' j) - 1)) → (∀ γ i, |KR γ i| ≤ C * t ^ (max (d' i) (d γ) - 1)) →
      (∀ (b : ι → ℝ) (z : κ → ℝ), c * (∑ γ, t ^ (d γ - 1) * b γ ^ 2 + ∑ i, t ^ (d' i - 1) * z i ^ 2) ≤ b ⬝ᵥ KK *ᵥ b + 2 * (b ⬝ᵥ KR *ᵥ z) + z ⬝ᵥ RR *ᵥ z) →
      (∀ b : ι → ℝ, b ⬝ᵥ KK *ᵥ b ≤ C * ∑ γ, t ^ (d γ - 1) * b γ ^ 2) →
      ∃ (K' : Matrix ι ι ℝ) (T : Matrix ι κ ℝ), (∀ (δ : ι → ℝ) (z : κ → ℝ), KK *ᵥ δ + KR *ᵥ z = K' *ᵥ δ + T *ᵥ (KRᵀ *ᵥ δ + RR *ᵥ z)) ∧ (∀ γ i, |T γ i| ≤ M) ∧
        (∀ b : ι → ℝ, c * ∑ γ, t ^ (d γ - 1) * b γ ^ 2 ≤ b ⬝ᵥ K' *ᵥ b ∧ b ⬝ᵥ K' *ᵥ b ≤ C * ∑ γ, t ^ (d γ - 1) * b γ ^ 2) ∧
        (∀ (δ : ι → ℝ) (z : κ → ℝ), ∑ γ, t ^ (d γ - 1) * δ γ ^ 2 + ∑ i, t ^ (d' i - 1) * z i ^ 2 ≤
          M * (∑ γ, t ^ (d γ - 1) * δ γ ^ 2 + (t ^ 47)⁻¹ * ∑ i, (KRᵀ *ᵥ δ + RR *ᵥ z) i ^ 2)) ∧ K'ᵀ = K' := by
  classical
  obtain ⟨M, M0, hM⟩ := bounded_solution d' h1 c0 C C 48
  refine ⟨max M (max (2 * |C| / c) (4 / c ^ 2)), le_max_of_le_left M0, fun t ht KK KR RR symK sym hR hKR low up => ?_⟩
  have w0 : ∀ (z : κ → ℝ), 0 ≤ ∑ i, t ^ (d' i - 1) * z i ^ 2 := fun z => Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg ht.1.le _) (sq_nonneg _)
  have w1 : ∀ (b : ι → ℝ), 0 ≤ ∑ i, t ^ (d i - 1) * b i ^ 2 := fun z => Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg ht.1.le _) (sq_nonneg _)
  have lowR : ∀ z : κ → ℝ, c * ∑ i, t ^ (d' i - 1) * z i ^ 2 ≤ z ⬝ᵥ RR *ᵥ z := fun z => by simpa using low 0 z
  have det : IsUnit RR.det := by
    rw [isUnit_iff_ne_zero]
    intro h
    obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    have h3 := lowR v
    rw [hv, dotProduct_zero] at h3
    have h4 : ∑ i, t ^ (d' i - 1) * v i ^ 2 = 0 := le_antisymm (by nlinarith [w0 v]) (w0 v)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_nonneg (pow_nonneg ht.1.le _) (sq_nonneg _)] at h4
    exact v0 (funext fun i => by simpa [(pow_pos ht.1 _).ne'] using h4 i (Finset.mem_univ i))
  set T := KR * RR⁻¹ with hT
  set K' := KK - T * KRᵀ with hK'
  have cancel : T * RR = KR := by rw [hT, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ det, Matrix.mul_one]
  -- the critical point
  have crit : ∀ b : ι → ℝ, ∃ z : κ → ℝ, b ⬝ᵥ K' *ᵥ b = b ⬝ᵥ KK *ᵥ b + b ⬝ᵥ KR *ᵥ z ∧ z ⬝ᵥ RR *ᵥ z = -(b ⬝ᵥ KR *ᵥ z) := fun b => by
    have hz : RR *ᵥ (RR⁻¹ *ᵥ (KRᵀ *ᵥ b)) = KRᵀ *ᵥ b := by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ det, Matrix.one_mulVec]
    refine ⟨-(RR⁻¹ *ᵥ (KRᵀ *ᵥ b)), ?_, ?_⟩
    · rw [hK', Matrix.sub_mulVec, dotProduct_sub, Matrix.mulVec_neg, dotProduct_neg, hT, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      ring
    · have h3 : ∀ z : κ → ℝ, z ⬝ᵥ KRᵀ *ᵥ b = b ⬝ᵥ KR *ᵥ z := fun z => by rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, dotProduct_comm]
      rw [Matrix.mulVec_neg, hz, Matrix.mulVec_neg, dotProduct_neg, dotProduct_neg, neg_dotProduct, neg_neg, neg_neg, h3]
  have symK' : K'ᵀ = K' := by
    rw [hK', hT, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, sym, symK, Matrix.transpose_transpose, Matrix.mul_assoc]
  refine ⟨K', T, fun δ z => ?_, fun γ i => ?_, fun b => ?_, fun δ z => ?_, symK'⟩
  · rw [hK', Matrix.sub_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, cancel]
    abel
  · refine (hM t ht RR hR (fun b => lowR b) (KR γ) (T γ) (fun j => ?_) (fun j => (hKR γ j).trans ?_) i (h2 i)).trans (le_max_left _ _)
    · have h3 : (T * RR) γ j = KR γ j := by rw [cancel]
      rw [Matrix.mul_apply] at h3
      rw [← h3]
      exact Finset.sum_congr rfl fun k _ => by rw [← congrFun (congrFun sym j) k, Matrix.transpose_apply, mul_comm]
    · have C0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hKR γ j)) (pow_pos ht.1 _)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.1.le ht.2 (by have := le_max_left (d' j) (d γ); omega)) C0
  · obtain ⟨z, hz1, hz2⟩ := crit b
    have h3 := low b z
    have h4 := up b
    have h5 := lowR z
    have h6 := w0 z
    have h7 := mul_nonneg c0.le h6
    constructor <;> linarith
  · set l := KRᵀ *ᵥ δ + RR *ᵥ z with hl
    set A := ∑ γ, t ^ (d γ - 1) * δ γ ^ 2 with hA
    set B := ∑ i, t ^ (d' i - 1) * z i ^ 2 with hB
    have A0 : 0 ≤ A := w1 δ
    have e1 : δ ⬝ᵥ KR *ᵥ z = z ⬝ᵥ l - z ⬝ᵥ RR *ᵥ z := by
      rw [hl, dotProduct_add, add_sub_cancel_right, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    have h3 := low δ z
    have h4 := up δ
    have h5 := lowR z
    have B0 : 0 ≤ B := w0 z
    have h6 : z ⬝ᵥ l ≤ c / 4 * B + 1 / c * ((t ^ 47)⁻¹ * ∑ i, l i ^ 2) := by
      rw [hB, dotProduct, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have p := pow_pos ht.1 47
      have p2 : t ^ 47 ≤ t ^ (d' i - 1) := pow_le_pow_of_le_one ht.1.le ht.2 (by have := h2 i; omega)
      have e : ∀ T x y : ℝ, 0 < T → c / 4 * (T * x ^ 2) + 1 / c * (T⁻¹ * y ^ 2) - x * y = (c * T * x - 2 * y) ^ 2 / (4 * c * T) := fun T x y hT => by
        field_simp; ring
      have e := e (t ^ 47) (z i) (l i) p
      have : 0 ≤ (c * t ^ 47 * z i - 2 * l i) ^ 2 / (4 * c * t ^ 47) := by positivity
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right p2 (sq_nonneg (z i))) (show 0 ≤ c / 4 by positivity)
      linarith
    set G := (t ^ 47)⁻¹ * ∑ i, l i ^ 2 with hG
    have G0 : 0 ≤ G := mul_nonneg (inv_nonneg.2 (pow_pos ht.1 47).le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h7 : c / 2 * (A + B) ≤ |C| * A + 2 / c * G := by
      have := mul_le_mul_of_nonneg_right (le_abs_self C) A0
      have := mul_nonneg c0.le B0
      have := mul_nonneg c0.le A0
      have e2 : 2 / c * G = 2 * (1 / c * G) := by ring
      rw [e2]
      linarith
    have h8 : A + B ≤ 2 * |C| / c * A + 4 / c ^ 2 * G := by
      have : A + B ≤ 2 / c * (|C| * A + 2 / c * G) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ c0]; linarith
      refine this.trans (le_of_eq ?_)
      field_simp; ring
    refine h8.trans ?_
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) A0) (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) G0)

/-- a row with bounded entries -/
theorem row_bound {A : Type*} (I : Finset A) (T : I → ℝ) (l : A → ℝ) {C : ℝ} (h : ∀ γ, |T γ| ≤ C) : (∑ γ, T γ * l γ) ^ 2 ≤ I.card * C ^ 2 * ∑ γ ∈ I, l γ ^ 2 := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun γ => T γ * l γ)
  have h2 : ∑ γ, (T γ * l γ) ^ 2 ≤ ∑ γ : I, C ^ 2 * l γ ^ 2 := Finset.sum_le_sum fun γ' _ => by
    rw [mul_pow, ← sq_abs (T γ')]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h γ') 2) (sq_nonneg _)
  rw [← Finset.mul_sum, Finset.sum_coe_sort I fun γ => l γ ^ 2] at h2
  rw [Finset.card_univ, Fintype.card_coe] at h1
  rw [mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))

theorem row_alg {x y C m W L : ℝ} (m0 : 0 ≤ m) (hx : x ^ 2 ≤ C ^ 2 * W ^ 2) (hy : y ^ 2 ≤ m * C ^ 2 * L ^ 2) : (x + y) ^ 2 ≤ 2 * (C ^ 2 * (1 + m)) * (W ^ 2 + L ^ 2) := by
  have b1 : 0 ≤ C ^ 2 * m * W ^ 2 := by positivity
  have b2 : 0 ≤ C ^ 2 * L ^ 2 := by positivity
  nlinarith [sq_nonneg (x - y)]

/-- the quadratic form in block form -/
theorem qf_blocks (KK : Matrix ι ι ℝ) (KR : Matrix ι κ ℝ) (RR : Matrix κ κ ℝ) (b : ι → ℝ) (z : κ → ℝ) :
    b ⬝ᵥ KK *ᵥ b + 2 * (b ⬝ᵥ KR *ᵥ z) + z ⬝ᵥ RR *ᵥ z =
      ∑ i, (∑ j, b i * KK i j * b j + ∑ k, b i * KR i k * z k) + ∑ k, (∑ i, z k * KR i k * b i + ∑ l, z k * RR k l * z l) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
  rw [Finset.sum_comm (f := fun k i => z k * (KR i k * b i))]
  have e : ∀ i k, z k * (KR i k * b i) = b i * (KR i k * z k) := fun i k => by ring
  simp only [e, ← mul_assoc (2 : ℝ), ← Finset.mul_sum]
  simp only [mul_assoc (2 : ℝ), ← Finset.mul_sum]
  ring

/-- the elimination, for a matrix on a finite set that is the union of two parts -/
theorem schur_finset {A : Type*} (O I I' : Finset A) (hI : ∀ γ ∈ I, γ ∈ O) (hI' : ∀ γ ∈ I', γ ∈ O) (disj : ∀ γ ∈ I', γ ∉ I) (hO : ∀ f : A → ℝ, ∑ γ ∈ O, f γ = ∑ γ : I, f γ + ∑ γ : I', f γ) (d : A → ℕ)
    (h1 : ∀ γ ∈ O, 1 ≤ d γ) (h2 : ∀ γ ∈ O, d γ ≤ 48) {c : ℝ} (c0 : 0 < c) (C : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ K : A → A → ℝ, (∀ γ ∈ O, ∀ γ' ∈ O, K γ γ' = K γ' γ) → (∀ γ ∈ O, ∀ γ' ∈ O, |K γ γ'| ≤ C * t ^ (max (d γ) (d γ') - 1)) →
      (∀ b : A → ℝ, c * ∑ γ ∈ O, t ^ (d γ - 1) * b γ ^ 2 ≤ ∑ γ ∈ O, ∑ γ' ∈ O, b γ * K γ γ' * b γ' ∧ ∑ γ ∈ O, ∑ γ' ∈ O, b γ * K γ γ' * b γ' ≤ C * ∑ γ ∈ O, t ^ (d γ - 1) * b γ ^ 2) →
      ∃ (K' : I → I → ℝ) (T : I → I' → ℝ), (∀ δ : A → ℝ, ∀ γ : I, ∑ γ' ∈ O, K γ γ' * δ γ' = ∑ γ', K' γ γ' * δ γ' + ∑ γ', T γ γ' * ∑ γ'' ∈ O, K γ' γ'' * δ γ'') ∧ (∀ γ γ', |T γ γ'| ≤ M) ∧
        (∀ b : I → ℝ, c * ∑ γ : I, t ^ (d γ - 1) * b γ ^ 2 ≤ ∑ γ, ∑ γ', b γ * K' γ γ' * b γ' ∧ ∑ γ, ∑ γ', b γ * K' γ γ' * b γ' ≤ C * ∑ γ : I, t ^ (d γ - 1) * b γ ^ 2) ∧
        (∀ δ : A → ℝ, ∑ γ ∈ O, t ^ (d γ - 1) * δ γ ^ 2 ≤ M * (∑ γ ∈ I, t ^ (d γ - 1) * δ γ ^ 2 + (t ^ 47)⁻¹ * ∑ γ ∈ I', (∑ γ'' ∈ O, K γ γ'' * δ γ'') ^ 2)) ∧
        ∀ (b : I → ℝ) (γ : I), (∑ γ', K' γ γ' * b γ') ^ 2 ≤ C ^ 2 * (t ^ (d γ - 1) * ∑ γ : I, t ^ (d γ - 1) * b γ ^ 2) := by
  classical
  obtain ⟨M, M0, hM⟩ := schur_alg (fun γ : I => d γ) (fun γ : I' => d γ) (fun γ => h1 γ (hI' γ γ.2)) (fun γ => h2 γ (hI' γ γ.2)) c0 C
  refine ⟨M, M0, fun t ht K sym ent qb => ?_⟩
  set KK : Matrix I I ℝ := Matrix.of fun γ γ' => K γ γ' with hKK
  set KR : Matrix I I' ℝ := Matrix.of fun γ γ' => K γ γ' with hKR
  set RR : Matrix I' I' ℝ := Matrix.of fun γ γ' => K γ γ' with hRR
  set ex : (I → ℝ) → (I' → ℝ) → A → ℝ := fun b z γ => if h : γ ∈ I then b ⟨γ, h⟩ else if h' : γ ∈ I' then z ⟨γ, h'⟩ else 0 with hex
  have eA : ∀ b z (γ : I), ex b z γ = b γ := fun b z γ => dite_eq_left γ.2
  have eR : ∀ b z (γ : I'), ex b z γ = z γ := fun b z γ => (dite_eq_right (disj γ γ.2)).trans (dite_eq_left γ.2)
  have w : ∀ b z, ∑ γ ∈ O, t ^ (d γ - 1) * ex b z γ ^ 2 = ∑ γ : I, t ^ (d γ - 1) * b γ ^ 2 + ∑ γ : I', t ^ (d γ - 1) * z γ ^ 2 := fun b z => by
    rw [hO]
    simp only [eA, eR]
  have q : ∀ b z, ∑ γ ∈ O, ∑ γ' ∈ O, ex b z γ * K γ γ' * ex b z γ' = b ⬝ᵥ KK *ᵥ b + 2 * (b ⬝ᵥ KR *ᵥ z) + z ⬝ᵥ RR *ᵥ z := fun b z => by
    rw [qf_blocks, hO]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [hO]
      simp only [eA, eR]
      rfl
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [hO]
      simp only [eA, eR]
      refine congrArg₂ (fun a b : ℝ => a + b) (Finset.sum_congr rfl fun i _ => ?_) rfl
      rw [sym _ (hI' k k.2) _ (hI i i.2)]
      rfl
  have low : ∀ b z, c * (∑ γ : I, t ^ (d γ - 1) * b γ ^ 2 + ∑ γ : I', t ^ (d γ - 1) * z γ ^ 2) ≤ b ⬝ᵥ KK *ᵥ b + 2 * (b ⬝ᵥ KR *ᵥ z) + z ⬝ᵥ RR *ᵥ z := fun b z => by
    rw [← w, ← q]; exact (qb _).1
  have up : ∀ b : I → ℝ, b ⬝ᵥ KK *ᵥ b ≤ C * ∑ γ : I, t ^ (d γ - 1) * b γ ^ 2 := fun b => by
    have := (qb (ex b 0)).2
    rw [w, q] at this
    simpa using this
  obtain ⟨K', T, h2, h3, h4, h5, sK⟩ := hM t ht KK KR RR (Matrix.ext fun i j => sym _ (hI j j.2) _ (hI i i.2)) (Matrix.ext fun i j => sym _ (hI' j j.2) _ (hI' i i.2)) (fun i j => ent _ (hI' i i.2) _ (hI' j j.2))
    (fun γ i => by rw [max_comm]; exact ent _ (hI γ γ.2) _ (hI' i i.2)) low up
  have lR : ∀ δ : A → ℝ, KRᵀ *ᵥ (fun γ : I => δ γ) + RR *ᵥ (fun γ : I' => δ γ) = fun γ : I' => ∑ γ' ∈ O, K γ γ' * δ γ' := fun δ => funext fun i => by
    rw [hO, Pi.add_apply]
    refine congrArg₂ (fun a b : ℝ => a + b) (Finset.sum_congr rfl fun j _ => ?_) rfl
    rw [sym _ (hI' i i.2) _ (hI j j.2)]
    rfl
  have lA : ∀ δ : A → ℝ, KK *ᵥ (fun γ : I => δ γ) + KR *ᵥ (fun γ : I' => δ γ) = fun γ : I => ∑ γ' ∈ O, K γ γ' * δ γ' := fun δ => funext fun i => by
    rw [hO]
    rfl
  have eq : ∀ b : I → ℝ, ∑ γ, ∑ γ', b γ * K' γ γ' * b γ' = b ⬝ᵥ K' *ᵥ b := fun b => by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  refine ⟨K', T, fun δ γ => ?_, h3, fun b => ?_, fun δ => ?_, fun b γ => ?_⟩
  · have h6 := h2 (fun γ => δ γ) (fun γ => δ γ)
    rw [lR, lA] at h6
    exact congrFun h6 γ
  · rw [eq]; exact h4 b
  · have h7 := h5 (fun γ => δ γ) (fun γ => δ γ)
    rw [lR] at h7
    rwa [hO, ← Finset.sum_coe_sort I fun γ => t ^ (d γ - 1) * δ γ ^ 2, ← Finset.sum_coe_sort I' fun γ => (∑ γ'' ∈ O, K γ γ'' * δ γ'') ^ 2]
  · have w1 : ∀ b : I → ℝ, 0 ≤ ∑ γ : I, t ^ (d γ - 1) * b γ ^ 2 := fun b => Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg ht.1.le _) (sq_nonneg _)
    have pos : ∀ b : I → ℝ, 0 ≤ b ⬝ᵥ K' *ᵥ b := fun b => (mul_nonneg c0.le (w1 b)).trans (h4 b).1
    have h8 := form_cs sK pos (Pi.single γ 1) b
    have e1 : Pi.single γ (1 : ℝ) ⬝ᵥ K' *ᵥ b = ∑ γ', K' γ γ' * b γ' := by rw [single_one_dotProduct]; rfl
    have e2 : ∑ γ' : I, t ^ (d γ' - 1) * (Pi.single γ (1 : ℝ) : I → ℝ) γ' ^ 2 = t ^ (d γ - 1) := by
      rw [Finset.sum_eq_single γ (fun γ' _ h => by rw [Pi.single_eq_of_ne h]; ring) fun h => absurd (Finset.mem_univ _) h, Pi.single_eq_same]
      ring
    have h9 := (h4 (Pi.single γ 1)).2
    rw [e2] at h9
    rw [e1] at h8
    calc _ ≤ _ := h8
      _ ≤ (C * t ^ (d γ - 1)) * (C * ∑ γ : I, t ^ (d γ - 1) * b γ ^ 2) := mul_le_mul h9 (h4 b).2 (pos b) ((pos _).trans h9)
      _ = _ := by ring

end SGF.SlowText
