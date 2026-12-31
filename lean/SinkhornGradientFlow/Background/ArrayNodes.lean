module
public import SinkhornGradientFlow.Background.ArrayFourier
public import SinkhornGradientFlow.Defs.Shared
public import Mathlib.Algebra.Field.GeomSum

/-! # The nodes of the array and the cancellation of its low frequencies

Support for Proposition 5.5 (manuscript, Section 5.4, "The periodic array", from line 6290). The cell of the torus
`V / (2 n a 𝓛)` contains the `(2n)^d` translates `a (w_i + λ)` of every node of a cubature. The Fourier coefficients of
this array vanish at all nonzero frequencies `k` with `|a k|² < M`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set Complex
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ]
  [DecidableEq κ]
  (b : Module.Basis κ ℤ 𝓛) {N : ℕ}

/-- the lattice points of the cell `{∑ s_j b_j : -n ≤ s_j < n}` -/
def cellPt (n : ℕ) (k : κ → Fin (2 * n)) : 𝓛 := ∑ j, ((k j : ℤ) - n) • b j

/-- the shares of the nodes in the cell -/
def nodeShare (n : ℕ) (om : Fin N → ℝ) (p : Fin N × (κ → Fin (2 * n))) : ℝ := om p.1 / (2 * n : ℕ) ^ Fintype.card κ

/-- the nodes in the cell, moved by `X` -/
def nodePos (n : ℕ) (a : ℝ) (w : Fin N → V) (X : Fin N × 𝓛 → V) (p : Fin N × (κ → Fin (2 * n))) : V :=
  a • (w p.1 + (cellPt b n p.2 : V)) + X (p.1, cellPt b n p.2)

omit [DecidableEq κ] in
theorem nodeShare_nonneg {n : ℕ} {om : Fin N → ℝ} (hom : ∀ i, 0 < om i) (p : Fin N × (κ → Fin (2 * n))) :
    0 ≤ nodeShare n om p := div_nonneg (hom _).le (by positivity)

theorem sum_nodeShare {n : ℕ} (hn : 0 < n) {om : Fin N → ℝ} (hom : ∑ i, om i = 1) :
    ∑ p : Fin N × (κ → Fin (2 * n)), nodeShare n om p = 1 := by
  classical
  have h : ((2 * n : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Fintype.sum_prod_type]
  simp only [nodeShare, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  rw [← hom]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast; field_simp

omit [DecidableEq κ] in
theorem repr_cellPt (n : ℕ) (k : κ → Fin (2 * n)) (j : κ) : b.repr (cellPt b n k) j = (k j : ℤ) - n := by
  classical
  rw [cellPt, map_sum, sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · simp

omit [DecidableEq κ] in
theorem cellPt_injective (n : ℕ) : Function.Injective (cellPt b n) := fun k k' h => by
  funext j
  have h1 := repr_cellPt b n k j
  rw [h, repr_cellPt] at h1
  exact Fin.ext (by omega)

omit [DecidableEq κ] in
/-- a lattice point with small coordinates belongs to the cell -/
theorem exists_cellPt {n : ℕ} {x : 𝓛} (h : ∀ j, |b.repr x j| < n) : ∃ k, cellPt b n k = x := by
  classical
  have h' := fun j => abs_lt.1 (h j)
  refine ⟨fun j => ⟨(b.repr x j + n).toNat, by have := h' j; omega⟩, b.repr.injective (Finsupp.ext fun j => ?_)⟩
  rw [repr_cellPt]
  have := h' j
  simp only []
  omega

omit [DecidableEq κ] in
/-- a translate of the cell contains no lattice point with small coordinates -/
theorem repr_cellPt_add {n : ℕ} (k : κ → Fin (2 * n)) {l : 𝓛} (hl : l ≠ 0) :
    ∃ j, (n : ℤ) ≤ |b.repr (cellPt b n k + (2 * n : ℤ) • l) j| := by
  classical
  have h : ∃ j, b.repr l j ≠ 0 := by
    by_contra! h
    exact hl (b.repr.injective (Finsupp.ext fun j => by rw [h j]; simp))
  obtain ⟨j, hj⟩ := h
  refine ⟨j, ?_⟩
  have hk := (k j).2
  rw [map_add, map_smul, add_apply, smul_apply, repr_cellPt, smul_eq_mul]
  rcases lt_or_gt_of_ne hj with h1 | h1
  · have h2 : (2 * n : ℤ) * b.repr l j ≤ 2 * n * (-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    exact le_abs.2 (.inr (by omega))
  · have h2 : (2 * n : ℤ) * 1 ≤ 2 * n * b.repr l j := mul_le_mul_of_nonneg_left (by omega) (by omega)
    exact le_abs.2 (.inl (by omega))

/-- the Fourier coefficient of the unmoved array splits into the cubature sum and geometric sums -/
theorem coef_nodePos_zero (n : ℕ) (a : ℝ) (w : Fin N → V) (om : Fin N → ℝ) (k : V) :
    coef (nodeShare (κ := κ) n om) (nodePos b n a w 0) k =
      (∑ i, (om i : ℂ) * cexp (-(Complex.I * ⟪a • k, w i⟫))) * (((2 * n : ℕ) : ℂ) ^ Fintype.card κ)⁻¹ *
        ∏ j, ∑ m : Fin (2 * n), cexp (-(Complex.I * ⟪a • k, (b j : V)⟫)) ^ ((m : ℤ) - n) := by
  classical
  rw [Finset.prod_univ_sum, coef, Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_mul, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h1 : (∏ j, cexp (-(Complex.I * ⟪a • k, (b j : V)⟫)) ^ ((m j : ℤ) - n)) =
      cexp (-(Complex.I * ⟪a • k, (cellPt b n m : V)⟫)) := by
    simp_rw [← Complex.exp_int_mul]
    rw [← Complex.exp_sum]; congr 1
    rw [cellPt, AddSubmonoidClass.coe_finsetSum, inner_sum, ofReal_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℝ, inner_smul_right]
    push_cast; ring
  rw [h1, nodePos, Pi.zero_apply, add_zero, inner_smul_right, ← real_inner_smul_left, inner_add_right, nodeShare]
  push_cast
  rw [mul_add, neg_add, Complex.exp_add]; ring

theorem geom_zpow_sum_eq_zero {n : ℕ} {ζ : ℂ} (h1 : ζ ≠ 1) (h : ζ ^ (2 * n) = 1) (h0 : ζ ≠ 0) :
    ∑ m : Fin (2 * n), ζ ^ ((m : ℤ) - n) = 0 := by
  have : ∀ m : Fin (2 * n), ζ ^ ((m : ℤ) - n) = ζ ^ (-(n : ℤ)) * ζ ^ (m : ℕ) := fun m => by
    rw [sub_eq_add_neg, add_comm, zpow_add₀ h0, zpow_natCast]
  rw [Finset.sum_congr rfl fun m _ => this m, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun m => ζ ^ m),
    geom_sum_eq h1, h, sub_self, zero_div, mul_zero]

/-- the array has no low frequencies other than zero -/
theorem coef_nodePos_eq_zero {M : ℝ} {w : Fin N → V} {om : Fin N → ℝ} (hcub : IsCubature 𝓛 M w om) {n : ℕ} (hn : 0 < n)
    {a : ℝ} (ha : 0 < a) {m : V} (hm : m ∈ ZLattice.dual 𝓛) (hm0 : m ≠ 0)
    (hM : ‖a • freqOf (2 * n * a) m‖ ^ 2 < M) :
    coef (nodeShare (κ := κ) n om) (nodePos b n a w 0) (freqOf (2 * n * a) m) = 0 := by
  classical
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hk : a • freqOf (2 * n * a) m = (π / n) • m := by
    rw [freqOf, smul_smul]; congr 1; field_simp
  have hk0 : a • freqOf (2 * n * a) m ≠ 0 := by rw [hk]; exact smul_ne_zero (by positivity) hm0
  rw [coef_nodePos_zero]
  set k := a • freqOf (2 * n * a) m
  by_cases h : ∀ j, cexp (-(Complex.I * ⟪k, (b j : V)⟫)) = 1
  · -- the frequency belongs to the dual lattice of the periods
    have hper : -k ∈ frequencies 𝓛 := by
      have hb : ∀ j, ∃ t : ℤ, ⟪-k, (b j : V)⟫ = 2 * π * t := fun j => by
        obtain ⟨t, ht⟩ := Complex.exp_eq_one_iff.1 (h j)
        refine ⟨t, ?_⟩
        have h2 : Complex.I * ((-⟪k, (b j : V)⟫ : ℝ) : ℂ) = Complex.I * ((2 * π * t : ℝ) : ℂ) := by
          push_cast; rw [mul_neg, ht]; ring
        rw [inner_neg_left]
        exact_mod_cast mul_left_cancel₀ I_ne_zero h2
      choose t ht using hb
      intro x hx
      refine ⟨∑ j, b.repr ⟨x, hx⟩ j * t j, ?_⟩
      have hx' : x = ∑ j, (b.repr ⟨x, hx⟩ j) • (b j : V) := by
        have h3 := congrArg (Subtype.val : 𝓛 → V) (b.sum_repr ⟨x, hx⟩)
        rw [AddSubmonoidClass.coe_finsetSum] at h3
        exact h3.symm
      conv_lhs => rw [hx']
      rw [inner_sum]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Int.cast_smul_eq_zsmul ℝ, inner_smul_right, ht]; ring
    have h1 := hcub.cancel (-k) hper (neg_ne_zero.2 hk0) (by rwa [norm_neg])
    have h2 : (∑ i, (om i : ℂ) * cexp (-(Complex.I * ⟪k, w i⟫))) = 0 := by
      rw [← h1]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_neg_left]; push_cast; ring_nf
    rw [h2]; ring
  · push Not at h
    obtain ⟨j, hj⟩ := h
    have h1 : cexp (-(Complex.I * ⟪k, (b j : V)⟫)) ^ (2 * n) = 1 := by
      obtain ⟨t, ht⟩ := ZLattice.mem_dual.1 hm (b j) (b j).2
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      refine ⟨-t, ?_⟩
      have h3 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [hk, real_inner_smul_left, ht]; push_cast; field_simp
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (geom_zpow_sum_eq_zero hj h1 (Complex.exp_ne_zero _)), mul_zero]
end SGF
