module
public import SinkhornGradientFlow.Determinants.RepeatedEntries
public import SinkhornGradientFlow.Determinants.SmoothKernel
public import Mathlib.Analysis.SpecialFunctions.Exp
import SinkhornGradientFlow.Determinants.Exponential
import SinkhornGradientFlow.Determinants.ZeroCount
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic

/-!
# Positive determinants of the exponential and Gaussian kernels with repeated arguments

The positivity at l. 11630–11660 of the manuscript. For nondecreasing lists `X`, `Y`, possibly with
repeated entries, the determinant of the mixed derivatives of `exp (x * y)`, of orders the numbers
of earlier equal entries, is positive. The same holds for the Gaussian kernels. It is nonnegative as
a limit of positive determinants, and nonzero by the count of zeros of exponential polynomials.
-/

open Filter Topology Set

namespace SGF

variable {n : ℕ}

theorem entryOrder_lt {X : Fin n → ℝ} {i j : Fin n} (hij : i < j) (h : X i = X j) :
    entryOrder X i < entryOrder X j := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun l hl => ?_, fun he => ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    exact ⟨hl.1.trans hij, hl.2.trans h⟩
  · have : i ∈ Finset.univ.filter fun l => l < j ∧ X l = X j := by simp [hij, h]
    rw [← he] at this
    simp at this

theorem entryOrder_inj {X : Fin n → ℝ} {i j : Fin n} (h : X i = X j)
    (ho : entryOrder X i = entryOrder X j) : i = j := by
  rcases lt_trichotomy i j with h' | h' | h'
  · exact absurd ho (entryOrder_lt h' h).ne
  · exact h'
  · exact absurd ho (entryOrder_lt h' h.symm).ne'

theorem entryOrder_lt_card (X : Fin n → ℝ) (i : Fin n) :
    entryOrder X i < (Finset.univ.filter fun j => X j = X i).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun l hl => ?_, fun he => ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    exact hl.2
  · have : i ∈ Finset.univ.filter fun j => X j = X i := by simp
    rw [← he] at this
    simp at this

theorem exists_entryOrder_eq (X : Fin n → ℝ) (x : ℝ) {r : ℕ}
    (hr : r < (Finset.univ.filter fun j => X j = x).card) :
    ∃ i, X i = x ∧ entryOrder X i = r := by
  have h1 : (Finset.univ.filter fun j => X j = x).image (entryOrder X) =
      Finset.range (Finset.univ.filter fun j => X j = x).card := by
    refine Finset.eq_of_subset_of_card_le (fun r hr => ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hr
      have hi := (Finset.mem_filter.1 hi).2
      rw [Finset.mem_range]
      simpa only [hi] using entryOrder_lt_card X i
    · rw [Finset.card_range, Finset.card_image_of_injOn]
      intro i hi j hj hij
      have hi := (Finset.mem_filter.1 hi).2
      have hj := (Finset.mem_filter.1 hj).2
      exact entryOrder_inj (hi.trans hj.symm) hij
  rw [← Finset.mem_range, ← h1, Finset.mem_image] at hr
  obtain ⟨i, hi, hi'⟩ := hr
  exact ⟨i, (Finset.mem_filter.1 hi).2, hi'⟩

theorem contDiff_exp_mul (N : ℕ) : ContDiff ℝ N fun p : ℝ × ℝ => Real.exp (p.1 * p.2) := by
  fun_prop

/-- The mixed derivatives of a smooth kernel at a pair of lists. -/
theorem tendsto_smooth {J : ℝ → ℝ → ℝ} (hJ : ∀ N : ℕ, ContDiff ℝ N fun p : ℝ × ℝ => J p.1 p.2)
    {X Y : Fin n → ℝ} {x y : ℝ → Fin n → ℝ} (hx : Tendsto x (𝓝[>] 0) (𝓝 X))
    (hy : Tendsto y (𝓝[>] 0) (𝓝 Y)) (hxm : ∀ᶠ a in 𝓝[>] 0, StrictMono (x a))
    (hym : ∀ᶠ a in 𝓝[>] 0, StrictMono (y a)) :
    Tendsto (fun a => (Matrix.of fun i j => J (x a i) (y a j)).det /
        (groupDiff X (x a) * groupDiff Y (y a))) (𝓝[>] 0)
      (𝓝 ((Matrix.of fun i j =>
          mixedDeriv J (entryOrder X i) (entryOrder Y j) (X i) (Y j)).det /
        ((∏ i, ((entryOrder X i).factorial : ℝ)) * ∏ j, ((entryOrder Y j).factorial : ℝ)))) := by
  have := tendsto_det_div (G := mixedDeriv J) (X := X) (Y := Y)
    (fun i j => mixedDerivAt_of_contDiff (hJ _) _ _) hx hy
    (hxm.mono fun a ha i j hij _ => ha.injective.ne hij)
    (hym.mono fun a ha i j hij _ => ha.injective.ne hij)
  simpa only [mixedDeriv_zero_zero] using this

theorem spread {X : Fin n → ℝ} (hX : Monotone X) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun a : ℝ => fun i : Fin n => X i + a * c * (i : ℕ)) (𝓝[>] 0) (𝓝 X) ∧
      ∀ᶠ a : ℝ in 𝓝[>] 0, StrictMono fun i : Fin n => X i + a * c * (i : ℕ) := by
  constructor
  · refine tendsto_pi_nhds.2 fun i => ?_
    have : Tendsto (fun a : ℝ => X i + a * c * (i : ℕ)) (𝓝 0) (𝓝 (X i + 0 * c * (i : ℕ))) :=
      Continuous.tendsto (by fun_prop) _
    simpa using this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with a ha i j hij
    have ha : (0 : ℝ) < a := ha
    have h1 : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
    have h2 := mul_lt_mul_of_pos_left h1 (mul_pos ha hc)
    have h3 := hX hij.le
    change X i + a * c * (i : ℕ) < X j + a * c * (j : ℕ)
    linarith

theorem factorials_pos (X Y : Fin n → ℝ) :
    0 < (∏ i, ((entryOrder X i).factorial : ℝ)) * ∏ j, ((entryOrder Y j).factorial : ℝ) :=
  mul_pos (Finset.prod_pos fun i _ => by exact_mod_cast (entryOrder X i).factorial_pos)
    (Finset.prod_pos fun i _ => by exact_mod_cast (entryOrder Y i).factorial_pos)

theorem mixedDeriv_exp_mul (r s : ℕ) (x y : ℝ) :
    mixedDeriv (fun x y => Real.exp (x * y)) r s x y =
      iteratedDeriv r (fun t => t ^ s * Real.exp (y * t)) x := by
  rw [mixedDeriv]
  congr 1
  funext t
  simp only [iteratedDeriv_exp_const_mul, mul_comm t y]

/-- The determinant does not vanish, by the count of zeros. -/
theorem det_mixedDeriv_exp_ne_zero (X Y : Fin n → ℝ) :
    (Matrix.of fun i j => mixedDeriv (fun x y => Real.exp (x * y))
      (entryOrder X i) (entryOrder Y j) (X i) (Y j)).det ≠ 0 := by
  classical
  intro h0
  obtain ⟨c, hc, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  set p : ℝ → Polynomial ℝ := fun b => ∑ j ∈ Finset.univ.filter (fun j => Y j = b),
    Polynomial.C (c j) * Polynomial.X ^ entryOrder Y j with hp
  have hf : (fun t => ∑ b ∈ Finset.univ.image Y, (p b).eval t * Real.exp (b * t)) =
      fun t => ∑ j, c j * (t ^ entryOrder Y j * Real.exp (Y j * t)) := by
    funext t
    rw [← Finset.sum_fiberwise_of_maps_to (g := Y) (t := Finset.univ.image Y)
      (fun j _ => Finset.mem_image_of_mem Y (Finset.mem_univ j))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hp, Polynomial.eval_finsetSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.1 hj).2]
    simp [mul_assoc]
  have hzero := expPoly_eq_zero (s := Finset.univ.image Y) (p := p) (b := id)
    (d := fun b => (Finset.univ.filter fun j => Y j = b).card)
    (Z := Finset.univ.image X) (μ := fun x => (Finset.univ.filter fun j => X j = x).card)
    (injOn_id _) (fun b _ => ?_) ?_ (fun x _ r hr => ?_)
  · refine hc (funext fun j => ?_)
    have h1 := congrArg (fun q => q.coeff (entryOrder Y j))
      (hzero (Y j) (Finset.mem_image_of_mem Y (Finset.mem_univ j)))
    simp only [hp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at h1
    rw [Finset.sum_eq_single_of_mem j (by simp) fun l hl hne => ?_] at h1
    · simpa using h1
    · exact ite_eq_right fun he => hne (entryOrder_inj (Finset.mem_filter.1 hl).2 he.symm)
  · by_cases h : p b = 0
    · exact .inl h
    · refine .inr ?_
      rw [Polynomial.natDegree_lt_iff_degree_lt h, Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      simp only [hp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      refine Finset.sum_eq_zero fun j hj => ite_eq_right fun he => ?_
      have h2 := entryOrder_lt_card Y j
      rw [(Finset.mem_filter.1 hj).2, ← he] at h2
      exact h2.not_ge hm
  · rw [← Finset.card_eq_sum_card_image, ← Finset.card_eq_sum_card_image]
  · obtain ⟨i, rfl, rfl⟩ := exists_entryOrder_eq X x hr
    simp only [id]
    rw [hf, iteratedDeriv_fun_sum fun j _ => ContDiff.contDiffAt (by fun_prop)]
    have h1 := congrFun hMc i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply,
      mixedDeriv_exp_mul] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [iteratedDeriv_const_mul_field, mul_comm]

public section

/-- **Positivity for the exponential kernel with repeated arguments.** The orders of differentiation
are the numbers of earlier equal entries; `mixedDeriv` differentiates in `y` first, and
`mixedDeriv_eq_swap` shows that the order does not matter. -/
theorem det_mixedDeriv_exp_pos {X Y : Fin n → ℝ} (hX : Monotone X) (hY : Monotone Y) :
    0 < (Matrix.of fun i j => mixedDeriv (fun x y => Real.exp (x * y))
      (entryOrder X i) (entryOrder Y j) (X i) (Y j)).det := by
  obtain ⟨tx, mx⟩ := spread hX one_pos
  obtain ⟨ty, my⟩ := spread hY one_pos
  have hl := tendsto_smooth (J := fun x y => Real.exp (x * y)) contDiff_exp_mul tx ty mx my
  have h0 := ge_of_tendsto hl (by
    filter_upwards [mx, my] with a h1 h2
    exact (div_pos (strictTotPos_exp_mul n _ _ h1 h2)
      (mul_pos (groupDiff_pos h1) (groupDiff_pos h2))).le)
  have h1 := not_lt.1 fun h => h0.not_gt (div_neg_of_neg_of_pos h (factorials_pos X Y))
  exact lt_of_le_of_ne h1 (det_mixedDeriv_exp_ne_zero X Y).symm

/-- **Positivity for the Gaussian kernel with repeated arguments.** -/
theorem det_mixedDeriv_gaussian_pos {X Y : Fin n → ℝ} (hX : Monotone X) (hY : Monotone Y)
    {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    0 < (Matrix.of fun i j => mixedDeriv (fun x y => c * Real.exp (-(x - y) ^ 2 / (2 * t)))
      (entryOrder X i) (entryOrder Y j) (X i) (Y j)).det := by
  set Y' : Fin n → ℝ := fun j => Y j / t with hY'
  have hY'm : Monotone Y' := fun i j hij => div_le_div_of_nonneg_right (hY hij) ht.le
  have hgrp (i j : Fin n) : Y' i = Y' j ↔ Y i = Y j := div_left_inj₀ ht.ne'
  set f : ℝ → ℝ := fun x => c * Real.exp (-x ^ 2 / (2 * t)) with hf
  set g : ℝ → ℝ := fun y => Real.exp (-y ^ 2 / (2 * t)) with hg
  set K : ℝ := ∏ j, t ^ entryOrder Y j with hK
  have hKpos : 0 < K := Finset.prod_pos fun _ _ => pow_pos ht _
  obtain ⟨tx, mx⟩ := spread hX one_pos
  obtain ⟨ty, my⟩ := spread hY one_pos
  obtain ⟨ty', my'⟩ := spread hY'm (inv_pos.2 ht)
  have l1 := tendsto_smooth (J := fun x y => c * Real.exp (-(x - y) ^ 2 / (2 * t)))
    (fun N => by fun_prop) tx ty mx my
  have l2 := tendsto_smooth (J := fun x y => Real.exp (x * y)) contDiff_exp_mul tx ty' mx my'
  -- the two quotients differ by a factor with a positive limit
  have hfac (a : ℝ) : (Matrix.of fun i j : Fin n => c * Real.exp (-((X i + a * 1 * (i : ℕ)) -
        (Y j + a * 1 * (j : ℕ))) ^ 2 / (2 * t))).det /
        (groupDiff X (fun i => X i + a * 1 * (i : ℕ)) *
          groupDiff Y fun j => Y j + a * 1 * (j : ℕ)) =
      ((∏ i : Fin n, f (X i + a * 1 * (i : ℕ))) * (∏ j : Fin n, g (Y j + a * 1 * (j : ℕ))) / K) *
      ((Matrix.of fun i j : Fin n => Real.exp ((X i + a * 1 * (i : ℕ)) *
        (Y' j + a * t⁻¹ * (j : ℕ)))).det / (groupDiff X (fun i => X i + a * 1 * (i : ℕ)) *
          groupDiff Y' fun j => Y' j + a * t⁻¹ * (j : ℕ))) := by
    have e1 : groupDiff Y (fun j => Y j + a * 1 * (j : ℕ)) =
        K * groupDiff Y' fun j => Y' j + a * t⁻¹ * (j : ℕ) := by
      rw [groupDiff, groupDiff, hK, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [entryOrder, ← Finset.prod_const]
      simp only [hgrp]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun h _ => ?_
      rw [hY']; field_simp
    have e2 : (Matrix.of fun i j : Fin n => c * Real.exp (-((X i + a * 1 * (i : ℕ)) -
        (Y j + a * 1 * (j : ℕ))) ^ 2 / (2 * t))) =
        Matrix.diagonal (fun i : Fin n => f (X i + a * 1 * (i : ℕ))) *
          (Matrix.of fun i j : Fin n => Real.exp ((X i + a * 1 * (i : ℕ)) *
            (Y' j + a * t⁻¹ * (j : ℕ)))) *
          Matrix.diagonal (fun j : Fin n => g (Y j + a * 1 * (j : ℕ))) := by
      ext i j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, hf, hg, hY']
      have e3 (u v w z : ℝ) (h : u = v + w + z) :
          c * Real.exp u = c * Real.exp v * Real.exp w * Real.exp z := by
        rw [h, Real.exp_add, Real.exp_add]; ring
      apply e3
      field_simp
      ring
    rw [e1, e2, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have l3 : Tendsto (fun a : ℝ => (∏ i : Fin n, f (X i + a * 1 * (i : ℕ))) *
      (∏ j : Fin n, g (Y j + a * 1 * (j : ℕ))) / K) (𝓝[>] 0)
      (𝓝 ((∏ i, f (X i)) * (∏ j, g (Y j)) / K)) := by
    have : Continuous fun a : ℝ => (∏ i : Fin n, f (X i + a * 1 * (i : ℕ))) *
        (∏ j : Fin n, g (Y j + a * 1 * (j : ℕ))) / K := by
      simp only [hf, hg]; fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have heq := tendsto_nhds_unique l1 ((l3.mul l2).congr fun a => (hfac a).symm)
  have hpos : 0 < (∏ i, f (X i)) * (∏ j, g (Y j)) / K :=
    div_pos (mul_pos (Finset.prod_pos fun i _ => mul_pos hc (Real.exp_pos _))
      (Finset.prod_pos fun j _ => Real.exp_pos _)) hKpos
  have := mul_pos hpos (div_pos (det_mixedDeriv_exp_pos hX hY'm) (factorials_pos X Y'))
  rw [← heq] at this
  exact (div_pos_iff_of_pos_right (factorials_pos X Y)).1 this

end

end SGF
