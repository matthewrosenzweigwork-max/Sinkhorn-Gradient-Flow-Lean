module
public import SinkhornGradientFlow.Determinants.DividedDifference
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-!
# Determinants with repeated arguments as limits

General supporting lemmas for Appendix A.2 of the manuscript (l. 11600 ff.). In a list `X` the
`i`-th entry has order `entryOrder X i`, the number of earlier equal entries. As lists with distinct
entries converge to `X` and `Y`, the determinant of a kernel divided by the differences within the
groups of equal entries converges to the determinant of the mixed derivatives of these orders,
divided by the factorials (`tendsto_det_div`).
-/

open Filter Topology Set

namespace SGF

@[expose] public section

variable {n : ℕ}

/-- The number of earlier entries equal to the `i`-th one: the order of differentiation. -/
noncomputable def entryOrder (X : Fin n → ℝ) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun h => h < i ∧ X h = X i).card

/-- The product of the differences of the points `x` within the groups of equal entries of `X`. -/
noncomputable def groupDiff (X x : Fin n → ℝ) : ℝ :=
  ∏ i, ∏ h ∈ Finset.univ.filter (fun h => h < i ∧ X h = X i), (x i - x h)

/-- The points `x` are distinct within the groups of equal entries of `X`. -/
def GroupInjective (X x : Fin n → ℝ) : Prop := ∀ i j, i ≠ j → X i = X j → x i ≠ x j

end

variable {n : ℕ}

/-- The entries up to the `i`-th that are equal to it. -/
noncomputable def entryBlock (X : Fin n → ℝ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun h => h ≤ i ∧ X h = X i

theorem mem_entryBlock {X : Fin n → ℝ} {i h : Fin n} :
    h ∈ entryBlock X i ↔ h ≤ i ∧ X h = X i := by simp [entryBlock]

theorem entryBlock_erase (X : Fin n → ℝ) (i : Fin n) :
    (entryBlock X i).erase i = Finset.univ.filter fun h => h < i ∧ X h = X i := by
  ext h
  simp only [Finset.mem_erase, mem_entryBlock, Finset.mem_filter, Finset.mem_univ, true_and,
    lt_iff_le_and_ne]
  tauto

theorem card_entryBlock (X : Fin n → ℝ) (i : Fin n) :
    (entryBlock X i).card = entryOrder X i + 1 := by
  rw [entryOrder, ← entryBlock_erase, Finset.card_erase_add_one (mem_entryBlock.2 ⟨le_rfl, rfl⟩)]

theorem GroupInjective.injOn {X x : Fin n → ℝ} (h : GroupInjective X x) (i : Fin n) :
    InjOn x (entryBlock X i) := by
  intro a ha b hb hab
  by_contra hne
  exact h a b hne ((mem_entryBlock.1 ha).2.trans (mem_entryBlock.1 hb).2.symm) hab

/-- The matrix that forms divided differences within the groups. -/
noncomputable def divMatrix (X x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i h => if h ∈ entryBlock X i then
    (∏ j ∈ (entryBlock X i).erase h, (x h - x j))⁻¹ else 0

theorem det_divMatrix (X x : Fin n → ℝ) : (divMatrix X x).det = (groupDiff X x)⁻¹ := by
  rw [Matrix.det_of_isLowerTriangular, groupDiff, ← Finset.prod_inv_distrib]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [divMatrix, Matrix.of_apply, ite_eq_left (mem_entryBlock.2 ⟨le_rfl, rfl⟩), entryBlock_erase]
  · intro i h hih
    have hih : i < h := hih
    rw [divMatrix, Matrix.of_apply, ite_eq_right fun hm => (mem_entryBlock.1 hm).1.not_gt hih]

theorem sum_divMatrix (X x : Fin n → ℝ) (i : Fin n) (f : ℝ → ℝ) :
    ∑ h, divMatrix X x i h * f (x h) = divDiff (entryBlock X i) x f := by
  rw [divDiff, ← Finset.sum_subset (Finset.subset_univ (entryBlock X i)) fun h _ hh => by
    rw [divMatrix, Matrix.of_apply, ite_eq_right hh, zero_mul]]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [divMatrix, Matrix.of_apply, ite_eq_left hh, div_eq_inv_mul]

public section

theorem groupDiff_ne_zero {X x : Fin n → ℝ} (h : GroupInjective X x) : groupDiff X x ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj => by
    have hj := (Finset.mem_filter.1 hj).2
    exact sub_ne_zero.2 (h i j hj.1.ne' hj.2.symm)

theorem groupDiff_pos {X x : Fin n → ℝ} (hx : StrictMono x) : 0 < groupDiff X x :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ hj =>
    sub_pos.2 (hx (Finset.mem_filter.1 hj).2.1)

/-- The determinant divided by the differences within the groups is the determinant of double
divided differences. -/
theorem det_div_groupDiff (J : ℝ → ℝ → ℝ) (X Y x y : Fin n → ℝ) :
    (Matrix.of fun i j => J (x i) (y j)).det / (groupDiff X x * groupDiff Y y) =
      (Matrix.of fun i j => divDiff (Finset.univ.filter fun h => h ≤ i ∧ X h = X i) x fun x' =>
        divDiff (Finset.univ.filter fun h => h ≤ j ∧ Y h = Y j) y fun y' => J x' y').det := by
  have : (Matrix.of fun i j => divDiff (Finset.univ.filter fun h => h ≤ i ∧ X h = X i) x fun x' =>
        divDiff (Finset.univ.filter fun h => h ≤ j ∧ Y h = Y j) y fun y' => J x' y') =
      divMatrix X x * (Matrix.of fun i j => J (x i) (y j)) * (divMatrix Y y).transpose := by
    ext i j
    rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.of_apply]
    change divDiff (entryBlock X i) x (fun x' => divDiff (entryBlock Y j) y fun y' => J x' y') = _
    rw [← sum_divMatrix X x i]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← sum_divMatrix Y y j, Matrix.mul_apply]
    congr 1
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  rw [this, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_divMatrix, det_divMatrix]
  rw [div_eq_mul_inv, mul_inv]; ring

/-- **Determinants with repeated arguments as limits.** The mixed derivatives are those of
`MixedDerivAt`: first in `y`, then in `x`. By `MixedDerivAt.eq_swap` the other order gives the same
limit when it is available. No order of the entries of `X` and `Y` is assumed. -/
theorem tendsto_det_div {α : Type*} {l : Filter α} {G : ℕ → ℕ → ℝ → ℝ → ℝ} {X Y : Fin n → ℝ}
    (hG : ∀ i j, MixedDerivAt G (entryOrder X i) (entryOrder Y j) (X i) (Y j))
    {x y : α → Fin n → ℝ} (hx : Tendsto x l (𝓝 X)) (hy : Tendsto y l (𝓝 Y))
    (hxi : ∀ᶠ a in l, GroupInjective X (x a)) (hyi : ∀ᶠ a in l, GroupInjective Y (y a)) :
    Tendsto (fun a => (Matrix.of fun i j => G 0 0 (x a i) (y a j)).det /
        (groupDiff X (x a) * groupDiff Y (y a))) l
      (𝓝 ((Matrix.of fun i j => G (entryOrder X i) (entryOrder Y j) (X i) (Y j)).det /
        ((∏ i, ((entryOrder X i).factorial : ℝ)) * ∏ j, ((entryOrder Y j).factorial : ℝ)))) := by
  have hlim : (Matrix.of fun i j => G (entryOrder X i) (entryOrder Y j) (X i) (Y j)).det /
        ((∏ i, ((entryOrder X i).factorial : ℝ)) * ∏ j, ((entryOrder Y j).factorial : ℝ)) =
      (Matrix.of fun i j => G (entryOrder X i) (entryOrder Y j) (X i) (Y j) /
        ((entryOrder X i).factorial * (entryOrder Y j).factorial)).det := by
    have : (Matrix.of fun i j => G (entryOrder X i) (entryOrder Y j) (X i) (Y j) /
        (((entryOrder X i).factorial : ℝ) * (entryOrder Y j).factorial)) =
        Matrix.diagonal (fun i => ((entryOrder X i).factorial : ℝ)⁻¹) *
          (Matrix.of fun i j => G (entryOrder X i) (entryOrder Y j) (X i) (Y j)) *
          Matrix.diagonal (fun j => ((entryOrder Y j).factorial : ℝ)⁻¹) := by
      ext i j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
      rw [div_eq_mul_inv, mul_inv]; ring
    rw [this, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
      Finset.prod_inv_distrib, Finset.prod_inv_distrib, div_eq_mul_inv, mul_inv]
    ring
  rw [hlim]
  simp only [det_div_groupDiff]
  refine ((Continuous.matrix_det continuous_id).tendsto _).comp
    (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_)
  have hxt (i : Fin n) : Tendsto (fun a => x a i) l (𝓝 (X i)) := (tendsto_pi_nhds.1 hx) i
  have hyt (j : Fin n) : Tendsto (fun a => y a j) l (𝓝 (Y j)) := (tendsto_pi_nhds.1 hy) j
  exact (hG i j).tendsto_divDiff (S := entryBlock X i) (T := entryBlock Y j)
    (card_entryBlock X i) (card_entryBlock Y j)
    (fun h hh => (mem_entryBlock.1 hh).2 ▸ hxt h) (fun h hh => (mem_entryBlock.1 hh).2 ▸ hyt h)
    (hxi.mono fun a ha => ha.injOn i) (hyi.mono fun a ha => ha.injOn j)

end

end SGF
