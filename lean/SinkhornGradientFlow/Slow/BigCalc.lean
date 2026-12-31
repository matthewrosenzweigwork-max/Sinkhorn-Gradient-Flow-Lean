module

public import SinkhornGradientFlow.Slow.Defs
public import SinkhornGradientFlow.Slow.Basis
import SinkhornGradientFlow.Slow.GramSolve

/-! # Proposition C.11: orders of magnitude for two scalar positions near `F` (l. 18229–18261)

`Big f n` says that `f`, a function of two positions near `F` and of the label, is at most `C r^n` in the supremum norm, where
`r` bounds the distance of the two positions and `C` depends neither on the label space nor on the positions. -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText.Data

variable {J e e' : ℕ} [NeZero J]

/-- two positions near `F` and a bound of their distance; `Q` restricts the second one -/
structure Pos (D : Data J e e') (R : ℝ) (Q : (Λ : D.Space) → (Λ.Ω → ℝ) → Prop) where
  Λ : D.Space
  H : Λ.Ω → ℝ
  H' : Λ.Ω → ℝ
  r : ℝ
  mH : AEStronglyMeasurable H Λ.P
  mH' : AEStronglyMeasurable H' Λ.P
  r0 : 0 ≤ r
  r1 : r ≤ 1
  near : ∀ᵐ w ∂Λ.P, |H w - Λ.F w| ≤ R
  near' : ∀ᵐ w ∂Λ.P, |H' w - Λ.F w| ≤ R
  dist : ∀ᵐ w ∂Λ.P, |H w - H' w| ≤ r
  res : Q Λ H'

variable {D : Data J e e'} {R : ℝ} {Q : (Λ : D.Space) → (Λ.Ω → ℝ) → Prop}

/-- `f = O(r^n)` in the supremum norm -/
def Big (f : (c : Pos D R Q) → c.Λ.Ω → ℝ) (n : ℕ) : Prop :=
  (∀ c, AEStronglyMeasurable (f c) c.Λ.P) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ c : Pos D R Q, ∀ᵐ w ∂c.Λ.P, |f c w| ≤ C * c.r ^ n

namespace Big

variable {f g : (c : Pos D R Q) → c.Λ.Ω → ℝ} {n m : ℕ}

theorem mono (h : Big f n) (hm : m ≤ n) : Big f m := by
  obtain ⟨h1, C, C0, hC⟩ := h
  exact ⟨h1, C, C0, fun c => (hC c).mono fun w hw => hw.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one c.r0 c.r1 hm) C0)⟩

theorem add (h : Big f n) (h' : Big g n) : Big (fun c w => f c w + g c w) n := by
  obtain ⟨h1, C, C0, hC⟩ := h
  obtain ⟨h1', C', C0', hC'⟩ := h'
  refine ⟨fun c => (h1 c).add (h1' c), C + C', add_nonneg C0 C0', fun c => ?_⟩
  filter_upwards [hC c, hC' c] with w hw hw'
  exact (abs_add_le _ _).trans ((add_le_add hw hw').trans_eq (add_mul _ _ _).symm)

theorem neg (h : Big f n) : Big (fun c w => -f c w) n := by
  obtain ⟨h1, C, C0, hC⟩ := h
  exact ⟨fun c => (h1 c).neg, C, C0, fun c => (hC c).mono fun w hw => by rwa [abs_neg]⟩

theorem sub (h : Big f n) (h' : Big g n) : Big (fun c w => f c w - g c w) n := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem mul (h : Big f n) (h' : Big g m) : Big (fun c w => f c w * g c w) (n + m) := by
  obtain ⟨h1, C, C0, hC⟩ := h
  obtain ⟨h1', C', C0', hC'⟩ := h'
  refine ⟨fun c => (h1 c).mul (h1' c), C * C', mul_nonneg C0 C0', fun c => ?_⟩
  filter_upwards [hC c, hC' c] with w hw hw'
  rw [abs_mul]
  refine (mul_le_mul hw hw' (abs_nonneg _) (mul_nonneg C0 (pow_nonneg c.r0 _))).trans_eq ?_
  rw [pow_add]; ring

theorem bdMul (h : Big f 0) (h' : Big g m) : Big (fun c w => f c w * g c w) m := by simpa only [zero_add] using h.mul h'

theorem mulBd (h : Big f n) (h' : Big g 0) : Big (fun c w => f c w * g c w) n := h.mul h'

theorem const (a : ℝ) : Big (D := D) (R := R) (Q := Q) (fun _ _ => a) 0 :=
  ⟨fun _ => aestronglyMeasurable_const, |a|, abs_nonneg _, fun c => ae_of_all _ fun _ => by rw [pow_zero, mul_one]⟩

theorem zero (n : ℕ) : Big (D := D) (R := R) (Q := Q) (fun _ _ => 0) n :=
  ⟨fun _ => aestronglyMeasurable_const, 0, le_rfl, fun c => ae_of_all _ fun _ => by rw [abs_zero, zero_mul]⟩

theorem const_mul (a : ℝ) (h : Big f n) : Big (fun c w => a * f c w) n := (const a).bdMul h

theorem div_const (h : Big f n) (a : ℝ) : Big (fun c w => f c w / a) n := by simpa only [div_eq_inv_mul] using h.const_mul a⁻¹

theorem sum {A : Type*} (I : Finset A) {f : A → (c : Pos D R Q) → c.Λ.Ω → ℝ} (h : ∀ i ∈ I, Big (f i) n) : Big (fun c w => ∑ i ∈ I, f i c w) n := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero n
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem pow (h : Big f 0) (k : ℕ) : Big (fun c w => f c w ^ k) 0 := by
  induction k with
  | zero => simpa only [pow_zero] using const 1
  | succ k ih => simpa only [pow_succ] using ih.mulBd h

theorem congr (h : Big f n) (e : ∀ c w, f c w = g c w) : Big g n := by
  have : f = g := funext fun c => funext fun w => e c w
  rwa [← this]

theorem integrable (h : Big f n) (c : Pos D R Q) : Integrable (f c) c.Λ.P := by
  obtain ⟨h1, C, C0, hC⟩ := h
  exact Integrable.of_bound (h1 c) (C * c.r ^ n) (hC c)

theorem integral (h : Big f n) : Big (fun c _ => ∫ w, f c w ∂c.Λ.P) n := by
  obtain ⟨h1, C, C0, hC⟩ := h
  refine ⟨fun _ => aestronglyMeasurable_const, C, C0, fun c => ae_of_all _ fun _ => ?_⟩
  have := norm_integral_le_of_norm_le_const (f := f c) (μ := c.Λ.P) (C := C * c.r ^ n) (hC c)
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this

theorem site (f : (Fin D.S.n × Fin D.S'.n) → ℝ) : Big (D := D) (R := R) (Q := Q) (fun c w => f (c.Λ.lab w).1) 0 :=
  ⟨fun c => c.Λ.aestronglyMeasurable_site f, ∑ ij, |f ij|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun c => ae_of_all _ fun w => by
    rw [pow_zero, mul_one]; exact Finset.single_le_sum (f := fun ij => |f ij|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)⟩

/-- the reversed pair -/
theorem diff : Big (D := D) (R := R) (Q := Q) (fun c w => c.H w - c.H' w) 1 :=
  ⟨fun c => c.mH.sub c.mH', 1, zero_le_one, fun c => c.dist.mono fun w hw => by rwa [pow_one, one_mul]⟩

theorem pos : Big (D := D) (R := R) (Q := Q) (fun c w => c.H w) 0 := by
  have h : Big (D := D) (R := R) (Q := Q) (fun c w => c.H w - c.Λ.F w) 0 :=
    ⟨fun c => c.mH.sub (c.Λ.aestronglyMeasurable_site (nodeF D.h D.S D.S')), |R|, abs_nonneg _, fun c => c.near.mono fun w hw => by rw [pow_zero, mul_one]; exact hw.trans (le_abs_self _)⟩
  exact (h.add (site (nodeF D.h D.S D.S'))).congr fun c w => sub_add_cancel _ _

theorem pos' : Big (D := D) (R := R) (Q := Q) (fun c w => c.H' w) 0 := (pos.sub (diff.mono zero_le_one)).congr fun c w => sub_sub_cancel _ _

theorem pow_diff (k : ℕ) : Big (D := D) (R := R) (Q := Q) (fun c w => c.H w ^ k - c.H' w ^ k) 1 := by
  induction k with
  | zero => simpa only [pow_zero, sub_self] using zero 1
  | succ k ih => exact ((ih.mulBd pos).add ((pos'.pow k).bdMul diff)).congr fun c w => by ring

/-- Taylor's formula for powers -/
theorem pow_taylor (k : ℕ) : Big (D := D) (R := R) (Q := Q) (fun c w => c.H w ^ k - c.H' w ^ k - k * c.H' w ^ (k - 1) * (c.H w - c.H' w)) 2 := by
  induction k with
  | zero => exact (zero 2).congr fun c w => by simp
  | succ k ih =>
    refine ((pos.bdMul ih).add (((const (k : ℝ)).mulBd (pos'.pow (k - 1))).bdMul (diff.mul diff))).congr fun c w => ?_
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]; push_cast; ring

end Big

/-! ### Columns, moments, Gram matrices -/

theorem big_col (α : Ix J e e') : Big (D := D) (R := R) (Q := Q) (fun c w => c.Λ.col c.H α w) 0 :=
  (((Big.const (hPart α : ℝ)).mulBd (Big.site (D.siteVal (zPart α)))).mulBd (Big.pos.pow (hPart α - 1))).congr fun c w => (c.Λ.col_eq c.H α w).symm

theorem big_col' (α : Ix J e e') : Big (D := D) (R := R) (Q := Q) (fun c w => c.Λ.col c.H' α w) 0 :=
  (((Big.const (hPart α : ℝ)).mulBd (Big.site (D.siteVal (zPart α)))).mulBd (Big.pos'.pow (hPart α - 1))).congr fun c w => (c.Λ.col_eq c.H' α w).symm

theorem big_col_diff (α : Ix J e e') : Big (D := D) (R := R) (Q := Q) (fun c w => c.Λ.col c.H α w - c.Λ.col c.H' α w) 1 :=
  (((Big.const (hPart α : ℝ)).mulBd (Big.site (D.siteVal (zPart α)))).bdMul (Big.pow_diff (hPart α - 1))).congr fun c w => by
    rw [c.Λ.col_eq c.H α w, c.Λ.col_eq c.H' α w]; ring

theorem big_dAt (α : Ix J e e') : Big (D := D) (R := R) (Q := Q) (fun c _ => c.Λ.dAt c.H α) 0 :=
  (((Big.site (D.siteVal (zPart α))).mulBd (Big.pos.pow (hPart α))).integral.sub (Big.const (rawMoment D.star α))).congr fun c _ => by
    simp only [Space.dAt, c.Λ.monomialAt_pos]

theorem big_dAt' (α : Ix J e e') : Big (D := D) (R := R) (Q := Q) (fun c _ => c.Λ.dAt c.H' α) 0 :=
  (((Big.site (D.siteVal (zPart α))).mulBd (Big.pos'.pow (hPart α))).integral.sub (Big.const (rawMoment D.star α))).congr fun c _ => by
    simp only [Space.dAt, c.Λ.monomialAt_pos]

theorem dAt_sub (c : Pos D R Q) (α : Ix J e e') : c.Λ.dAt c.H α - c.Λ.dAt c.H' α = ∫ w, D.siteVal (zPart α) (c.Λ.lab w).1 * (c.H w ^ hPart α - c.H' w ^ hPart α) ∂c.Λ.P := by
  rw [Space.dAt, Space.dAt, sub_sub_sub_cancel_right]
  simp only [c.Λ.monomialAt_pos, mul_sub]
  exact (integral_sub (((Big.site (D.siteVal (zPart α))).mulBd (Big.pos.pow (hPart α))).integrable c) (((Big.site (D.siteVal (zPart α))).mulBd (Big.pos'.pow (hPart α))).integrable c)).symm

theorem big_dAt_diff (α : Ix J e e') : Big (D := D) (R := R) (Q := Q) (fun c _ => c.Λ.dAt c.H α - c.Λ.dAt c.H' α) 1 :=
  ((Big.site (D.siteVal (zPart α))).bdMul (Big.pow_diff (hPart α))).integral.congr fun c _ => (dAt_sub c α).symm

/-- the first order part of the moments -/
theorem big_dAt_taylor (α : Ix J e e') : Big (D := D) (R := R) (Q := Q) (fun c _ => c.Λ.dAt c.H α - c.Λ.dAt c.H' α - ∫ w, c.Λ.col c.H' α w * (c.H w - c.H' w) ∂c.Λ.P) 2 := by
  refine ((Big.site (D.siteVal (zPart α))).bdMul (Big.pow_taylor (hPart α))).integral.congr fun c _ => ?_
  rw [dAt_sub, ← integral_sub (((Big.site (D.siteVal (zPart α))).bdMul (Big.pow_diff (hPart α))).integrable c) (((big_col' α).bdMul Big.diff).integrable c)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [c.Λ.col_eq c.H' α w]; ring

variable (s : D.Selection)

theorem big_gram_diff (γ γ' : s.idxR) : Big (D := D) (R := R) (Q := Q) (fun c _ => c.Λ.gram s c.H γ γ' - c.Λ.gram s c.H' γ γ') 1 := by
  refine (((big_col_diff (γ : Ix J e e')).mulBd (big_col γ')).add ((big_col' γ).bdMul (big_col_diff γ'))).integral.congr fun c _ => ?_
  rw [Space.gram, Space.gram, ← integral_sub (((big_col γ).mulBd (big_col γ')).integrable c) (((big_col' γ).mulBd (big_col' γ')).integrable c)]
  exact integral_congr_ae (ae_of_all _ fun w => by ring)

theorem big_colMap {b : (c : Pos D R Q) → s.idxR → ℝ} {n : ℕ} (hb : ∀ γ, Big (fun c _ => b c γ) n) : Big (fun c w => c.Λ.colMap s c.H (b c) w) n :=
  (Big.sum (f := fun (γ : s.idxR) c w => b c γ * c.Λ.col c.H γ w) Finset.univ fun γ _ => (hb γ).mulBd (big_col (γ : Ix J e e'))).congr fun _ _ => rfl

theorem big_colMap' {b : (c : Pos D R Q) → s.idxR → ℝ} {n : ℕ} (hb : ∀ γ, Big (fun c _ => b c γ) n) : Big (fun c w => c.Λ.colMap s c.H' (b c) w) n :=
  (Big.sum (f := fun (γ : s.idxR) c w => b c γ * c.Λ.col c.H' γ w) Finset.univ fun γ _ => (hb γ).mulBd (big_col' (γ : Ix J e e'))).congr fun _ _ => rfl

theorem big_colMap_diff {b : (c : Pos D R Q) → s.idxR → ℝ} {n : ℕ} (hb : ∀ γ, Big (fun c _ => b c γ) n) : Big (fun c w => c.Λ.colMap s c.H (b c) w - c.Λ.colMap s c.H' (b c) w) (n + 1) := by
  refine (Big.sum (f := fun (γ : s.idxR) c w => b c γ * (c.Λ.col c.H γ w - c.Λ.col c.H' γ w)) Finset.univ fun γ _ => (hb γ).mul (big_col_diff (γ : Ix J e e'))).congr fun c w => ?_
  rw [Space.colMap, Space.colMap, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun γ _ => by ring

theorem big_colAdj {g : (c : Pos D R Q) → c.Λ.Ω → ℝ} {n : ℕ} (hg : Big g n) (γ : s.idxR) : Big (fun c _ => c.Λ.colAdj s c.H (g c) γ) n :=
  ((big_col (γ : Ix J e e')).bdMul hg).integral

theorem big_colAdj' {g : (c : Pos D R Q) → c.Λ.Ω → ℝ} {n : ℕ} (hg : Big g n) (γ : s.idxR) : Big (fun c _ => c.Λ.colAdj s c.H' (g c) γ) n :=
  ((big_col' (γ : Ix J e e')).bdMul hg).integral

theorem big_colAdj_diff {g : (c : Pos D R Q) → c.Λ.Ω → ℝ} {n : ℕ} (hg : Big g n) (γ : s.idxR) :
    Big (fun c _ => c.Λ.colAdj s c.H (g c) γ - c.Λ.colAdj s c.H' (g c) γ) (n + 1) := by
  refine (hg.mul (big_col_diff (γ : Ix J e e'))).integral.congr fun c _ => ?_
  rw [Space.colAdj, Space.colAdj, ← integral_sub (((big_col (γ : Ix J e e')).bdMul hg).integrable c) (((big_col' (γ : Ix J e e')).bdMul hg).integrable c)]
  exact integral_congr_ae (ae_of_all _ fun w => by ring)

theorem big_colAdj_sub {g g' : (c : Pos D R Q) → c.Λ.Ω → ℝ} {n m : ℕ} (hg : Big g n) (hg' : Big g' m) (γ : s.idxR) (c : Pos D R Q) :
    c.Λ.colAdj s c.H' (fun w => g c w - g' c w) γ = c.Λ.colAdj s c.H' (g c) γ - c.Λ.colAdj s c.H' (g' c) γ := by
  rw [Space.colAdj, Space.colAdj, Space.colAdj, ← integral_sub (((big_col' (γ : Ix J e e')).bdMul hg).integrable c) (((big_col' (γ : Ix J e e')).bdMul hg').integrable c)]
  exact integral_congr_ae (ae_of_all _ fun w => by ring)

/-- solutions of linear systems whose matrix is bounded below -/
theorem big_solve {ι : Type*} [Fintype ι] {k : ℝ} (hk : 0 < k) {M : Pos D R Q → Matrix ι ι ℝ} (hM : ∀ c, ∀ b : ι → ℝ, k * ∑ i, b i ^ 2 ≤ ∑ i, b i * (M c).mulVec b i)
    {x : Pos D R Q → ι → ℝ} {n : ℕ} (h : ∀ i, Big (fun c _ => (M c).mulVec (x c) i) n) (i : ι) : Big (fun c _ => x c i) n := by
  choose h1 C C0 hC using h
  refine ⟨fun _ => aestronglyMeasurable_const, (∑ j, C j) / k, div_nonneg (Finset.sum_nonneg fun j _ => C0 j) hk.le, fun c => ae_of_all _ fun _ => ?_⟩
  refine (abs_le_of_form hk (hM c (x c)) i).trans ?_
  rw [div_mul_eq_mul_div, Finset.sum_mul]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => ?_) hk.le
  obtain ⟨w, hw⟩ := (hC j c).exists
  exact hw

end SGF.SlowText.Data
