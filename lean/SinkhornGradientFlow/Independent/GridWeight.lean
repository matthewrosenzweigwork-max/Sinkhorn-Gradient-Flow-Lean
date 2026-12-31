module
public import SinkhornGradientFlow.Independent.BridgeDefs

/-! # The weights on a time mesh: positivity, the lattice identity and the change of the endpoints

Facts for N245 (manuscript l. 11296–11328), stated for arbitrary real interior positions -/

@[expose] public section
open MeasureTheory Set SGF
open scoped unitInterval
noncomputable section
namespace SGF.BridgeText

variable {l k : ℕ} (D : ℝ → ℝ → ℝ) (θ : ℝ)

theorem pathWeight_pos {t : Fin (k + 3) → ℝ} (ht : StrictMono t) (y x : ℝ) (η : Fin (k + 1) → ℝ) :
    0 < pathWeight D θ t y x η := by
  refine Finset.prod_pos fun j _ => mul_pos ?_ (Real.exp_pos _)
  have : 0 < t j.succ - t j.castSucc := sub_pos.2 (ht j.castSucc_lt_succ)
  have : (0 : ℝ) < 2 * Real.pi * (t j.succ - t j.castSucc) := by positivity
  unfold heatKernel
  positivity

theorem gridWeight_pos {t : Fin (k + 3) → ℝ} (ht : StrictMono t) (X Y : Fin l → ℝ) (ξ : Fin l → Fin (k + 1) → ℝ) :
    0 < gridWeight D θ t X Y ξ := Finset.prod_pos fun _ _ => pathWeight_pos D θ ht _ _ _

theorem withEnds_inf (y x : ℝ) (η η' : Fin (k + 1) → ℝ) (j : Fin (k + 3)) :
    withEnds y x (η ⊓ η') j = min (withEnds y x η j) (withEnds y x η' j) := by
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [withEnds]
  · refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [withEnds]

theorem withEnds_sup (y x : ℝ) (η η' : Fin (k + 1) → ℝ) (j : Fin (k + 3)) :
    withEnds y x (η ⊔ η') j = max (withEnds y x η j) (withEnds y x η' j) := by
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [withEnds]
  · refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [withEnds]

theorem quad_minmax (a b c d : ℝ) :
    -(min b d - min a c) ^ 2 - (max b d - max a c) ^ 2 + (b - a) ^ 2 + (d - c) ^ 2 =
      |a - c| * |b - d| - (a - c) * (b - d) := by
  rcases le_total a c with h1 | h1 <;> rcases le_total b d with h2 | h2 <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h1, h2]
  · rw [abs_of_nonpos (sub_nonpos.2 h1), abs_of_nonpos (sub_nonpos.2 h2)]; ring
  · rw [abs_of_nonpos (sub_nonpos.2 h1), abs_of_nonneg (sub_nonneg.2 h2)]; ring
  · rw [abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonpos (sub_nonpos.2 h2)]; ring
  · rw [abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg (sub_nonneg.2 h2)]; ring

/-- the logarithm of one factor -/
def stepLog (t : Fin (k + 3) → ℝ) (y x : ℝ) (η : Fin (k + 1) → ℝ) (j : Fin (k + 2)) : ℝ :=
  Real.log (√(2 * Real.pi * (t j.succ - t j.castSucc)))⁻¹ -
    (withEnds y x η j.succ - withEnds y x η j.castSucc) ^ 2 / (2 * (t j.succ - t j.castSucc)) +
    θ * (t j.succ - t j.castSucc) * D (t j.succ) (withEnds y x η j.succ)

theorem pathWeight_eq_exp {t : Fin (k + 3) → ℝ} (ht : StrictMono t) (y x : ℝ) (η : Fin (k + 1) → ℝ) :
    pathWeight D θ t y x η = Real.exp (∑ j, stepLog D θ t y x η j) := by
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  have : 0 < t j.succ - t j.castSucc := sub_pos.2 (ht j.castSucc_lt_succ)
  have c : 0 < (√(2 * Real.pi * (t j.succ - t j.castSucc)))⁻¹ := by
    have : (0 : ℝ) < 2 * Real.pi * (t j.succ - t j.castSucc) := by positivity
    positivity
  rw [stepLog, Real.exp_add, sub_eq_add_neg (Real.log _), Real.exp_add, Real.exp_log c, heatKernel, neg_div]

/-- the excess of the logarithm of the meet and join over the two arrays -/
def lattExcess (t : Fin (k + 3) → ℝ) (X Y : Fin l → ℝ) (ξ ζ : Fin l → Fin (k + 1) → ℝ) : ℝ :=
  ∑ i, ∑ j : Fin (k + 2), (let a := withEnds (Y i) (X i) (ξ i) j.castSucc - withEnds (Y i) (X i) (ζ i) j.castSucc
    let b := withEnds (Y i) (X i) (ξ i) j.succ - withEnds (Y i) (X i) (ζ i) j.succ
    (|a| * |b| - a * b) / (2 * (t j.succ - t j.castSucc)))

theorem lattExcess_nonneg {t : Fin (k + 3) → ℝ} (ht : StrictMono t) (X Y : Fin l → ℝ) (ξ ζ : Fin l → Fin (k + 1) → ℝ) :
    0 ≤ lattExcess t X Y ξ ζ := by
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  have : 0 < t j.succ - t j.castSucc := sub_pos.2 (ht j.castSucc_lt_succ)
  refine div_nonneg (sub_nonneg.2 ?_) (by positivity)
  rw [← abs_mul]
  exact le_abs_self _

theorem gridWeight_lattice_eq {t : Fin (k + 3) → ℝ} (ht : StrictMono t) (X Y : Fin l → ℝ)
    (ξ ζ : Fin l → Fin (k + 1) → ℝ) :
    gridWeight D θ t X Y (ξ ⊓ ζ) * gridWeight D θ t X Y (ξ ⊔ ζ) =
      gridWeight D θ t X Y ξ * gridWeight D θ t X Y ζ * Real.exp (lattExcess t X Y ξ ζ) := by
  simp only [gridWeight, pathWeight_eq_exp D θ ht, ← Real.exp_sum, ← Real.exp_add, lattExcess,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [stepLog, Pi.inf_apply, Pi.sup_apply, withEnds_inf, withEnds_sup]
  set a := withEnds (Y i) (X i) (ξ i) j.castSucc
  set b := withEnds (Y i) (X i) (ξ i) j.succ
  set c := withEnds (Y i) (X i) (ζ i) j.castSucc
  set d := withEnds (Y i) (X i) (ζ i) j.succ
  have e : D (t j.succ) (min b d) + D (t j.succ) (max b d) = D (t j.succ) b + D (t j.succ) d := by
    rcases le_total b d with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, add_comm]
  have q := quad_minmax a b c d
  linear_combination (θ * (t j.succ - t j.castSucc)) * e + (1 / (2 * (t j.succ - t j.castSucc))) * q

theorem gridWeight_supermodular {t : Fin (k + 3) → ℝ} (ht : StrictMono t) (X Y : Fin l → ℝ)
    (ξ ζ : Fin l → Fin (k + 1) → ℝ) :
    gridWeight D θ t X Y ξ * gridWeight D θ t X Y ζ ≤
      gridWeight D θ t X Y (ξ ⊓ ζ) * gridWeight D θ t X Y (ξ ⊔ ζ) := by
  rw [gridWeight_lattice_eq D θ ht]
  exact le_mul_of_one_le_right (mul_pos (gridWeight_pos D θ ht _ _ _) (gridWeight_pos D θ ht _ _ _)).le
    (Real.one_le_exp (lattExcess_nonneg ht _ _ _ _))

/-- the factor by which a change of the endpoints multiplies the weights, up to a constant -/
def endTilt (t : Fin (k + 3) → ℝ) (X Y X₂ Y₂ : Fin l → ℝ) (ξ : Fin l → Fin (k + 1) → ℝ) : ℝ :=
  Real.exp (∑ i, ((Y₂ i - Y i) * ξ i 0 / (t (Fin.succ 0) - t (Fin.castSucc (0 : Fin (k + 2)))) +
    (X₂ i - X i) * ξ i (Fin.last k) / (t (Fin.last (k + 1)).succ - t (Fin.last (k + 1)).castSucc)))

theorem endTilt_pos (t : Fin (k + 3) → ℝ) (X Y X₂ Y₂ : Fin l → ℝ) (ξ : Fin l → Fin (k + 1) → ℝ) :
    0 < endTilt t X Y X₂ Y₂ ξ := Real.exp_pos _

theorem endTilt_mono {t : Fin (k + 3) → ℝ} (ht : StrictMono t) {X Y X₂ Y₂ : Fin l → ℝ} (hX : X ≤ X₂) (hY : Y ≤ Y₂) :
    Monotone (endTilt (k := k) t X Y X₂ Y₂) := by
  intro ξ ζ h
  refine Real.exp_le_exp.2 (Finset.sum_le_sum fun i _ => add_le_add ?_ ?_)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h i 0) (sub_nonneg.2 (hY i)))
      (sub_nonneg.2 (ht (Fin.castSucc_lt_succ)).le)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h i _) (sub_nonneg.2 (hX i)))
      (sub_nonneg.2 (ht (Fin.castSucc_lt_succ)).le)

theorem withEnds_zero (y x : ℝ) (η : Fin (k + 1) → ℝ) : withEnds y x η 0 = y := rfl

theorem withEnds_succ_castSucc (y x : ℝ) (η : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    withEnds y x η i.castSucc.succ = η i := by
  simp [withEnds]

theorem withEnds_last (y x : ℝ) (η : Fin (k + 1) → ℝ) : withEnds y x η (Fin.last (k + 2)) = x := by
  rw [show Fin.last (k + 2) = (Fin.last (k + 1)).succ from rfl, withEnds, Fin.cons_succ, Fin.snoc_last]

theorem pathWeight_change {t : Fin (k + 3) → ℝ} (ht : StrictMono t) (y x y₂ x₂ : ℝ) :
    ∃ c > 0, ∀ η : Fin (k + 1) → ℝ, pathWeight D θ t y₂ x₂ η = c * (pathWeight D θ t y x η *
      Real.exp ((y₂ - y) * η 0 / (t (Fin.succ 0) - t (Fin.castSucc (0 : Fin (k + 2)))) +
        (x₂ - x) * η (Fin.last k) / (t (Fin.last (k + 1)).succ - t (Fin.last (k + 1)).castSucc))) := by
  set d0 := t (Fin.succ 0) - t (Fin.castSucc (0 : Fin (k + 2))) with hd0
  set d1 := t (Fin.last (k + 1)).succ - t (Fin.last (k + 1)).castSucc with hd1
  have p0 : 0 < d0 := sub_pos.2 (ht (Fin.castSucc_lt_succ))
  have p1 : 0 < d1 := sub_pos.2 (ht (Fin.castSucc_lt_succ))
  set K : ℝ := (y ^ 2 - y₂ ^ 2) / (2 * d0) + (x ^ 2 - x₂ ^ 2) / (2 * d1) +
    θ * d1 * (D (t (Fin.last (k + 1)).succ) x₂ - D (t (Fin.last (k + 1)).succ) x) with hK
  refine ⟨Real.exp K, Real.exp_pos _, fun η => ?_⟩
  rw [pathWeight_eq_exp D θ ht, pathWeight_eq_exp D θ ht, ← Real.exp_add, ← Real.exp_add]
  congr 1
  have split (f : Fin (k + 2) → ℝ) : ∑ j, f j =
      f 0 + (∑ i : Fin k, f i.castSucc.succ) + f (Fin.last (k + 1)) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    exact (add_assoc _ _ _).symm
  rw [split, split]
  -- the interior factors do not depend on the endpoints
  have mid (y' x' : ℝ) (i : Fin k) : stepLog D θ t y' x' η i.castSucc.succ =
      stepLog D θ t 0 0 η i.castSucc.succ := by
    have a (u v : ℝ) : withEnds u v η i.castSucc.succ.castSucc = η i.castSucc := by
      rw [← Fin.succ_castSucc, withEnds_succ_castSucc]
    have b (u v : ℝ) : withEnds u v η i.castSucc.succ.succ = η i.succ := by
      rw [Fin.succ_castSucc, withEnds_succ_castSucc]
    simp only [stepLog, a, b]
  have first (y' x' : ℝ) : stepLog D θ t y' x' η 0 =
      Real.log (√(2 * Real.pi * d0))⁻¹ - (η 0 - y') ^ 2 / (2 * d0) + θ * d0 * D (t (Fin.succ 0)) (η 0) := by
    have a : withEnds y' x' η (Fin.succ 0) = η 0 := withEnds_succ_castSucc y' x' η 0
    have b : withEnds y' x' η (Fin.castSucc (0 : Fin (k + 2))) = y' := rfl
    simp only [stepLog, a, b, ← hd0]
  have last (y' x' : ℝ) : stepLog D θ t y' x' η (Fin.last (k + 1)) =
      Real.log (√(2 * Real.pi * d1))⁻¹ - (x' - η (Fin.last k)) ^ 2 / (2 * d1) +
        θ * d1 * D (t (Fin.last (k + 1)).succ) x' := by
    have a : withEnds y' x' η (Fin.last (k + 1)).succ = x' := withEnds_last y' x' η
    have b : withEnds y' x' η (Fin.last (k + 1)).castSucc = η (Fin.last k) := by
      rw [show (Fin.last (k + 1)).castSucc = (Fin.last k).castSucc.succ from rfl, withEnds_succ_castSucc]
    simp only [stepLog, a, b, ← hd1]
  simp only [first, last]
  rw [Finset.sum_congr rfl fun i _ => mid y₂ x₂ i, Finset.sum_congr rfl fun i _ => mid y x i, hK]
  have q0 : d0 ≠ 0 := p0.ne'
  have q1 : d1 ≠ 0 := p1.ne'
  field_simp
  ring

theorem gridWeight_change {t : Fin (k + 3) → ℝ} (ht : StrictMono t) (X Y X₂ Y₂ : Fin l → ℝ) :
    ∃ c > 0, ∀ ξ : Fin l → Fin (k + 1) → ℝ,
      gridWeight D θ t X₂ Y₂ ξ = c * (gridWeight D θ t X Y ξ * endTilt t X Y X₂ Y₂ ξ) := by
  choose c c0 hc using fun i => pathWeight_change D θ ht (Y i) (X i) (Y₂ i) (X₂ i)
  refine ⟨∏ i, c i, Finset.prod_pos fun i _ => c0 i, fun ξ => ?_⟩
  rw [gridWeight, gridWeight, endTilt, Real.exp_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => hc i (ξ i)

end SGF.BridgeText
