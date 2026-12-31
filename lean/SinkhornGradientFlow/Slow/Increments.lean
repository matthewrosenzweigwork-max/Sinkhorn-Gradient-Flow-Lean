module

public import SinkhornGradientFlow.Slow.GramSolve

/-! # Proposition C.11: the increments of the columns and of `C M⁻¹` (l. 18056–18061) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.SlowText.Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

/-- bounds and increments of the columns in a bounded region -/
theorem exists_col_lip (D : Data J e e') : ∃ C : ℝ, 1 ≤ C ∧ ∀ (Λ : D.Space) (H H' : Λ.Ω → ℝ) (w : Λ.Ω) (B : ℝ), |H w| ≤ B → |H' w| ≤ B → ∀ α : Ix J e e', Finsupp.degree α ≤ 49 →
    |Λ.col H α w| ≤ C * (1 + B) ^ 48 ∧ |Λ.col H α w - Λ.col H' α w| ≤ C * (1 + B) ^ 48 * |H w - H' w| := by
  obtain ⟨C, C1, hC⟩ := exists_site_bound D
  have pw : ∀ x y B : ℝ, |x| ≤ B → |y| ≤ B → ∀ k ≤ 48, |x| ^ k ≤ (1 + B) ^ 48 ∧ |x ^ k - y ^ k| ≤ 48 * (1 + B) ^ 48 * |x - y| := by
    intro x y B hx hy k hk
    have B0 : 0 ≤ B := (abs_nonneg _).trans hx
    have q : ∀ j ≤ 48, B ^ j ≤ (1 + B) ^ 48 := fun j hj => (pow_le_pow_left₀ B0 (by linarith) j).trans (pow_le_pow_right₀ (by linarith) hj)
    refine ⟨(pow_le_pow_left₀ (abs_nonneg _) hx k).trans (q k hk), (abs_pow_sub_pow_le x y k).trans ?_⟩
    have k1 : (k : ℝ) ≤ 48 := by exact_mod_cast hk
    have k2 : max |x| |y| ^ (k - 1) ≤ (1 + B) ^ 48 := (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) (max_le hx hy) _).trans (q _ ((Nat.sub_le _ _).trans hk))
    calc |x - y| * k * max |x| |y| ^ (k - 1) ≤ |x - y| * 48 * (1 + B) ^ 48 :=
          mul_le_mul (mul_le_mul_of_nonneg_left k1 (abs_nonneg _)) k2 (pow_nonneg (le_max_of_le_left (abs_nonneg _)) _) (by positivity)
      _ = _ := by ring
  refine ⟨C * 48, by linarith, fun Λ H H' w B hx hy α hα => ?_⟩
  have c0 : 0 ≤ C := by linarith
  have hk : hPart α - 1 ≤ 48 := by have := (hPart_le α).trans hα; omega
  obtain ⟨p1, p2⟩ := pw _ _ B hx hy _ hk
  have B0 : 0 ≤ B := (abs_nonneg _).trans hx
  have hc := (hC α hα (Λ.lab w).1).2
  rw [Λ.col_eq, Λ.col_eq]
  constructor
  · rw [abs_mul, abs_pow]
    refine (mul_le_mul hc p1 (by positivity) c0).trans ?_
    have : 0 ≤ C * (1 + B) ^ 48 := by positivity
    linarith
  · rw [← mul_sub, abs_mul]
    exact (mul_le_mul hc p2 (abs_nonneg _) c0).trans (le_of_eq (by ring))

section solve

variable (Λ : D.Space) (s : D.Selection) {H H' : Λ.Ω → ℝ}

/-- increments of the Gram matrix -/
theorem Space.gram_lip (hH : MemLp H 400 Λ.P) (hH' : MemLp H' 400 Λ.P) {p δ : ℝ} (p0 : 0 ≤ p)
    (h : ∀ᵐ w ∂Λ.P, ∀ γ : s.idxR, |Λ.col H γ w| ≤ p ∧ |Λ.col H' γ w| ≤ p ∧ |Λ.col H γ w - Λ.col H' γ w| ≤ p * δ) (γ γ' : s.idxR) :
    |Λ.gram s H γ γ' - Λ.gram s H' γ γ'| ≤ 2 * p ^ 2 * δ := by
  rw [Space.gram, Space.gram, ← integral_sub (Λ.integrable_col_mul_col hH (degree_of_idxR s γ) (degree_of_idxR s γ')) (Λ.integrable_col_mul_col hH' (degree_of_idxR s γ) (degree_of_idxR s γ'))]
  have h1 : ∀ᵐ w ∂Λ.P, ‖Λ.col H γ w * Λ.col H γ' w - Λ.col H' γ w * Λ.col H' γ' w‖ ≤ 2 * p ^ 2 * δ := by
    filter_upwards [h] with w hw
    obtain ⟨a1, a2, a3⟩ := hw γ
    obtain ⟨b1, b2, b3⟩ := hw γ'
    rw [Real.norm_eq_abs, show Λ.col H γ w * Λ.col H γ' w - Λ.col H' γ w * Λ.col H' γ' w = (Λ.col H γ w - Λ.col H' γ w) * Λ.col H γ' w + Λ.col H' γ w * (Λ.col H γ' w - Λ.col H' γ' w) from by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have q1 := mul_le_mul a3 b1 (abs_nonneg _) ((abs_nonneg _).trans a3)
    have q2 := mul_le_mul a2 b3 (abs_nonneg _) p0
    linarith
  have := norm_integral_le_of_norm_le_const h1
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this

open Classical in
/-- the row `γ` of `C(H) M(H)⁻¹` -/
@[expose] def Space.row (H : Λ.Ω → ℝ) (γ : s.idxR) (w : Λ.Ω) : ℝ := Λ.colMap s H ((Λ.gram s H)⁻¹.mulVec (Pi.single γ 1)) w

open Classical in
theorem Space.colMap_solve (H : Λ.Ω → ℝ) (y : s.idxR → ℝ) (w : Λ.Ω) : Λ.colMap s H ((Λ.gram s H)⁻¹.mulVec y) w = ∑ γ, Λ.row s H γ w * y γ := by
  simp only [Space.row, Space.colMap, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun γ' _ => ?_
  rw [Matrix.mulVec_single_one, Matrix.col_apply]
  ring

variable {c : ℝ}

open Classical in
/-- bounds and increments of `C(H) M(H)⁻¹` -/
theorem Space.row_lip (hH : MemLp H 400 Λ.P) (hH' : MemLp H' 400 Λ.P) (hc : 0 < c) (hG : ∀ b : s.idxR → ℝ, c * ∑ γ, b γ ^ 2 ≤ ∫ w, Λ.colMap s H b w ^ 2 ∂Λ.P)
    (hG' : ∀ b : s.idxR → ℝ, c * ∑ γ, b γ ^ 2 ≤ ∫ w, Λ.colMap s H' b w ^ 2 ∂Λ.P) {p δ : ℝ} (p0 : 0 ≤ p) (δ0 : 0 ≤ δ)
    (h : ∀ᵐ w ∂Λ.P, ∀ γ : s.idxR, |Λ.col H γ w| ≤ p ∧ |Λ.col H' γ w| ≤ p ∧ |Λ.col H γ w - Λ.col H' γ w| ≤ p * δ) (γ : s.idxR) (w : Λ.Ω)
    (hw : ∀ γ : s.idxR, |Λ.col H γ w| ≤ p ∧ |Λ.col H' γ w| ≤ p ∧ |Λ.col H γ w - Λ.col H' γ w| ≤ p * δ) :
    |Λ.row s H γ w| ≤ Fintype.card s.idxR * (c⁻¹ * p) ∧
      |Λ.row s H γ w - Λ.row s H' γ w| ≤ Fintype.card s.idxR * (Fintype.card s.idxR * (Fintype.card s.idxR * (2 * p ^ 2 * c⁻¹)) * c⁻¹ * p + c⁻¹ * p) * δ := by
  have F := Λ.form_of_gram s hH hG
  have F' := Λ.form_of_gram s hH' hG'
  have c0 := inv_nonneg.2 hc.le
  have one : ∑ j : s.idxR, |(Pi.single γ (1 : ℝ) : s.idxR → ℝ) j| = 1 := by
    rw [Finset.sum_eq_single γ (fun j _ hj => by rw [Pi.single_eq_of_ne hj, abs_zero]) fun h => absurd (Finset.mem_univ _) h, Pi.single_eq_same, abs_one]
  obtain ⟨x, hx⟩ : ∃ x, x = (Λ.gram s H)⁻¹.mulVec (Pi.single γ 1) := ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x, x = (Λ.gram s H')⁻¹.mulVec (Pi.single γ 1) := ⟨_, rfl⟩
  have b1 : ∀ i, |x i| ≤ c⁻¹ := fun i => by have := abs_inv_mulVec_le hc F (Pi.single γ 1) i; rwa [one, one_div, ← hx] at this
  have b2 : ∀ i, |x' i| ≤ c⁻¹ := fun i => by have := abs_inv_mulVec_le hc F' (Pi.single γ 1) i; rwa [one, one_div, ← hx'] at this
  have b3 : ∀ i, |x i - x' i| ≤ Fintype.card s.idxR * (Fintype.card s.idxR * (2 * p ^ 2 * c⁻¹)) * c⁻¹ * δ := fun i => by
    refine (abs_solve_sub_le hc F (y := Pi.single γ 1) (y' := Pi.single γ 1) (by rw [hx]; exact mulVec_inv hc F _) (by rw [hx']; exact mulVec_inv hc F' _) i).trans ?_
    rw [div_eq_mul_inv, show (Fintype.card s.idxR : ℝ) * (Fintype.card s.idxR * (2 * p ^ 2 * c⁻¹)) * c⁻¹ * δ = (Fintype.card s.idxR * (Fintype.card s.idxR * (2 * p ^ 2 * δ * c⁻¹))) * c⁻¹ from by ring]
    refine mul_le_mul_of_nonneg_right ?_ c0
    simp only [sub_self, abs_zero, Finset.sum_const_zero, zero_add]
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_const]
    exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => mul_le_mul (Λ.gram_lip s hH hH' p0 h j k) (b2 k) (abs_nonneg _) (by positivity)
  rw [Space.row, Space.row, ← hx, ← hx', Space.colMap, Space.colMap]
  constructor
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans (by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]))
    rw [abs_mul]
    exact mul_le_mul (b1 i) (hw i).1 (abs_nonneg _) c0
  · rw [← Finset.sum_sub_distrib, mul_assoc]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans (by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]))
    rw [show x i * Λ.col H i w - x' i * Λ.col H' i w = (x i - x' i) * Λ.col H i w + x' i * (Λ.col H i w - Λ.col H' i w) from by ring, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      refine (mul_le_mul (b3 i) (hw i).1 (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    · rw [abs_mul]
      refine (mul_le_mul (b2 i) (hw i).2.2 (abs_nonneg _) c0).trans (le_of_eq (by ring))

/-- the projection in the supremum norm -/
theorem Space.abs_proj_le (hH : MemLp H 400 Λ.P) (hc : 0 < c) (hG : ∀ b : s.idxR → ℝ, c * ∑ γ, b γ ^ 2 ≤ ∫ w, Λ.colMap s H b w ^ 2 ∂Λ.P) {p q : ℝ} (p0 : 0 ≤ p) (q0 : 0 ≤ q)
    (h : ∀ᵐ w ∂Λ.P, ∀ γ : s.idxR, |Λ.col H γ w| ≤ p) {g : Λ.Ω → ℝ} (hg : ∀ᵐ w ∂Λ.P, |g w| ≤ q) :
    ∀ᵐ w ∂Λ.P, |Λ.proj s H g w| ≤ Fintype.card s.idxR * (Fintype.card s.idxR * p * c⁻¹ * p) * q := by
  classical
  have y1 : ∀ γ, |Λ.colAdj s H g γ| ≤ p * q := fun γ => by
    have h1 : ∀ᵐ w ∂Λ.P, ‖Λ.col H γ w * g w‖ ≤ p * q := by
      filter_upwards [h, hg] with w h1 h2
      rw [norm_mul]; exact mul_le_mul (h1 γ) h2 (norm_nonneg _) p0
    have := norm_integral_le_of_norm_le_const h1
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this
  filter_upwards [h] with w hw
  rw [Space.proj, Space.colMap, mul_assoc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans (by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]))
  rw [abs_mul]
  have h1 : (∑ j, |Λ.colAdj s H g j|) / c ≤ Fintype.card s.idxR * (p * q) * c⁻¹ := by
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ((Finset.sum_le_sum fun i _ => y1 i).trans (by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ])) (inv_nonneg.2 hc.le)
  have h2 := (abs_inv_mulVec_le hc (Λ.form_of_gram s hH hG) (Λ.colAdj s H g) i).trans h1
  refine le_trans (mul_le_mul ?_ (hw i) (abs_nonneg _) (by positivity)) (le_of_eq (show Fintype.card s.idxR * (p * q) * c⁻¹ * p = Fintype.card s.idxR * p * c⁻¹ * p * q by ring))
  convert h2

end solve

end SGF.SlowText.Data
