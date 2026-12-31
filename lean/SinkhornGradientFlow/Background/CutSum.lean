module
public import SinkhornGradientFlow.Background.CutDefs
import Mathlib.Analysis.Calculus.SmoothSeries

/-! # Series over the sites

Support for the two Fourier estimates (manuscript, l. 6367-6411 and l. 10064-10069). A series of smooth functions can be
differentiated term by term when the derivatives are summable uniformly on unit balls. `Spread m z B` says that the
masses `m` at the points `z` have the bound `B` for the weights `(1 + |y - z|)^{-(d+1)}`; it holds for all motions of the
array, and it passes to every subfamily. -/

public section
open MeasureTheory ProbabilityTheory Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Cut
variable {d : ℕ} {ι : Type*}

/-- term by term differentiation, with bounds that are uniform on unit balls -/
theorem iteratedFDeriv_tsum_local {f : ι → E d → ℝ} (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hb : ∀ (n : ℕ) (y₀ : E d), ∃ v : ι → ℝ, Summable v ∧ ∀ j, ∀ y ∈ Metric.ball y₀ 1, ‖iteratedFDeriv ℝ n (f j) y‖ ≤ v j) :
    ContDiff ℝ ∞ (fun y => ∑' j, f j y) ∧ ∀ n y, iteratedFDeriv ℝ n (fun y => ∑' j, f j y) y = ∑' j, iteratedFDeriv ℝ n (f j) y := by
  have hs : ∀ n y, Summable fun j => iteratedFDeriv ℝ n (f j) y := fun n y => by
    obtain ⟨v, hv, h⟩ := hb n y
    exact .of_norm_bounded hv fun j => h j y (Metric.mem_ball_self one_pos)
  have key : ∀ n, (iteratedFDeriv ℝ n (fun y => ∑' j, f j y) = fun y => ∑' j, iteratedFDeriv ℝ n (f j) y) →
      ∀ y, HasFDerivAt (iteratedFDeriv ℝ n (fun y => ∑' j, f j y)) (∑' j, fderiv ℝ (iteratedFDeriv ℝ n (f j)) y) y := fun n h y => by
    obtain ⟨v, hv, h1⟩ := hb (n + 1) y
    rw [h]
    refine hasFDerivAt_tsum_of_isPreconnected hv Metric.isOpen_ball (convex_ball y 1).isPreconnected (fun j x _ => ?_) (fun j x hx => ?_)
      (Metric.mem_ball_self one_pos) (hs n y) (Metric.mem_ball_self one_pos)
    · exact ((hf j).differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _) x).hasFDerivAt
    · rw [norm_fderiv_iteratedFDeriv]; exact h1 j x hx
  have h : ∀ n, iteratedFDeriv ℝ n (fun y => ∑' j, f j y) = fun y => ∑' j, iteratedFDeriv ℝ n (f j) y := fun n => by
    induction n with
    | zero =>
      funext y
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
      exact ((continuousMultilinearCurryFin0 ℝ (E d) ℝ).symm.toContinuousLinearEquiv.map_tsum)
    | succ n ih =>
      funext y
      simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
      rw [(key n ih y).fderiv]
      exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E d) ℝ).symm.toContinuousLinearEquiv.map_tsum)
  exact ⟨contDiff_of_differentiable_iteratedFDeriv fun n _ y => (key n (h n) y).differentiableAt, fun n y => congrFun (h n) y⟩

/-- the masses `m` at the points `z` have the bound `B` for the weights `(1 + |y - z|)^{-(d+1)}` -/
def Spread (m : ι → ℝ) (z : ι → E d) (B : ℝ) : Prop :=
  (∀ j, 0 ≤ m j) ∧ ∀ y, (Summable fun j => m j * (1 + ‖y - z j‖)⁻¹ ^ (d + 1)) ∧ ∑' j, m j * (1 + ‖y - z j‖)⁻¹ ^ (d + 1) ≤ B

variable {m : ι → ℝ} {z : ι → E d} {B : ℝ}

theorem Spread.mk (h1 : ∀ j, 0 ≤ m j) (h2 : ∀ y, (Summable fun j => m j * (1 + ‖y - z j‖)⁻¹ ^ (d + 1)) ∧
    ∑' j, m j * (1 + ‖y - z j‖)⁻¹ ^ (d + 1) ≤ B) : Spread m z B := ⟨h1, h2⟩

theorem Spread.mass_nonneg (h : Spread m z B) (j : ι) : 0 ≤ m j := h.1 j

theorem Spread.weight (h : Spread m z B) (y : E d) : (Summable fun j => m j * (1 + ‖y - z j‖)⁻¹ ^ (d + 1)) ∧
    ∑' j, m j * (1 + ‖y - z j‖)⁻¹ ^ (d + 1) ≤ B := h.2 y

theorem Spread.nonneg (h : Spread m z B) : 0 ≤ B :=
  (tsum_nonneg fun j => mul_nonneg (h.1 j) (by positivity)).trans (h.2 0).2

theorem Spread.subtype (h : Spread m z B) (O : Set ι) : Spread (fun j : O => m j.1) (fun j : O => z j.1) B :=
  ⟨fun j => h.1 j.1, fun y => ⟨(h.2 y).1.comp_injective Subtype.val_injective,
    (Summable.tsum_subtype_le (fun j => m j * (1 + ‖y - z j‖)⁻¹ ^ (d + 1)) O (fun j => mul_nonneg (h.1 j) (by positivity)) (h.2 y).1).trans (h.2 y).2⟩⟩

/-- the weights at two points of distance at most one -/
theorem weight_shift {y y₀ : E d} (h : ‖y - y₀‖ ≤ 1) (z : E d) (n : ℕ) : (1 + ‖y - z‖)⁻¹ ^ n ≤ 2 ^ n * (1 + ‖y₀ - z‖)⁻¹ ^ n := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ n
  rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
  have h1 : ‖y₀ - z‖ ≤ ‖y - z‖ + ‖y - y₀‖ := by
    have := norm_sub_le (y - z) (y - y₀); rwa [sub_sub_sub_cancel_left] at this
  nlinarith [norm_nonneg (y - z)]

variable {G : ι → E d → ℝ}

/-- a series over spread points of functions that decay from the points -/
theorem Spread.series (h : Spread m z B) (hG : ∀ j, ContDiff ℝ ∞ (G j))
    (hb : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j y, ‖iteratedFDeriv ℝ n (G j) y‖ ≤ C * (1 + ‖y - z j‖)⁻¹ ^ (d + 1)) :
    ContDiff ℝ ∞ (fun y => ∑' j, m j * G j y) ∧
      (∀ n y, iteratedFDeriv ℝ n (fun y => ∑' j, m j * G j y) y = ∑' j, m j • iteratedFDeriv ℝ n (G j) y) ∧
      ∀ n y, Summable fun j => m j * ‖iteratedFDeriv ℝ n (G j) y‖ := by
  have hG' : ∀ j, ContDiff ℝ ∞ fun y => m j * G j y := fun j => contDiff_const.mul (hG j)
  have e : ∀ n j y, iteratedFDeriv ℝ n (fun y => m j * G j y) y = m j • iteratedFDeriv ℝ n (G j) y := fun n j y =>
    iteratedFDeriv_const_smul_apply (a := m j) ((hG j).of_le (by exact_mod_cast le_top)).contDiffAt
  have h1 := iteratedFDeriv_tsum_local hG' fun n y₀ => by
    obtain ⟨C, hC, h2⟩ := hb n
    refine ⟨fun j => C * 2 ^ (d + 1) * (m j * (1 + ‖y₀ - z j‖)⁻¹ ^ (d + 1)), (h.2 y₀).1.mul_left _, fun j y hy => ?_⟩
    have hy' : ‖y - y₀‖ ≤ 1 := (mem_ball_iff_norm.1 hy).le
    have hm := h.1 j
    rw [e, norm_smul, Real.norm_of_nonneg hm]
    calc _ ≤ m j * (C * (2 ^ (d + 1) * (1 + ‖y₀ - z j‖)⁻¹ ^ (d + 1))) := by
          gcongr; exact (h2 j y).trans (by gcongr; exact weight_shift hy' _ _)
      _ = _ := by ring
  refine ⟨h1.1, fun n y => (h1.2 n y).trans (tsum_congr fun j => e n j y), fun n y => ?_⟩
  obtain ⟨C, hC, h2⟩ := hb n
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (h.1 j) (norm_nonneg _)) (fun j => ?_) ((h.2 y).1.mul_left C)
  calc _ ≤ m j * (C * (1 + ‖y - z j‖)⁻¹ ^ (d + 1)) := mul_le_mul_of_nonneg_left (h2 j y) (h.1 j)
    _ = _ := by ring

/-- the bound of a derivative of the series from bounds of the terms at one point -/
theorem Spread.norm_series_le (h : Spread m z B) (hG : ∀ j, ContDiff ℝ ∞ (G j))
    (hb : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j y, ‖iteratedFDeriv ℝ n (G j) y‖ ≤ C * (1 + ‖y - z j‖)⁻¹ ^ (d + 1)) {n : ℕ} {y : E d} {b : ι → ℝ}
    (hs : Summable fun j => m j * b j) (h2 : ∀ j, ‖iteratedFDeriv ℝ n (G j) y‖ ≤ b j) :
    ‖iteratedFDeriv ℝ n (fun y => ∑' j, m j * G j y) y‖ ≤ ∑' j, m j * b j := by
  rw [(h.series hG hb).2.1]
  refine tsum_of_norm_bounded hs.hasSum fun j => ?_
  rw [norm_smul, Real.norm_of_nonneg (h.1 j)]
  exact mul_le_mul_of_nonneg_left (h2 j) (h.1 j)

theorem Spread.norm_series_le' (h : Spread m z B) (hG : ∀ j, ContDiff ℝ ∞ (G j))
    (hb : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j y, ‖iteratedFDeriv ℝ n (G j) y‖ ≤ C * (1 + ‖y - z j‖)⁻¹ ^ (d + 1)) {n : ℕ} {y : E d} {C : ℝ} (hC : 0 ≤ C)
    (h2 : ∀ j, ‖iteratedFDeriv ℝ n (G j) y‖ ≤ C * (1 + ‖y - z j‖)⁻¹ ^ (d + 1)) :
    ‖iteratedFDeriv ℝ n (fun y => ∑' j, m j * G j y) y‖ ≤ C * B := by
  have e : ∀ j, m j * (C * (1 + ‖y - z j‖)⁻¹ ^ (d + 1)) = C * (m j * (1 + ‖y - z j‖)⁻¹ ^ (d + 1)) := fun j => by ring
  refine (h.norm_series_le hG hb (b := fun j => C * (1 + ‖y - z j‖)⁻¹ ^ (d + 1)) ?_ h2).trans ?_
  · simp_rw [e]; exact (h.2 y).1.mul_left C
  · simp_rw [e]; rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (h.2 y).2 hC
end SGF.Cut
