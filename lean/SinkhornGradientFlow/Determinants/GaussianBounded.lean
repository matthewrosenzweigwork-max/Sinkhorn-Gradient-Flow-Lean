module
public import SinkhornGradientFlow.Determinants.Composition
public import Mathlib.Analysis.SpecialFunctions.Exp
import SinkhornGradientFlow.Determinants.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Continuous kernels with a Gaussian bound

A class of kernels that contains the Gaussian kernels and is preserved by composition through
Lebesgue measure and by multiplication with a bounded continuous function of one variable, such as
`exp (θ * D z)` with `D` continuous and bounded above. It supplies the integrability hypotheses for
the composition of strictly totally positive kernels in Appendix A.2 of the
manuscript (l. 11117 ff.).
-/

open MeasureTheory Set

namespace SGF

@[expose] public section

/-- A continuous kernel bounded by a multiple of `exp (-c (x - y)²)` for some `c > 0`. -/
def GaussianBounded (k : ℝ → ℝ → ℝ) : Prop :=
  Continuous (fun p : ℝ × ℝ => k p.1 p.2) ∧
    ∃ C c : ℝ, 0 < c ∧ ∀ x y, |k x y| ≤ C * Real.exp (-c * (x - y) ^ 2)

/-- Composition of two kernels through Lebesgue measure. -/
noncomputable def kernelComp (k₁ k₂ : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun x y => ∫ z, k₁ x z * k₂ z y

end

public section

theorem gaussianBounded_gaussian (c : ℝ) {t : ℝ} (ht : 0 < t) :
    GaussianBounded fun x y => c * Real.exp (-(x - y) ^ 2 / (2 * t)) := by
  refine ⟨by fun_prop, |c|, 1 / (2 * t), by positivity, fun x y => le_of_eq ?_⟩
  rw [abs_mul, Real.abs_exp]
  congr 2; ring

theorem GaussianBounded.mul_left {k : ℝ → ℝ → ℝ} (hk : GaussianBounded k) {w : ℝ → ℝ}
    (hw : Continuous w) {B : ℝ} (hB : ∀ z, |w z| ≤ B) :
    GaussianBounded fun x y => w x * k x y := by
  obtain ⟨hc, C, c, hc0, h⟩ := hk
  refine ⟨(hw.comp continuous_fst).mul hc, B * C, c, hc0, fun x y => ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul (hB x) (h x y) (abs_nonneg _) ((abs_nonneg _).trans (hB x))

theorem GaussianBounded.flip {k : ℝ → ℝ → ℝ} (hk : GaussianBounded k) :
    GaussianBounded fun x y => k y x := by
  obtain ⟨hc, C, c, hc0, h⟩ := hk
  refine ⟨hc.comp continuous_swap, C, c, hc0, fun x y => (h y x).trans_eq ?_⟩
  congr 2; ring

theorem GaussianBounded.mul_right {k : ℝ → ℝ → ℝ} (hk : GaussianBounded k) {w : ℝ → ℝ}
    (hw : Continuous w) {B : ℝ} (hB : ∀ z, |w z| ≤ B) :
    GaussianBounded fun x y => k x y * w y := by
  simpa only [mul_comm] using (hk.flip.mul_left hw hB).flip

/-- The factor `exp (a D)` with `a ≥ 0` and `D` continuous and bounded above. -/
theorem GaussianBounded.mul_exp {k : ℝ → ℝ → ℝ} (hk : GaussianBounded k) {D : ℝ → ℝ}
    (hD : Continuous D) {B a : ℝ} (hB : ∀ z, D z ≤ B) (ha : 0 ≤ a) :
    GaussianBounded fun x y => k x y * Real.exp (a * D y) :=
  hk.mul_right (by fun_prop) (B := Real.exp (a * B)) fun z => by
    rw [Real.abs_exp]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hB z) ha)

/-- The integrand of a composition is dominated by a Gaussian centred at the midpoint. -/
theorem GaussianBounded.exists_bound {k₁ k₂ : ℝ → ℝ → ℝ} (h₁ : GaussianBounded k₁)
    (h₂ : GaussianBounded k₂) : ∃ C c : ℝ, 0 < c ∧ ∀ x y u,
      |k₁ x ((x + y) / 2 + u) * k₂ ((x + y) / 2 + u) y| ≤
        C * Real.exp (-(c / 2) * (x - y) ^ 2) * Real.exp (-(2 * c) * u ^ 2) := by
  obtain ⟨-, C₁, c₁, hc₁, h₁⟩ := h₁
  obtain ⟨-, C₂, c₂, hc₂, h₂⟩ := h₂
  have hC₁ : 0 ≤ C₁ := by simpa using (abs_nonneg _).trans (h₁ 0 0)
  have hC₂ : 0 ≤ C₂ := by simpa using (abs_nonneg _).trans (h₂ 0 0)
  refine ⟨C₁ * C₂, min c₁ c₂, lt_min hc₁ hc₂, fun x y u => ?_⟩
  set z := (x + y) / 2 + u with hz
  have e1 : Real.exp (-c₁ * (x - z) ^ 2) ≤ Real.exp (-min c₁ c₂ * (x - z) ^ 2) :=
    Real.exp_le_exp.2 (by nlinarith [min_le_left c₁ c₂, sq_nonneg (x - z)])
  have e2 : Real.exp (-c₂ * (z - y) ^ 2) ≤ Real.exp (-min c₁ c₂ * (z - y) ^ 2) :=
    Real.exp_le_exp.2 (by nlinarith [min_le_right c₁ c₂, sq_nonneg (z - y)])
  rw [abs_mul]
  calc |k₁ x z| * |k₂ z y|
      ≤ (C₁ * Real.exp (-min c₁ c₂ * (x - z) ^ 2)) *
          (C₂ * Real.exp (-min c₁ c₂ * (z - y) ^ 2)) :=
        mul_le_mul ((h₁ x z).trans (by gcongr)) ((h₂ z y).trans (by gcongr)) (abs_nonneg _)
          (by positivity)
    _ = C₁ * C₂ * (Real.exp (-min c₁ c₂ * (x - z) ^ 2) *
          Real.exp (-min c₁ c₂ * (z - y) ^ 2)) := by ring
    _ = _ := by
        rw [← Real.exp_add, mul_assoc (C₁ * C₂), ← Real.exp_add]
        congr 2
        rw [hz]; ring

theorem GaussianBounded.integrable_mul {k₁ k₂ : ℝ → ℝ → ℝ} (h₁ : GaussianBounded k₁)
    (h₂ : GaussianBounded k₂) (x y : ℝ) : Integrable fun z => k₁ x z * k₂ z y := by
  obtain ⟨C, c, hc, h⟩ := h₁.exists_bound h₂
  have hi : Integrable fun u => k₁ x ((x + y) / 2 + u) * k₂ ((x + y) / 2 + u) y := by
    refine ((integrable_exp_neg_mul_sq (b := 2 * c) (by positivity)).const_mul
      (C * Real.exp (-(c / 2) * (x - y) ^ 2))).mono' ?_ (.of_forall fun u => h x y u)
    have c1 : Continuous fun u : ℝ => k₁ x ((x + y) / 2 + u) :=
      h₁.1.comp (g := fun p : ℝ × ℝ => k₁ p.1 p.2) (f := fun u => (x, (x + y) / 2 + u))
        (by fun_prop)
    have c2 : Continuous fun u : ℝ => k₂ ((x + y) / 2 + u) y :=
      h₂.1.comp (g := fun p : ℝ × ℝ => k₂ p.1 p.2) (f := fun u => ((x + y) / 2 + u, y))
        (by fun_prop)
    exact (c1.mul c2).aestronglyMeasurable
  have := hi.comp_add_left (-((x + y) / 2))
  simpa using this

/-- The class is closed under composition. -/
theorem GaussianBounded.kernelComp {k₁ k₂ : ℝ → ℝ → ℝ} (h₁ : GaussianBounded k₁)
    (h₂ : GaussianBounded k₂) : GaussianBounded (kernelComp k₁ k₂) := by
  obtain ⟨C, c, hc, h⟩ := h₁.exists_bound h₂
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (h 0 0 0)
  have hg := integrable_exp_neg_mul_sq (b := 2 * c) (by positivity)
  have hsub (x y : ℝ) : SGF.kernelComp k₁ k₂ x y =
      ∫ u, k₁ x ((x + y) / 2 + u) * k₂ ((x + y) / 2 + u) y :=
    (integral_add_left_eq_self (fun z => k₁ x z * k₂ z y) ((x + y) / 2)).symm
  refine ⟨?_, C * ∫ u, Real.exp (-(2 * c) * u ^ 2), c / 2, by positivity, fun x y => ?_⟩
  · simp only [hsub]
    have hc1 (u : ℝ) : Continuous fun p : ℝ × ℝ =>
        k₁ p.1 ((p.1 + p.2) / 2 + u) * k₂ ((p.1 + p.2) / 2 + u) p.2 :=
      (h₁.1.comp (g := fun p : ℝ × ℝ => k₁ p.1 p.2)
        (f := fun p : ℝ × ℝ => (p.1, (p.1 + p.2) / 2 + u)) (by fun_prop)).mul
      (h₂.1.comp (g := fun p : ℝ × ℝ => k₂ p.1 p.2)
        (f := fun p : ℝ × ℝ => ((p.1 + p.2) / 2 + u, p.2)) (by fun_prop))
    refine continuous_of_dominated (bound := fun u => C * Real.exp (-(2 * c) * u ^ 2))
      (fun p => ?_) (fun p => .of_forall fun u => (h p.1 p.2 u).trans ?_) (hg.const_mul C)
      (.of_forall hc1)
    · have c1 : Continuous fun u : ℝ => k₁ p.1 ((p.1 + p.2) / 2 + u) :=
        h₁.1.comp (g := fun p : ℝ × ℝ => k₁ p.1 p.2) (f := fun u => (p.1, (p.1 + p.2) / 2 + u))
          (by fun_prop)
      have c2 : Continuous fun u : ℝ => k₂ ((p.1 + p.2) / 2 + u) p.2 :=
        h₂.1.comp (g := fun p : ℝ × ℝ => k₂ p.1 p.2) (f := fun u => ((p.1 + p.2) / 2 + u, p.2))
          (by fun_prop)
      exact (c1.mul c2).aestronglyMeasurable
    · gcongr
      refine mul_le_of_le_one_right hC (Real.exp_le_one_iff.2 ?_)
      nlinarith [sq_nonneg (p.1 - p.2)]
  · rw [hsub, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hg.const_mul _)
      (.of_forall fun u => h x y u)).trans_eq ?_
    rw [integral_const_mul]; ring

/-- Composition of strictly totally positive kernels with Gaussian bounds. -/
theorem StrictTotPos.kernelComp {k₁ k₂ : ℝ → ℝ → ℝ} (h₁ : StrictTotPos k₁) (h₂ : StrictTotPos k₂)
    (b₁ : GaussianBounded k₁) (b₂ : GaussianBounded k₂) : StrictTotPos (kernelComp k₁ k₂) :=
  h₁.comp h₂ volume (b₁.integrable_mul b₂)

/-- A Gaussian kernel weighted by `exp (a D)`, with `a ≥ 0` and `D` continuous
and bounded above, is strictly totally positive with a Gaussian bound, so all finite compositions
of such kernels are. -/
theorem strictTotPos_gaussian_mul_exp {c t : ℝ} (hc : 0 < c) (ht : 0 < t) {D : ℝ → ℝ}
    (hD : Continuous D) {B a : ℝ} (hB : ∀ z, D z ≤ B) (ha : 0 ≤ a) :
    StrictTotPos (fun x y => c * Real.exp (-(x - y) ^ 2 / (2 * t)) * Real.exp (a * D y)) ∧
      GaussianBounded fun x y => c * Real.exp (-(x - y) ^ 2 / (2 * t)) * Real.exp (a * D y) := by
  refine ⟨?_, (gaussianBounded_gaussian c ht).mul_exp hD hB ha⟩
  simpa using (strictTotPos_gaussian hc ht).scale (f := fun _ => 1) (g := fun y => Real.exp (a * D y))
    (fun _ => one_pos) (fun _ => Real.exp_pos _) strictMono_id strictMono_id

end

end SGF
