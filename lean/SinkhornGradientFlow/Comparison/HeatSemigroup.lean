module
public import SinkhornGradientFlow.Determinants.GaussianBounded
public import SinkhornGradientFlow.DefsB.Rest2
import SinkhornGradientFlow.Determinants.Exponential
import Mathlib.Tactic

/-! # The heat kernel as a kernel of two variables, and mesh kernels

Appendix A.2 (`sc:bridge`) of the manuscript, lines 11300–11320: the composition of heat kernels and weights along
a time mesh. -/

public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace SGF

/-- `g_t(x - y)` -/
@[expose] noncomputable def heatPair (t x y : ℝ) : ℝ := heatKernel t (x - y)

/-- the product of two heat kernels -/
theorem heatPair_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y z : ℝ) :
    heatPair a x z * heatPair b z y =
      heatPair (a + b) x y * heatPair (a * b / (a + b)) z ((b * x + a * y) / (a + b)) := by
  have hab : 0 < a + b := by positivity
  simp only [heatPair, heatKernel]
  have h1 : √(2 * Real.pi * a) * √(2 * Real.pi * b) = √(2 * Real.pi * (a + b)) * √(2 * Real.pi * (a * b / (a + b))) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp
  have h2 : Real.exp (-(x - z) ^ 2 / (2 * a)) * Real.exp (-(z - y) ^ 2 / (2 * b)) =
      Real.exp (-(x - y) ^ 2 / (2 * (a + b))) *
        Real.exp (-(z - (b * x + a * y) / (a + b)) ^ 2 / (2 * (a * b / (a + b)))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; field_simp; ring
  calc _ = (√(2 * Real.pi * a) * √(2 * Real.pi * b))⁻¹ *
        (Real.exp (-(x - z) ^ 2 / (2 * a)) * Real.exp (-(z - y) ^ 2 / (2 * b))) := by rw [mul_inv]; ring
    _ = _ := by rw [h1, h2, mul_inv]; ring

theorem heatPair_eq_gaussianPDFReal {t : ℝ} (ht : 0 ≤ t) (x y : ℝ) :
    heatPair t x y = gaussianPDFReal y t.toNNReal x := by
  simp only [heatPair, heatKernel, gaussianPDFReal, Real.coe_toNNReal _ ht]

theorem heatPair_symm (t x y : ℝ) : heatPair t x y = heatPair t y x := by
  simp only [heatPair, heatKernel]; rw [show (x - y) ^ 2 = (y - x) ^ 2 by ring]

theorem heatPair_pos {t : ℝ} (ht : 0 < t) (x y : ℝ) : 0 < heatPair t x y := by
  unfold heatPair heatKernel; positivity

theorem integral_heatPair {t : ℝ} (ht : 0 < t) (y : ℝ) : ∫ x, heatPair t x y = 1 := by
  simp only [heatPair_eq_gaussianPDFReal ht.le]
  exact integral_gaussianPDFReal_eq_one y (Real.toNNReal_pos.2 ht).ne'

theorem integrable_heatPair {t : ℝ} (ht : 0 < t) (y : ℝ) : Integrable fun x => heatPair t x y := by
  simp only [heatPair_eq_gaussianPDFReal ht.le]
  exact integrable_gaussianPDFReal _ _

theorem gaussianBounded_heatPair {t : ℝ} (ht : 0 < t) : GaussianBounded (heatPair t) :=
  gaussianBounded_gaussian _ ht

theorem strictTotPos_heatPair {t : ℝ} (ht : 0 < t) : StrictTotPos (heatPair t) :=
  strictTotPos_gaussian (c := (√(2 * Real.pi * t))⁻¹) (by positivity) ht

/-- the semigroup property -/
theorem kernelComp_heatPair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    kernelComp (heatPair a) (heatPair b) = heatPair (a + b) := by
  funext x y
  simp only [kernelComp, heatPair_mul ha hb]
  rw [integral_const_mul, integral_heatPair (by positivity), mul_one]

theorem GaussianBounded.abs {k : ℝ → ℝ → ℝ} (h : GaussianBounded k) : GaussianBounded fun x y => |k x y| := by
  obtain ⟨hc, C, c, hc0, hb⟩ := h
  exact ⟨hc.abs, C, c, hc0, fun x y => by rw [abs_abs]; exact hb x y⟩

theorem GaussianBounded.continuous_left {k : ℝ → ℝ → ℝ} (h : GaussianBounded k) (y : ℝ) : Continuous fun x => k x y :=
  h.1.comp (g := fun p : ℝ × ℝ => k p.1 p.2) (f := fun x => (x, y)) (by fun_prop)

/-- associativity of the composition -/
theorem kernelComp_assoc {k₁ k₂ k₃ : ℝ → ℝ → ℝ} (h₁ : GaussianBounded k₁) (h₂ : GaussianBounded k₂)
    (h₃ : GaussianBounded k₃) : kernelComp (kernelComp k₁ k₂) k₃ = kernelComp k₁ (kernelComp k₂ k₃) := by
  funext x y
  simp only [kernelComp]
  have c1 := h₁.1
  have c2 := h₂.1
  have c3 := h₃.1
  have hc : Continuous fun p : ℝ × ℝ => k₁ x p.1 * k₂ p.1 p.2 * k₃ p.2 y :=
    ((c1.comp (g := fun p : ℝ × ℝ => k₁ p.1 p.2) (f := fun p : ℝ × ℝ => (x, p.1)) (by fun_prop)).mul c2).mul
      (c3.comp (g := fun p : ℝ × ℝ => k₃ p.1 p.2) (f := fun p : ℝ × ℝ => (p.2, y)) (by fun_prop))
  have hi : Integrable (Function.uncurry fun z w => k₁ x z * k₂ z w * k₃ w y) (volume.prod volume) := by
    refine (integrable_prod_iff hc.aestronglyMeasurable).2 ⟨.of_forall fun z => ?_, ?_⟩
    · refine ((h₂.integrable_mul h₃ z y).const_mul (k₁ x z)).congr (.of_forall fun w => ?_)
      simp only [Function.uncurry]; ring
    · refine (h₁.abs.integrable_mul (h₂.abs.kernelComp h₃.abs) x y).congr (.of_forall fun z => ?_)
      simp only [kernelComp, Function.uncurry, norm_mul, Real.norm_eq_abs, mul_assoc]
      rw [integral_const_mul]
  have h := integral_integral_swap hi
  calc ∫ w, (∫ z, k₁ x z * k₂ z w) * k₃ w y = ∫ w, ∫ z, k₁ x z * k₂ z w * k₃ w y :=
        integral_congr_ae (.of_forall fun w => (integral_mul_const _ _).symm)
    _ = ∫ z, ∫ w, k₁ x z * k₂ z w * k₃ w y := h.symm
    _ = _ := integral_congr_ae (.of_forall fun z => by
        simp only [mul_assoc]; exact integral_const_mul _ _)

/-- a weight along the mesh -/
structure IsMeshWeight (w : ℝ → ℝ) (b : ℝ) : Prop where
  continuous : Continuous w
  pos : ∀ z, 0 < w z
  le : ∀ z, w z ≤ b

/-- times of the mesh -/
structure IsMesh (t : ℕ → ℝ) : Prop where
  strictMono : StrictMono t
  mem : ∀ j, t j ∈ Ioo (0 : ℝ) 1

/-- a heat step after a weight: `g_a(x - z) w(z)` -/
@[expose] noncomputable def heatStep (a : ℝ) (w : ℝ → ℝ) (x z : ℝ) : ℝ := heatPair a x z * w z

/-- the kernel from time `0` to time `t j`, with the weights at the times `t 0, …, t (j - 1)` -/
@[expose] noncomputable def meshLeft (t : ℕ → ℝ) (w : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => heatPair (t 0)
  | j + 1 => kernelComp (heatStep (t (j + 1) - t j) (w j)) (meshLeft t w j)

/-- the kernel from time `0` to time `1` with the weights at the times `t 0, …, t (j - 1)` -/
@[expose] noncomputable def meshKernel (t : ℕ → ℝ) (w : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => heatPair 1
  | j + 1 => kernelComp (heatStep (1 - t j) (w j)) (meshLeft t w j)

theorem gaussianBounded_heatStep {a : ℝ} (ha : 0 < a) {w : ℝ → ℝ} {b : ℝ} (hw : IsMeshWeight w b) :
    GaussianBounded (heatStep a w) :=
  (gaussianBounded_heatPair ha).mul_right hw.continuous fun z => by rw [abs_of_pos (hw.pos z)]; exact hw.le z

theorem strictTotPos_heatStep {a : ℝ} (ha : 0 < a) {w : ℝ → ℝ} (hw : ∀ z, 0 < w z) : StrictTotPos (heatStep a w) := by
  have := (strictTotPos_heatPair ha).scale (f := fun _ => 1) (g := w) (fun _ => one_pos) hw strictMono_id strictMono_id
  have h2 : StrictTotPos fun x z => heatPair a x z * w z := by simpa using this
  exact h2

section
variable {t : ℕ → ℝ} (ht : IsMesh t) {w : ℕ → ℝ → ℝ} {b : ℝ} (hw : ∀ j, IsMeshWeight (w j) b)
include ht hw

theorem meshLeft_spec : ∀ j, StrictTotPos (meshLeft t w j) ∧ GaussianBounded (meshLeft t w j)
  | 0 => ⟨strictTotPos_heatPair (ht.mem 0).1, gaussianBounded_heatPair (ht.mem 0).1⟩
  | j + 1 => by
    have h := meshLeft_spec j
    have ha : 0 < t (j + 1) - t j := sub_pos.2 (ht.strictMono (Nat.lt_succ_self j))
    have hb := gaussianBounded_heatStep ha (hw j)
    exact ⟨(strictTotPos_heatStep ha (hw j).pos).kernelComp h.1 hb h.2, hb.kernelComp h.2⟩

theorem meshKernel_spec : ∀ j, StrictTotPos (meshKernel t w j) ∧ GaussianBounded (meshKernel t w j)
  | 0 => ⟨strictTotPos_heatPair one_pos, gaussianBounded_heatPair one_pos⟩
  | j + 1 => by
    have h := meshLeft_spec ht hw j
    have ha : 0 < 1 - t j := sub_pos.2 (ht.mem j).2
    have hb := gaussianBounded_heatStep ha (hw j)
    exact ⟨(strictTotPos_heatStep ha (hw j).pos).kernelComp h.1 hb h.2, hb.kernelComp h.2⟩

/-- the kernel before the weight at time `t j` is switched on -/
theorem meshKernel_eq (j : ℕ) : meshKernel t w j = kernelComp (heatPair (1 - t j)) (meshLeft t w j) := by
  have h1 : 0 < 1 - t j := sub_pos.2 (ht.mem j).2
  cases j with
  | zero =>
    rw [meshKernel, meshLeft, kernelComp_heatPair h1 (ht.mem 0).1, sub_add_cancel]
  | succ j =>
    have ha : 0 < t (j + 1) - t j := sub_pos.2 (ht.strictMono (Nat.lt_succ_self j))
    rw [meshKernel, meshLeft, ← kernelComp_assoc (gaussianBounded_heatPair h1) (gaussianBounded_heatStep ha (hw j))
      (meshLeft_spec ht hw j).2]
    congr 1
    funext x z
    have h2 := congrFun (congrFun (kernelComp_heatPair h1 ha) x) z
    rw [sub_add_sub_cancel] at h2
    rw [heatStep, ← h2, kernelComp, kernelComp, ← integral_mul_const]
    simp only [heatStep, mul_assoc]

end
end SGF
