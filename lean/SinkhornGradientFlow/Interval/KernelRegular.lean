module
public import SinkhornGradientFlow.Interval.KernelSmooth
import SinkhornGradientFlow.Interval.ExpBounds
import Mathlib.Tactic

/-! # Derivatives of every order in the first variable

Manuscript line 11095: `K` and `∂_y K` have continuous derivatives of every order in `x`. -/

public section
open MeasureTheory Filter Topology Set
noncomputable section
namespace SGF

/-- `n` derivatives in the first variable, all continuous in both variables -/
def XSmooth : ℕ → (ℝ → ℝ → ℝ) → Prop
  | 0, G => Continuous fun z : ℝ × ℝ => G z.1 z.2
  | n + 1, G => (Continuous fun z : ℝ × ℝ => G z.1 z.2) ∧ ∃ G', (∀ x y, HasDerivAt (fun x => G x y) (G' x y) x) ∧ XSmooth n G'

namespace XSmooth
variable {n : ℕ} {G H : ℝ → ℝ → ℝ}

theorem continuous (h : XSmooth n G) : Continuous fun z : ℝ × ℝ => G z.1 z.2 := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem pred : ∀ {n : ℕ} {G : ℝ → ℝ → ℝ}, XSmooth (n + 1) G → XSmooth n G
  | 0, _, h => h.1
  | _ + 1, _, ⟨h, G', h1, h2⟩ => ⟨h, G', h1, h2.pred⟩

theorem add (hG : XSmooth n G) (hH : XSmooth n H) : XSmooth n fun x y => G x y + H x y := by
  induction n generalizing G H with
  | zero => exact Continuous.add hG hH
  | succ n ih =>
    obtain ⟨c1, G', d1, s1⟩ := hG
    obtain ⟨c2, H', d2, s2⟩ := hH
    exact ⟨c1.add c2, _, fun x y => (d1 x y).fun_add (d2 x y), ih s1 s2⟩

theorem mul (hG : XSmooth n G) (hH : XSmooth n H) : XSmooth n fun x y => G x y * H x y := by
  induction n generalizing G H with
  | zero => exact Continuous.mul hG hH
  | succ n ih =>
    have pG := hG.pred
    have pH := hH.pred
    obtain ⟨c1, G', d1, s1⟩ := hG
    obtain ⟨c2, H', d2, s2⟩ := hH
    exact ⟨c1.mul c2, _, fun x y => (d1 x y).fun_mul (d2 x y), (ih s1 pH).add (ih pG s2)⟩

theorem of_right {φ : ℝ → ℝ} (hφ : Continuous φ) : XSmooth n fun _ y => φ y := by
  induction n generalizing φ with
  | zero => exact hφ.comp continuous_snd
  | succ n ih => exact ⟨hφ.comp continuous_snd, fun _ _ => 0, fun x y => hasDerivAt_const x (φ y), ih continuous_const⟩

theorem of_left {φ : ℝ → ℝ} (hφ : ∀ N : ℕ, ContDiff ℝ N φ) : XSmooth n fun x _ => φ x := by
  induction n generalizing φ with
  | zero => exact (hφ 0).continuous.comp continuous_fst
  | succ n ih =>
    refine ⟨(hφ 0).continuous.comp continuous_fst, fun x _ => deriv φ x, fun x _ => ((hφ 1).differentiable (by norm_num) x).hasDerivAt, ih fun N => ?_⟩
    have := hφ (N + 1)
    push_cast at this
    exact (contDiff_succ_iff_deriv.1 this).2.2

theorem contDiff (h : XSmooth n G) (y : ℝ) : ContDiff ℝ n fun x => G x y := by
  induction n generalizing G with
  | zero => exact contDiff_zero.2 (h.continuous.comp (f := fun x => (x, y)) (by fun_prop))
  | succ n ih =>
    obtain ⟨-, G', d1, s1⟩ := h
    push_cast
    refine contDiff_succ_iff_deriv.2 ⟨fun x => (d1 x y).differentiableAt, by simp, ?_⟩
    rw [show deriv (fun x => G x y) = fun x => G' x y from funext fun x => (d1 x y).deriv]
    exact ih s1

theorem continuous_iteratedDeriv (h : XSmooth n G) : Continuous fun z : ℝ × ℝ => iteratedDeriv n (fun x => G x z.2) z.1 := by
  induction n generalizing G with
  | zero => simpa only [iteratedDeriv_zero] using h.continuous
  | succ n ih =>
    obtain ⟨-, G', d1, s1⟩ := h
    have e (y : ℝ) : deriv (fun x => G x y) = fun x => G' x y := funext fun x => (d1 x y).deriv
    simp only [iteratedDeriv_succ', e]
    exact ih s1

end XSmooth

namespace IsHeatWeight
variable {W : ℝ → ℝ} {m C : ℝ} (h : IsHeatWeight W m C)
include h

theorem xSmooth_tailJ (n k : ℕ) : XSmooth n (tailJ W k) := by
  induction n generalizing k with
  | zero => exact h.continuous_tailJ k
  | succ n ih => exact ⟨h.continuous_tailJ k, _, h.hasDerivAt_tailJ_left k, ih (k + 1)⟩

theorem contDiff_meanB (N : ℕ) : ContDiff ℝ N fun x => x + weightB W 1 x := by
  have hF := h.expInt_pos
  rw [show (fun x => x + weightB W 1 x) = fun x => expInt (lineMeasure W) (fun _ => 1) 1 x / expInt (lineMeasure W) (fun _ => 1) 0 x from
    funext fun x => by rw [← h.add_weightB_one, mul_div_cancel_right₀ _ (hF x).ne']]
  exact (h.allExp.contDiff_expInt 1 N).div (h.allExp.contDiff_expInt 0 N) fun x => (hF x).ne'

theorem xSmooth_kernel (n : ℕ) : XSmooth n (bridgeKernel (weightV W)) := by
  have hg : ∀ N : ℕ, ContDiff ℝ N (heatKernel 1) := fun N => by unfold heatKernel; fun_prop
  have hw : Continuous fun y => (heatWeight W y)⁻¹ := h.continuous_weight.inv₀ fun y => (Real.exp_pos _).ne'
  have h1 := (((XSmooth.of_left hg).mul ((h.xSmooth_tailJ n 1).add
    (((XSmooth.of_left (n := n) (φ := fun _ => -1) fun N => contDiff_const).mul (.of_left h.contDiff_meanB)).mul (h.xSmooth_tailJ n 0)))).mul (.of_right hw))
  convert h1 using 1
  funext x y
  rw [h.bridgeKernel_eq]; ring

theorem xSmooth_kernelY (n : ℕ) : XSmooth n (kernelY W) := by
  have hg : ∀ N : ℕ, ContDiff ℝ N fun x : ℝ => (√(2 * Real.pi * 1))⁻¹ * Real.exp (-x ^ 2 / 2) := fun N => by fun_prop
  have he : XSmooth n fun x y => Real.exp (x * y) := by
    have key (k : ℕ) : XSmooth n fun x y => y ^ k * Real.exp (x * y) := by
      induction n generalizing k with
      | zero => exact (by fun_prop : Continuous fun z : ℝ × ℝ => z.2 ^ k * Real.exp (z.1 * z.2))
      | succ n ih =>
        refine ⟨by fun_prop, _, fun x y => ?_, ih (k + 1)⟩
        refine ((((hasDerivAt_id x).mul_const y).exp).const_mul (y ^ k)).congr_deriv ?_
        simp only [id]; ring
    simpa only [pow_zero, one_mul] using key 0
  have hy : Continuous fun y : ℝ => Real.exp (-y ^ 2 / 2) := by fun_prop
  have h1 := ((((XSmooth.of_left h.contDiff_meanB).add (.of_right (n := n) (φ := fun y => -y) (by fun_prop))).mul
    (((XSmooth.of_left hg).mul he).mul (.of_right hy))).add ((XSmooth.of_right (φ := fun y => -weightB W 0 y) h.continuous_weightB_zero.neg).mul (h.xSmooth_kernel n)))
  convert h1 using 1
  funext x y
  have e : Real.exp (-(x - y) ^ 2 / (2 * 1)) = Real.exp (-x ^ 2 / 2) * Real.exp (x * y) * Real.exp (-y ^ 2 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [kernelY, heatKernel, e]; ring

end IsHeatWeight

/-- **manuscript line 11095**: `K` and `∂_y K` have continuous derivatives of every order in `x` -/
theorem bridgeKernel_smooth_left {U : ℝ → ℝ} {s p : PTwo ℝ} {f g : ℝ → ℝ} (h : IsLineStationary U s p) (hd : IsDualPair unitCoeff s p f g) (n : ℕ) :
    (∀ y, ContDiff ℝ n fun x => bridgeKernel (heatV U s f) x y) ∧
      (∀ x y, DifferentiableAt ℝ (fun y => bridgeKernel (heatV U s f) x y) y) ∧
      (∀ y, ContDiff ℝ n fun x => deriv (fun y => bridgeKernel (heatV U s f) x y) y) ∧
      (Continuous fun z : ℝ × ℝ => iteratedDeriv n (fun x => bridgeKernel (heatV U s f) x z.2) z.1) ∧
      Continuous fun z : ℝ × ℝ => iteratedDeriv n (fun x => deriv (fun y => bridgeKernel (heatV U s f) x y) z.2) z.1 := by
  obtain ⟨m, C, hm, hC, hW⟩ := h.exists_isHeatWeight
  have w := hW f g hd
  rw [bridgeKernel_heatV_eq_weightV h hd]
  have e (x y : ℝ) : deriv (fun y => bridgeKernel (weightV (lineW U s f)) x y) y = kernelY (lineW U s f) x y := (w.hasDerivAt_bridgeKernel x y).deriv
  simp only [e]
  exact ⟨(w.xSmooth_kernel n).contDiff, fun x y => (w.hasDerivAt_bridgeKernel x y).differentiableAt, (w.xSmooth_kernelY n).contDiff,
    (w.xSmooth_kernel n).continuous_iteratedDeriv, (w.xSmooth_kernelY n).continuous_iteratedDeriv⟩

end SGF
