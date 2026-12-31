module
public import SinkhornGradientFlow.Background.CutInverse
public import SinkhornGradientFlow.Strip.Boxes
import SinkhornGradientFlow.Strip.Nonzero
import Mathlib.Analysis.Complex.PhragmenLindelof

/-! # N153: functions with a frequency band at complex points

Manuscript, l. 7825-7849. A function with frequencies in `|ξ| ≤ K` that is at most `η` on the real space is at most
`η e^{K|Im z|}` at `z`, by the theorem of Phragmén and Lindelöf in a half plane. So the estimates on the real space carry over
to bounded complex sets. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace
noncomputable section
namespace SGF.Arr
open SGF.Strip (imC reC)
variable {d : ℕ}

/-- `Φ` is the entire extension of `f`; it is unique -/
def IsEntireExt (f : E d → ℝ) (Φ : CE d → ℂ) : Prop := Differentiable ℂ Φ ∧ ∀ x : E d, Φ (toC x) = ((f x : ℝ) : ℂ)

theorem IsEntireExt.unique {f : E d → ℝ} {Φ Φ' : CE d → ℂ} (h : IsEntireExt f Φ) (h' : IsEntireExt f Φ') : Φ = Φ' :=
  eq_of_eq_toC h.1 h'.1 fun x => (h.2 x).trans (h'.2 x).symm

/-- the plane wave at a complex point -/
theorem norm_cexp_inner_eq (s : E d) (z : CE d) : ‖Complex.exp (Complex.I * ⟪toC s, z⟫_ℂ)‖ = Real.exp (-⟪s, imC z⟫) := by
  rw [Complex.norm_exp]
  congr 1
  nth_rewrite 1 [← Strip.pt_eq z]
  rw [Strip.pt, inner_add_right, inner_smul_right, inner_toC, inner_toC]
  simp

/-- a function with a band is the restriction of an entire function of exponential type -/
theorem HasBand.exists_entire {K m : ℝ} {f : E d → ℝ} (h : HasBand K m f) (hm : 0 ≤ m) :
    ∃ F : CE d → ℂ, IsEntireExt f F ∧ ∀ z, ‖F z‖ ≤ m * Real.exp (K * ‖imC z‖) := by
  obtain ⟨ν, θ, h1, h2, h3, hi, hK, h8, -, -, h6⟩ := h.exists_rwave hm
  have hint (R : ℝ) : Integrable (fun ξ : E d => Real.exp (R * ‖ξ‖) * ‖θ ξ‖) ν := by
    refine (integrable_const (Real.exp (|R| * |K|))).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (hK.mono fun ξ hξ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_right (Real.exp_pos _).le (h3 ξ)).trans (Real.exp_le_exp.2 ?_)
    exact mul_le_mul (le_abs_self R) (hξ.trans (le_abs_self K)) (norm_nonneg _) (abs_nonneg _)
  refine ⟨cwave ν (fun ξ => ξ) θ, ⟨differentiable_cwave aestronglyMeasurable_id h2.aestronglyMeasurable hint, fun x => ?_⟩, fun z => ?_⟩
  · rw [cwave_toC, h6]; rfl
  · refine (norm_integral_le_of_norm_le (integrable_const (Real.exp (K * ‖imC z‖))) (hK.mono fun ξ hξ => ?_)).trans ?_
    · rw [norm_mul, norm_cexp_inner_eq]
      refine (mul_le_of_le_one_right (Real.exp_pos _).le (h3 ξ)).trans (Real.exp_le_exp.2 ?_)
      rw [← inner_neg_left]
      refine (real_inner_le_norm _ _).trans ?_
      rw [norm_neg]; exact mul_le_mul_of_nonneg_right hξ (norm_nonneg _)
    · rw [integral_const, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le

/-- the bound on the real space gives the bound at complex points -/
theorem norm_le_of_real_bound {F : CE d → ℂ} (hF : Differentiable ℂ F) {K m η : ℝ} (hm : ∀ z, ‖F z‖ ≤ m * Real.exp (K * ‖imC z‖))
    (hη : ∀ x : E d, ‖F (toC x)‖ ≤ η) (z : CE d) : ‖F z‖ ≤ η * Real.exp (K * ‖imC z‖) := by
  obtain ⟨x, hx⟩ : ∃ x, x = reC z := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = imC z := ⟨_, rfl⟩
  have hz : toC x + Complex.I • toC θ = z := by rw [hx, hθ]; exact Strip.pt_eq z
  let G : ℂ → ℂ := fun w => F (toC x + (Complex.I * w) • toC θ) * Complex.exp (-((K * ‖θ‖ : ℝ) * w))
  have him (w : ℂ) : imC (toC x + (Complex.I * w) • toC θ) = w.re • θ := by
    ext i; simp [Strip.imC_apply]
  have hGn (w : ℂ) (hw : 0 ≤ w.re) : ‖G w‖ ≤ m := by
    have h1 := hm (toC x + (Complex.I * w) • toC θ)
    rw [him, norm_smul, Real.norm_of_nonneg hw] at h1
    have h2 : ‖Complex.exp (-((K * ‖θ‖ : ℝ) * w))‖ = Real.exp (-(K * (w.re * ‖θ‖))) := by
      rw [Complex.norm_exp, Complex.neg_re, Complex.re_ofReal_mul]; congr 1; ring
    calc _ = ‖F (toC x + (Complex.I * w) • toC θ)‖ * Real.exp (-(K * (w.re * ‖θ‖))) := by rw [norm_mul, h2]
      _ ≤ m * Real.exp (K * (w.re * ‖θ‖)) * Real.exp (-(K * (w.re * ‖θ‖))) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = m := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hGd : Differentiable ℂ G := (hF.comp (by fun_prop)).mul (by fun_prop)
  have key : ‖G 1‖ ≤ η := by
    refine PhragmenLindelof.right_half_plane_of_bounded_on_real hGd.diffContOnCl ⟨1, by norm_num, 0, ?_⟩ ?_ (fun y => ?_) (by simp)
    · refine Asymptotics.IsBigO.of_bound m ?_
      refine eventually_inf_principal.2 (.of_forall fun w hw => ?_)
      rw [zero_mul, Real.exp_zero, norm_one, mul_one]; exact hGn w (le_of_lt hw)
    · refine ⟨m, eventually_map.2 ?_⟩
      filter_upwards [eventually_ge_atTop 0] with y hy using hGn y (by simpa using hy)
    · have h1 : toC x + (Complex.I * (y * Complex.I)) • toC θ = toC (x - y • θ) := by
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, toC_apply, smul_eq_mul, PiLp.sub_apply, Complex.ofReal_sub, Complex.ofReal_mul]
        linear_combination ((y : ℂ) * (θ i : ℂ)) * Complex.I_mul_I
      have h2 : ‖Complex.exp (-((K * ‖θ‖ : ℝ) * (y * Complex.I)))‖ = 1 := by
        rw [Complex.norm_exp]; simp
      change ‖F (toC x + (Complex.I * (y * Complex.I)) • toC θ) * Complex.exp (-((K * ‖θ‖ : ℝ) * (y * Complex.I)))‖ ≤ η
      rw [norm_mul, h2, mul_one, h1]; exact hη _
  have h3 : ‖Complex.exp (-((K * ‖θ‖ : ℝ) * (1 : ℂ)))‖ = Real.exp (-(K * ‖θ‖)) := by
    rw [Complex.norm_exp, mul_one, Complex.neg_re, Complex.ofReal_re]
  have h4 : ‖F z‖ * Real.exp (-(K * ‖θ‖)) ≤ η := by
    have : ‖G 1‖ = ‖F z‖ * Real.exp (-(K * ‖θ‖)) := by
      change ‖F (toC x + (Complex.I * 1) • toC θ) * Complex.exp (-((K * ‖θ‖ : ℝ) * (1 : ℂ)))‖ = _
      rw [norm_mul, h3, mul_one, hz]
    rwa [← this]
  rw [← hθ]
  calc ‖F z‖ = ‖F z‖ * Real.exp (-(K * ‖θ‖)) * Real.exp (K * ‖θ‖) := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le

/-- **the transfer to complex points**: a function with frequencies in `|ξ| ≤ K` and values at most `η` on the real space -/
theorem HasBand.exists_entire_le {K m η : ℝ} {f : E d → ℝ} (h : HasBand K m f) (hη : ∀ x, |f x| ≤ η) :
    ∃ F : CE d → ℂ, IsEntireExt f F ∧ ∀ z, ‖F z‖ ≤ η * Real.exp (K * ‖imC z‖) := by
  obtain ⟨F, hF, hb⟩ := h.nonneg_mass.exists_entire (le_max_right _ _)
  exact ⟨F, hF, norm_le_of_real_bound hF.1 hb fun x => by rw [hF.2, Complex.norm_real]; exact hη x⟩

/-- **l. 7838–7839**: the exponential on a bounded complex set -/
theorem wave_bound (d : ℕ) (C M : ℝ) : ∃ C' : ℝ, ∀ a : ℝ, 0 < a → ∀ ξ : E d, ‖ξ‖ ≤ C / a → ∀ z : CE d, ‖z‖ ≤ M →
    ‖Complex.exp (Complex.I * ∑ i, (ξ i : ℂ) * z i)‖ ≤ Real.exp (C' / a) := by
  refine ⟨C * M, fun a ha ξ hξ z hz => ?_⟩
  have e : ∑ i, (ξ i : ℂ) * z i = ⟪toC ξ, z⟫_ℂ := by
    simp only [PiLp.inner_apply, toC_apply, RCLike.inner_apply, Complex.conj_ofReal]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [e, norm_cexp_inner_eq]
  refine Real.exp_le_exp.2 ?_
  rw [← inner_neg_left]
  refine (real_inner_le_norm _ _).trans ?_
  rw [norm_neg]
  calc ‖ξ‖ * ‖imC z‖ ≤ C / a * M := mul_le_mul hξ ((Strip.norm_imC_le z).trans hz) (norm_nonneg _) ((norm_nonneg _).trans hξ)
    _ = _ := by ring

/-- **l. 7848–7849**: the common limit at `Aw`, `w = D⁻¹y`, is `P_α ũ(y)` with `ũ(y) = u(D⁻¹y)`; here `A = αI` and `D = (εα)^{1/2}I`. That it has no zeros
on the boxes is the `background_ne_zero` -/
theorem limit_is_average {ε : Coeff} {α : ℝ} (hα : 0 < α) {u : E d → ℝ} (hu : IsFactor u) {ℋ : CE d → ℂ} (hℋ : IsEntireExt (heat 1 u) ℋ) (y : CE d) :
    ℋ (scaleC (fun _ => α) (coordC ε (fun _ => α) y)) = OneTarget.avgC α (α * ε.1) (fun x => u ((√(ε.1 * α))⁻¹ • x)) y := by
  obtain ⟨cu, -, ⟨C, hCu⟩, -⟩ := Strip.exists_entire_of_isFactor hu
  have e1 : ℋ = Strip.heatC u := eq_of_eq_toC hℋ.1 (Strip.differentiable_heatC cu hCu) fun x => by rw [hℋ.2, Strip.heatC_toC]
  have hs : 0 < ε.1 * α := mul_pos ε.2 hα
  have hr : √(ε.1 * α) ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have e : scaleC (fun _ => α) (coordC ε (fun _ => α) y) = ((α / √(ε.1 * α) : ℝ) : ℂ) • y := by
    ext i; simp only [scaleC, coordC, PiLp.smul_apply, smul_eq_mul]; push_cast; ring
  rw [mul_comm α ε.1, OneTarget.avgC_eq hs, e1, e, Strip.avgZ]
  congr 1
  funext w
  rw [smul_smul, inv_mul_cancel₀ hr, one_smul]

end SGF.Arr
