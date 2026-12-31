module
public import SinkhornGradientFlow.Background.Correction

/-! # Derivatives of a Gaussian average

Support for the array of Section 5.4 (manuscript, l. 6416-6485): the Gaussian convolution of a smooth function with bounded derivatives is
differentiated under the integral sign, so the bounds of the derivatives pass to the convolution. -/

public section
open MeasureTheory ProbabilityTheory Topology Set SGF
open scoped ContDiff
noncomputable section
namespace SGF.Cut
variable {d : ℕ}

/-- one derivative under the Gaussian integral -/
theorem hasFDerivAt_average {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E d → F} (hf : ContDiff ℝ 1 f) {B B' : ℝ} (hB : ∀ x, ‖f x‖ ≤ B)
    (hB' : ∀ x, ‖fderiv ℝ f x‖ ≤ B') (y : E d) :
    HasFDerivAt (fun y => ∫ g, f (y + √1 • g) ∂stdGaussian (E d)) (∫ g, fderiv ℝ f (y + √1 • g) ∂stdGaussian (E d)) y := by
  have hs : ∀ y : E d, Continuous fun g : E d => y + √1 • g := fun y => by fun_prop
  have hdc : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (F := fun y g => f (y + √1 • g))
    (F' := fun y g => fderiv ℝ f (y + √1 • g)) (bound := fun _ => B') Filter.univ_mem (.of_forall fun y => (hf.continuous.comp (hs y)).aestronglyMeasurable)
    ((integrable_const B).mono' (hf.continuous.comp (hs y)).aestronglyMeasurable (ae_of_all _ fun g => hB _)) (hdc.comp (hs y)).aestronglyMeasurable
    (ae_of_all _ fun g y _ => hB' _) (integrable_const _) (ae_of_all _ fun g y _ => ?_)
  have h1 : HasFDerivAt (fun y => y + √1 • g) (ContinuousLinearMap.id ℝ (E d)) y := (hasFDerivAt_id y).add_const _
  exact ((hf.differentiable one_ne_zero) (y + √1 • g)).hasFDerivAt.comp y h1

/-- the bounds of all derivatives pass to the average -/
theorem average_jets (n : ℕ) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E d → F}, ContDiff ℝ ∞ f →
    (∀ k : ℕ, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ B) → ContDiff ℝ n (fun y => ∫ g, f (y + √1 • g) ∂stdGaussian (E d)) ∧
      ∀ B : ℝ, (∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ B) → ∀ y, ‖iteratedFDeriv ℝ n (fun y => ∫ g, f (y + √1 • g) ∂stdGaussian (E d)) y‖ ≤ B := by
  have hd : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E d → F}, ContDiff ℝ ∞ f →
      (∀ k : ℕ, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ B) → ∀ y,
      HasFDerivAt (fun y => ∫ g, f (y + √1 • g) ∂stdGaussian (E d)) (∫ g, fderiv ℝ f (y + √1 • g) ∂stdGaussian (E d)) y := fun {F _ _ f} hf hb y => by
    obtain ⟨B, hB⟩ := hb 0
    obtain ⟨B', hB'⟩ := hb 1
    refine hasFDerivAt_average (hf.of_le (by exact_mod_cast le_top)) (B := B) (B' := B') (fun x => ?_) (fun x => ?_) y
    · have := hB x; rwa [norm_iteratedFDeriv_zero] at this
    · have := hB' x; rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this
  induction n with
  | zero =>
    intro F _ _ f hf hb
    refine ⟨contDiff_zero.2 (continuous_iff_continuousAt.2 fun y => (hd hf hb y).continuousAt), fun B hB y => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun g => ?_)).trans_eq (by rw [probReal_univ, mul_one])
    have := hB (y + √1 • g); rwa [norm_iteratedFDeriv_zero] at this
  | succ n ih =>
    intro F _ _ f hf hb
    have hf' : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by exact_mod_cast le_top)
    have hb' : ∀ k : ℕ, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ k (fderiv ℝ f) x‖ ≤ B := fun k => by
      obtain ⟨B, hB⟩ := hb (k + 1)
      exact ⟨B, fun x => by rw [norm_iteratedFDeriv_fderiv]; exact hB x⟩
    have e : fderiv ℝ (fun y => ∫ g, f (y + √1 • g) ∂stdGaussian (E d)) = fun y => ∫ g, fderiv ℝ f (y + √1 • g) ∂stdGaussian (E d) :=
      funext fun y => (hd hf hb y).fderiv
    obtain ⟨h1, h2⟩ := ih hf' hb'
    refine ⟨?_, fun B hB y => ?_⟩
    · push_cast
      exact contDiff_succ_iff_fderiv.2 ⟨fun y => (hd hf hb y).differentiableAt, by simp, by rw [e]; exact h1⟩
    · rw [← norm_iteratedFDeriv_fderiv, e]
      exact h2 B (fun x => by rw [norm_iteratedFDeriv_fderiv]; exact hB x) y

theorem contDiff_heat {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) (hb : ∀ n : ℕ, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ B) : ContDiff ℝ ∞ (heat 1 f) :=
  contDiff_infty.2 fun n => (average_jets n hf hb).1

/-- the bound of a derivative passes to the Gaussian average -/
theorem norm_iteratedFDeriv_heat_le {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) (hb : ∀ n : ℕ, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ B) {n : ℕ} {B : ℝ}
    (h : ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ B) (y : E d) : ‖iteratedFDeriv ℝ n (heat 1 f) y‖ ≤ B :=
  (average_jets n hf hb).2 B h y
end SGF.Cut
