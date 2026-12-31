module
public import SinkhornGradientFlow.Determinants.DividedDifference
public import SinkhornGradientFlow.DefsB.Rest2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-!
# Mixed derivatives of smooth kernels

General supporting lemmas for Appendix A.2 of the manuscript (l. 11600 ff.). For a kernel of class
`C^(r+s)` the derivative of order `s` in `y` followed by that of order `r` in `x` satisfies
`MixedDerivAt`, and the order of differentiation does not matter.
-/

open Filter Topology

namespace SGF

theorem contDiff_deriv_right {J : ℝ → ℝ → ℝ} {M : ℕ}
    (h : ContDiff ℝ (M + 1 : ℕ) fun p : ℝ × ℝ => J p.1 p.2) :
    ContDiff ℝ M fun p : ℝ × ℝ => deriv (J p.1) p.2 := by
  have h1 : (fun p : ℝ × ℝ => deriv (J p.1) p.2) =
      fun p => fderiv ℝ (fun p : ℝ × ℝ => J p.1 p.2) p (0, 1) := by
    funext p
    have hd : HasFDerivAt (fun p : ℝ × ℝ => J p.1 p.2)
        (fderiv ℝ (fun p : ℝ × ℝ => J p.1 p.2) p) (p.1, p.2) :=
      ((h.differentiable (by simp)) p).hasFDerivAt
    have hl : HasDerivAt (fun y : ℝ => (p.1, y)) ((0 : ℝ), (1 : ℝ)) p.2 :=
      HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2)
    exact (hd.comp_hasDerivAt p.2 hl).deriv
  rw [h1]
  exact (h.fderiv_right (m := M) (by norm_cast)).clm_apply contDiff_const

theorem contDiff_iteratedDeriv_right : ∀ (s : ℕ) {M : ℕ} {J : ℝ → ℝ → ℝ},
    ContDiff ℝ (M + s : ℕ) (fun p : ℝ × ℝ => J p.1 p.2) →
      ContDiff ℝ M fun p : ℝ × ℝ => iteratedDeriv s (J p.1) p.2
  | 0, _, _, h => by simpa using h
  | s + 1, M, J, h => by
    simp only [iteratedDeriv_succ']
    exact contDiff_iteratedDeriv_right s (J := fun x => deriv (J x)) (contDiff_deriv_right h)

theorem contDiff_mixedDeriv {J : ℝ → ℝ → ℝ} {M r s : ℕ}
    (h : ContDiff ℝ (M + r + s : ℕ) fun p : ℝ × ℝ => J p.1 p.2) :
    ContDiff ℝ M fun p : ℝ × ℝ => mixedDeriv J r s p.1 p.2 := by
  have h1 := contDiff_iteratedDeriv_right s h
  have h2 := contDiff_iteratedDeriv_right r (J := fun y x => iteratedDeriv s (J x) y)
    (h1.comp (contDiff_snd.prodMk contDiff_fst))
  exact h2.comp (contDiff_snd.prodMk contDiff_fst)

public section

theorem mixedDeriv_zero_left (J : ℝ → ℝ → ℝ) (s : ℕ) (x y : ℝ) :
    mixedDeriv J 0 s x y = iteratedDeriv s (J x) y := by simp [mixedDeriv]

theorem mixedDeriv_zero_zero (J : ℝ → ℝ → ℝ) (x y : ℝ) : mixedDeriv J 0 0 x y = J x y := by
  simp [mixedDeriv]

theorem mixedDerivAt_of_contDiff {J : ℝ → ℝ → ℝ} {r s : ℕ}
    (h : ContDiff ℝ (r + s : ℕ) fun p : ℝ × ℝ => J p.1 p.2) (x₀ y₀ : ℝ) :
    MixedDerivAt (mixedDeriv J) r s x₀ y₀ := by
  refine ⟨.of_forall fun p => ⟨fun j hj => ?_, fun i hi => ?_⟩, ?_⟩
  · simp only [mixedDeriv_zero_left, iteratedDeriv_succ]
    have h1 : ContDiff ℝ (r + s : ℕ) (J p.1) := h.comp (contDiff_const.prodMk contDiff_id)
    exact ((h1.differentiable_iteratedDeriv j (by exact_mod_cast (by omega : j < r + s)))
      p.2).hasDerivAt
  · simp only [mixedDeriv, iteratedDeriv_succ]
    have h1 : ContDiff ℝ r fun x => iteratedDeriv s (J x) p.2 :=
      (contDiff_iteratedDeriv_right s h).comp (contDiff_id.prodMk contDiff_const)
    exact ((h1.differentiable_iteratedDeriv i (by exact_mod_cast hi)) p.1).hasDerivAt
  · exact (contDiff_mixedDeriv (M := 0) (by simpa using h)).continuous.continuousAt

/-- **Mixed derivatives of a `C^(r+s)` kernel do not depend on the order.** -/
theorem mixedDeriv_eq_swap {J : ℝ → ℝ → ℝ} {r s : ℕ}
    (h : ContDiff ℝ (r + s : ℕ) fun p : ℝ × ℝ => J p.1 p.2) (x y : ℝ) :
    iteratedDeriv r (fun x' => iteratedDeriv s (fun y' => J x' y') y) x =
      iteratedDeriv s (fun y' => iteratedDeriv r (fun x' => J x' y') x) y := by
  have h' : ContDiff ℝ (s + r : ℕ) fun p : ℝ × ℝ => (fun y x => J x y) p.1 p.2 := by
    rw [add_comm]; exact h.comp (contDiff_snd.prodMk contDiff_fst)
  exact (mixedDerivAt_of_contDiff h x y).eq_swap (mixedDerivAt_of_contDiff h' y x)
    fun x y => by simp only [mixedDeriv_zero_zero]

end

end SGF
