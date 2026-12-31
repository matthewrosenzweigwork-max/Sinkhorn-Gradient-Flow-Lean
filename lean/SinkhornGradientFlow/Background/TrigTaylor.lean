module
public import SinkhornGradientFlow.Background.CorrFamily

/-! # Strict maxima of the interpolants, near the nodes

Support for Proposition 5.5 (manuscript, Section 5.4, "Critical points", from line 6600). Near a lattice translate of a
node where the gradient of `P` vanishes and its Hessian is at most `-c`, the Hessian is at most `-c/2`, and the gradient
points back to the node. -/

public section
open Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {𝓛 : Submodule ℤ V} {F : Finset V} {c : V → ℂ} {P : V → ℝ}

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- a trigonometric polynomial with frequencies of the lattice is periodic -/
theorem IsTrig.periodic (h : IsTrig F c P) (hF : ∀ k ∈ F, k ∈ frequencies 𝓛) (x : 𝓛) (y : V) : P (y + x) = P y := by
  have h1 : (P (y + x) : ℂ) = P y := by
    rw [h, h]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨m, hm⟩ := hF k hk x x.2
    rw [inner_add_right, hm]
    push_cast
    rw [mul_add, Complex.exp_add]
    have : Complex.exp (Complex.I * (2 * Real.pi * m)) = 1 := by
      rw [show Complex.I * (2 * Real.pi * m) = m * (2 * Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [this, mul_one]
  exact_mod_cast h1

variable {S D₁ c₀ : ℝ} (h : IsTrig F c P) (hS : ∑ l ∈ F, ‖c l‖ ≤ S) (hD₁ : 1 ≤ D₁) (hF : ∀ l ∈ F, ‖l‖ ≤ D₁) {y : V}
  (hess : ∀ v, iteratedFDeriv ℝ 2 P y ![v, v] ≤ -c₀ * ‖v‖ ^ 2)

include h hS hD₁ hF hess in
theorem IsTrig.hess_near {k : V} (hk : S * D₁ ^ 3 * ‖k‖ ≤ c₀ / 2) (v : V) :
    iteratedFDeriv ℝ 2 P (y + k) ![v, v] ≤ -(c₀ / 2) * ‖v‖ ^ 2 := by
  have hP : ContDiff ℝ ∞ P := h.analytic.contDiff
  have h1 : ‖iteratedFDeriv ℝ 2 P (y + k) - iteratedFDeriv ℝ 2 P y‖ ≤ S * D₁ ^ 3 * ‖(y + k) - y‖ := by
    refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z _ => ?_) (fun z _ => ?_) (mem_univ _)
      (mem_univ _)
    · exact (hP.differentiable_iteratedFDeriv (m := 2) (WithTop.coe_lt_coe.2 (ENat.coe_lt_top 2))).differentiableAt
    · rw [norm_fderiv_iteratedFDeriv]; exact h.jetLe hS hD₁ hF 3 z 3 le_rfl
  rw [add_sub_cancel_left] at h1
  have h2 := (iteratedFDeriv ℝ 2 P (y + k) - iteratedFDeriv ℝ 2 P y).le_opNorm ![v, v]
  rw [Fin.prod_univ_two, Real.norm_eq_abs] at h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  have h3 : |iteratedFDeriv ℝ 2 P (y + k) ![v, v] - iteratedFDeriv ℝ 2 P y ![v, v]| ≤ c₀ / 2 * (‖v‖ * ‖v‖) := by
    refine h2.trans ?_
    gcongr
    exact h1.trans hk
  have h4 := (abs_le.1 h3).2
  have h5 := hess v
  nlinarith

include h hS hD₁ hF hess in
theorem IsTrig.grad_near (hcrit : fderiv ℝ P y = 0) {k : V} (hk : S * D₁ ^ 3 * ‖k‖ ≤ c₀ / 2) :
    fderiv ℝ P (y + k) k ≤ -(c₀ / 2) * ‖k‖ ^ 2 := by
  have hP : ContDiff ℝ ∞ P := h.analytic.contDiff
  have hd : ContDiff ℝ ∞ (fderiv ℝ P) := hP.fderiv_right (by simp)
  have hS0 : 0 ≤ S := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hS
  have hg : ∀ s : ℝ, HasDerivAt (fun s : ℝ => fderiv ℝ P (y + s • k) k) (iteratedFDeriv ℝ 2 P (y + s • k) ![k, k]) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => y + s • k) k s := by
      simpa using ((hasDerivAt_id s).smul_const k).const_add y
    have h2 := ((hd.differentiable (by simp)).differentiableAt (x := y + s • k)).hasFDerivAt.comp_hasDerivAt s h1
    have h3 := h2.clm_apply (hasDerivAt_const s k)
    rw [iteratedFDeriv_two_apply]
    simpa using h3
  have h1 := (convex_Icc (0 : ℝ) 1).image_sub_le_mul_sub_of_deriv_le (f := fun s : ℝ => fderiv ℝ P (y + s • k) k)
    (C := -(c₀ / 2) * ‖k‖ ^ 2) (fun s _ => (hg s).continuousAt.continuousWithinAt)
    (fun s _ => (hg s).differentiableAt.differentiableWithinAt) (fun s hs => by
      rw [interior_Icc] at hs
      rw [(hg s).deriv]
      refine h.hess_near hS hD₁ hF hess (le_trans ?_ hk) k
      rw [norm_smul, Real.norm_of_nonneg hs.1.le]
      have : s * ‖k‖ ≤ ‖k‖ := mul_le_of_le_one_left (norm_nonneg _) hs.2.le
      gcongr) 0 (by simp) 1 (by simp) zero_le_one
  simpa [hcrit] using h1
end SGF
