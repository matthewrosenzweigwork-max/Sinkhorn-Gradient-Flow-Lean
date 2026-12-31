module
public import SinkhornGradientFlow.Defs.Shared
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Trigonometric polynomials under linear maps

Used for the products of cubatures, l. 6882 of the manuscript. -/

public section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {𝓛 : Submodule ℤ V} {𝓜 : Submodule ℤ W} {n₀ n₁ S S' : ℝ} {P Q : V → ℝ}

theorem IsTrigPoly.contDiff (h : IsTrigPoly 𝓛 n₀ S P) : ContDiff ℝ ∞ P := by
  obtain ⟨F, c, -, -, hP⟩ := h
  have e : P = fun w => (∑ l ∈ F, c l * Complex.exp (Complex.I * (⟪l, w⟫ : ℝ))).re := funext fun w => by rw [← hP, Complex.ofReal_re]
  rw [e]
  refine Complex.reCLM.contDiff.comp (ContDiff.sum fun l _ => contDiff_const.mul (ContDiff.cexp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ?_))))
  exact (innerSL ℝ l).contDiff

theorem IsTrigPoly.mono (h : IsTrigPoly 𝓛 n₀ S P) (hn : n₀ ≤ n₁) (hS : S ≤ S') : IsTrigPoly 𝓛 n₁ S' P := by
  obtain ⟨F, c, h1, h2, h3⟩ := h
  exact ⟨F, c, fun l hl => ⟨(h1 l hl).1, (h1 l hl).2.trans hn⟩, h2.trans hS, h3⟩

theorem IsTrigPoly.add (h : IsTrigPoly 𝓛 n₀ S P) (h' : IsTrigPoly 𝓛 n₀ S' Q) : IsTrigPoly 𝓛 n₀ (S + S') fun w => P w + Q w := by
  classical
  obtain ⟨F, c, h1, h2, h3⟩ := h
  obtain ⟨F', c', h1', h2', h3'⟩ := h'
  have e : ∀ (G G' : Finset V) (b : V → ℂ) (g : V → ℂ), G ⊆ G' → ∑ l ∈ G', (if l ∈ G then b l else 0) * g l = ∑ l ∈ G, b l * g l := fun G G' b g hG => by
    rw [← Finset.sum_subset hG (f := fun l => (if l ∈ G then b l else 0) * g l) fun l _ hl => by rw [if_neg hl, zero_mul]]
    exact Finset.sum_congr rfl fun l hl => by rw [if_pos hl]
  have e' : ∀ (G G' : Finset V) (b : V → ℂ), G ⊆ G' → ∑ l ∈ G', ‖if l ∈ G then b l else 0‖ = ∑ l ∈ G, ‖b l‖ := fun G G' b hG => by
    rw [← Finset.sum_subset hG (f := fun l => ‖if l ∈ G then b l else 0‖) fun l _ hl => by rw [if_neg hl, norm_zero]]
    exact Finset.sum_congr rfl fun l hl => by rw [if_pos hl]
  refine ⟨F ∪ F', fun l => (if l ∈ F then c l else 0) + if l ∈ F' then c' l else 0, fun l hl => ?_, ?_, fun w => ?_⟩
  · rcases Finset.mem_union.1 hl with hl | hl
    · exact h1 l hl
    · exact h1' l hl
  · refine (Finset.sum_le_sum fun l _ => norm_add_le _ _).trans ?_
    rw [Finset.sum_add_distrib, e' _ _ _ Finset.subset_union_left, e' _ _ _ Finset.subset_union_right]
    exact add_le_add h2 h2'
  · simp only [add_mul, Finset.sum_add_distrib]
    rw [e _ _ _ _ Finset.subset_union_left, e _ _ _ _ Finset.subset_union_right, ← h3, ← h3', Complex.ofReal_add]

/-- composition with a linear map that sends periods to periods -/
theorem IsTrigPoly.comp (h : IsTrigPoly 𝓛 n₀ S P) (L : W →L[ℝ] V) (hL : Function.Injective (ContinuousLinearMap.adjoint L))
    (hp : ∀ x ∈ 𝓜, L x ∈ 𝓛) (hn : ∀ l, ‖l‖ ^ 2 ≤ n₀ → ‖ContinuousLinearMap.adjoint L l‖ ^ 2 ≤ n₁) :
    IsTrigPoly 𝓜 n₁ S fun w => P (L w) := by
  classical
  obtain ⟨F, c, h1, h2, h3⟩ := h
  have inv : ∀ l, Function.invFun (ContinuousLinearMap.adjoint L) (ContinuousLinearMap.adjoint L l) = l := Function.leftInverse_invFun hL
  refine ⟨F.image (ContinuousLinearMap.adjoint L), fun l => c (Function.invFun (ContinuousLinearMap.adjoint L) l), fun l hl => ?_, ?_, fun w => ?_⟩
  · obtain ⟨l, hl', rfl⟩ := Finset.mem_image.1 hl
    refine ⟨fun x hx => ?_, hn l (h1 l hl').2⟩
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact (h1 l hl').1 _ (hp x hx)
  · rw [Finset.sum_image hL.injOn]
    simpa only [inv] using h2
  · rw [Finset.sum_image hL.injOn, h3]
    simp only [inv, ContinuousLinearMap.adjoint_inner_left]

theorem gradient_eq_zero_iff {f : V → ℝ} {x : V} : gradient f x = 0 ↔ fderiv ℝ f x = 0 := by
  rw [gradient, LinearIsometryEquiv.map_eq_zero_iff]

theorem gradient_comp_clm_eq_zero {f : V → ℝ} (hf : ContDiff ℝ ∞ f) (L : W →L[ℝ] V) {x : W} (h : gradient f (L x) = 0) :
    gradient (fun w => f (L w)) x = 0 := by
  rw [gradient_eq_zero_iff] at h ⊢
  have := ((hf.differentiable (by simp) (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv
  rw [h, ContinuousLinearMap.zero_comp] at this
  exact this

theorem iteratedFDeriv_two_comp_clm {f : V → ℝ} (hf : ContDiff ℝ ∞ f) (L : W →L[ℝ] V) (x v : W) :
    iteratedFDeriv ℝ 2 (fun w => f (L w)) x ![v, v] = iteratedFDeriv ℝ 2 f (L x) ![L v, L v] := by
  have := L.iteratedFDeriv_comp_right (f := f) (n := 2) (hf.of_le (by simp)) x (i := 2) le_rfl
  change iteratedFDeriv ℝ 2 (f ∘ L) x ![v, v] = _
  rw [this, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  ext i; fin_cases i <;> rfl

end SGF
