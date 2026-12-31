module
public import SinkhornGradientFlow.Ranges.ProductCubature
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # The product of two cubatures

L. 6885–6901 of the manuscript. -/

public section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- **products of cubatures**: with cutoff one in both blocks the larger ratio suffices -/
theorem UnitCubature.prod {r₁ r₂ r : ℝ} (h₁ : UnitCubature V r₁) (h₂ : UnitCubature W r₂) (hr₁ : r₁ ≤ r) (hr₂ : r₂ ≤ r) :
    UnitCubature (WithLp 2 (V × W)) r := by
  classical
  obtain ⟨𝓛₁, d₁, s₁, J₁, N₁, w₁, a₁, c₁, k₁, C₁, hk₁, hC₁, e₁⟩ := h₁.mono hr₁
  obtain ⟨𝓛₂, d₂, s₂, J₂, N₂, w₂, a₂, c₂, k₂, C₂, hk₂, hC₂, e₂⟩ := h₂.mono hr₂
  let L₁ : WithLp 2 (V × W) →L[ℝ] V := (ContinuousLinearMap.fst ℝ V W).comp (WithLp.prodContinuousLinearEquiv 2 ℝ V W : WithLp 2 (V × W) →L[ℝ] V × W)
  let L₂ : WithLp 2 (V × W) →L[ℝ] W := (ContinuousLinearMap.snd ℝ V W).comp (WithLp.prodContinuousLinearEquiv 2 ℝ V W : WithLp 2 (V × W) →L[ℝ] V × W)
  have hL₁ : ∀ z, L₁ z = z.fst := fun z => rfl
  have hL₂ : ∀ z, L₂ z = z.snd := fun z => rfl
  have A₁ : ∀ l, ContinuousLinearMap.adjoint L₁ l = WithLp.toLp 2 (l, 0) := fun l => ext_inner_right ℝ fun y => by
    rw [ContinuousLinearMap.adjoint_inner_left, hL₁, WithLp.prod_inner_apply]; simp
  have A₂ : ∀ l, ContinuousLinearMap.adjoint L₂ l = WithLp.toLp 2 (0, l) := fun l => ext_inner_right ℝ fun y => by
    rw [ContinuousLinearMap.adjoint_inner_left, hL₂, WithLp.prod_inner_apply]; simp
  let 𝓜 : Submodule ℤ (WithLp 2 (V × W)) := 𝓛₁.comap (L₁.toLinearMap.restrictScalars ℤ) ⊓ 𝓛₂.comap (L₂.toLinearMap.restrictScalars ℤ)
  have hmem : ∀ z, z ∈ 𝓜 ↔ z.fst ∈ 𝓛₁ ∧ z.snd ∈ 𝓛₂ := fun z => Iff.rfl
  have ext' : ∀ {y z : WithLp 2 (V × W)}, y.fst = z.fst → y.snd = z.snd → y = z := fun {y z} h h' =>
    (WithLp.equiv 2 (V × W)).injective (Prod.ext h h')
  let e : Fin (N₁ * N₂) ≃ Fin N₁ × Fin N₂ := finProdFinEquiv.symm
  have hsum : ∀ (F : Fin N₁ × Fin N₂ → ℂ), ∑ i, F (e i) = ∑ i, ∑ j, F (i, j) := fun F => by rw [e.sum_comp F, Fintype.sum_prod_type]
  refine ⟨𝓜, ?_, ?_, max J₁ J₂, N₁ * N₂, fun i => WithLp.toLp 2 (w₁ (e i).1, w₂ (e i).2), fun i => a₁ (e i).1 * a₂ (e i).2,
    ⟨fun i => mul_pos (c₁.pos _) (c₂.pos _), ?_, fun i j hij h => ?_, fun l hl hl0 hlM => ?_⟩, min k₁ k₂, C₁ + C₂, by positivity, by positivity, ?_⟩
  · exact DiscreteTopology.of_continuous_injective (f := fun y : 𝓜 => ((⟨L₁ y, y.2.1⟩ : 𝓛₁), (⟨L₂ y, y.2.2⟩ : 𝓛₂)))
      (((L₁.continuous.comp continuous_subtype_val).subtype_mk _).prodMk ((L₂.continuous.comp continuous_subtype_val).subtype_mk _)) fun y z h =>
        Subtype.ext (ext' (congrArg (fun p => (p.1 : V)) h) (congrArg (fun p => (p.2 : W)) h))
  · refine top_unique fun z _ => ?_
    have h1 : WithLp.toLp 2 (z.fst, (0 : W)) ∈ Submodule.span ℝ (𝓜 : Set (WithLp 2 (V × W))) := by
      refine Submodule.span_induction (p := fun x _ => WithLp.toLp 2 (x, (0 : W)) ∈ Submodule.span ℝ (𝓜 : Set (WithLp 2 (V × W))))
        (fun x hx => Submodule.subset_span ⟨hx, zero_mem _⟩) (zero_mem _) (fun x y _ _ h1 h2 => ?_) (fun a x _ h => ?_) (s₁ ▸ Submodule.mem_top : z.fst ∈ Submodule.span ℝ (𝓛₁ : Set V))
      · convert add_mem h1 h2 using 1
        exact ext' rfl (by simp)
      · convert Submodule.smul_mem _ a h using 1
        exact ext' rfl (by simp)
    have h2 : WithLp.toLp 2 ((0 : V), z.snd) ∈ Submodule.span ℝ (𝓜 : Set (WithLp 2 (V × W))) := by
      refine Submodule.span_induction (p := fun x _ => WithLp.toLp 2 ((0 : V), x) ∈ Submodule.span ℝ (𝓜 : Set (WithLp 2 (V × W))))
        (fun x hx => Submodule.subset_span ⟨zero_mem _, hx⟩) (zero_mem _) (fun x y _ _ h1 h2 => ?_) (fun a x _ h => ?_) (s₂ ▸ Submodule.mem_top : z.snd ∈ Submodule.span ℝ (𝓛₂ : Set W))
      · convert add_mem h1 h2 using 1
        exact ext' (by simp) rfl
      · convert Submodule.smul_mem _ a h using 1
        exact ext' (by simp) rfl
    convert add_mem h1 h2 using 1
    exact ext' (by simp) (by simp)
  · rw [e.sum_comp fun p => a₁ p.1 * a₂ p.2, Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, c₂.sum_one, mul_one, c₁.sum_one]
  · obtain ⟨h1, h2⟩ := (hmem _).1 h
    have h3 : (e i).1 = (e j).1 := by by_contra hne; exact c₁.distinct _ _ hne h1
    have h4 : (e i).2 = (e j).2 := by by_contra hne; exact c₂.distinct _ _ hne h2
    exact hij (e.injective (Prod.ext h3 h4))
  · -- the Fourier sum factors
    have hfac : ∑ i, ((a₁ (e i).1 * a₂ (e i).2 : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪l, WithLp.toLp 2 (w₁ (e i).1, w₂ (e i).2)⟫ : ℝ)) =
        (∑ i, (a₁ i : ℂ) * Complex.exp (Complex.I * (⟪l.fst, w₁ i⟫ : ℝ))) * ∑ j, (a₂ j : ℂ) * Complex.exp (Complex.I * (⟪l.snd, w₂ j⟫ : ℝ)) := by
      rw [hsum fun p => ((a₁ p.1 * a₂ p.2 : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪l, WithLp.toLp 2 (w₁ p.1, w₂ p.2)⟫ : ℝ)), Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [WithLp.prod_inner_apply]
      change _ * Complex.exp (Complex.I * ((⟪l.fst, w₁ i⟫ + ⟪l.snd, w₂ j⟫ : ℝ) : ℂ)) = _
      push_cast
      rw [mul_add, Complex.exp_add]; ring
    rw [hfac]
    have hn : ‖l.fst‖ ^ 2 + ‖l.snd‖ ^ 2 < 1 := by rwa [← WithLp.prod_norm_sq_eq_of_L2]
    have f₁ : l.fst ∈ frequencies 𝓛₁ := fun x hx => by
      obtain ⟨k, hk⟩ := hl (WithLp.toLp 2 (x, 0)) ⟨hx, zero_mem _⟩
      exact ⟨k, by rw [← hk, WithLp.prod_inner_apply]; simp⟩
    have f₂ : l.snd ∈ frequencies 𝓛₂ := fun x hx => by
      obtain ⟨k, hk⟩ := hl (WithLp.toLp 2 (0, x)) ⟨zero_mem _, hx⟩
      exact ⟨k, by rw [← hk, WithLp.prod_inner_apply]; simp⟩
    by_cases h0 : l.fst = 0
    · have h0' : l.snd ≠ 0 := fun h => hl0 (ext' h0 h)
      rw [c₂.cancel _ f₂ h0' (by nlinarith [sq_nonneg ‖l.fst‖]), mul_zero]
    · rw [c₁.cancel _ f₁ h0 (by nlinarith [sq_nonneg ‖l.snd‖]), zero_mul]
  · filter_upwards [e₁, e₂, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)] with t ⟨w₁', P₁, hP₁, h₁⟩ ⟨w₂', P₂, hP₂, h₂⟩ ht ht1
    have ht0 : (0 : ℝ) < t := ht
    have hti : 1 ≤ t⁻¹ := (one_le_inv₀ ht0).2 (le_of_lt ht1)
    have j₁ : Function.Injective (ContinuousLinearMap.adjoint L₁) := fun x y h => by rw [A₁, A₁] at h; exact congrArg (fun z : WithLp 2 (V × W) => z.fst) h
    have j₂ : Function.Injective (ContinuousLinearMap.adjoint L₂) := fun x y h => by rw [A₂, A₂] at h; exact congrArg (fun z : WithLp 2 (V × W) => z.snd) h
    have q₁ := hP₁.comp (𝓜 := 𝓜) L₁ j₁ (fun x hx => hx.1) (n₁ := r) fun l hl => by rw [A₁, WithLp.prod_norm_sq_eq_of_L2]; simpa using hl
    have q₂ := hP₂.comp (𝓜 := 𝓜) L₂ j₂ (fun x hx => hx.2) (n₁ := r) fun l hl => by rw [A₂, WithLp.prod_norm_sq_eq_of_L2]; simpa using hl
    refine ⟨fun i => WithLp.toLp 2 (w₁' (e i).1, w₂' (e i).2), fun z => P₁ (L₁ z) + P₂ (L₂ z), (q₁.add q₂).mono le_rfl ?_, fun i => ⟨?_, False.elim, ?_, fun v => ?_⟩⟩
    · rw [add_mul]
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _
    · have b₁ := (h₁ (e i).1).1
      have b₂ := (h₂ (e i).2).1
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), WithLp.prod_norm_sq_eq_of_L2]
      change ‖w₁' (e i).1 - w₁ (e i).1‖ ^ 2 + ‖w₂' (e i).2 - w₂ (e i).2‖ ^ 2 ≤ _
      have b₁' := pow_le_pow_left₀ (norm_nonneg _) b₁ 2
      have b₂' := pow_le_pow_left₀ (norm_nonneg _) b₂ 2
      nlinarith [mul_pos (mul_pos hC₁ ht0) (mul_pos hC₂ ht0)]
    · have g₁ := gradient_eq_zero_iff.1 (gradient_comp_clm_eq_zero hP₁.contDiff L₁ (x := WithLp.toLp 2 (w₁' (e i).1, w₂' (e i).2)) (h₁ (e i).1).2.2.1)
      have g₂ := gradient_eq_zero_iff.1 (gradient_comp_clm_eq_zero hP₂.contDiff L₂ (x := WithLp.toLp 2 (w₁' (e i).1, w₂' (e i).2)) (h₂ (e i).2).2.2.1)
      rw [gradient_eq_zero_iff, fderiv_fun_add (q₁.contDiff.differentiable (by simp) _) (q₂.contDiff.differentiable (by simp) _), g₁, g₂, add_zero]
    · have h3 := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := 2) (x := WithLp.toLp 2 (w₁' (e i).1, w₂' (e i).2)) (q₁.contDiff.of_le (by simp)).contDiffAt (q₂.contDiff.of_le (by simp)).contDiffAt
      have h4 : iteratedFDeriv ℝ 2 (fun z => P₁ (L₁ z) + P₂ (L₂ z)) (WithLp.toLp 2 (w₁' (e i).1, w₂' (e i).2)) ![v, v] =
          iteratedFDeriv ℝ 2 P₁ (w₁' (e i).1) ![v.fst, v.fst] + iteratedFDeriv ℝ 2 P₂ (w₂' (e i).2) ![v.snd, v.snd] := by
        refine (congrArg (fun F => F ![v, v]) h3).trans ?_
        exact congrArg₂ (· + ·) (iteratedFDeriv_two_comp_clm hP₁.contDiff L₁ _ v) (iteratedFDeriv_two_comp_clm hP₂.contDiff L₂ _ v)
      rw [h4, WithLp.prod_norm_sq_eq_of_L2]
      have b₁ := (h₁ (e i).1).2.2.2 v.fst
      have b₂ := (h₂ (e i).2).2.2.2 v.snd
      have m₁ := mul_le_mul_of_nonneg_right (min_le_left k₁ k₂) (sq_nonneg ‖v.fst‖)
      have m₂ := mul_le_mul_of_nonneg_right (min_le_right k₁ k₂) (sq_nonneg ‖v.snd‖)
      linarith

end SGF
