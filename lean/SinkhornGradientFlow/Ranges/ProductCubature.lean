module
public import SinkhornGradientFlow.Ranges.TrigMaps
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Products of cubatures

L. 6882–6901 of the manuscript: after a dilation all cutoffs are one; the product of two cubatures, with the sum of the two trigonometric
polynomials, is a cubature with interpolants, and the larger of the two ratios suffices. -/

@[expose] public section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace SGF

/-- a full lattice of periods with an interpolated cubature of cutoff one and squared frequencies at most `r` -/
def UnitCubature (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (r : ℝ) : Prop :=
  ∃ 𝓛 : Submodule ℤ V, DiscreteTopology 𝓛 ∧ Submodule.span ℝ (𝓛 : Set V) = ⊤ ∧ ∃ J, HasInterpolatedCubature 𝓛 1 r J False

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem UnitCubature.mono {r r' : ℝ} (h : UnitCubature V r) (hr : r ≤ r') : UnitCubature V r' := by
  obtain ⟨𝓛, h1, h2, J, N, w, om, hc, c, C, hc0, hC0, hev⟩ := h
  refine ⟨𝓛, h1, h2, J, N, w, om, hc, c, C, hc0, hC0, hev.mono fun t ⟨w', P, hP, h⟩ => ⟨w', P, hP.mono hr le_rfl, h⟩⟩

/-- **dilation**, l. 6883: frequencies are divided by `√M`, periods and nodes multiplied by `√M`; `T` is an isometry -/
theorem unitCubature_of_dilation {𝓛 : Submodule ℤ V} [hd : DiscreteTopology 𝓛] (hs : Submodule.span ℝ (𝓛 : Set V) = ⊤)
    {M n₀ : ℝ} {J : ℕ} (hM : 0 < M) (h : HasInterpolatedCubature 𝓛 M n₀ J False) (T : V ≃ₗᵢ[ℝ] W) : UnitCubature W (n₀ / M) := by
  obtain ⟨N, w, om, hc, c, C, hc0, hC0, hev⟩ := h
  have hr : 0 < √M := Real.sqrt_pos.2 hM
  have hrr : √M ^ 2 = M := Real.sq_sqrt hM.le
  -- the inverse of the dilation
  let L : W →L[ℝ] V := (√M)⁻¹ • (T.symm.toContinuousLinearEquiv : W →L[ℝ] V)
  have hL : ∀ y, L y = (√M)⁻¹ • T.symm y := fun y => rfl
  have hLT : ∀ x, L (√M • T x) = x := fun x => by rw [hL, map_smul, T.symm_apply_apply, inv_smul_smul₀ hr.ne']
  have hTL : ∀ y, √M • T (L y) = y := fun y => by rw [hL, map_smul, T.apply_symm_apply, smul_inv_smul₀ hr.ne']
  have hLi : Function.Injective L := fun y z h => by rw [← hTL y, ← hTL z, h]
  have hadj : ∀ l, ContinuousLinearMap.adjoint L l = (√M)⁻¹ • T l := fun l => by
    refine ext_inner_right ℝ fun y => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, hL, real_inner_smul_right, real_inner_smul_left, ← T.inner_map_map, T.apply_symm_apply]
  have hadji : Function.Injective (ContinuousLinearMap.adjoint L) := fun l k h => by
    rw [hadj, hadj] at h
    exact T.injective (smul_right_injective W (inv_ne_zero hr.ne') h)
  let 𝓜 : Submodule ℤ W := 𝓛.comap (L.toLinearMap.restrictScalars ℤ)
  have hmem : ∀ y, y ∈ 𝓜 ↔ L y ∈ 𝓛 := fun y => Iff.rfl
  refine ⟨𝓜, ?_, ?_, J, N, fun i => √M • T (w i), om, ⟨hc.pos, hc.sum_one, fun i j hij h => ?_, fun l hl hl0 hlM => ?_⟩, c / M, C * max 1 √M, by positivity, by positivity, ?_⟩
  · exact DiscreteTopology.of_continuous_injective (f := fun y : 𝓜 => (⟨L y, y.2⟩ : 𝓛))
      ((L.continuous.comp continuous_subtype_val).subtype_mk _) fun y z h => Subtype.ext (hLi (congrArg Subtype.val h))
  · refine top_unique fun y _ => ?_
    have h1 : L y ∈ Submodule.span ℝ (𝓛 : Set V) := hs ▸ Submodule.mem_top
    have h2 : √M • T (L y) ∈ Submodule.span ℝ (𝓜 : Set W) := by
      refine Submodule.span_induction (p := fun x _ => √M • T x ∈ Submodule.span ℝ (𝓜 : Set W)) (fun x hx => ?_) ?_ (fun x z _ _ h1 h2 => ?_) (fun a x _ h => ?_) h1
      · exact Submodule.subset_span (show L (√M • T x) ∈ 𝓛 by rw [hLT]; exact hx)
      · rw [map_zero, smul_zero]; exact zero_mem _
      · rw [map_add, smul_add]; exact add_mem h1 h2
      · rw [map_smul, smul_comm]; exact Submodule.smul_mem _ _ h
    rwa [hTL] at h2
  · refine hc.distinct i j hij ?_
    have := (hmem _).1 h
    rwa [map_sub, hLT, hLT] at this
  · have hin : ∀ x, ⟪√M • T.symm l, x⟫ = ⟪l, √M • T x⟫ := fun x => by
      rw [real_inner_smul_left, real_inner_smul_right, ← T.inner_map_map, T.apply_symm_apply]
    have h1 := hc.cancel (√M • T.symm l) (fun x hx => ?_) ?_ ?_
    · simpa only [hin] using h1
    · rw [hin]; exact hl _ ((hmem _).2 (by rwa [hLT]))
    · exact smul_ne_zero hr.ne' fun h => hl0 (by rw [← T.apply_symm_apply l, h, map_zero])
    · rw [norm_smul, T.symm.norm_map, Real.norm_of_nonneg hr.le, mul_pow, hrr]
      exact mul_lt_of_lt_one_right hM hlM
  · filter_upwards [hev, self_mem_nhdsWithin] with t ⟨w', P, hP, h⟩ ht
    have ht0 : (0 : ℝ) < t := ht
    refine ⟨fun i => √M • T (w' i), fun y => P (L y), (hP.comp L hadji (fun x hx => hx) (n₁ := n₀ / M) fun l hl => ?_).mono le_rfl ?_, fun i => ⟨?_, False.elim, ?_, fun v => ?_⟩⟩
    · rw [hadj, norm_smul, T.norm_map, norm_inv, Real.norm_of_nonneg hr.le, mul_pow, inv_pow, hrr, div_eq_inv_mul]
      gcongr
    · have : C * 1 ≤ C * max 1 √M := by gcongr; exact le_max_left _ _
      rw [mul_one] at this
      gcongr
    · beta_reduce
      rw [← smul_sub, ← map_sub, norm_smul, T.norm_map, Real.norm_of_nonneg hr.le]
      calc √M * ‖w' i - w i‖ ≤ max 1 √M * (C * t) := mul_le_mul (le_max_right _ _) (h i).1 (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · exact gradient_comp_clm_eq_zero hP.contDiff L (by rw [hLT]; exact (h i).2.2.1)
    · rw [iteratedFDeriv_two_comp_clm hP.contDiff, hLT]
      refine ((h i).2.2.2 _).trans_eq ?_
      rw [hL, norm_smul, T.symm.norm_map, norm_inv, Real.norm_of_nonneg hr.le, mul_pow, inv_pow, hrr]
      field_simp

end SGF
