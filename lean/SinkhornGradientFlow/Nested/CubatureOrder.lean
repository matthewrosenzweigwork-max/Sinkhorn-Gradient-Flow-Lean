module
public import SinkhornGradientFlow.Ranges.ProductCubature
import SinkhornGradientFlow.DefsB.Thms
import SinkhornGradientFlow.Independent.CubatureThreeFour
import SinkhornGradientFlow.Independent.CubatureFive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Products of cubatures with the order of the interpolants

Manuscript, l. 10029-10030 (N216): by Lemmas 6.1 and 6.4 and the products of Section 5.3 (l. 6882-6901) one can take `J = 1` and
`n₀ / M_g ≤ 11/12` for `d ≥ 3`. The files `Ranges/ProductCubature`, `Ranges/CubatureProd` and `Ranges/Choice` leave the order `J` open; here
the same proofs carry it through the dilation and the products. -/

@[expose] public section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace SGF

/-- a full lattice of periods with an interpolated cubature of cutoff one, squared frequencies at most `r`, and coefficient sums `O(t^{-J})` -/
def UnitCubatureOrder (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (J : ℕ) (r : ℝ) : Prop :=
  ∃ 𝓛 : Submodule ℤ V, DiscreteTopology 𝓛 ∧ Submodule.span ℝ (𝓛 : Set V) = ⊤ ∧ HasInterpolatedCubature 𝓛 1 r J False

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem UnitCubatureOrder.mono {J : ℕ} {r r' : ℝ} (h : UnitCubatureOrder V J r) (hr : r ≤ r') : UnitCubatureOrder V J r' := by
  obtain ⟨𝓛, h1, h2, N, w, om, hc, c, C, hc0, hC0, hev⟩ := h
  refine ⟨𝓛, h1, h2, N, w, om, hc, c, C, hc0, hC0, hev.mono fun t ⟨w', P, hP, h⟩ => ⟨w', P, hP.mono hr le_rfl, h⟩⟩

/-- **dilation**, l. 6883: frequencies are divided by `√M`, periods and nodes multiplied by `√M`; `T` is an isometry -/
theorem unitCubatureOrder_of_dilation {𝓛 : Submodule ℤ V} [hd : DiscreteTopology 𝓛] (hs : Submodule.span ℝ (𝓛 : Set V) = ⊤)
    {M n₀ : ℝ} {J : ℕ} (hM : 0 < M) (h : HasInterpolatedCubature 𝓛 M n₀ J False) (T : V ≃ₗᵢ[ℝ] W) : UnitCubatureOrder W J (n₀ / M) := by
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
  refine ⟨𝓜, ?_, ?_, N, fun i => √M • T (w i), om, ⟨hc.pos, hc.sum_one, fun i j hij h => ?_, fun l hl hl0 hlM => ?_⟩, c / M, C * max 1 √M, by positivity, by positivity, ?_⟩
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

/-- **products of cubatures**: with cutoff one in both blocks the larger ratio suffices -/
theorem UnitCubatureOrder.prod {J : ℕ} {r₁ r₂ r : ℝ} (h₁ : UnitCubatureOrder V J r₁) (h₂ : UnitCubatureOrder W J r₂) (hr₁ : r₁ ≤ r) (hr₂ : r₂ ≤ r) :
    UnitCubatureOrder (WithLp 2 (V × W)) J r := by
  classical
  obtain ⟨𝓛₁, d₁, s₁, N₁, w₁, a₁, c₁, k₁, C₁, hk₁, hC₁, e₁⟩ := h₁.mono hr₁
  obtain ⟨𝓛₂, d₂, s₂, N₂, w₂, a₂, c₂, k₂, C₂, hk₂, hC₂, e₂⟩ := h₂.mono hr₂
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
  refine ⟨𝓜, ?_, ?_, N₁ * N₂, fun i => WithLp.toLp 2 (w₁ (e i).1, w₂ (e i).2), fun i => a₁ (e i).1 * a₂ (e i).2,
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

theorem LatticeCubature.unitCubatureOrder {d : ℕ} {M n₀ : ℝ} (hM : 0 < M) (h : LatticeCubature d M n₀ False) : UnitCubatureOrder (E d) 1 (n₀ / M) := by
  obtain ⟨𝓛, h1, h2, h3⟩ := h
  exact unitCubatureOrder_of_dilation h2 hM h3 (LinearIsometryEquiv.refl ℝ _)

theorem UnitCubatureOrder.add {m n J : ℕ} {r : ℝ} (h₁ : UnitCubatureOrder (E m) J r) (h₂ : UnitCubatureOrder (E n) J r) : UnitCubatureOrder (E (m + n)) J r := by
  obtain ⟨𝓛, h1, h2, h3⟩ := h₁.prod h₂ le_rfl le_rfl
  have hf : Module.finrank ℝ (WithLp 2 (E m × E n)) = m + n := by
    rw [(WithLp.linearEquiv 2 ℝ (E m × E n)).finrank_eq, Module.finrank_prod]; simp
  have := unitCubatureOrder_of_dilation h2 one_pos h3 ((stdOrthonormalBasis ℝ (WithLp 2 (E m × E n))).reindex (finCongr hf)).repr
  rwa [div_one] at this

theorem unitCubatureOrder_four : UnitCubatureOrder (E 4) 1 (7 / 8) := by
  have := cubature_three_four.2.unitCubatureOrder (by norm_num); norm_num at this; exact this

/-- **products**, l. 6896–6901: every `d ≥ 6` is a sum of threes and fours; with five, `11/12` suffices for `d ≥ 3` -/
theorem unitCubatureOrder_of_three_le {d : ℕ} (hd : 3 ≤ d) : UnitCubatureOrder (E d) 1 (11 / 12) := by
  have h3 : UnitCubatureOrder (E 3) 1 (11 / 12) := by have := cubature_three_four.1.unitCubatureOrder (by norm_num); norm_num at this; exact this
  have h4 : UnitCubatureOrder (E 4) 1 (11 / 12) := unitCubatureOrder_four.mono (by norm_num)
  have h5 : UnitCubatureOrder (E 5) 1 (11 / 12) := by have := cubature_five.unitCubatureOrder (by norm_num); norm_num at this; exact this
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases Nat.lt_or_ge d 6 with h | h
    · interval_cases d <;> assumption
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hd
      exact h3.add (ih n (by omega) (by omega))

end SGF
