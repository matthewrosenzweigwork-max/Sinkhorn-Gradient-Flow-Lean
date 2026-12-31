module
public import SinkhornGradientFlow.Iteration.Order
public import SinkhornGradientFlow.Iteration.FactorStep
import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting
import TauCeti.Probability.Distributions.Gaussian.NullSets

/-! # The one-dimensional variable of a factor

Manuscript, Section 7.2, lines 8980–8994: in a scalar factor the signed coordinate and in a radial factor the radius of the
position evolve by a one-dimensional update, which is strictly increasing on `[-r, r]` and exceeds `r/2` outside. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF
variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [MeasurableSpace U] [BorelSpace U] {T : U → U} {r κ : ℝ} {e : U}

/-- the signed coordinate along a unit vector of a line, or the radius -/
@[expose] def IsFactorCoord (φ : U → ℝ) : Prop :=
  (Module.finrank ℝ U = 1 ∧ ∃ e : U, ‖e‖ = 1 ∧ φ = fun x => ⟪x, e⟫) ∨ φ = fun x => ‖x‖

theorem IsFactorCoord.continuous {φ : U → ℝ} (h : IsFactorCoord φ) : Continuous φ := by
  rcases h with ⟨-, e, -, rfl⟩ | rfl <;> fun_prop

theorem eq_inner_smul (h1 : Module.finrank ℝ U = 1) (he : ‖e‖ = 1) (x : U) : x = ⟪x, e⟫ • e := by
  have h0 : e ≠ 0 := by rintro rfl; simp at he
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one h1 h0 x
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he]
  simp

theorem IsFactorCoord.abs_eq {φ : U → ℝ} (h : IsFactorCoord φ) (x : U) : |φ x| = ‖x‖ := by
  rcases h with ⟨h1, e, he, rfl⟩ | rfl
  · nth_rw 2 [eq_inner_smul h1 he x]
    rw [norm_smul, he, mul_one, Real.norm_eq_abs]
  · exact abs_of_nonneg (norm_nonneg x)

/-- l. 8984–8995: the update along a unit vector -/
theorem isRankUpdate_inner (hr : 0 < r) (hT : Continuous T) (he : ‖e‖ = 1)
    (hm : ∀ u v, ‖u‖ ≤ r → ‖v‖ ≤ r → 1 / 2 * ‖u - v‖ ^ 2 ≤ ⟪T u - T v, u - v⟫)
    (hg : ∀ u, ‖T u - u‖ ≤ κ * (1 + ‖u‖)) (hκ : ∀ s, r ≤ s → κ * (1 + s) < s / 2) :
    IsRankUpdate r fun s => ⟪T (s • e), e⟫ := by
  have hn (s : ℝ) : ‖s • e‖ = |s| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
  have hd (s : ℝ) : |⟪T (s • e), e⟫ - s| ≤ κ * (1 + |s|) := by
    have h1 : ⟪T (s • e), e⟫ - s = ⟪T (s • e) - s • e, e⟫ := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]; ring
    rw [h1]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [he, mul_one, ← hn s]
    exact hg _
  refine ⟨by fun_prop, fun s hs t ht hst => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · have h1 := hm (t • e) (s • e) (by rw [hn]; exact abs_le.2 ht) (by rw [hn]; exact abs_le.2 hs)
    rw [← sub_smul, hn, real_inner_smul_right, inner_sub_left, sq_abs] at h1
    have h2 : 0 < t - s := sub_pos.2 hst
    have h3 : 0 < (t - s) * (⟪T (t • e), e⟫ - ⟪T (s • e), e⟫) := lt_of_lt_of_le (by positivity) h1
    exact sub_pos.1 (pos_of_mul_pos_right h3 h2.le)
  · have h1 := (abs_le.1 (hd s)).1
    rw [abs_of_nonneg (hr.le.trans hs)] at h1
    linarith [hκ s hs]
  · have h1 := (abs_le.1 (hd s)).2
    rw [abs_of_nonpos (by linarith)] at h1
    linarith [hκ (-s) (by linarith)]

/-- l. 8985–8990: a map which commutes with the linear isometries acts on the radius -/
theorem norm_apply_of_equivariant (hr : 0 < r) (hT : ∀ (R : U ≃ₗᵢ[ℝ] U) x, T (R x) = R (T x)) (he : ‖e‖ = 1)
    (hf : IsRankUpdate r fun s => ⟪T (s • e), e⟫) :
    (∀ (s : ℝ) (e' : U), ‖e'‖ = 1 → T (s • e') = ⟪T (s • e), e⟫ • e') ∧ ∀ x, ‖T x‖ = ⟪T (‖x‖ • e), e⟫ := by
  have h1 (s : ℝ) : T (s • e) = ⟪T (s • e), e⟫ • e := by
    have h2 := hT (ℝ ∙ e).reflection (s • e)
    rw [Submodule.reflection_mem_subspace_eq_self (Submodule.smul_mem _ s (Submodule.mem_span_singleton_self e))] at h2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ((Submodule.reflection_eq_self_iff _).1 h2.symm)
    rw [← hc, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
    simp
  have h3 (s : ℝ) (e' : U) (he' : ‖e'‖ = 1) : T (s • e') = ⟪T (s • e), e⟫ • e' := by
    have h4 : (ℝ ∙ (e - e'))ᗮ.reflection e = e' := Submodule.reflection_sub (he.trans he'.symm)
    have h5 := hT (ℝ ∙ (e - e'))ᗮ.reflection (s • e)
    rw [map_smul, h4] at h5
    rw [h5]
    nth_rw 1 [h1 s]
    rw [map_smul, h4]
  have hT0 : T 0 = 0 := by
    have h6 := hT (LinearIsometryEquiv.neg ℝ) 0
    simp only [LinearIsometryEquiv.coe_neg, neg_zero] at h6
    have h7 : (2 : ℝ) • T 0 = 0 := by rw [two_smul]; nth_rw 1 [h6]; exact neg_add_cancel _
    exact (smul_eq_zero.1 h7).resolve_left two_ne_zero
  have h0 : ⟪T ((0 : ℝ) • e), e⟫ = 0 := by rw [zero_smul, hT0, inner_zero_left]
  have hpos (s : ℝ) (hs : 0 ≤ s) : 0 ≤ ⟪T (s • e), e⟫ := by
    rcases le_or_gt s r with h | h
    · rw [← h0]
      exact hf.strictMonoOn.monotoneOn ⟨by linarith, hr.le⟩ ⟨by linarith, h⟩ hs
    · exact (half_pos hr).le.trans (hf.right s h.le).le
  refine ⟨h3, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · rw [norm_zero, zero_smul, hT0, norm_zero, inner_zero_left]
  · have h7 : ‖(‖x‖)⁻¹ • x‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
    have h8 := h3 ‖x‖ _ h7
    rw [smul_inv_smul₀ (norm_ne_zero_iff.2 hx)] at h8
    rw [h8, norm_smul, h7, mul_one, Real.norm_of_nonneg (hpos _ (norm_nonneg x))]

/-- l. 8980–8994 -/
theorem exists_factorCoord [Nontrivial U] (hr : 0 < r) {T : ℕ → U → U} (hT : ∀ j, Continuous (T j))
    (hm : ∀ j u v, ‖u‖ ≤ r → ‖v‖ ≤ r → 1 / 2 * ‖u - v‖ ^ 2 ≤ ⟪T j u - T j v, u - v⟫)
    (hg : ∀ j u, ‖T j u - u‖ ≤ κ * (1 + ‖u‖)) (hκ : ∀ s, r ≤ s → κ * (1 + s) < s / 2)
    (h : Module.finrank ℝ U = 1 ∨ ∀ j (R : U ≃ₗᵢ[ℝ] U) x, T j (R x) = R (T j x)) :
    ∃ (φ : U → ℝ) (f : ℕ → ℝ → ℝ), IsFactorCoord φ ∧ (∀ j, IsRankUpdate r (f j)) ∧ ∀ j x, φ (T j x) = f j (φ x) := by
  obtain ⟨e, he⟩ := exists_norm_eq U zero_le_one
  have hf (j : ℕ) := isRankUpdate_inner hr (hT j) he (hm j) (hg j) hκ
  rcases h with h | h
  · refine ⟨fun x => ⟪x, e⟫, fun j s => ⟪T j (s • e), e⟫, Or.inl ⟨h, e, he, rfl⟩, hf, fun j x => ?_⟩
    simp only
    rw [← eq_inner_smul h he x]
  · exact ⟨fun x => ‖x‖, fun j s => ⟪T j (s • e), e⟫, Or.inr rfl, hf,
      fun j => (norm_apply_of_equivariant hr (h j) he (hf j)).2⟩

/-- the initial distribution function is continuous -/
theorem nullSingletonClass_map_factorCoord [Nontrivial U] {φ : U → ℝ} (h : IsFactorCoord φ) :
    NullSingletonClass ((stdGaussian U).map φ) := by
  refine ⟨fun s => ?_⟩
  rw [Measure.map_apply h.continuous.measurable (measurableSet_singleton s)]
  refine TauCeti.Probability.stdGaussian_absolutelyContinuous_volume ?_
  refine measure_mono_null (t := Metric.sphere (0 : U) |s|) (fun x hx => ?_) (Measure.addHaar_sphere _ _ _)
  rw [mem_sphere_zero_iff_norm, ← h.abs_eq x]
  exact congrArg _ hx

end SGF
