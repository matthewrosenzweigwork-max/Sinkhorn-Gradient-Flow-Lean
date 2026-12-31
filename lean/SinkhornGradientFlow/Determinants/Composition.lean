module
public import SinkhornGradientFlow.Determinants.StrictTotalPositivity
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.Determinant.Andreief
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-!
# The Andreief identity on ordered lists and composition of kernels

General supporting lemmas for Appendix A.2 of the manuscript (l. 11117 ff.). The determinant of a
composition of two kernels is the integral, over strictly increasing lists, of the product of the
two determinants. The measure may have atoms. Hence strict total positivity passes to compositions
through a σ-finite measure that charges all open sets.
-/

open MeasureTheory Set

namespace SGF

public section

theorem isOpen_strictMono (n : ℕ) : IsOpen {z : Fin n → ℝ | StrictMono z} := by
  have : {z : Fin n → ℝ | StrictMono z} = ⋂ i, ⋂ j, {z | i < j → z i < z j} := by
    ext z; simp [StrictMono]
  rw [this]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases h : i < j
  · simpa [h] using isOpen_lt (continuous_apply i) (continuous_apply j)
  · simp [h]

theorem measurableSet_strictMono (n : ℕ) : MeasurableSet {z : Fin n → ℝ | StrictMono z} :=
  (isOpen_strictMono n).measurableSet

/-- The integral of a symmetric function vanishing at ties is `n!` times its integral over the
increasing lists. -/
theorem integral_eq_factorial_mul_setIntegral {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    {h : (Fin n → ℝ) → ℝ} (hi : Integrable h (Measure.pi fun _ => μ))
    (hsymm : ∀ z (σ : Equiv.Perm (Fin n)), h (z ∘ σ) = h z)
    (hties : ∀ z, ¬ Function.Injective z → h z = 0) :
    ∫ z, h z ∂(Measure.pi fun _ => μ) =
      n.factorial * ∫ z in {z | StrictMono z}, h z ∂(Measure.pi fun _ => μ) := by
  classical
  set ν : Measure (Fin n → ℝ) := Measure.pi fun _ => μ
  set S : Set (Fin n → ℝ) := {z | StrictMono z} with hS
  have hSm : MeasurableSet S := measurableSet_strictMono n
  have mp (σ : Equiv.Perm (Fin n)) : MeasurePreserving (fun z : Fin n → ℝ => z ∘ σ) ν ν := by
    have := measurePreserving_piCongrLeft (fun _ : Fin n => μ) σ.symm
    convert this using 1
    funext z i
    obtain ⟨j, rfl⟩ := σ.symm.surjective i
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    simp
  have hpt (z : Fin n → ℝ) : h z = ∑ σ : Equiv.Perm (Fin n), S.indicator h (z ∘ σ) := by
    by_cases hz : Function.Injective z
    · have h1 : StrictMono (z ∘ Tuple.sort z) :=
        (Tuple.monotone_sort z).strictMono_of_injective (hz.comp (Tuple.sort z).injective)
      rw [Finset.sum_eq_single (Tuple.sort z) (fun σ _ hσ => ?_) (by simp),
        indicator_of_mem (show z ∘ Tuple.sort z ∈ S from h1), hsymm]
      refine indicator_of_notMem (fun h2 => hσ ?_) _
      have h2 : StrictMono (z ∘ σ) := h2
      have h3 := Tuple.unique_monotone (f := z) h2.monotone (Tuple.monotone_sort z)
      exact Equiv.ext fun i => hz (congrFun h3 i)
    · rw [hties z hz]
      refine (Finset.sum_eq_zero fun σ _ => indicator_of_notMem (fun h2 => hz ?_) _).symm
      have h2 : StrictMono (z ∘ σ) := h2
      simpa [Function.comp_assoc] using h2.injective.comp σ.symm.injective
  have hi' : Integrable (S.indicator h) ν := hi.indicator hSm
  calc ∫ z, h z ∂ν = ∫ z, ∑ σ : Equiv.Perm (Fin n), S.indicator h (z ∘ σ) ∂ν :=
        integral_congr_ae (.of_forall hpt)
    _ = ∑ σ : Equiv.Perm (Fin n), ∫ z, S.indicator h (z ∘ σ) ∂ν :=
        integral_finsetSum _ fun σ _ => (mp σ).integrable_comp_of_integrable hi'
    _ = ∑ _σ : Equiv.Perm (Fin n), ∫ z, S.indicator h z ∂ν := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        have := integral_map (mp σ).measurable.aemeasurable (f := S.indicator h)
          (by rw [(mp σ).map_eq]; exact hi'.aestronglyMeasurable)
        rw [(mp σ).map_eq] at this
        exact this.symm
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          integral_indicator hSm]

/-- The product of the two determinants in the Andreief identity is integrable. -/
theorem integrable_det_mul_det_kernel {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    {k₁ k₂ : ℝ → ℝ → ℝ} {X Y : Fin n → ℝ}
    (h : ∀ i j, Integrable (fun z => k₁ (X i) z * k₂ z (Y j)) μ) :
    Integrable (fun Z : Fin n → ℝ => (Matrix.of fun i j => k₁ (X i) (Z j)).det *
      (Matrix.of fun i j => k₂ (Z i) (Y j)).det) (Measure.pi fun _ => μ) := by
  have := MeasureTheory.integrable_det_mul_det (μ := μ) (f := fun i => k₁ (X i))
    (g := fun j z => k₂ z (Y j)) h
  refine this.congr (.of_forall fun Z => ?_)
  change _ * _ = _ * _
  congr 1
  exact Matrix.det_transpose (Matrix.of fun i j => k₂ (Z i) (Y j))

/-- **The Andreief identity on ordered lists** for a σ-finite measure, possibly with atoms. -/
theorem det_integral_eq_setIntegral {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    {k₁ k₂ : ℝ → ℝ → ℝ} {X Y : Fin n → ℝ}
    (h : ∀ i j, Integrable (fun z => k₁ (X i) z * k₂ z (Y j)) μ) :
    (Matrix.of fun i j => ∫ z, k₁ (X i) z * k₂ z (Y j) ∂μ).det =
      ∫ Z in {Z : Fin n → ℝ | StrictMono Z}, (Matrix.of fun i j => k₁ (X i) (Z j)).det *
        (Matrix.of fun i j => k₂ (Z i) (Y j)).det ∂(Measure.pi fun _ => μ) := by
  have h1 := MeasureTheory.integral_det_mul_det (μ := μ) (f := fun i => k₁ (X i))
    (g := fun j z => k₂ z (Y j)) h
  have h2 := integral_eq_factorial_mul_setIntegral μ (integrable_det_mul_det_kernel μ h)
    (fun Z σ => ?_) (fun Z hZ => ?_)
  · have h3 : ∫ Z : Fin n → ℝ, (Matrix.of fun i j => k₁ (X i) (Z j)).det *
        (Matrix.of fun i j => k₂ (Z i) (Y j)).det ∂(Measure.pi fun _ => μ) =
        ∫ Z : Fin n → ℝ, (Matrix.of fun i j => k₁ (X i) (Z j)).det *
        (Matrix.of fun i j => k₂ (Z j) (Y i)).det ∂(Measure.pi fun _ => μ) := by
      refine integral_congr_ae (.of_forall fun Z => ?_)
      change _ * _ = _ * _
      congr 1
      exact (Matrix.det_transpose (Matrix.of fun i j => k₂ (Z i) (Y j))).symm
    rw [h3, h1, Fintype.card_fin] at h2
    exact mul_left_cancel₀ (by exact_mod_cast n.factorial_ne_zero) h2
  · have e1 : (Matrix.of fun i j => k₁ (X i) ((Z ∘ σ) j)) =
        (Matrix.of fun i j => k₁ (X i) (Z j)).submatrix id σ := rfl
    have e2 : (Matrix.of fun i j => k₂ ((Z ∘ σ) i) (Y j)) =
        (Matrix.of fun i j => k₂ (Z i) (Y j)).submatrix σ id := rfl
    rw [e1, e2, Matrix.det_permute', Matrix.det_permute]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  · simp only [Function.Injective, not_forall] at hZ
    obtain ⟨i, j, hij, hne⟩ := hZ
    rw [Matrix.det_zero_of_column_eq (M := Matrix.of fun i j => k₁ (X i) (Z j)) hne
      (fun l => by simp [hij]), zero_mul]

/-- **Composition of strictly totally positive kernels**, through a σ-finite measure that charges
every nonempty open set. -/
theorem StrictTotPos.comp {k₁ k₂ : ℝ → ℝ → ℝ} (h₁ : StrictTotPos k₁) (h₂ : StrictTotPos k₂)
    (μ : Measure ℝ) [SigmaFinite μ] [μ.IsOpenPosMeasure]
    (h : ∀ x y, Integrable (fun z => k₁ x z * k₂ z y) μ) :
    StrictTotPos fun x y => ∫ z, k₁ x z * k₂ z y ∂μ := by
  intro n X Y hX hY
  rw [det_integral_eq_setIntegral μ fun i j => h _ _]
  set S : Set (Fin n → ℝ) := {Z | StrictMono Z} with hS
  have hpos : ∀ Z ∈ S, 0 < (Matrix.of fun i j => k₁ (X i) (Z j)).det *
      (Matrix.of fun i j => k₂ (Z i) (Y j)).det := fun Z hZ =>
    mul_pos (h₁ n X Z hX hZ) (h₂ n Z Y hZ hY)
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem (measurableSet_strictMono n)).mono fun Z hZ => (hpos Z hZ).le)
    (integrable_det_mul_det_kernel μ fun i j => h _ _).integrableOn]
  rw [inter_eq_right.2 fun Z hZ => (hpos Z hZ).ne']
  exact (isOpen_strictMono n).measure_pos _
    ⟨fun i => (i : ℝ), fun i j hij => Nat.cast_lt.2 hij⟩

/-- A measure with a positive density with respect to Lebesgue measure charges all open sets. -/
theorem isOpenPosMeasure_withDensity {w : ℝ → ℝ} (hw : Measurable w) (h0 : ∀ z, 0 < w z) :
    (volume.withDensity fun z => ENNReal.ofReal (w z)).IsOpenPosMeasure :=
  (withDensity_absolutelyContinuous' hw.ennreal_ofReal.aemeasurable
    (.of_forall fun z => (ENNReal.ofReal_pos.2 (h0 z)).ne')).isOpenPosMeasure

end

end SGF
