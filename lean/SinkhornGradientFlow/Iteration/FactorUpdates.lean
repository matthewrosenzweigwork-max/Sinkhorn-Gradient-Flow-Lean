module
public import SinkhornGradientFlow.Iteration.Retained
import SinkhornGradientFlow.Iteration.CommonMoment
import SinkhornGradientFlow.Iteration.Growth
import SinkhornGradientFlow.Iteration.Tail
import SinkhornGradientFlow.Iteration.Discard

/-! # The one-dimensional updates for a given variable of each factor

Manuscript, Section 7.2, lines 8980–9028: as `factor_ranks`, but the variable is given: the signed coordinate in a scalar factor and the radius in a factor of dimension
at least two. The estimates of the updates are those of `factor_ranks`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF

/-- l. 8980–8994 for a given variable -/
theorem exists_update_of_coord {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U] [Nontrivial U]
    {r κ : ℝ} (hr : 0 < r) {φ : U → ℝ} (hφ : IsFactorCoord φ) (hφ1 : φ = (fun x => ‖x‖) → Module.finrank ℝ U ≠ 1) {T : ℕ → U → U} (hT : ∀ j, Continuous (T j))
    (hm : ∀ j u v, ‖u‖ ≤ r → ‖v‖ ≤ r → 1 / 2 * ‖u - v‖ ^ 2 ≤ ⟪T j u - T j v, u - v⟫)
    (hg : ∀ j u, ‖T j u - u‖ ≤ κ * (1 + ‖u‖)) (hκ : ∀ s, r ≤ s → κ * (1 + s) < s / 2)
    (h : Module.finrank ℝ U = 1 ∨ ∀ j (R : U ≃ₗᵢ[ℝ] U) x, T j (R x) = R (T j x)) :
    ∃ f : ℕ → ℝ → ℝ, (∀ j, IsRankUpdate r (f j)) ∧ ∀ j x, φ (T j x) = f j (φ x) := by
  rcases hφ with ⟨h1, e, he, rfl⟩ | rfl
  · refine ⟨fun j s => ⟪T j (s • e), e⟫, fun j => isRankUpdate_inner hr (hT j) he (hm j) (hg j) hκ, fun j x => ?_⟩
    simp only
    rw [← eq_inner_smul h1 he x]
  · obtain ⟨e, he⟩ := exists_norm_eq U zero_le_one
    have hf (j : ℕ) := isRankUpdate_inner hr (hT j) he (hm j) (hg j) hκ
    exact ⟨fun j s => ⟪T j (s • e), e⟫, hf, fun j => (norm_apply_of_equivariant hr (h.resolve_left (hφ1 rfl) j) he (hf j)).2⟩

/-- the updates of the given variable of one factor along the iteration, with the tail bounds of (ng:mom) -/
theorem factor_updates (d : ℕ) [NeZero d] (ε : Coeff) : ∃ a C ζ : ℝ, 0 < a ∧ 0 < C ∧ 0 < ζ ∧ ζ ≤ 1 ∧
    ∀ (γ p : PTwo (E d)) (U : E d → ℝ), γ.meas = stdGaussian (E d) → IsMatchedTarget ε p U →
      ∀ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (W : ι → Submodule ℝ (E d)), IsLineRadialDecomposition W p →
      ∀ h δ r η : ℝ, 0 < h → h ≤ ζ → 0 < δ → δ ^ 2 ≤ ζ → d * h ≤ δ ^ 2 → r = δ / √h / √d →
      η = C * Real.exp (-(a * (r / 2) ^ 2)) → ∀ i, W i ≠ ⊥ → ∀ φ : W i → ℝ, IsFactorCoord φ → (φ = (fun x => ‖x‖) → Module.finrank ℝ (W i) ≠ 1) →
        ∃ f : ℕ → ℝ → ℝ, (∀ j, IsRankUpdate r (f j)) ∧
        (∀ j x, φ ((W i).orthogonalProjectionOnto (iterMap ε p h γ j x)) = rankIter f j (φ ((W i).orthogonalProjectionOnto x))) ∧
        (∀ j, (iterate ε p (fun _ => h) γ j).meas.map (fun x => φ ((W i).orthogonalProjectionOnto x)) =
          rankLaw f (γ.meas.map fun x => φ ((W i).orthogonalProjectionOnto x)) j) ∧
        (∀ j, (rankLaw f (γ.meas.map fun x => φ ((W i).orthogonalProjectionOnto x)) j).real (Ici (r / 2)) ≤ η) ∧
        ∀ j, (rankLaw f (γ.meas.map fun x => φ ((W i).orthogonalProjectionOnto x)) j).real (Iic (-(r / 2))) ≤ η := by
  obtain ⟨a, M, ha, HM⟩ := common_gaussian_moment d ε
  obtain ⟨C0, hC0, HV⟩ := velocity_growth (E d) ε ha M
  obtain ⟨ζ1, hζ, hζ1, HD⟩ := exists_small_derivative d ε
  refine ⟨a, M + 1, min ζ1 (1 / (8 * (C0 + 1))), ha, by positivity, by positivity, (min_le_left _ _).trans hζ1, ?_⟩
  intro γ p U hγ hp ι _ _ W hW h δ r η h0 hh hδ hδ1 hdh hr hη i hi φ hφ hφ1
  have hhζ := hh.trans (min_le_left _ _)
  have hh1 := hhζ.trans hζ1
  obtain ⟨mp, mQ, -⟩ := HM p U hp
  have mQ := mQ γ hγ (fun _ => h) fun _ => ⟨h0.le, hh1⟩
  have hG := hasGaussianMoment_of_mem_gaussianSet ha mp
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le
  have hsh : 0 < √h := Real.sqrt_pos.2 h0
  have hsd : 1 ≤ √(d : ℝ) := Real.one_le_sqrt.2 hd
  have hr2 : r ^ 2 = δ ^ 2 / h / d := by rw [hr, div_pow, Real.sq_div_sqrt h0, Real.sq_sqrt (by positivity)]
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : 1 ≤ r := by
    have : 1 ≤ r ^ 2 := by rw [hr2, div_div, one_le_div (by positivity)]; linarith
    nlinarith
  have hrR : r ≤ δ / √h := by rw [hr]; exact div_le_self (by positivity) hsd
  set Q : ℕ → PTwo (E d) := iterate ε p (fun _ => h) γ with hQ
  set T : ℕ → E d → E d := fun j => stepMap ε p h (Q j) with hT
  have hsm (j : ℕ) := (stepMap_monotone hG h0.le (Q j) fun x hx => HD γ p U hγ hp h δ h0 hhζ hδ
    (hδ1.trans (min_le_left _ _)) j x hx).1
  -- the update of the factor
  have := (Submodule.nontrivial_iff_ne_bot).2 hi
  obtain ⟨w1, w2, w3, w4⟩ := hW
  set T' : ℕ → W i → W i := fun j u => (W i).orthogonalProjectionOnto (T j u) with hT'
  have hind := (indepFactors_stdGaussian w1 hγ).1
  have hit (j : ℕ) := (iterate_factor ε w1 w2 hind w3 hG (fun _ => h) j)
  have hTT (j : ℕ) (x : E d) : (W i).orthogonalProjectionOnto (T j x) = T' j ((W i).orthogonalProjectionOnto x) := by
    simp only [hT', hT]
    rw [stepMap_factor ε w1 w2 (hit j).1 w3 hG, stepMap_factor ε w1 w2 (hit j).1 w3 hG,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hcT (j : ℕ) : Continuous (T j) := continuous_iff_continuousAt.2 fun x => (hasFDerivAt_stepMap hG h (Q j) x).continuousAt
  have hPu (u : W i) : (W i).orthogonalProjectionOnto (u : E d) = u := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self u
  have hm (j : ℕ) (u v : W i) (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) : 1 / 2 * ‖u - v‖ ^ 2 ≤ ⟪T' j u - T' j v, u - v⟫ := by
    have h1 := hsm j u v (by simpa using hu.trans hrR) (by simpa using hv.trans hrR)
    simp only [hT']
    rw [← map_sub, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    exact h1
  have hg (j : ℕ) (u : W i) : ‖T' j u - u‖ ≤ h * C0 * (1 + ‖u‖) := by
    have h1 : T' j u - u = (W i).orthogonalProjectionOnto (h • velocity ε (Q j) p u) := by
      nth_rw 2 [← hPu u]
      simp only [hT', hT]
      rw [← map_sub, stepMap, add_sub_cancel_left]
    rw [h1]
    refine ((W i).norm_orthogonalProjectionOnto_apply_le _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg h0.le, mul_assoc]
    gcongr
    exact (HV _ (mQ j) p mp (u : E d)).1
  have hκ (s : ℝ) (hs : r ≤ s) : h * C0 * (1 + s) < s / 2 := by
    have h1 : h * (C0 + 1) ≤ 1 / 8 := by
      have := hh.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    have h2 : h * C0 * (1 + s) ≤ 1 / 8 * (1 + s) := by
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      linarith
    linarith
  have hrad : Module.finrank ℝ (W i) = 1 ∨ ∀ j (R : W i ≃ₗᵢ[ℝ] W i) x, T' j (R x) = R (T' j x) := by
    refine (w4 i).imp_right fun hR j R x => ?_
    have e (u : W i) : T' j u = stepMap ε (factor p (W i)) h (factor (Q j) (W i)) u := by
      simp only [hT', hT]
      rw [stepMap_factor ε w1 w2 (hit j).1 w3 hG, hPu]
    rw [e, e]
    refine IsRadialLaw.stepMap ?_ hR ?_ R x
    · rw [(hit j).2 i]
      exact (isRadialLaw_stdGaussian ((indepFactors_stdGaussian w1 hγ).2 i)).iterate hR ε _ j
    · obtain ⟨b, hb, hib⟩ := hG
      refine ⟨b, hb, ?_⟩
      rw [factor_meas, integrable_map_measure (by fun_prop) (W i).orthogonalProjectionOnto.continuous.measurable.aemeasurable]
      refine hib.mono' (by fun_prop) (ae_of_all _ fun y => ?_)
      rw [Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le]
      gcongr
      exact (W i).norm_orthogonalProjectionOnto_apply_le y
  obtain ⟨f, hf, hφf⟩ := exists_update_of_coord hr0 hφ hφ1 (T := T')
    (fun j => (W i).orthogonalProjectionOnto.continuous.comp ((hcT j).comp continuous_subtypeVal)) hm hg hκ hrad
  have mφ : Measurable fun x : E d => φ ((W i).orthogonalProjectionOnto x) :=
    hφ.continuous.measurable.comp (W i).orthogonalProjectionOnto.continuous.measurable
  set F : ℕ → Measure ℝ := fun j => (Q j).meas.map fun x => φ ((W i).orthogonalProjectionOnto x) with hF
  have hφT (j : ℕ) (x : E d) : φ ((W i).orthogonalProjectionOnto (T j x)) = f j (φ ((W i).orthogonalProjectionOnto x)) := by
    rw [hTT, hφf]
  have hFs (j : ℕ) : F (j + 1) = (F j).map (f j) := by
    simp only [hF]
    rw [Measure.map_map (hf j).continuous.measurable mφ, show Q (j + 1) = step ε p h (Q j) from rfl,
      ← (measurePreserving_stepMap ε p h (Q j)).map_eq, Measure.map_map mφ (measurable_stepMap _ _ _ _)]
    exact congrArg ((Q j).meas.map ·) (funext (hφT j))
  have hFP (j : ℕ) : IsProbabilityMeasure (F j) := (Measure.isProbabilityMeasure_map_iff mφ.aemeasurable).2 inferInstance
  have hFr (j : ℕ) : F j = rankLaw f (F 0) j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [hFs, ih]; rfl
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  have tail (j : ℕ) (A : Set ℝ) (hA : MeasurableSet A) (hA2 : ∀ s ∈ A, r / 2 ≤ |s|) : (F j).real A ≤ η := by
    simp only [hF]
    rw [map_measureReal_apply mφ hA]
    calc _ ≤ (Q j).meas.real {x | r / 2 ≤ ‖x‖} := by
          refine measureReal_mono fun x hx => ?_
          have h1 := hA2 _ hx
          rw [hφ.abs_eq] at h1
          exact h1.trans ((W i).norm_orthogonalProjectionOnto_apply_le x)
      _ ≤ M * Real.exp (-(a * (r / 2) ^ 2)) := measureReal_tail_le ha (mQ j) (by positivity)
      _ ≤ _ := by rw [hη]; gcongr; linarith
  have t1 (j : ℕ) : (F j).real (Ici (r / 2)) ≤ η := tail j _ measurableSet_Ici fun s hs => hs.trans (le_abs_self s)
  have t2 (j : ℕ) : (F j).real (Iic (-(r / 2))) ≤ η := tail j _ measurableSet_Iic fun s hs => by
    have := neg_abs_le s
    linarith [show s ≤ -(r / 2) from hs]
  have h1 (j : ℕ) (x : E d) : φ ((W i).orthogonalProjectionOnto (iterMap ε p h γ j x)) = rankIter f j (φ ((W i).orthogonalProjectionOnto x)) := by
    induction j with
    | zero => rfl
    | succ j ih => exact (hφT j _).trans (by rw [ih]; rfl)
  exact ⟨f, hf, h1, hFr, fun j => by have := t1 j; rwa [hFr j] at this, fun j => by have := t2 j; rwa [hFr j] at this⟩

end SGF
