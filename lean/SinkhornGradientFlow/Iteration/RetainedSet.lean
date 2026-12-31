module
public import SinkhornGradientFlow.Iteration.FactorUpdates
import SinkhornGradientFlow.Iteration.InitialRank
import SinkhornGradientFlow.Iteration.Discard

/-! # The retained set in the form of the text

Manuscript, Section 7.2, lines 8977–8979 and 9018–9028. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF

/-- the rank of a uniform variable lies outside `(η, 1-η)` with probability at most `2η` -/
theorem rank_discard {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {R : Ω → ℝ} (hR : Measurable R)
    (h : Pr.map R = (volume : Measure ℝ).restrict (Ioo 0 1)) {η : ℝ} (hη : 0 ≤ η) : Pr.real (R ⁻¹' (Ioo η (1 - η))ᶜ) ≤ 2 * η := by
  have hP : IsProbabilityMeasure (Pr.map R) := (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance
  rw [preimage_compl, probReal_compl_eq_one_sub (hR measurableSet_Ioo), ← map_measureReal_apply hR measurableSet_Ioo, h, measureReal_restrict_apply measurableSet_Ioo,
    inter_eq_left.2 (Ioo_subset_Ioo hη (by linarith)), measureReal_def, Real.volume_Ioo]
  rcases le_total (1 - η - η) 0 with h1 | h1
  · rw [ENNReal.ofReal_of_nonpos h1, ENNReal.toReal_zero]; linarith
  · rw [ENNReal.toReal_ofReal h1]; linarith

/-- the variables of l. 8980–8981 -/
theorem exists_coords {d : ℕ} {ι : Type} (W : ι → Submodule ℝ (E d)) : ∃ φ : ∀ i, W i → ℝ, (∀ i, Module.finrank ℝ (W i) = 1 → ∃ e : W i, ‖e‖ = 1 ∧ φ i = fun x => ⟪x, e⟫) ∧
    (∀ i, 2 ≤ Module.finrank ℝ (W i) → φ i = fun x => ‖x‖) ∧ ∀ i, W i ≠ ⊥ → IsFactorCoord (φ i) ∧ (φ i = (fun x => ‖x‖) → Module.finrank ℝ (W i) ≠ 1) := by
  have H (i : ι) : ∃ φ : W i → ℝ, (Module.finrank ℝ (W i) = 1 → ∃ e : W i, ‖e‖ = 1 ∧ φ = fun x => ⟪x, e⟫) ∧ (2 ≤ Module.finrank ℝ (W i) → φ = fun x => ‖x‖) ∧
      (W i ≠ ⊥ → IsFactorCoord φ ∧ (φ = (fun x => ‖x‖) → Module.finrank ℝ (W i) ≠ 1)) := by
    by_cases h1 : Module.finrank ℝ (W i) = 1
    · have : Nontrivial (W i) := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
      obtain ⟨e, he⟩ := exists_norm_eq (W i) zero_le_one
      refine ⟨fun x => ⟪x, e⟫, fun _ => ⟨e, he, rfl⟩, fun h2 => by omega, fun _ => ⟨.inl ⟨h1, e, he, rfl⟩, fun h2 => ?_⟩⟩
      have h3 := congrFun h2 (-e)
      simp only [inner_neg_left, real_inner_self_eq_norm_sq, he, norm_neg] at h3
      norm_num at h3
    · exact ⟨fun x => ‖x‖, fun h => absurd h h1, fun _ => rfl, fun _ => ⟨.inr rfl, fun _ => h1⟩⟩
  choose φ h1 h2 h3 using H
  exact ⟨φ, h1, h2, h3⟩

/-- `|X|² ≤ d (r/2)² = R²/4` from the bounds of the factors, l. 9025 -/
theorem norm_sq_le_of_factors {d : ℕ} [NeZero d] {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → Submodule ℝ (E d)} (h1 : OrthogonalFamily ℝ (fun i => W i) fun i => (W i).subtypeₗᵢ)
    (h2 : (⨆ i, W i) = ⊤) {h δ r : ℝ} (h0 : 0 < h) (hr : r = δ / √h / √d) {x : E d} (hx : ∀ i, W i ≠ ⊥ → ‖(W i).orthogonalProjectionOnto x‖ < r / 2) :
    ‖x‖ ^ 2 ≤ (δ / √h) ^ 2 / 4 := by
  classical
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have hr2 : r ^ 2 = δ ^ 2 / h / d := by rw [hr, div_pow, Real.sq_div_sqrt h0, Real.sq_sqrt (by positivity)]
  have hκ : (Fintype.card {i // W i ≠ ⊥} : ℝ) ≤ d := by
    have k := h1.independent.subtype_ne_bot_le_finrank
    rw [finrank_euclideanSpace_fin] at k
    exact_mod_cast k
  rw [norm_sq_factor h1 h2]
  have k (i : ι) : ‖(W i).orthogonalProjectionOnto x‖ ^ 2 ≤ if W i ≠ ⊥ then (r / 2) ^ 2 else 0 := by
    split_ifs with hi
    · exact pow_le_pow_left₀ (norm_nonneg _) (hx i hi).le 2
    · have hi : W i = ⊥ := not_not.1 hi
      have k2 : ((W i).orthogonalProjectionOnto x : E d) = 0 := (Submodule.mem_bot ℝ).1 (hi.le ((W i).orthogonalProjectionOnto x).2)
      rw [← Submodule.norm_coe, k2]
      simp
  refine (Finset.sum_le_sum fun i _ => k i).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype]
  calc _ ≤ d * (r / 2) ^ 2 := by gcongr
    _ = _ := by rw [div_pow, hr2, Real.sq_div_sqrt h0]; field_simp; norm_num

/-- **l. 8977–8979 and 9018–9028**: the retained set in the form of the text. The variable is the signed coordinate in a scalar factor and the radius in a
factor of dimension at least two. The retained positions are those with all ranks in `(η, 1-η)`; along them the variable is the quantile of the same rank -/
theorem retained_set (d : ℕ) [NeZero d] (ε : Coeff) : ∃ a C ζ : ℝ, 0 < a ∧ 0 < C ∧ 0 < ζ ∧ ζ ≤ 1 ∧
    ∀ (γ p : PTwo (E d)) (U : E d → ℝ), γ.meas = stdGaussian (E d) → IsMatchedTarget ε p U →
      ∀ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (W : ι → Submodule ℝ (E d)), IsLineRadialDecomposition W p →
      ∀ h δ r η : ℝ, 0 < h → h ≤ ζ → 0 < δ → δ ^ 2 ≤ ζ → d * h ≤ δ ^ 2 → r = δ / √h / √d → η = C * Real.exp (-(a * (r / 2) ^ 2)) →
        ∃ φ : ∀ i, W i → ℝ, (∀ i, Module.finrank ℝ (W i) = 1 → ∃ e : W i, ‖e‖ = 1 ∧ φ i = fun x => ⟪x, e⟫) ∧
          (∀ i, 2 ≤ Module.finrank ℝ (W i) → φ i = fun x => ‖x‖) ∧ ∃ A : Set (E d), MeasurableSet A ∧
          (A = {x | ∀ i, W i ≠ ⊥ → cdf (γ.meas.map fun y => φ i ((W i).orthogonalProjectionOnto y)) (φ i ((W i).orthogonalProjectionOnto x)) ∈ Ioo η (1 - η)}) ∧
          (∀ x ∈ A, ∀ j, ‖iterMap ε p h γ j x‖ ^ 2 ≤ (δ / √h) ^ 2 / 4 ∧ ∀ i, W i ≠ ⊥ → φ i ((W i).orthogonalProjectionOnto (iterMap ε p h γ j x)) =
            ((iterate ε p (fun _ => h) γ j).meas.map fun y => φ i ((W i).orthogonalProjectionOnto y)).quantile
              (cdf (γ.meas.map fun y => φ i ((W i).orthogonalProjectionOnto y)) (φ i ((W i).orthogonalProjectionOnto x)))) ∧
          γ.meas.real Aᶜ ≤ 2 * d * η := by
  obtain ⟨a, C, ζ, ha, hC, hζ, hζ1, H⟩ := factor_updates d ε
  refine ⟨a, C, ζ, ha, hC, hζ, hζ1, fun γ p U hγ hp ι iF iD W hW h δ r η h0 hh hδ hδ1 hdh hr hη => ?_⟩
  obtain ⟨φ, c1, c2, c3⟩ := exists_coords W
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have hr0 : 0 < r := by rw [hr]; positivity
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  obtain ⟨F, hF⟩ : ∃ F : ι → Measure ℝ, ∀ i, F i = γ.meas.map fun y => φ i ((W i).orthogonalProjectionOnto y) := ⟨_, fun i => rfl⟩
  have mφ (i : ι) (hi : W i ≠ ⊥) : Measurable fun x : E d => φ i ((W i).orthogonalProjectionOnto x) :=
    (c3 i hi).1.continuous.measurable.comp (W i).orthogonalProjectionOnto.continuous.measurable
  have eF (i : ι) (hi : W i ≠ ⊥) : F i = (stdGaussian (W i)).map (φ i) := by
    rw [hF, ← (indepFactors_stdGaussian hW.1 hγ).2 i, factor_meas, Measure.map_map (c3 i hi).1.continuous.measurable (W i).orthogonalProjectionOnto.continuous.measurable]
    rfl
  have mc (i : ι) : Measurable (cdf (F i)) := (monotone_cdf _).measurable
  refine ⟨φ, c1, c2, _, ?_, rfl, ?_, ?_⟩
  · simp only [ofPred_forall, ← hF]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi => (mc i).comp (mφ i hi) measurableSet_Ioo
  · intro x hx j
    have k (i : ι) (hi : W i ≠ ⊥) : φ i ((W i).orthogonalProjectionOnto (iterMap ε p h γ j x)) = ((iterate ε p (fun _ => h) γ j).meas.map fun y => φ i ((W i).orthogonalProjectionOnto y)).quantile
          (cdf (F i) (φ i ((W i).orthogonalProjectionOnto x))) ∧ |φ i ((W i).orthogonalProjectionOnto (iterMap ε p h γ j x))| < r / 2 := by
      have := (Submodule.nontrivial_iff_ne_bot).2 hi
      have hu := hx i hi
      rw [← hF] at hu
      obtain ⟨f, f1, f2, f3, f4, f5⟩ := H γ p U hγ hp ι iF iD W hW h δ r η h0 hh hδ hδ1 hdh hr hη i hi (φ i) (c3 i hi).1 (c3 i hi).2
      rw [f2, f3, ← hF]
      rw [← hF] at f4 f5
      have hP : IsProbabilityMeasure (F i) := by rw [hF]; exact (Measure.isProbabilityMeasure_map_iff (mφ i hi).aemeasurable).2 inferInstance
      have q := (initial_rank (c3 i hi).1).2.2.2 ((W i).orthogonalProjectionOnto x)
      rw [← eF i hi] at q
      have k := rankIter_quantile f1 hr0 hη0 f4 f5 hu j
      rw [q (hη0.trans_lt hu.1)] at k
      exact k
    refine ⟨norm_sq_le_of_factors hW.1 hW.2.1 h0 hr fun i hi => ?_, fun i hi => by rw [← hF]; exact (k i hi).1⟩
    rw [← (c3 i hi).1.abs_eq]
    exact (k i hi).2
  · classical
    have hκ : (Fintype.card {i // W i ≠ ⊥} : ℝ) ≤ d := by
      have k := hW.1.independent.subtype_ne_bot_le_finrank
      rw [finrank_euclideanSpace_fin] at k
      exact_mod_cast k
    have e : {x : E d | ∀ i, W i ≠ ⊥ → cdf (γ.meas.map fun y => φ i ((W i).orthogonalProjectionOnto y)) (φ i ((W i).orthogonalProjectionOnto x)) ∈ Ioo η (1 - η)}ᶜ ⊆
        ⋃ i : {i // W i ≠ ⊥}, (fun x => cdf (F i) (φ i ((W i).orthogonalProjectionOnto x))) ⁻¹' (Ioo η (1 - η))ᶜ := fun x hx => by
      simp only [mem_compl_iff, mem_ofPred_eq, not_forall] at hx
      obtain ⟨i, hi, hx⟩ := hx
      refine mem_iUnion.2 ⟨⟨i, hi⟩, ?_⟩
      rw [mem_preimage, hF]
      exact hx
    have b (i : {i // W i ≠ ⊥}) : γ.meas.real ((fun x => cdf (F i) (φ i ((W i).orthogonalProjectionOnto x))) ⁻¹' (Ioo η (1 - η))ᶜ) ≤ 2 * η := by
      have := (Submodule.nontrivial_iff_ne_bot).2 i.2
      refine rank_discard ((mc i).comp (mφ i i.2)) ?_ hη0
      have q := (initial_rank (c3 i i.2).1).2.2.1
      rw [← eF i i.2] at q
      have q2 : stdGaussian (W i) = γ.meas.map (W i).orthogonalProjectionOnto := ((indepFactors_stdGaussian hW.1 hγ).2 i).symm.trans (factor_meas _ _)
      rw [q2, Measure.map_map (show Measurable fun x => cdf (F i) (φ i x) from (mc i).comp (c3 i i.2).1.continuous.measurable) (W i).orthogonalProjectionOnto.continuous.measurable] at q
      exact q
    refine (measureReal_mono e).trans ((measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun i _ => b i).trans ?_))
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    calc _ ≤ d * (2 * η) := by gcongr
      _ = _ := by ring

end SGF
