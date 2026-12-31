module
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.Iteration.FactorCoord
public import SinkhornGradientFlow.Iteration.DivAverage
import SinkhornGradientFlow.Iteration.CommonMoment
import SinkhornGradientFlow.Iteration.Growth
import SinkhornGradientFlow.Iteration.Tail
import SinkhornGradientFlow.Iteration.Discard

/-! # The initial positions retained for all times

Manuscript, Section 7.2, lines 8967–9041: the product structure of every `Q_j`, (ng:order) and (ng:ranks) in each factor
along the iteration, and one set of initial positions for all times. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF

/-- an orthogonal decomposition into one-dimensional or radial factors of `p` -/
@[expose] def IsLineRadialDecomposition {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {ι : Type} (W : ι → Submodule ℝ V) (p : PTwo V) : Prop :=
  OrthogonalFamily ℝ (fun i => W i) (fun i => (W i).subtypeₗᵢ) ∧ (⨆ i, W i) = ⊤ ∧ IndepFactors W p ∧
    ∀ i, Module.finrank ℝ (W i) = 1 ∨ IsRadialLaw (factor p (W i))

theorem isProductOfLineOrRadial_iff {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (p : PTwo V) : IsProductOfLineOrRadial p ↔
      ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (W : ι → Submodule ℝ V), IsLineRadialDecomposition W p := by
  simp only [IsProductOfLineOrRadial, IsLineRadialDecomposition, IsRadialLaw, factor_meas]
  rfl

/-- **the product structure of every `Q_j`**, l. 8967–8979: the same subspaces decompose `Q_j`, the radial factors stay
radial, and the laws of the factors are the iterates of the factors -/
theorem IsLineRadialDecomposition.iterate {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → Submodule ℝ V} {p γ : PTwo V}
    (hW : IsLineRadialDecomposition W p) (hG : HasGaussianMoment p.meas) (hγ : γ.meas = stdGaussian V) (ε : Coeff)
    (h : ℕ → ℝ) (j : ℕ) : IsLineRadialDecomposition W (iterate ε p h γ j) ∧
      (∀ i, factor (iterate ε p h γ j) (W i) = SGF.iterate ε (factor p (W i)) h (factor γ (W i)) j) ∧
      ∀ i, IsRadialLaw (factor p (W i)) → IsRadialLaw (factor (iterate ε p h γ j) (W i)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hW
  obtain ⟨h5, h6⟩ := indepFactors_stdGaussian h1 hγ
  obtain ⟨h7, h8⟩ := iterate_factor ε h1 h2 h5 h3 hG h j
  have h9 (i : ι) (hi : IsRadialLaw (factor p (W i))) : IsRadialLaw (factor (SGF.iterate ε p h γ j) (W i)) := by
    rw [h8 i]
    exact (isRadialLaw_stdGaussian (h6 i)).iterate hi ε h j
  exact ⟨⟨h1, h2, h7, fun i => (h4 i).imp_right (h9 i)⟩, h8, h9⟩

/-- **(ng:order)** and **(ng:ranks)** along the iteration, l. 8980–9041. For every factor there are a one-dimensional
variable `φ` (signed coordinate or radius) and its updates `f_j`; `F_j` is the law of `φ` at step `j`. The initial positions
whose rank lies in `(η, 1-η)` stay in the ball of radius `r/2` of the factor at every step. -/
theorem factor_ranks (d : ℕ) [NeZero d] (ε : Coeff) : ∃ a C ζ : ℝ, 0 < a ∧ 0 < C ∧ 0 < ζ ∧ ζ ≤ 1 ∧
    ∀ (γ p : PTwo (E d)) (U : E d → ℝ), γ.meas = stdGaussian (E d) → IsMatchedTarget ε p U →
      ∀ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (W : ι → Submodule ℝ (E d)), IsLineRadialDecomposition W p →
      ∀ h δ r η : ℝ, 0 < h → h ≤ ζ → 0 < δ → δ ^ 2 ≤ ζ → d * h ≤ δ ^ 2 → r = δ / √h / √d →
      η = C * Real.exp (-(a * (r / 2) ^ 2)) → ∀ i, W i ≠ ⊥ → ∃ (φ : W i → ℝ) (f : ℕ → ℝ → ℝ) (F : ℕ → Measure ℝ),
        IsFactorCoord φ ∧ (∀ j, IsRankUpdate r (f j)) ∧
        (∀ j, F j = (iterate ε p (fun _ => h) γ j).meas.map fun x => φ ((W i).orthogonalProjectionOnto x)) ∧
        (∀ j x, φ ((W i).orthogonalProjectionOnto (stepMap ε p h (iterate ε p (fun _ => h) γ j) x)) =
          f j (φ ((W i).orthogonalProjectionOnto x))) ∧
        (∀ j y, |y| < r / 2 → ∃ z ∈ Ioo (-r) r, f j z = y ∧ {s | f j s ≤ y} = {s | s ≤ z} ∧
          cdf (F (j + 1)) y = cdf (F j) z) ∧
        (∀ j u, u ∈ Ioo η (1 - η) → f j ((F j).quantile u) = (F (j + 1)).quantile u ∧ |(F j).quantile u| < r / 2) ∧
        ∃ S : Set ℝ, MeasurableSet S ∧ (F 0).real Sᶜ ≤ 2 * η ∧ ∀ x, φ ((W i).orthogonalProjectionOnto x) ∈ S →
          ∀ j, ‖(W i).orthogonalProjectionOnto (iterMap ε p h γ j x)‖ < r / 2 := by
  obtain ⟨a, M, ha, HM⟩ := common_gaussian_moment d ε
  obtain ⟨C0, hC0, HV⟩ := velocity_growth (E d) ε ha M
  obtain ⟨ζ1, hζ, hζ1, HD⟩ := exists_small_derivative d ε
  refine ⟨a, M + 1, min ζ1 (1 / (8 * (C0 + 1))), ha, by positivity, by positivity, (min_le_left _ _).trans hζ1, ?_⟩
  intro γ p U hγ hp ι _ _ W hW h δ r η h0 hh hδ hδ1 hdh hr hη i hi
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
  obtain ⟨φ, f, hφ, hf, hφf⟩ := exists_factorCoord hr0 (T := T')
    (fun j => (W i).orthogonalProjectionOnto.continuous.comp ((hcT j).comp continuous_subtype_val)) hm hg hκ hrad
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
  refine ⟨φ, f, F, hφ, hf, fun j => rfl, hφT, fun j y hy => ?_, fun j u hu => ?_, ?_⟩
  · obtain ⟨z, h1, h2, h3, h4⟩ := (hf j).cdf_map hr0 hy
    exact ⟨z, h1, h2, h3, by rw [hFs]; exact h4 (F j) (hFP j)⟩
  · have h1 := abs_quantile_lt hη0 (t1 (j + 1)) (t2 (j + 1)) hu
    rw [hFs] at h1 ⊢
    exact ⟨(hf j).apply_quantile hr0 (hη0.trans_lt hu.1) (by linarith [hu.2]) h1, abs_quantile_lt hη0 (t1 j) (t2 j) hu⟩
  · have : NullSingletonClass (F 0) := by
      have h1 : F 0 = (stdGaussian (W i)).map φ := by
        rw [← (indepFactors_stdGaussian w1 hγ).2 i, factor_meas, Measure.map_map hφ.continuous.measurable
          (W i).orthogonalProjectionOnto.continuous.measurable]
        rfl
      rw [h1]
      exact nullSingletonClass_map_factorCoord hφ
    obtain ⟨S, s1, s2, s3⟩ := exists_retained_ranks hf hr0 (μ := F 0) hη0 (fun j => by rw [← hFr]; exact t1 j)
      (fun j => by rw [← hFr]; exact t2 j)
    refine ⟨S, s1, s2, fun x hx j => ?_⟩
    have h1 (j : ℕ) : φ ((W i).orthogonalProjectionOnto (iterMap ε p h γ j x)) =
        rankIter f j (φ ((W i).orthogonalProjectionOnto x)) := by
      induction j with
      | zero => rfl
      | succ j ih => exact (hφT j _).trans (by rw [ih]; rfl)
    rw [← hφ.abs_eq, h1]
    exact s3 _ hx j

/-- **one set of initial positions for all times**, l. 9024–9041: `|X_j|² ≤ R²/4` for every `j`, and the discarded mass is
at most `C exp(-2c_δ/h)` with `c_δ = aδ²/(8d)` -/
theorem exists_retained_forall (d : ℕ) [NeZero d] (ε : Coeff) : ∃ a C ζ : ℝ, 0 < a ∧ 0 < C ∧ 0 < ζ ∧ ζ ≤ 1 ∧
    ∀ (γ p : PTwo (E d)) (U : E d → ℝ), γ.meas = stdGaussian (E d) → IsMatchedTarget ε p U → IsProductOfLineOrRadial p →
      ∀ h δ : ℝ, 0 < h → h ≤ ζ → 0 < δ → δ ^ 2 ≤ ζ → d * h ≤ δ ^ 2 → ∃ S : Set (E d), MeasurableSet S ∧
        (∀ x ∈ S, ∀ j, ‖iterMap ε p h γ j x‖ ^ 2 ≤ (δ / √h) ^ 2 / 4) ∧
        γ.meas.real Sᶜ ≤ C * Real.exp (-(2 * (a * δ ^ 2 / (8 * d)) / h)) := by
  obtain ⟨a, C, ζ, ha, hC, hζ, hζ1, H⟩ := factor_ranks d ε
  refine ⟨a, 2 * d * C, ζ, ha, by have : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
                                  positivity, hζ, hζ1, fun γ p U hγ hp hW h δ h0 hh hδ hδ1 hdh => ?_⟩
  obtain ⟨ι, iF, iD, W, hW⟩ := (isProductOfLineOrRadial_iff p).1 hW
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  set r := δ / √h / √d with hr
  have hr2 : r ^ 2 = δ ^ 2 / h / d := by rw [hr, div_pow, Real.sq_div_sqrt h0, Real.sq_sqrt (by positivity)]
  have hr0 : 0 ≤ r := by positivity
  classical
  let κ := {i // W i ≠ ⊥}
  have hκ : (Fintype.card κ : ℝ) ≤ d := by
    have h1 := hW.1.independent.subtype_ne_bot_le_finrank
    rw [finrank_euclideanSpace_fin] at h1
    exact_mod_cast h1
  choose φ f F g1 g2 g3 g4 g5 g6 S g7 g8 g9 using fun i : κ =>
    H γ p U hγ hp ι iF iD W hW h δ r _ h0 hh hδ hδ1 hdh hr rfl i.1 i.2
  have mφ (i : κ) : Measurable fun x : E d => φ i ((W i).orthogonalProjectionOnto x) :=
    (g1 i).continuous.measurable.comp (W i).orthogonalProjectionOnto.continuous.measurable
  refine ⟨⋂ i, (fun x => φ i ((W i).orthogonalProjectionOnto x)) ⁻¹' S i,
    MeasurableSet.iInter fun i => mφ i (g7 i), fun x hx j => ?_, ?_⟩
  · rw [norm_sq_factor hW.1 hW.2.1]
    have h1 (i : ι) : ‖(W i).orthogonalProjectionOnto (iterMap ε p h γ j x)‖ ^ 2 ≤ if W i ≠ ⊥ then (r / 2) ^ 2 else 0 := by
      split_ifs with hi
      · have := (g9 ⟨i, hi⟩ x (mem_iInter.1 hx ⟨i, hi⟩) j).le
        gcongr
      · have := (W i).norm_orthogonalProjectionOnto_apply_le (iterMap ε p h γ j x)
        have hi : W i = ⊥ := not_not.1 hi
        have h2 : ((W i).orthogonalProjectionOnto (iterMap ε p h γ j x) : E d) = 0 := by
          have := ((W i).orthogonalProjectionOnto (iterMap ε p h γ j x)).2
          rw [hi] at this
          exact (Submodule.mem_bot ℝ).1 (by rw [← hi]; rw [hi]; exact this)
        rw [← Submodule.norm_coe, h2]
        simp
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype]
    calc _ ≤ d * (r / 2) ^ 2 := by gcongr
      _ = _ := by rw [div_pow, hr2, Real.sq_div_sqrt h0]; field_simp; norm_num
  · rw [compl_iInter]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    have h1 (i : κ) : γ.meas.real ((fun x => φ i ((W i).orthogonalProjectionOnto x)) ⁻¹' S i)ᶜ ≤
        2 * (C * Real.exp (-(a * (r / 2) ^ 2))) := by
      rw [← preimage_compl, ← map_measureReal_apply (mφ i) (g7 i).compl]
      have := g8 i
      rwa [g3 i 0] at this
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    calc _ ≤ d * (2 * (C * Real.exp (-(a * (r / 2) ^ 2)))) := by gcongr
      _ = _ := by
        rw [div_pow, hr2]
        have : a * (δ ^ 2 / h / d / 2 ^ 2) = 2 * (a * δ ^ 2 / (8 * d)) / h := by field_simp; norm_num
        rw [this]; ring

end SGF
