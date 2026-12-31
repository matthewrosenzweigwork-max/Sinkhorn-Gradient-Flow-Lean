module
public import SinkhornGradientFlow.Determinants.GaussianBounded
public import SinkhornGradientFlow.Determinants.FKG
import SinkhornGradientFlow.Determinants.Supermodular
import Mathlib.Tactic

/-!
# Products of determinants on ordered arrays

General supporting lemmas for Appendix A.2 of the manuscript (l. 11117 ff.). For kernels
`k 0, …, k m` and two lists `X`, `Y`, the product of the determinants between consecutive rows of
the array `X, ζ 0, …, ζ (m - 1), Y`, set to zero unless every row is increasing, is a function of
the interior rows `ζ`. It is measurable, log-supermodular jointly in `ζ`, `X` and `Y`, and its
integral is the determinant of the composed kernel, hence finite and positive. These are the
hypotheses of `FourFunctions.fkg`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace SGF

@[expose] public section

open Classical in
/-- The determinant of `k` on two lists, set to zero unless both are strictly increasing. -/
noncomputable def ordDet (k : ℝ → ℝ → ℝ) {n : ℕ} (X Y : Fin n → ℝ) : ℝ≥0∞ :=
  if StrictMono X ∧ StrictMono Y then
    ENNReal.ofReal (Matrix.of fun i j => k (X i) (Y j)).det else 0

/-- The rows `X, ζ 0, …, ζ (m - 1), Y`. -/
def pathRows {n m : ℕ} (X Y : Fin n → ℝ) (ζ : Fin m → Fin n → ℝ) : Fin (m + 2) → Fin n → ℝ :=
  Fin.cons X (Fin.snoc ζ Y : Fin (m + 1) → Fin n → ℝ)

/-- The product of the determinants between consecutive rows. -/
noncomputable def pathDensity {n m : ℕ} (k : Fin (m + 1) → ℝ → ℝ → ℝ) (X Y : Fin n → ℝ)
    (ζ : Fin m → Fin n → ℝ) : ℝ≥0∞ :=
  ∏ j : Fin (m + 1), ordDet (k j) (pathRows X Y ζ j.castSucc) (pathRows X Y ζ j.succ)

/-- The composition of the kernels `k 0, …, k m` through Lebesgue measure. -/
noncomputable def pathKernel : {m : ℕ} → (Fin (m + 1) → ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ
  | 0, k => k 0
  | _ + 1, k => kernelComp (k 0) (pathKernel (Fin.tail k))

end

public section

variable {n m : ℕ}

theorem ordDet_of_strictMono (k : ℝ → ℝ → ℝ) {X Y : Fin n → ℝ} (hX : StrictMono X)
    (hY : StrictMono Y) :
    ordDet k X Y = ENNReal.ofReal (Matrix.of fun i j => k (X i) (Y j)).det :=
  ite_eq_left ⟨hX, hY⟩

theorem ordDet_eq_zero (k : ℝ → ℝ → ℝ) {X Y : Fin n → ℝ}
    (h : ¬ (StrictMono X ∧ StrictMono Y)) : ordDet k X Y = 0 := ite_eq_right h

theorem measurable_ordDet {k : ℝ → ℝ → ℝ} (hk : Measurable fun p : ℝ × ℝ => k p.1 p.2) :
    Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) => ordDet k p.1 p.2 := by
  classical
  refine Measurable.ite ?_ ?_ measurable_const
  · exact ((measurableSet_strictMono n).preimage measurable_fst).inter
      ((measurableSet_strictMono n).preimage measurable_snd)
  · simp only [Matrix.det_apply, Matrix.of_apply]
    refine (Finset.measurable_sum _ fun σ _ => ?_).ennreal_ofReal
    refine (Finset.measurable_prod _ fun i _ => ?_).const_smul _
    exact hk.comp (f := fun p : (Fin n → ℝ) × (Fin n → ℝ) => (p.1 (σ i), p.2 i)) (by fun_prop)

theorem measurable_pathRows (X Y : Fin n → ℝ) (j : Fin (m + 2)) :
    Measurable fun ζ : Fin m → Fin n → ℝ => pathRows X Y ζ j := by
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [pathRows, Fin.cons_zero]; fun_prop
  · simp only [pathRows, Fin.cons_succ]
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Fin.snoc_last]; fun_prop
    · simp only [Fin.snoc_castSucc]; fun_prop

/-- **Measurability** of the product of determinants. -/
theorem measurable_pathDensity {k : Fin (m + 1) → ℝ → ℝ → ℝ}
    (hk : ∀ j, Measurable fun p : ℝ × ℝ => k j p.1 p.2) (X Y : Fin n → ℝ) :
    Measurable (pathDensity k X Y) :=
  Finset.measurable_prod _ fun j _ => (measurable_ordDet (hk j)).comp
    ((measurable_pathRows X Y j.castSucc).prodMk (measurable_pathRows X Y j.succ))

theorem pathRows_inf (X Y U V : Fin n → ℝ) (ζ η : Fin m → Fin n → ℝ) (j : Fin (m + 2)) :
    pathRows (X ⊓ U) (Y ⊓ V) (ζ ⊓ η) j = pathRows X Y ζ j ⊓ pathRows U V η j := by
  refine Fin.cases rfl (fun j => ?_) j
  simp only [pathRows, Fin.cons_succ]
  refine Fin.lastCases (by simp) (fun j => by simp) j

theorem pathRows_sup (X Y U V : Fin n → ℝ) (ζ η : Fin m → Fin n → ℝ) (j : Fin (m + 2)) :
    pathRows (X ⊔ U) (Y ⊔ V) (ζ ⊔ η) j = pathRows X Y ζ j ⊔ pathRows U V η j := by
  refine Fin.cases rfl (fun j => ?_) j
  simp only [pathRows, Fin.cons_succ]
  refine Fin.lastCases (by simp) (fun j => by simp) j

/-- **Joint log-supermodularity** of the product of determinants in the interior rows and the two
end rows. With equal end rows this is the hypothesis of the FKG inequality; with ordered end rows
it is the hypothesis of Holley's inequality. -/
theorem pathDensity_mul_le {k : Fin (m + 1) → ℝ → ℝ → ℝ} (hk : ∀ j, StrictTotPos (k j))
    (X Y U V : Fin n → ℝ) (ζ η : Fin m → Fin n → ℝ) :
    pathDensity k X Y ζ * pathDensity k U V η ≤
      pathDensity k (X ⊓ U) (Y ⊓ V) (ζ ⊓ η) * pathDensity k (X ⊔ U) (Y ⊔ V) (ζ ⊔ η) := by
  simp only [pathDensity, ← Finset.prod_mul_distrib, pathRows_inf, pathRows_sup]
  exact Finset.prod_le_prod fun j _ => (hk j).ofReal_det_mul_le _ _ _ _

/-- The Andreief identity on increasing lists, in terms of `ordDet`. -/
theorem lintegral_ordDet_mul_ordDet {k₁ k₂ : ℝ → ℝ → ℝ} (h₁ : StrictTotPos k₁)
    (h₂ : StrictTotPos k₂) (b₁ : GaussianBounded k₁) (b₂ : GaussianBounded k₂)
    (X Y : Fin n → ℝ) :
    ∫⁻ Z, ordDet k₁ X Z * ordDet k₂ Z Y = ordDet (kernelComp k₁ k₂) X Y := by
  by_cases h : StrictMono X ∧ StrictMono Y
  · obtain ⟨hX, hY⟩ := h
    set S : Set (Fin n → ℝ) := {Z | StrictMono Z} with hS
    have hSm : MeasurableSet S := measurableSet_strictMono n
    have hi : ∀ i j, Integrable fun z => k₁ (X i) z * k₂ z (Y j) := fun i j =>
      b₁.integrable_mul b₂ _ _
    have e1 : (fun Z => ordDet k₁ X Z * ordDet k₂ Z Y) = S.indicator fun Z =>
        ENNReal.ofReal ((Matrix.of fun i j => k₁ (X i) (Z j)).det *
          (Matrix.of fun i j => k₂ (Z i) (Y j)).det) := by
      funext Z
      by_cases hZ : StrictMono Z
      · rw [indicator_of_mem (show Z ∈ S from hZ), ordDet_of_strictMono _ hX hZ,
          ordDet_of_strictMono _ hZ hY, ENNReal.ofReal_mul (h₁ n _ _ hX hZ).le]
      · rw [indicator_of_notMem (show Z ∉ S from hZ), ordDet_eq_zero _ fun h => hZ h.2, zero_mul]
    rw [e1, lintegral_indicator hSm, ordDet_of_strictMono _ hX hY]
    have h3 := det_integral_eq_setIntegral volume hi
    change _ = ENNReal.ofReal (Matrix.of fun i j => ∫ z, k₁ (X i) z * k₂ z (Y j)).det
    rw [h3]
    refine (ofReal_integral_eq_lintegral_ofReal
      (integrable_det_mul_det_kernel volume hi).integrableOn ?_).symm
    exact (ae_restrict_mem hSm).mono fun Z hZ =>
      (mul_pos (h₁ n _ _ hX hZ) (h₂ n _ _ hZ hY)).le
  · rw [ordDet_eq_zero _ h]
    refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun Z => ?_)
    change ordDet k₁ X Z * ordDet k₂ Z Y = 0
    by_cases hX : StrictMono X
    · rw [ordDet_eq_zero k₂ fun h' => h ⟨hX, h'.2⟩, mul_zero]
    · rw [ordDet_eq_zero k₁ fun h' => hX h'.1, zero_mul]

theorem pathKernel_spec : ∀ {m : ℕ} {k : Fin (m + 1) → ℝ → ℝ → ℝ}, (∀ j, StrictTotPos (k j)) →
    (∀ j, GaussianBounded (k j)) → StrictTotPos (pathKernel k) ∧ GaussianBounded (pathKernel k)
  | 0, _, h, b => ⟨h 0, b 0⟩
  | m + 1, k, h, b => by
    obtain ⟨h1, h2⟩ := pathKernel_spec (m := m) (k := Fin.tail k) (fun j => h j.succ)
      fun j => b j.succ
    exact ⟨(h 0).kernelComp h1 (b 0) h2, (b 0).kernelComp h2⟩

/-- **The total mass** of the product of determinants is the determinant of the composed
kernel. -/
theorem lintegral_pathDensity : ∀ {m : ℕ} {k : Fin (m + 1) → ℝ → ℝ → ℝ},
    (∀ j, StrictTotPos (k j)) → (∀ j, GaussianBounded (k j)) → ∀ X Y : Fin n → ℝ,
    ∫⁻ ζ, pathDensity k X Y ζ = ordDet (pathKernel k) X Y
  | 0, k, _, _, X, Y => by
    have : ∀ ζ : Fin 0 → Fin n → ℝ, pathDensity k X Y ζ = ordDet (k 0) X Y := fun ζ => by
      simp only [pathDensity, Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      rfl
    simp only [this, lintegral_const]
    rw [show (volume : Measure (Fin 0 → Fin n → ℝ)) = Measure.dirac isEmptyElim from
      Measure.pi_of_empty _ _]
    simp [pathKernel]
  | m + 1, k, h, b, X, Y => by
    obtain ⟨h1, h2⟩ := pathKernel_spec (m := m) (k := Fin.tail k) (fun j => h j.succ)
      fun j => b j.succ
    have hm := measurable_pathDensity (fun j => (b j).1.measurable) X Y
    have hm' (Z : Fin n → ℝ) := measurable_pathDensity (m := m) (k := Fin.tail k)
      (fun j => (b j.succ).1.measurable) Z Y
    have hcons (Z : Fin n → ℝ) (ζ : Fin m → Fin n → ℝ) :
        pathDensity k X Y (Fin.cons Z ζ : Fin (m + 1) → Fin n → ℝ) =
          ordDet (k 0) X Z * pathDensity (Fin.tail k) Z Y ζ := by
      have e : pathRows X Y (Fin.cons Z ζ : Fin (m + 1) → Fin n → ℝ) =
          Fin.cons X (pathRows Z Y ζ) := by
        rw [pathRows, pathRows, ← Fin.cons_snoc_eq_snoc_cons]
      rw [pathDensity, Fin.prod_univ_succ, e]
      rfl
    have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => Fin n → ℝ) 0).symm
    rw [← mp.lintegral_comp hm, Measure.volume_eq_prod,
      lintegral_prod (fun z => pathDensity k X Y ((MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (m + 1) => Fin n → ℝ) 0).symm z)) (hm.comp mp.measurable).aemeasurable]
    have hc (Z : Fin n → ℝ) (ζ : Fin m → Fin n → ℝ) :
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin n → ℝ) 0).symm (Z, ζ) =
          Fin.cons Z ζ := by
      simp [MeasurableEquiv.piFinSuccAbove]
    calc _ = ∫⁻ Z, ∫⁻ ζ, ordDet (k 0) X Z * pathDensity (Fin.tail k) Z Y ζ := by
          refine lintegral_congr fun Z => lintegral_congr fun ζ => ?_
          rw [hc, hcons]
      _ = ∫⁻ Z, ordDet (k 0) X Z * ordDet (pathKernel (Fin.tail k)) Z Y := by
          refine lintegral_congr fun Z => ?_
          rw [lintegral_const_mul _ (hm' Z),
            lintegral_pathDensity (k := Fin.tail k) (fun j => h j.succ) (fun j => b j.succ)]
      _ = _ := lintegral_ordDet_mul_ordDet (h 0) h1 (b 0) h2 X Y

/-- **Finite mass.** -/
theorem isFiniteMeasure_pathDensity {k : Fin (m + 1) → ℝ → ℝ → ℝ} (h : ∀ j, StrictTotPos (k j))
    (b : ∀ j, GaussianBounded (k j)) (X Y : Fin n → ℝ) :
    IsFiniteMeasure (volume.withDensity (pathDensity k X Y)) := by
  refine isFiniteMeasure_withDensity ?_
  rw [lintegral_pathDensity h b]
  by_cases hXY : StrictMono X ∧ StrictMono Y
  · rw [ordDet_of_strictMono _ hXY.1 hXY.2]; exact ENNReal.ofReal_ne_top
  · rw [ordDet_eq_zero _ hXY]; exact ENNReal.zero_ne_top

/-- **Positive mass** when the two end rows are increasing. -/
theorem lintegral_pathDensity_pos {k : Fin (m + 1) → ℝ → ℝ → ℝ} (h : ∀ j, StrictTotPos (k j))
    (b : ∀ j, GaussianBounded (k j)) {X Y : Fin n → ℝ} (hX : StrictMono X) (hY : StrictMono Y) :
    0 < ∫⁻ ζ, pathDensity k X Y ζ := by
  rw [lintegral_pathDensity h b, ordDet_of_strictMono _ hX hY]
  exact ENNReal.ofReal_pos.2 ((pathKernel_spec h b).1 n X Y hX hY)

/-- The four functions theorem on finite powers of a lattice on which it holds. -/
theorem FourFunctions.pi_fin {α : Type*} [Lattice α] [MeasurableSpace α] {ν : Measure α}
    [SigmaFinite ν] (hν : FourFunctions ν) : ∀ m : ℕ, FourFunctions (Measure.pi fun _ : Fin m => ν)
  | 0 => by
    intro f₁ f₂ f₃ f₄ h₁ h₂ h₃ h₄ h
    rw [Measure.pi_of_empty _ isEmptyElim, lintegral_dirac' _ h₁, lintegral_dirac' _ h₂,
      lintegral_dirac' _ h₃, lintegral_dirac' _ h₄]
    simpa using h isEmptyElim isEmptyElim
  | m + 1 => by
    refine (hν.prod (pi_fin hν m)).of_equiv
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) 0).symm
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) 0).symm ?_ ?_ <;>
    · intro x y
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp [MeasurableEquiv.piFinSuccAbove]

/-- The four functions theorem on arrays of real numbers. -/
theorem fourFunctions_array (n m : ℕ) :
    FourFunctions (volume : Measure (Fin m → Fin n → ℝ)) :=
  (fourFunctions_pi fun _ : Fin n => (volume : Measure ℝ)).pi_fin m

/-- **FKG for ordered arrays**: all hypotheses of `FourFunctions.fkg` hold for the product of
determinants. -/
theorem pathDensity_fkg {k : Fin (m + 1) → ℝ → ℝ → ℝ} (h : ∀ j, StrictTotPos (k j))
    (b : ∀ j, GaussianBounded (k j)) (X Y : Fin n → ℝ) {g g' : (Fin m → Fin n → ℝ) → ℝ}
    (hg : Measurable g) (hg' : Measurable g') (hgm : Monotone g) (hgm' : Monotone g')
    (h1 : Integrable g (volume.withDensity (pathDensity k X Y)))
    (h2 : Integrable g' (volume.withDensity (pathDensity k X Y)))
    (h12 : Integrable (g * g') (volume.withDensity (pathDensity k X Y))) :
    (∫ ζ, g ζ ∂(volume.withDensity (pathDensity k X Y))) *
        ∫ ζ, g' ζ ∂(volume.withDensity (pathDensity k X Y)) ≤
      (volume.withDensity (pathDensity k X Y)).real univ *
        ∫ ζ, g ζ * g' ζ ∂(volume.withDensity (pathDensity k X Y)) := by
  have := isFiniteMeasure_pathDensity h b X Y
  refine (fourFunctions_array n m).fkg (measurable_pathDensity (fun j => (b j).1.measurable) X Y)
    hg hg' hgm hgm' (fun ζ η => ?_) h1 h2 h12
  simpa using pathDensity_mul_le h X Y X Y ζ η

end

end SGF
