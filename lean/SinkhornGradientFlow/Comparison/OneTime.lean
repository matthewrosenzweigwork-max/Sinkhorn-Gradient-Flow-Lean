module
public import SinkhornGradientFlow.Comparison.Rows
import SinkhornGradientFlow.Determinants.Supermodular
import Mathlib.Tactic

/-! # Ordered ensembles at one time

Appendix A.2 (`sc:bridge`) of the manuscript, lines 11255–11360. The density at a time `τ` of ordered paths is
`det k₁(X, Z) det k₂(Z, Y)`. The insertion of one entry into each endpoint list changes the average of
`exp (∑ u(z_i))`, `0 ≤ u ≤ U` increasing, by a factor in `[1, e^U]`; this replaces the bound `0 ≤ F ≤ 1` on the
counting function and the integration by parts. -/

public section
open MeasureTheory Set
open scoped ENNReal

namespace SGF
variable {k₁ k₂ : ℝ → ℝ → ℝ} {n : ℕ}

/-- `det k₁(X, Z) det k₂(Z, Y)` -/
@[expose] noncomputable def oneDensity (k₁ k₂ : ℝ → ℝ → ℝ) {n : ℕ} (X Y Z : Fin n → ℝ) : ℝ≥0∞ :=
  ordDet k₁ X Z * ordDet k₂ Z Y

/-- the integral of `f` against the density -/
@[expose] noncomputable def oneMass (k₁ k₂ : ℝ → ℝ → ℝ) {n : ℕ} (X Y : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ Z, f Z * oneDensity k₁ k₂ X Y Z

/-- `∏ w(z_i)` -/
@[expose] noncomputable def prodWeight (w : ℝ → ℝ≥0∞) {n : ℕ} (Z : Fin n → ℝ) : ℝ≥0∞ := ∏ i, w (Z i)

theorem ordDet_flip (k : ℝ → ℝ → ℝ) (X Y : Fin n → ℝ) : ordDet (fun x y => k y x) X Y = ordDet k Y X := by
  by_cases h : StrictMono X ∧ StrictMono Y
  · rw [ordDet_of_strictMono _ h.1 h.2, ordDet_of_strictMono _ h.2 h.1, ← Matrix.det_transpose]; rfl
  · rw [ordDet_eq_zero _ h, ordDet_eq_zero _ fun h' => h h'.symm]

theorem holley_volume {φ ψ h : (Fin n → ℝ) → ℝ≥0∞} (hφ : Measurable φ) (hψ : Measurable ψ) (hh : Measurable h)
    (hmono : Monotone h) (H : ∀ x y, φ x * ψ y ≤ φ (x ⊓ y) * ψ (x ⊔ y)) :
    (∫⁻ x, h x * φ x) * ∫⁻ x, ψ x ≤ (∫⁻ x, φ x) * ∫⁻ x, h x * ψ x :=
  (fourFunctions_pi_fin (n := n) fun _ => (volume : Measure ℝ)).holley_lintegral hφ hψ hh hmono H

section
variable (m₁ : Measurable fun p : ℝ × ℝ => k₁ p.1 p.2) (m₂ : Measurable fun p : ℝ × ℝ => k₂ p.1 p.2)
include m₁ m₂

theorem measurable_oneDensity (X Y : Fin n → ℝ) : Measurable (oneDensity k₁ k₂ X Y) :=
  ((measurable_ordDet m₁).comp (measurable_const.prodMk measurable_id)).mul
    ((measurable_ordDet m₂).comp (measurable_id.prodMk measurable_const))

omit m₁ m₂ in
theorem measurable_prodWeight {w : ℝ → ℝ≥0∞} (hw : Measurable w) : Measurable (prodWeight w : (Fin n → ℝ) → ℝ≥0∞) :=
  Finset.measurable_fun_prod _ fun i _ => hw.comp (measurable_pi_apply i)

omit m₁ m₂ in
theorem monotone_prodWeight {w : ℝ → ℝ≥0∞} (hw : Monotone w) : Monotone (prodWeight w : (Fin n → ℝ) → ℝ≥0∞) :=
  fun _ _ h => Finset.prod_le_prod fun i _ => hw (h i)

/-- integration over `l + 1` points with the last one apart -/
theorem oneMass_snoc (X Y : Fin (n + 1) → ℝ) {f : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    oneMass k₁ k₂ X Y f = ∫⁻ Z : Fin n → ℝ, ∫⁻ ζ : ℝ, f (Fin.snoc Z ζ) * oneDensity k₁ k₂ X Y (Fin.snoc Z ζ) := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm
  have hm : Measurable fun Z => f Z * oneDensity k₁ k₂ X Y Z := hf.mul (measurable_oneDensity m₁ m₂ X Y)
  rw [oneMass, ← h.lintegral_comp hm, Measure.volume_eq_prod]
  refine (lintegral_prod_symm _ (hm.comp h.measurable).aemeasurable).trans ?_
  refine lintegral_congr fun Z => lintegral_congr fun ζ => ?_
  have : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm (ζ, Z) = Fin.snoc Z ζ := by
    exact Fin.insertNth_last' (β := ℝ) ζ Z
  simp only [Function.comp, this]

/-- integration over `l + 1` points with the first one apart -/
theorem oneMass_cons (X Y : Fin (n + 1) → ℝ) {f : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    oneMass k₁ k₂ X Y f = ∫⁻ Z : Fin n → ℝ, ∫⁻ ζ : ℝ, f (Fin.cons ζ Z) * oneDensity k₁ k₂ X Y (Fin.cons ζ Z) := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  have hm : Measurable fun Z => f Z * oneDensity k₁ k₂ X Y Z := hf.mul (measurable_oneDensity m₁ m₂ X Y)
  rw [oneMass, ← h.lintegral_comp hm, Measure.volume_eq_prod]
  refine (lintegral_prod_symm _ (hm.comp h.measurable).aemeasurable).trans ?_
  refine lintegral_congr fun Z => lintegral_congr fun ζ => ?_
  have : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (ζ, Z) = Fin.cons ζ Z := by
    exact Fin.insertNth_zero' (β := ℝ) ζ Z
  simp only [Function.comp, this]

omit m₁ m₂ in
theorem measurable_snoc : Measurable fun p : (Fin n → ℝ) × ℝ => (Fin.snoc p.1 p.2 : Fin (n + 1) → ℝ) :=
  measurable_pi_iff.2 fun i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using measurable_snd
    · simp only [Fin.snoc_castSucc, Fin.cons_succ]; exact (measurable_pi_apply i).comp measurable_fst

omit m₁ m₂ in
theorem measurable_cons : Measurable fun p : (Fin n → ℝ) × ℝ => (Fin.cons p.2 p.1 : Fin (n + 1) → ℝ) :=
  measurable_pi_iff.2 fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using measurable_snd
    · simp only [Fin.snoc_castSucc, Fin.cons_succ]; exact (measurable_pi_apply i).comp measurable_fst

variable (h₁ : StrictTotPos k₁) (h₂ : StrictTotPos k₂)
include h₁ h₂

/-- the averages of increasing functions increase with the endpoints -/
theorem oneMass_mono_endpoints {X Y X' Y' : Fin n → ℝ} (hX : X ≤ X') (hY : Y ≤ Y') {h : (Fin n → ℝ) → ℝ≥0∞}
    (hh : Measurable h) (hm : Monotone h) :
    oneMass k₁ k₂ X Y h * oneMass k₁ k₂ X' Y' (fun _ => 1) ≤
      oneMass k₁ k₂ X Y (fun _ => 1) * oneMass k₁ k₂ X' Y' h := by
  simp only [oneMass, one_mul]
  refine holley_volume
    (measurable_oneDensity m₁ m₂ X Y) (measurable_oneDensity m₁ m₂ X' Y') hh hm fun Z W => ?_
  have e1 := h₁.ofReal_det_mul_le X Z X' W
  have e2 := h₂.ofReal_det_mul_le Z Y W Y'
  rw [inf_eq_left.2 hX, sup_eq_right.2 hX] at e1
  rw [inf_eq_left.2 hY, sup_eq_right.2 hY] at e2
  have := mul_le_mul' e1 e2
  calc oneDensity k₁ k₂ X Y Z * oneDensity k₁ k₂ X' Y' W
      = (ordDet k₁ X Z * ordDet k₁ X' W) * (ordDet k₂ Z Y * ordDet k₂ W Y') := by simp only [oneDensity]; ring
    _ ≤ (ordDet k₁ X (Z ⊓ W) * ordDet k₁ X' (Z ⊔ W)) * (ordDet k₂ (Z ⊓ W) Y * ordDet k₂ (Z ⊔ W) Y') := this
    _ = _ := by simp only [oneDensity]; ring

/-- **insertion, upper bound**: `Ẽ e^{∑u} ≤ e^U E e^{∑u}` for increasing `u ≤ U` -/
theorem oneMass_insert_le {X Y : Fin n → ℝ} {X' Y' : Fin (n + 1) → ℝ} (hX : ∀ i : Fin n, X' i.castSucc ≤ X i)
    (hY : ∀ i : Fin n, Y' i.castSucc ≤ Y i) {w : ℝ → ℝ≥0∞} (hw : Measurable w) (hm : Monotone w) {U : ℝ≥0∞}
    (hU : ∀ x, w x ≤ U) :
    oneMass k₁ k₂ X' Y' (prodWeight w) * oneMass k₁ k₂ X Y (fun _ => 1) ≤
      U * (oneMass k₁ k₂ X' Y' (fun _ => 1) * oneMass k₁ k₂ X Y (prodWeight w)) := by
  have hφ := measurable_oneDensity m₁ m₂ X Y
  have hφ' : Measurable fun p : (Fin n → ℝ) × ℝ => oneDensity k₁ k₂ X' Y' (Fin.snoc p.1 p.2) :=
    (measurable_oneDensity m₁ m₂ X' Y').comp measurable_snoc
  have hs (Z : Fin n → ℝ) : Measurable fun ζ : ℝ => oneDensity k₁ k₂ X' Y' (Fin.snoc Z ζ) := hφ'.comp measurable_prodMk_left
  have hψ : Measurable fun Z : Fin n → ℝ => ∫⁻ ζ : ℝ, oneDensity k₁ k₂ X' Y' (Fin.snoc Z ζ) := hφ'.lintegral_prod_right'
  have h3 := holley_volume hψ hφ
    (measurable_prodWeight hw) (monotone_prodWeight hm) fun Z W => by
      rw [← lintegral_mul_const _ (hs _), ← lintegral_mul_const _ (hs _)]
      refine lintegral_mono fun ζ => ?_
      have e1 := h₁.flip.ordDet_snoc_mul_le hX Z W ζ
      have e2 := h₂.ordDet_snoc_mul_le hY Z W ζ
      simp only [ordDet_flip] at e1
      have := mul_le_mul' e1 e2
      calc oneDensity k₁ k₂ X' Y' (Fin.snoc Z ζ) * oneDensity k₁ k₂ X Y W
          = (ordDet k₁ X' (Fin.snoc Z ζ) * ordDet k₁ X W) * (ordDet k₂ (Fin.snoc Z ζ) Y' * ordDet k₂ W Y) := by
            simp only [oneDensity]; ring
        _ ≤ _ := this
        _ = _ := by simp only [oneDensity]; ring
  have e0 : oneMass k₁ k₂ X' Y' (fun _ => 1) = ∫⁻ Z : Fin n → ℝ, ∫⁻ ζ : ℝ, oneDensity k₁ k₂ X' Y' (Fin.snoc Z ζ) := by
    rw [oneMass_snoc m₁ m₂ X' Y' measurable_const]; simp only [one_mul]
  have hwψ : Measurable fun Z : Fin n → ℝ => prodWeight w Z * ∫⁻ ζ : ℝ, oneDensity k₁ k₂ X' Y' (Fin.snoc Z ζ) :=
    (measurable_prodWeight hw).mul hψ
  have e1 : oneMass k₁ k₂ X' Y' (prodWeight w) ≤
      U * ∫⁻ Z : Fin n → ℝ, prodWeight w Z * ∫⁻ ζ : ℝ, oneDensity k₁ k₂ X' Y' (Fin.snoc Z ζ) := by
    rw [oneMass_snoc m₁ m₂ X' Y' (measurable_prodWeight hw), ← lintegral_const_mul _ hwψ]
    refine lintegral_mono fun Z => ?_
    simp only
    rw [← lintegral_const_mul _ (hs Z), ← lintegral_const_mul _ ((hs Z).const_mul _)]
    refine lintegral_mono fun ζ => ?_
    have : prodWeight w (Fin.snoc Z ζ : Fin (n + 1) → ℝ) = prodWeight w Z * w ζ := by
      simp [prodWeight, Fin.prod_univ_castSucc]
    simp only
    rw [this]
    calc prodWeight w Z * w ζ * _ ≤ prodWeight w Z * U * _ := by gcongr; exact hU ζ
      _ = _ := by ring
  simp only [oneMass, one_mul] at h3 e0 e1 ⊢
  calc _ ≤ _ := mul_le_mul_left e1 _
    _ = U * ((∫⁻ Z : Fin n → ℝ, prodWeight w Z * ∫⁻ ζ : ℝ, oneDensity k₁ k₂ X' Y' (Fin.snoc Z ζ)) *
          ∫⁻ Z, oneDensity k₁ k₂ X Y Z) := by ring
    _ ≤ _ := by rw [e0]; exact mul_le_mul_right h3 U

/-- **insertion, lower bound**: `E e^{∑u} ≤ Ẽ e^{∑u}` for increasing `u ≥ 0` -/
theorem oneMass_le_insert {X Y : Fin n → ℝ} {X' Y' : Fin (n + 1) → ℝ} (hX : ∀ i : Fin n, X i ≤ X' i.succ)
    (hY : ∀ i : Fin n, Y i ≤ Y' i.succ) {w : ℝ → ℝ≥0∞} (hw : Measurable w) (hm : Monotone w)
    (h1 : ∀ x, 1 ≤ w x) :
    oneMass k₁ k₂ X Y (prodWeight w) * oneMass k₁ k₂ X' Y' (fun _ => 1) ≤
      oneMass k₁ k₂ X Y (fun _ => 1) * oneMass k₁ k₂ X' Y' (prodWeight w) := by
  have hφ := measurable_oneDensity m₁ m₂ X Y
  have hφ' : Measurable fun p : (Fin n → ℝ) × ℝ => oneDensity k₁ k₂ X' Y' (Fin.cons p.2 p.1) :=
    (measurable_oneDensity m₁ m₂ X' Y').comp measurable_cons
  have hs (Z : Fin n → ℝ) : Measurable fun ζ : ℝ => oneDensity k₁ k₂ X' Y' (Fin.cons ζ Z) := hφ'.comp measurable_prodMk_left
  have hψ : Measurable fun Z : Fin n → ℝ => ∫⁻ ζ : ℝ, oneDensity k₁ k₂ X' Y' (Fin.cons ζ Z) := hφ'.lintegral_prod_right'
  have h3 := holley_volume hφ hψ
    (measurable_prodWeight hw) (monotone_prodWeight hm) fun W Z => by
      rw [← lintegral_const_mul _ (hs _), ← lintegral_const_mul _ (hs _)]
      refine lintegral_mono fun ζ => ?_
      have e1 := h₁.flip.ordDet_cons_mul_le hX Z W ζ
      have e2 := h₂.ordDet_cons_mul_le hY Z W ζ
      simp only [ordDet_flip] at e1
      have := mul_le_mul' e1 e2
      calc oneDensity k₁ k₂ X Y W * oneDensity k₁ k₂ X' Y' (Fin.cons ζ Z)
          = (ordDet k₁ X W * ordDet k₁ X' (Fin.cons ζ Z)) * (ordDet k₂ W Y * ordDet k₂ (Fin.cons ζ Z) Y') := by
            simp only [oneDensity]; ring
        _ ≤ _ := this
        _ = _ := by simp only [oneDensity]; ring
  have e0 : oneMass k₁ k₂ X' Y' (fun _ => 1) = ∫⁻ Z : Fin n → ℝ, ∫⁻ ζ : ℝ, oneDensity k₁ k₂ X' Y' (Fin.cons ζ Z) := by
    rw [oneMass_cons m₁ m₂ X' Y' measurable_const]; simp only [one_mul]
  have e1 : (∫⁻ Z : Fin n → ℝ, prodWeight w Z * ∫⁻ ζ : ℝ, oneDensity k₁ k₂ X' Y' (Fin.cons ζ Z)) ≤
      oneMass k₁ k₂ X' Y' (prodWeight w) := by
    rw [oneMass_cons m₁ m₂ X' Y' (measurable_prodWeight hw)]
    refine lintegral_mono fun Z => ?_
    simp only
    rw [← lintegral_const_mul _ (hs Z)]
    refine lintegral_mono fun ζ => ?_
    have : prodWeight w (Fin.cons ζ Z : Fin (n + 1) → ℝ) = w ζ * prodWeight w Z := by
      simp [prodWeight, Fin.prod_univ_succ]
    simp only
    rw [this]
    exact mul_le_mul_left (le_mul_of_one_le_left zero_le (h1 ζ)) _
  simp only [oneMass, one_mul] at h3 e0 e1 ⊢
  rw [e0]
  exact h3.trans (mul_le_mul_right e1 _)

end
end SGF
