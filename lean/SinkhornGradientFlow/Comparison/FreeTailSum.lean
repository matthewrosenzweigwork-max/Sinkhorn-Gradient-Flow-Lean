module
public import SinkhornGradientFlow.Comparison.FreeTail
import Mathlib.Tactic

/-! # Tails of ordered free bridges, both sides

Appendix A.2 (`sc:bridge`) of the manuscript: the expectation of `∑ e^{(|z_i| - L - 1)₊² / 2}` for the free bridges at
one time. The lower tail follows from the upper one by reflection. -/

public section
open MeasureTheory Set
open scoped ENNReal

namespace SGF
variable {n : ℕ}

/-- `(-x_n, …, -x_1)` -/
@[expose] def flipNeg (X : Fin n → ℝ) : Fin n → ℝ := fun i => -X i.rev

theorem flipNeg_flipNeg (X : Fin n → ℝ) : flipNeg (flipNeg X) = X := by
  funext i; simp [flipNeg]

theorem flipNeg_strictMono {X : Fin n → ℝ} (h : StrictMono X) : StrictMono (flipNeg X) := fun i j hij =>
  neg_lt_neg (h (Fin.rev_lt_rev.2 hij))

theorem ordDet_heat_flipNeg (t : ℝ) (X Y : Fin n → ℝ) :
    ordDet (heatPair t) (flipNeg X) (flipNeg Y) = ordDet (heatPair t) X Y := by
  by_cases h : StrictMono X ∧ StrictMono Y
  · rw [ordDet_of_strictMono _ h.1 h.2, ordDet_of_strictMono _ (flipNeg_strictMono h.1) (flipNeg_strictMono h.2)]
    congr 1
    have e : (Matrix.of fun i j => heatPair t (flipNeg X i) (flipNeg Y j)) =
        (Matrix.of fun i j => heatPair t (X i) (Y j)).submatrix Fin.revPerm Fin.revPerm := by
      ext i j
      simp only [Matrix.of_apply, Matrix.submatrix_apply, Fin.revPerm_apply, flipNeg, heatPair, heatKernel]
      congr 3; ring
    rw [e, Matrix.det_submatrix_equiv_self]
  · rw [ordDet_eq_zero _ h, ordDet_eq_zero _ fun h' => h ⟨?_, ?_⟩]
    · simpa [flipNeg_flipNeg] using flipNeg_strictMono h'.1
    · simpa [flipNeg_flipNeg] using flipNeg_strictMono h'.2

theorem measurePreserving_flipNeg : MeasurePreserving (flipNeg : (Fin n → ℝ) → Fin n → ℝ) := by
  have h1 := volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) Fin.revPerm
  have h2 : MeasurePreserving (fun X : Fin n → ℝ => fun i => -X i) :=
    volume_preserving_pi fun _ => Measure.measurePreserving_neg volume
  have h3 := h2.comp h1
  convert h3 using 1
  funext X i
  simp only [Function.comp, flipNeg]
  have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => ℝ) Fin.revPerm X i.rev
  simp only [Fin.revPerm_apply, Fin.rev_rev] at this
  rw [this]

/-- `∑ e^{(|z_i| - a)₊² / 2}` -/
@[expose] noncomputable def tailSum (a : ℝ) (Z : Fin n → ℝ) : ℝ := ∑ i, tailFun a |Z i|

theorem one_le_tailFun (a u : ℝ) : 1 ≤ tailFun a u := Real.one_le_exp (by positivity)

theorem continuous_tailSum (a : ℝ) : Continuous (tailSum a : (Fin n → ℝ) → ℝ) :=
  continuous_finsetSum _ fun i _ => (continuous_tailFun a).comp (continuous_apply i).abs

theorem tailFun_le_tailSum (a : ℝ) (Z : Fin n → ℝ) (i : Fin n) : tailFun a |Z i| ≤ tailSum a Z :=
  Finset.single_le_sum (f := fun i => tailFun a |Z i|) (fun j _ => zero_le_one.trans (one_le_tailFun a _)) (Finset.mem_univ i)

theorem tailSum_nonneg (a : ℝ) (Z : Fin n → ℝ) : 0 ≤ tailSum a Z :=
  Finset.sum_nonneg fun j _ => zero_le_one.trans (one_le_tailFun a _)

/-- **tail estimate for the free bridges** -/
theorem oneMass_tailSum_le {t : ℝ} (h0 : 0 < t) (h1 : t < 1) {L : ℝ} {N : ℕ} (hN : n ≤ N) {X Y : Fin n → ℝ}
    (hX : StrictMono X) (hY : StrictMono Y) (hXL : ∀ i, |X i| ≤ L) (hYL : ∀ i, |Y i| ≤ L) :
    oneMass (heatPair (1 - t)) (heatPair t) X Y (fun Z => ENNReal.ofReal (tailSum (L + 1) Z)) ≤
      ENNReal.ofReal (4 * Real.exp 1 * (N : ℝ) ^ (2 * N + 1)) * ordDet (heatPair 1) X Y := by
  cases n with
  | zero => simp [oneMass, tailSum]
  | succ m =>
    have h1' : 0 < 1 - t := sub_pos.2 h1
    have m₁ := measurable_heatPair h1'
    have m₂ := measurable_heatPair h0
    set K := ENNReal.ofReal (2 * Real.exp 1 * (N : ℝ) ^ (2 * N)) with hK
    have hup := oneMass_last_le h0 h1 (L := L) (Nat.lt_of_succ_le hN) hX hY (fun i => (le_abs_self _).trans (hXL i))
      fun i => (le_abs_self _).trans (hYL i)
    have hlo0 := oneMass_last_le h0 h1 (L := L) (Nat.lt_of_succ_le hN) (flipNeg_strictMono hX) (flipNeg_strictMono hY)
      (fun i => (neg_le_abs _).trans (hXL _)) fun i => (neg_le_abs _).trans (hYL _)
    rw [ordDet_heat_flipNeg] at hlo0
    have hg : Measurable fun u => ENNReal.ofReal (tailFun (L + 1) u) := (continuous_tailFun _).measurable.ennreal_ofReal
    have hlo : oneMass (heatPair (1 - t)) (heatPair t) X Y (fun Z => ENNReal.ofReal (tailFun (L + 1) (-Z 0))) ≤
        K * ordDet (heatPair 1) X Y := by
      refine le_of_eq_of_le ?_ hlo0
      have hm : Measurable fun Z : Fin (m + 1) → ℝ => ENNReal.ofReal (tailFun (L + 1) (Z (Fin.last m))) *
          oneDensity (heatPair (1 - t)) (heatPair t) (flipNeg X) (flipNeg Y) Z :=
        (hg.comp (measurable_pi_apply _)).mul (measurable_oneDensity m₁ m₂ _ _)
      rw [oneMass, oneMass, ← (measurePreserving_flipNeg (n := m + 1)).lintegral_comp hm]
      refine lintegral_congr fun Z => ?_
      simp only [oneDensity, ordDet_heat_flipNeg, flipNeg, Fin.rev_last]
    have hpt (Z : Fin (m + 1) → ℝ) : ENNReal.ofReal (tailSum (L + 1) Z) * oneDensity (heatPair (1 - t)) (heatPair t) X Y Z ≤
        N * (ENNReal.ofReal (tailFun (L + 1) (Z (Fin.last m))) * oneDensity (heatPair (1 - t)) (heatPair t) X Y Z +
          ENNReal.ofReal (tailFun (L + 1) (-Z 0)) * oneDensity (heatPair (1 - t)) (heatPair t) X Y Z) := by
      by_cases hZ : StrictMono Z
      · rw [← add_mul, ← mul_assoc]
        gcongr
        have hp (u : ℝ) : 0 ≤ tailFun (L + 1) u := zero_le_one.trans (one_le_tailFun _ _)
        rw [← ENNReal.ofReal_add (hp _) (hp _), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hi (i : Fin (m + 1)) : tailFun (L + 1) |Z i| ≤ tailFun (L + 1) (Z (Fin.last m)) + tailFun (L + 1) (-Z 0) := by
          rcases abs_cases (Z i) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
          · exact (tailFun_mono _ (hZ.monotone (Fin.le_last i))).trans (le_add_of_nonneg_right (hp _))
          · exact (tailFun_mono _ (neg_le_neg (hZ.monotone (Fin.zero_le i)))).trans (le_add_of_nonneg_left (hp _))
        calc tailSum (L + 1) Z ≤ ∑ _i : Fin (m + 1), (tailFun (L + 1) (Z (Fin.last m)) + tailFun (L + 1) (-Z 0)) :=
              Finset.sum_le_sum fun i _ => hi i
          _ = ((m + 1 : ℕ) : ℝ) * (tailFun (L + 1) (Z (Fin.last m)) + tailFun (L + 1) (-Z 0)) := by simp; ring
          _ ≤ _ := by
            have : ((m + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
            exact mul_le_mul_of_nonneg_right this (add_nonneg (hp _) (hp _))
      · have : oneDensity (heatPair (1 - t)) (heatPair t) X Y Z = 0 := by
          rw [oneDensity, ordDet_eq_zero _ fun h => hZ h.2, zero_mul]
        simp [this]
    have hd := measurable_oneDensity (n := m + 1) m₁ m₂ X Y
    have ha : Measurable fun Z : Fin (m + 1) → ℝ =>
        ENNReal.ofReal (tailFun (L + 1) (Z (Fin.last m))) * oneDensity (heatPair (1 - t)) (heatPair t) X Y Z :=
      (hg.comp (measurable_pi_apply _)).mul hd
    have hb : Measurable fun Z : Fin (m + 1) → ℝ =>
        ENNReal.ofReal (tailFun (L + 1) (-Z 0)) * oneDensity (heatPair (1 - t)) (heatPair t) X Y Z :=
      (hg.comp (measurable_pi_apply _).neg).mul hd
    calc _ ≤ _ := lintegral_mono hpt
      _ = N * (oneMass (heatPair (1 - t)) (heatPair t) X Y (fun Z => ENNReal.ofReal (tailFun (L + 1) (Z (Fin.last m)))) +
            oneMass (heatPair (1 - t)) (heatPair t) X Y (fun Z => ENNReal.ofReal (tailFun (L + 1) (-Z 0)))) := by
          have hs : Measurable fun Z : Fin (m + 1) → ℝ =>
              ENNReal.ofReal (tailFun (L + 1) (Z (Fin.last m))) * oneDensity (heatPair (1 - t)) (heatPair t) X Y Z +
                ENNReal.ofReal (tailFun (L + 1) (-Z 0)) * oneDensity (heatPair (1 - t)) (heatPair t) X Y Z := ha.add hb
          rw [lintegral_const_mul _ hs, lintegral_add_left ha]; rfl
      _ ≤ N * (K * ordDet (heatPair 1) X Y + K * ordDet (heatPair 1) X Y) := by gcongr
      _ = _ := by
          have : ENNReal.ofReal (4 * Real.exp 1 * (N : ℝ) ^ (2 * N + 1)) = N * (2 * K) := by
            rw [hK, ← ENNReal.ofReal_natCast, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
              ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            congr 1; ring
          rw [this]; ring

end SGF
