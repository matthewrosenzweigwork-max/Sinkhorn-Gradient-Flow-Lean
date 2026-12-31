module
public import SinkhornGradientFlow.Comparison.FreeTailSum
import Mathlib.Tactic

/-! # The law of the bridges at one mesh time

Appendix A.2 (`sc:bridge`) of the manuscript: the normalized density of the ordered points at the time `t j`, when the
weights at the earlier times are switched on. -/

public section
open MeasureTheory Set
open scoped ENNReal

namespace SGF
variable {n : ℕ}

/-- the inputs at the mesh times: the bounds for the potential -/
structure IsMeshPotential (C : ℝ) (t : ℕ → ℝ) (d : ℕ → ℝ → ℝ) : Prop where
  continuous : ∀ j, Continuous (d j)
  le : ∀ j x, d j x ≤ C
  ge_sq : ∀ j x, -(C * (1 + x ^ 2)) ≤ d j x
  ge_inv : ∀ j x, -(C / t j) ≤ d j x

/-- `e^{δ d}` -/
@[expose] noncomputable def expWeight (δ : ℝ) (d : ℕ → ℝ → ℝ) (j : ℕ) (z : ℝ) : ℝ := Real.exp (δ * d j z)

theorem IsMeshPotential.isMeshWeight {C δ : ℝ} {t : ℕ → ℝ} {d : ℕ → ℝ → ℝ} (hd : IsMeshPotential C t d) (hδ : 0 ≤ δ)
    (j : ℕ) : IsMeshWeight (expWeight δ d j) (Real.exp (δ * C)) where
  continuous := by
    have := hd.continuous j
    unfold expWeight; fun_prop
  pos z := Real.exp_pos _
  le z := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hd.le j z) hδ)

theorem ordDet_heatStep (a : ℝ) {w : ℝ → ℝ} (hw : ∀ z, 0 < w z) (X Z : Fin n → ℝ) :
    ordDet (heatStep a w) X Z = ordDet (heatPair a) X Z * prodWeight (fun z => ENNReal.ofReal (w z)) Z := by
  by_cases h : StrictMono X ∧ StrictMono Z
  · rw [ordDet_of_strictMono _ h.1 h.2, ordDet_of_strictMono _ h.1 h.2, prodWeight,
      ← ENNReal.ofReal_prod_of_nonneg fun i _ => (hw _).le, mul_comm,
      ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => (hw _).le), ← Matrix.det_mul_row]
    congr 2
    ext i j; simp only [Matrix.of_apply, heatStep]; ring
  · rw [ordDet_eq_zero _ h, ordDet_eq_zero _ h, zero_mul]

theorem ordDet_ne_zero {k : ℝ → ℝ → ℝ} (hk : StrictTotPos k) {X Y : Fin n → ℝ} (hX : StrictMono X) (hY : StrictMono Y) :
    ordDet k X Y ≠ 0 := by
  rw [ordDet_of_strictMono _ hX hY]; exact (ENNReal.ofReal_pos.2 (hk n X Y hX hY)).ne'

theorem ordDet_ne_top (k : ℝ → ℝ → ℝ) (X Y : Fin n → ℝ) : ordDet k X Y ≠ ⊤ := by
  by_cases h : StrictMono X ∧ StrictMono Y
  · rw [ordDet_of_strictMono _ h.1 h.2]; exact ENNReal.ofReal_ne_top
  · rw [ordDet_eq_zero _ h]; exact ENNReal.zero_ne_top

/-- the normalized law of the points at the time `t j` -/
@[expose] noncomputable def stepLaw (t : ℕ → ℝ) (w : ℕ → ℝ → ℝ) (j : ℕ) (X Y : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  (ordDet (meshKernel t w j) X Y)⁻¹ • volume.withDensity (oneDensity (heatPair (1 - t j)) (meshLeft t w j) X Y)

/-- the logarithm of the determinant of the mesh kernel -/
@[expose] noncomputable def meshLog (t : ℕ → ℝ) (w : ℕ → ℝ → ℝ) (j : ℕ) (X Y : Fin n → ℝ) : ℝ :=
  Real.log (ordDet (meshKernel t w j) X Y).toReal

section
variable {t : ℕ → ℝ} (ht : IsMesh t) {w : ℕ → ℝ → ℝ} {b : ℝ} (hw : ∀ j, IsMeshWeight (w j) b)
include ht hw

theorem measurable_meshLeft (j : ℕ) : Measurable fun p : ℝ × ℝ => meshLeft t w j p.1 p.2 :=
  (meshLeft_spec ht hw j).2.1.measurable

theorem measurable_stepDensity (j : ℕ) (X Y : Fin n → ℝ) :
    Measurable (oneDensity (heatPair (1 - t j)) (meshLeft t w j) X Y) :=
  measurable_oneDensity (measurable_heatPair (sub_pos.2 (ht.mem j).2)) (measurable_meshLeft ht hw j) X Y

theorem lintegral_stepLaw (j : ℕ) (X Y : Fin n → ℝ) {f : (Fin n → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ Z, f Z ∂stepLaw t w j X Y = (ordDet (meshKernel t w j) X Y)⁻¹ *
      oneMass (heatPair (1 - t j)) (meshLeft t w j) X Y f := by
  rw [stepLaw, lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ (measurable_stepDensity ht hw j X Y) hf,
    smul_eq_mul, oneMass]
  congr 1
  exact lintegral_congr fun Z => mul_comm _ _

theorem oneMass_step_one (j : ℕ) (X Y : Fin n → ℝ) :
    oneMass (heatPair (1 - t j)) (meshLeft t w j) X Y (fun _ => 1) = ordDet (meshKernel t w j) X Y := by
  have h1 : 0 < 1 - t j := sub_pos.2 (ht.mem j).2
  have h := meshLeft_spec ht hw j
  simp only [oneMass, one_mul, oneDensity]
  rw [lintegral_ordDet_mul_ordDet (strictTotPos_heatPair h1) h.1 (gaussianBounded_heatPair h1) h.2, meshKernel_eq ht hw]

theorem oneMass_step_weight (j : ℕ) (X Y : Fin n → ℝ) :
    oneMass (heatPair (1 - t j)) (meshLeft t w j) X Y (prodWeight fun z => ENNReal.ofReal (w j z)) =
      ordDet (meshKernel t w (j + 1)) X Y := by
  have h1 : 0 < 1 - t j := sub_pos.2 (ht.mem j).2
  have h := meshLeft_spec ht hw j
  rw [meshKernel, ← lintegral_ordDet_mul_ordDet (strictTotPos_heatStep h1 (hw j).pos) h.1 (gaussianBounded_heatStep h1 (hw j)) h.2,
    oneMass]
  refine lintegral_congr fun Z => ?_
  rw [oneDensity, ordDet_heatStep _ (hw j).pos]; ring

theorem isProbabilityMeasure_stepLaw (j : ℕ) {X Y : Fin n → ℝ} (hX : StrictMono X) (hY : StrictMono Y) :
    IsProbabilityMeasure (stepLaw t w j X Y) := ⟨by
  have := lintegral_stepLaw ht hw j X Y (f := fun _ => 1) measurable_const
  rw [lintegral_one, oneMass_step_one ht hw, ENNReal.inv_mul_cancel (ordDet_ne_zero (meshKernel_spec ht hw j).1 hX hY)
    (ordDet_ne_top _ _ _)] at this
  exact this⟩

theorem meshKernel_det_pos (j : ℕ) {X Y : Fin n → ℝ} (hX : StrictMono X) (hY : StrictMono Y) :
    0 < (ordDet (meshKernel t w j) X Y).toReal :=
  ENNReal.toReal_pos (ordDet_ne_zero (meshKernel_spec ht hw j).1 hX hY) (ordDet_ne_top _ _ _)

/-- a product of the weights is bounded and continuous -/
theorem integrable_prod_weight (j : ℕ) {X Y : Fin n → ℝ} (hX : StrictMono X) (hY : StrictMono Y) {v : ℝ → ℝ} {c : ℝ}
    (hv : IsMeshWeight v c) : Integrable (fun Z => ∏ i, v (Z i)) (stepLaw t w j X Y) := by
  have := isProbabilityMeasure_stepLaw ht hw j hX hY
  have hc : Continuous fun Z : Fin n → ℝ => ∏ i, v (Z i) :=
    continuous_finsetProd _ fun i _ => hv.continuous.comp (continuous_apply i)
  refine (integrable_const (c ^ n)).mono' hc.aestronglyMeasurable (.of_forall fun Z => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Finset.prod_pos fun i _ => hv.pos _)]
  exact (Finset.prod_le_prod₀ (fun i _ => (hv.pos _).le) fun i _ => hv.le _).trans (by simp)

/-- the expectation of a product of weights as a quotient of masses -/
theorem integral_prod_weight (j : ℕ) {X Y : Fin n → ℝ} {v : ℝ → ℝ} {c : ℝ} (hv : IsMeshWeight v c) :
    ∫ Z, ∏ i, v (Z i) ∂stepLaw t w j X Y = ((ordDet (meshKernel t w j) X Y)⁻¹ *
      oneMass (heatPair (1 - t j)) (meshLeft t w j) X Y (prodWeight fun z => ENNReal.ofReal (v z))).toReal := by
  have hc : Continuous fun Z : Fin n → ℝ => ∏ i, v (Z i) :=
    continuous_finsetProd _ fun i _ => hv.continuous.comp (continuous_apply i)
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun Z => Finset.prod_nonneg fun i _ => (hv.pos _).le)
    hc.aestronglyMeasurable, ← lintegral_stepLaw ht hw j X Y (measurable_prodWeight hv.continuous.measurable.ennreal_ofReal)]
  congr 1
  refine lintegral_congr fun Z => ?_
  rw [prodWeight, ENNReal.ofReal_prod_of_nonneg fun i _ => (hv.pos _).le]

/-- one more weight -/
theorem meshLog_succ (j : ℕ) {X Y : Fin n → ℝ} (hX : StrictMono X) (hY : StrictMono Y) :
    meshLog t w (j + 1) X Y = meshLog t w j X Y + Real.log (∫ Z, ∏ i, w j (Z i) ∂stepLaw t w j X Y) := by
  have h0 := meshKernel_det_pos ht hw j hX hY
  have h1 := meshKernel_det_pos ht hw (j + 1) hX hY
  rw [integral_prod_weight ht hw j (hw j), oneMass_step_weight ht hw, ENNReal.toReal_mul, ENNReal.toReal_inv, meshLog,
    meshLog, Real.log_mul (inv_ne_zero h0.ne') h1.ne', Real.log_inv]
  ring

/-- domination of the left kernel -/
theorem ordDet_meshLeft_le (j : ℕ) (Z Y : Fin n → ℝ) :
    ordDet (meshLeft t w j) Z Y ≤ ENNReal.ofReal b ^ (n * j) * ordDet (heatPair (t j)) Z Y := by
  induction j generalizing Z with
  | zero => simp [meshLeft]
  | succ j ih =>
    have ha : 0 < t (j + 1) - t j := sub_pos.2 (ht.strictMono (Nat.lt_succ_self j))
    have h := meshLeft_spec ht hw j
    have h0 := (ht.mem j).1
    have m₁ := measurable_heatPair ha
    have m₂ := measurable_heatPair h0
    have e : heatPair (t (j + 1)) = kernelComp (heatPair (t (j + 1) - t j)) (heatPair (t j)) := by
      rw [kernelComp_heatPair ha h0, sub_add_cancel]
    have hm : Measurable fun W => ordDet (heatPair (t (j + 1) - t j)) Z W * ordDet (heatPair (t j)) W Y :=
      measurable_oneDensity m₁ m₂ Z Y
    rw [meshLeft, e, ← lintegral_ordDet_mul_ordDet (strictTotPos_heatStep ha (hw j).pos) h.1 (gaussianBounded_heatStep ha (hw j)) h.2,
      ← lintegral_ordDet_mul_ordDet (strictTotPos_heatPair ha) (strictTotPos_heatPair h0) (gaussianBounded_heatPair ha)
        (gaussianBounded_heatPair h0), ← lintegral_const_mul _ hm]
    refine lintegral_mono fun W => ?_
    have h2 : prodWeight (fun z => ENNReal.ofReal (w j z)) W ≤ ENNReal.ofReal b ^ n :=
      (Finset.prod_le_prod fun i _ => ENNReal.ofReal_le_ofReal ((hw j).le (W i))).trans (by simp)
    rw [ordDet_heatStep _ (hw j).pos]
    calc _ ≤ ordDet (heatPair (t (j + 1) - t j)) Z W * ENNReal.ofReal b ^ n *
          (ENNReal.ofReal b ^ (n * j) * ordDet (heatPair (t j)) W Y) := by gcongr; exact ih W
      _ = _ := by rw [mul_add, mul_one, pow_add]; ring

end
end SGF
