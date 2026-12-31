module
public import SinkhornGradientFlow.Interval.StepCompose
public import SinkhornGradientFlow.Comparison.MeshLimit
import Mathlib.Tactic

/-! # The mesh kernels applied to a function

For (sc:kernel), manuscript lines 11031-11094: with the midpoints as mesh times the mesh kernels applied to `f_0`
converge to `f_1`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace SGF

/-- the midpoints of the `n + 1` cells, continued to an increasing sequence in the unit interval -/
def midTime (n j : ℕ) : ℝ :=
  if j ≤ n then ((j : ℝ) + 1 / 2) / (n + 1) else 1 - 1 / (2 * (n + 1) * ((j : ℝ) - n + 1))

theorem midTime_of_le {n j : ℕ} (h : j ≤ n) : midTime n j = ((j : ℝ) + 1 / 2) / (n + 1) := ite_eq_left h
theorem midTime_of_ge {n j : ℕ} (h : n ≤ j) : midTime n j = 1 - 1 / (2 * (n + 1) * ((j : ℝ) - n + 1)) := by
  rcases h.eq_or_lt with rfl | h
  · rw [midTime_of_le le_rfl]; field_simp; ring
  · exact ite_eq_right (by omega)

theorem isMesh_midTime (n : ℕ) : IsMesh (midTime n) where
  strictMono := strictMono_nat_of_lt_succ fun j => by
    have hn : (0 : ℝ) < n + 1 := by positivity
    rcases lt_or_ge j n with h | h
    · rw [midTime_of_le h.le, midTime_of_le h]; push_cast; gcongr; linarith
    · have hj : (n : ℝ) ≤ j := by exact_mod_cast h
      rw [midTime_of_ge h, midTime_of_ge (h.trans (Nat.le_succ j))]
      push_cast
      have h1 : 0 < (j : ℝ) - n + 1 := by linarith
      gcongr; linarith
  mem j := by
    have hn : (0 : ℝ) < n + 1 := by positivity
    rcases le_or_gt j n with h | h
    · rw [midTime_of_le h]
      have hj : (j : ℝ) ≤ n := by exact_mod_cast h
      exact ⟨by positivity, by rw [div_lt_one hn]; linarith⟩
    · have hj : (n : ℝ) ≤ j := by exact_mod_cast h.le
      rw [midTime_of_ge h.le]
      have h1 : 1 ≤ (j : ℝ) - n + 1 := by linarith
      have h2 : 1 < 2 * ((n : ℝ) + 1) * ((j : ℝ) - n + 1) := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have h3 : 1 / (2 * ((n : ℝ) + 1) * ((j : ℝ) - n + 1)) < 1 := by rw [div_lt_one (by linarith)]; exact h2
      have h4 : 0 < 1 / (2 * ((n : ℝ) + 1) * ((j : ℝ) - n + 1)) := by positivity
      constructor <;> linarith

theorem inCells_midTime (n : ℕ) : InCells (n + 1) (midTime n) := fun j hj => by
  rw [midTime_of_le (Nat.lt_succ_iff.1 hj)]
  push_cast
  constructor <;> gcongr <;> linarith

/-- a heat step after a weight, applied to a function -/
theorem integral_kernelComp_heatStep {a b : ℝ} (ha : 0 < a) {w : ℝ → ℝ} (hw : IsMeshWeight w b) {k : ℝ → ℝ → ℝ}
    (hk : GaussianBounded k) {g : ℝ → ℝ} (hg : Continuous g) (hgi : Integrable g) (x : ℝ) :
    Continuous (fun z => ∫ y, k z y * g y) ∧
      ∫ y, kernelComp (heatStep a w) k x y * g y = gaussAvg (fun z => w z * ∫ y, k z y * g y) a x := by
  obtain ⟨hc, K, c, hc0, hK⟩ := hk
  have hK0 : 0 ≤ K := by
    have := (abs_nonneg _).trans (hK 0 0)
    simpa using this
  have hK' (z y : ℝ) : |k z y| ≤ K := (hK z y).trans (mul_le_of_le_one_right hK0 (Real.exp_le_one_iff.2 (by
    have : 0 ≤ c * (z - y) ^ 2 := by positivity
    linarith)))
  have hcont : Continuous (fun z => ∫ y, k z y * g y) := by
    refine continuous_of_dominated (bound := fun y => K * |g y|) (fun z => ?_) (fun z => .of_forall fun y => ?_)
      (hgi.abs.const_mul K) (.of_forall fun y => ?_)
    · have : Continuous fun y => k z y := hc.comp (g := fun p : ℝ × ℝ => k p.1 p.2) (f := fun y => (z, y)) (by fun_prop)
      exact (this.mul hg).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]; gcongr; exact hK' z y
    · have : Continuous fun z => k z y := hc.comp (g := fun p : ℝ × ℝ => k p.1 p.2) (f := fun z => (z, y)) (by fun_prop)
      exact this.mul_const _
  refine ⟨hcont, ?_⟩
  have hb0 : 0 ≤ b := (hw.pos 0).le.trans (hw.le 0)
  have hwc := hw.continuous
  have hhc : Continuous fun z => heatPair a x z := by unfold heatPair heatKernel; fun_prop
  have hhi : Integrable fun z => heatPair a x z := by
    simp only [heatPair_symm a x]; exact integrable_heatPair ha x
  have hi : Integrable (Function.uncurry fun y z => heatStep a w x z * k z y * g y) (volume.prod volume) := by
    refine ((hgi.abs.mul_prod hhi).const_mul (b * K)).mono' ?_ (.of_forall fun p => ?_)
    · have : Continuous (Function.uncurry fun y z => heatStep a w x z * k z y * g y) := by
        simp only [heatStep, Function.uncurry_def]
        exact ((hhc.comp continuous_snd).mul (hwc.comp continuous_snd)).mul
          (hc.comp (g := fun p : ℝ × ℝ => k p.1 p.2) (f := fun p : ℝ × ℝ => (p.2, p.1)) (by fun_prop)) |>.mul (hg.comp continuous_fst)
      exact this.aestronglyMeasurable
    · simp only [Function.uncurry_def, Real.norm_eq_abs, heatStep, abs_mul, abs_of_pos (heatPair_pos ha x p.2),
        abs_of_pos (hw.pos p.2)]
      have h1 := hK' p.2 p.1
      have h2 := hw.le p.2
      have h3 := (heatPair_pos ha x p.2).le
      have h4 := (hw.pos p.2).le
      calc _ ≤ heatPair a x p.2 * b * K * |g p.1| := by gcongr
        _ = _ := by ring
  have hF : Continuous fun z => w z * ∫ y, k z y * g y := hwc.mul hcont
  rw [gaussAvg_eq_integral _ hF ha]
  calc ∫ y, kernelComp (heatStep a w) k x y * g y = ∫ y, ∫ z, heatStep a w x z * k z y * g y :=
        integral_congr_ae (.of_forall fun y => (integral_mul_const _ _).symm)
    _ = ∫ z, ∫ y, heatStep a w x z * k z y * g y := integral_integral_swap hi
    _ = _ := integral_congr_ae (.of_forall fun z => by
        simp only [mul_assoc, heatStep, heatPair]
        rw [integral_const_mul, integral_const_mul])

end SGF
