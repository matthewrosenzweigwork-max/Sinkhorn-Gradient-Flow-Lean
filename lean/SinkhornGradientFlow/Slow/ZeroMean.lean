module

public import SinkhornGradientFlow.Slow.Defs
import SinkhornGradientFlow.Slow.GramSolve

/-! # Proposition C.11: `K_F` and `P(F)` on functions with zero mean over the site pairs (l. 18262–18263) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText.Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

/-- the set of labels with a given site pair -/
theorem Space.nullMeasurableSet_site (Λ : D.Space) (ij : Fin D.S.n × Fin D.S'.n) : NullMeasurableSet {w | (Λ.lab w).1 = ij} Λ.P :=
  (measurable_fst.comp_aemeasurable Λ.law.aemeasurable).nullMeasurable (measurableSet_singleton ij)

/-- the integral against a function of the site pair, by the site pairs -/
theorem Space.integral_site_mul (Λ : D.Space) (c : (Fin D.S.n × Fin D.S'.n) → ℝ) {x : Λ.Ω → ℝ} (hx : Integrable x Λ.P) :
    ∫ w, c (Λ.lab w).1 * x w ∂Λ.P = ∑ ij, c ij * ∫ w in {w | (Λ.lab w).1 = ij}, x w ∂Λ.P := by
  classical
  have e : ∀ w, c (Λ.lab w).1 * x w = ∑ ij, {w | (Λ.lab w).1 = ij}.indicator (fun w => c ij * x w) w := fun w => by
    rw [Finset.sum_eq_single (Λ.lab w).1 (fun ij _ h => indicator_of_notMem (fun h' : (Λ.lab w).1 = ij => h h'.symm) (fun w' => c ij * x w')) (fun h => absurd (Finset.mem_univ _) h)]
    exact (indicator_of_mem (show w ∈ {w' | (Λ.lab w').1 = (Λ.lab w).1} from rfl) (fun w' => c (Λ.lab w).1 * x w')).symm
  simp only [e]
  rw [integral_finsetSum _ fun ij _ => (hx.const_mul (c ij)).indicator₀ (Λ.nullMeasurableSet_site ij)]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [integral_indicator₀ (Λ.nullMeasurableSet_site ij), integral_const_mul]

/-- the columns at `F` are functions of the site pair -/
theorem Space.col_F (Λ : D.Space) (α : Ix J e e') (w : Λ.Ω) : Λ.col Λ.F α w = dLast α (D.at' (Λ.lab w).1 (nodeF D.h D.S D.S' (Λ.lab w).1)) := rfl

variable (s : D.Selection)

/-- **l. 18262–18263**: `K_F` and `P(F)` vanish on functions with zero conditional mean given the site pair -/
theorem zero_mean_part (Λ : D.Space) {x : Λ.Ω → ℝ} (hx : Integrable x Λ.P)
    (h0 : ∀ ij, ∫ w in {w | (Λ.lab w).1 = ij}, x w ∂Λ.P = 0) (w : Λ.Ω) : Λ.KF x w = 0 ∧ Λ.proj s Λ.F x w = 0 := by
  classical
  have key : ∀ α : Ix J e e', ∫ w, Λ.col Λ.F α w * x w ∂Λ.P = 0 := fun α => by
    simp only [Λ.col_F]
    rw [Λ.integral_site_mul (fun ij => dLast α (D.at' ij (nodeF D.h D.S D.S' ij))) hx]
    simp only [h0, mul_zero, Finset.sum_const_zero]
  constructor
  · simp only [Space.KF, key, mul_zero, zero_div, Finset.sum_const_zero]
  · have e : Λ.colAdj s Λ.F x = 0 := funext fun γ => key γ
    rw [Space.proj, e, Matrix.mulVec_zero, Space.colMap]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]

end SGF.SlowText.Data
