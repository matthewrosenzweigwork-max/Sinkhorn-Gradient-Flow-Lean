module

public import SinkhornGradientFlow.Slow.Defs
import SinkhornGradientFlow.Slow.Basis
import SinkhornGradientFlow.Slow.Gram
import SinkhornGradientFlow.Slow.GramSolve
import SinkhornGradientFlow.Slow.SignalSplit
import SinkhornGradientFlow.Slow.CurveMoments

/-! # Proposition C.11: the projected field on the curve `Y_ρ` (l. 18103–18113) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText.Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'} (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs)

include hcs

/-- **l. 18103–18113, (ng:eq:rho)**, first part: the projected field on the curve `Y_ρ` -/
theorem curve_field {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (Λ : D.Space) :
    let Y : Λ.Ω → ℝ := fun w => D.Y ρ (Λ.lab w)
    (∀ α ∈ orders J e e' 1 49, Λ.dAt Y α = ρ * D.dF α) ∧
    (∀ w, Λ.U Y w = (2 - ρ) * (D.kappa * D.F (Λ.lab w) + D.T0 (Λ.lab w).1)) ∧
    (∀ γ, Λ.colAdj s Y (fun w => D.F (Λ.lab w) - ρ * Y w) γ = 0) ∧
    ∀ w, Λ.f s Y w = D.kappa * (2 - ρ) * (D.F (Λ.lab w) - ρ * Y w) := by
  intro Y
  have h1 : ∀ α ∈ orders J e e' 1 49, Λ.dAt Y α = ρ * D.dF α := fun α hα => Λ.dAt_curve hρ (mem_orders.1 hα).2
  have h2 : ∀ w, Λ.U Y w = (2 - ρ) * (D.kappa * D.F (Λ.lab w) + D.T0 (Λ.lab w).1) := fun w => by
    have e := (signal_split s).2.1 (Λ.lab w).1 (Y w)
    change _ = (2 - ρ) * (D.kappa * nodeF D.h D.S D.S' (Λ.lab w).1 + D.T0 (Λ.lab w).1)
    rw [← e, Space.U, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [h1 α (mem_orders.2 ⟨le_trans (by norm_num) (mem_orders.1 hα).1, (mem_orders.1 hα).2⟩), Space.col, Space.pos]
    ring
  have h3 : ∀ γ, Λ.colAdj s Y (fun w => D.F (Λ.lab w) - ρ * Y w) γ = 0 := fun γ => Λ.colAdj_curve s hρ γ
  refine ⟨h1, h2, h3, fun w => ?_⟩
  obtain ⟨b, b', -, hb⟩ := (signal_split s).2.2
  have hY : MemLp Y 400 Λ.P := Λ.memLp_curve ρ
  have hG := gram_curve s hcs hρ Λ
  have eU : Λ.U Y = (D.kappa * (2 - ρ)) • (fun w => D.F (Λ.lab w) - ρ * Y w) + Λ.colMap s Y ((2 - ρ) • b + (D.kappa * (2 - ρ) * ρ) • b') := by
    funext w
    rw [h2 w, Pi.add_apply, Λ.colMap_add, Λ.colMap_smul, Λ.colMap_smul, (hb Λ Y w).1, (hb Λ Y w).2, Pi.smul_apply, smul_eq_mul]
    ring
  have hF : MemLp (fun w => D.F (Λ.lab w) - ρ * Y w) 2 Λ.P := Λ.memLp_curve_diff ρ
  have eP : Λ.proj s Y (Λ.U Y) = Λ.colMap s Y ((2 - ρ) • b + (D.kappa * (2 - ρ) * ρ) • b') := by
    funext w
    rw [eU, Λ.proj_add s hY (hF.const_smul _) (Λ.memLp_colMap s hY _), Λ.proj_smul, Λ.proj_colMap s hY hcs.1 hG]
    have h0 : Λ.proj s Y (fun w => D.F (Λ.lab w) - ρ * Y w) w = 0 := by
      rw [Space.proj, show Λ.colAdj s Y (fun w => D.F (Λ.lab w) - ρ * Y w) = 0 from funext h3, Matrix.mulVec_zero]
      simp [Space.colMap]
    rw [h0, mul_zero, zero_add]
  rw [Space.f, eP, congrFun eU w, Pi.add_apply, add_sub_cancel_right]
  rfl

end SGF.SlowText.Data
