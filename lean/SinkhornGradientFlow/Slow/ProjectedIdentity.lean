module

public import SinkhornGradientFlow.Slow.Defs
import SinkhornGradientFlow.Slow.GramSolve
import SinkhornGradientFlow.Plans.RowLaw

/-! # Proposition C.11: the projected identity `Ḣ = f(H) + C M⁻¹ ṁ + (I - P)E` (l. 18050–18055) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText.Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

section state
variable {s : D.Selection} {cs Ccut t : ℝ} {Λ : D.Space} (Z : State s cs Ccut t Λ)

/-- the velocities of a state are square integrable, for every `t` -/
theorem State.memLp_V : MemLp Z.V 2 Λ.P := by
  have h1 : MemLp (fun w => velocity Z.ε Z.q (D.p t) (Z.X w)) 2 Λ.P := by
    have h := memLp_velocity Z.ε Z.q (D.p t)
    rw [Z.law] at h
    exact (memLp_map_measure_iff h.aestronglyMeasurable Z.measX.aemeasurable).1 h
  have h2 : MemLp (fun w => Z.V w - (t ^ 48)⁻¹ • velocity Z.ε Z.q (D.p t) (Z.X w)) 2 Λ.P :=
    MemLp.of_bound (Z.measV.aestronglyMeasurable.sub (h1.const_smul (t ^ 48)⁻¹).aestronglyMeasurable) (t ^ 2) Z.vel
  have h3 := h2.add (h1.const_smul (t ^ 48)⁻¹)
  rwa [show (fun w => Z.V w - (t ^ 48)⁻¹ • velocity Z.ε Z.q (D.p t) (Z.X w)) + (t ^ 48)⁻¹ • (fun w => velocity Z.ε Z.q (D.p t) (Z.X w)) = Z.V from
    funext fun w => sub_add_cancel _ _] at h3

theorem State.memLp_lastV : MemLp (fun w => lastCoord (Z.V w)) 2 Λ.P := by
  have hm : Measurable (lastCoord : Jt J e e' → ℝ) := by
    change Measurable fun x : Jt J e e' => x (.inr ())
    fun_prop
  refine Z.memLp_V.mono (hm.comp Z.measV).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs]
  exact PiLp.norm_apply_le (Z.V w) (.inr ())

end state

theorem Space.memLp_U (Λ : D.Space) {H : Λ.Ω → ℝ} (hH : MemLp H 400 Λ.P) : MemLp (Λ.U H) 2 Λ.P :=
  memLp_finsetSum _ fun α hα => (Λ.memLp_col hH (mem_orders.1 hα).2).const_mul _

variable (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs)

include hcs

open Classical in
/-- **l. 18050–18055**: the projected identity `Ḣ = f(H) + C M⁻¹ ṁ + (I - P)E`, where `ṁ = C(H)^* Ḣ` -/
theorem projected_identity {Ccut t : ℝ} {Λ : D.Space} (Z : State s cs Ccut t Λ) : ∀ᵐ w ∂Λ.P,
    lastCoord (Z.V w) = Λ.f s Z.H w +
      Λ.colMap s Z.H ((Λ.gram s Z.H)⁻¹.mulVec (Λ.colAdj s Z.H fun w => lastCoord (Z.V w))) w +
      (Z.err w - Λ.proj s Z.H Z.err w) := by
  have hH : MemLp Z.H 400 Λ.P := Z.last.memLp
  have hG : ∀ b : s.idxR → ℝ, cs * ∑ γ, b γ ^ 2 ≤ ∫ w, Λ.colMap s Z.H b w ^ 2 ∂Λ.P := Z.last.gram
  have hU := Λ.memLp_U hH
  have hC := Λ.memLp_colMap s hH Z.beta
  have hE : MemLp Z.err 2 Λ.P := (Z.memLp_lastV.sub hU).sub hC
  have hV : (fun w => lastCoord (Z.V w)) = Λ.U Z.H + Λ.colMap s Z.H Z.beta + Z.err := by
    funext w
    change _ = Λ.U Z.H w + Λ.colMap s Z.H Z.beta w + (lastCoord (Z.V w) - Λ.U Z.H w - Λ.colMap s Z.H Z.beta w)
    ring
  refine ae_of_all _ fun w => ?_
  have h1 : Λ.proj s Z.H (fun w => lastCoord (Z.V w)) w = Λ.proj s Z.H (Λ.U Z.H) w + Λ.colMap s Z.H Z.beta w + Λ.proj s Z.H Z.err w := by
    rw [hV, Λ.proj_add s hH (hU.add hC) hE, Λ.proj_add s hH hU hC, Λ.proj_colMap s hH hcs.1 hG]
  change _ = Λ.U Z.H w - Λ.proj s Z.H (Λ.U Z.H) w + Λ.proj s Z.H (fun w => lastCoord (Z.V w)) w + _
  rw [h1, congrFun hV w]
  simp only [Pi.add_apply]
  ring

end SGF.SlowText.Data
