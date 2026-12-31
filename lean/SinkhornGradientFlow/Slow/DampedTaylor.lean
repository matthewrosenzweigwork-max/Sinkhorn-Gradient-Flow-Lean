module

public import SinkhornGradientFlow.Slow.Defs
public import SinkhornGradientFlow.Slow.BigCalc
public import SinkhornGradientFlow.Slow.DampedCalc
import SinkhornGradientFlow.Slow.Basis
import SinkhornGradientFlow.Slow.Gram
import SinkhornGradientFlow.Slow.GramSolve
import SinkhornGradientFlow.Slow.CurveMoments
import SinkhornGradientFlow.Slow.CurveField
import SinkhornGradientFlow.Slow.SignalSplit
import SinkhornGradientFlow.Slow.MomentLipschitz

/-! # Proposition C.11: the derivative of the damped field at `F` (l. 18233–18261) -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText.Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

/-- the second position is `F` -/
def AtF (Λ : D.Space) (H' : Λ.Ω → ℝ) : Prop := H' = Λ.F

theorem Space.dAt_F (Λ : D.Space) {α : Ix J e e'} (hα : Finsupp.degree α ≤ 49) : Λ.dAt Λ.F α = D.dF α := by
  rw [← Λ.curve_one, Λ.dAt_curve ⟨zero_le_one, le_rfl⟩ hα, one_mul]

variable (s : D.Selection)

theorem Space.m_F (Λ : D.Space) (γ : s.idxR) : Λ.m s Λ.F γ = 0 := by
  rw [Space.m, Λ.dAt_F (degree_of_idxR s γ)]
  refine D.dF_zero (degree_of_idxR s γ) fun a b h => ?_
  have h1 := (mem_orders.1 (s.mem_idxR.1 γ.2).1).2
  rw [h, degree_special] at h1
  norm_num at h1

/-- the field vanishes at `F` -/
theorem g_F {cs : ℝ} (hcs : IsGramBound s cs) (Λ : D.Space) (w : Λ.Ω) : Λ.g s Λ.F w = 0 := by
  classical
  have h := (curve_field s hcs (ρ := 1) ⟨zero_le_one, le_rfl⟩ Λ).2.2.2 w
  rw [Λ.curve_one] at h
  have e : Λ.m s Λ.F = 0 := funext fun γ => Λ.m_F s γ
  rw [Space.g, h, e, Matrix.mulVec_zero, Space.colMap]
  have h2 : D.F (Λ.lab w) = Λ.F w := rfl
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, h2]
  ring

/-- the field through the part of `U` that vanishes at `F` -/
theorem U_split : ∃ b₀ : s.idxR → ℝ, ∀ (Λ : D.Space) (H : Λ.Ω → ℝ) (w : Λ.Ω),
    Λ.U H w - Λ.colMap s H b₀ w = D.kappa * (Λ.F w - H w) + ∑ α ∈ orders J e e' 49 49, (D.dF α - Λ.dAt H α) / fact α * Λ.col H α w := by
  obtain ⟨-, h2, b, b', -, hb⟩ := signal_split s
  refine ⟨b + D.kappa • b', fun Λ H w => ?_⟩
  rw [Λ.colMap_add, Λ.colMap_smul, (hb Λ H w).1, (hb Λ H w).2, Space.U]
  have h := h2 (Λ.lab w).1 (H w)
  have e : ∑ α ∈ orders J e e' 49 49, (2 * D.dF α - Λ.dAt H α) / fact α * Λ.col H α w =
      ∑ α ∈ orders J e e' 49 49, D.dF α / fact α * dLast α (D.at' (Λ.lab w).1 (H w)) + ∑ α ∈ orders J e e' 49 49, (D.dF α - Λ.dAt H α) / fact α * Λ.col H α w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => by rw [Space.col, Space.pos]; ring
  rw [e, h]
  have h3 : nodeF D.h D.S D.S' (Λ.lab w).1 = Λ.F w := rfl
  rw [h3]
  ring

variable {R : ℝ}

/-- `K_F (H - F)` -/
theorem big_KF : Big (D := D) (R := R) (Q := AtF) (fun c w => c.Λ.KF (fun w => c.H w - c.H' w) w) 1 := by
  refine (Big.sum (D := D) (R := R) (Q := AtF) (f := fun α c w => c.Λ.col c.H' α w * (∫ w', c.Λ.col c.H' α w' * (c.H w' - c.H' w') ∂c.Λ.P) / fact α) (orders J e e' 49 49) fun α _ =>
    ((big_col' α).bdMul ((big_col' α).bdMul Big.diff).integral).div_const (fact α)).congr fun c w => ?_
  have h : c.H' = c.Λ.F := c.res
  rw [Space.KF, h]

/-- the first order part of `U(H) - T₀ - κ H` -/
theorem big_v {b₀ : s.idxR → ℝ} (hb : ∀ (Λ : D.Space) (H : Λ.Ω → ℝ) (w : Λ.Ω),
    Λ.U H w - Λ.colMap s H b₀ w = D.kappa * (Λ.F w - H w) + ∑ α ∈ orders J e e' 49 49, (D.dF α - Λ.dAt H α) / fact α * Λ.col H α w) :
    Big (D := D) (R := R) (Q := AtF) (fun c w => c.Λ.U c.H w - c.Λ.colMap s c.H b₀ w + D.kappa * (c.H w - c.H' w) + c.Λ.KF (fun w => c.H w - c.H' w) w) 2 := by
  refine (Big.sum (D := D) (R := R) (Q := AtF) (f := fun α c w => -((c.Λ.dAt c.H α - c.Λ.dAt c.H' α - ∫ w, c.Λ.col c.H' α w * (c.H w - c.H' w) ∂c.Λ.P) / fact α * c.Λ.col c.H α w) -
      (∫ w, c.Λ.col c.H' α w * (c.H w - c.H' w) ∂c.Λ.P) / fact α * (c.Λ.col c.H α w - c.Λ.col c.H' α w)) (orders J e e' 49 49) fun α _ =>
    (((big_dAt_taylor α).div_const (fact α)).mulBd (big_col α)).neg.sub ((((big_col' α).bdMul Big.diff).integral.div_const (fact α)).mul (big_col_diff α))).congr fun c w => ?_
  have h : c.H' = c.Λ.F := c.res
  have e : ∀ x y : ℝ, D.kappa * (c.Λ.F w - c.H w) + x + D.kappa * (c.H w - c.H' w) + y = x + y := fun x y => by rw [h]; ring
  rw [hb, e, Space.KF, ← Finset.sum_add_distrib, h]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [c.Λ.dAt_F (mem_orders.1 hα).2]
  ring

/-- **l. 18233–18261**: the derivative of the damped field at `F` -/
theorem big_g_taylor {k : ℝ} (hG : GramLow s k R) : Big (D := D) (R := R) (Q := AtF) (fun c w => c.Λ.g s c.H w - c.Λ.Dg s (fun w => c.H w - c.H' w) w) 2 := by
  classical
  obtain ⟨b₀, hb⟩ := U_split s
  have bv2 := big_v (R := R) s hb
  set v : (c : Pos D R AtF) → c.Λ.Ω → ℝ := fun c w => c.Λ.U c.H w - c.Λ.colMap s c.H b₀ w with hv
  set x : (c : Pos D R AtF) → c.Λ.Ω → ℝ := fun c w => c.H w - c.H' w with hx
  have bx : Big x 1 := Big.diff
  have bK : Big (fun c w => c.Λ.KF (x c) w) 1 := big_KF
  have bv : Big v 1 := ((bv2.mono one_le_two).sub ((bx.const_mul D.kappa).add bK)).congr fun c w => by simp only [hv, hx]; ring
  -- the coefficients relative to `b₀`
  set ζ : (c : Pos D R AtF) → s.idxR → ℝ := fun c => c.Λ.theta s c.H - b₀ with hζ
  have m4 : ∀ c : Pos D R AtF, MemLp c.H 400 c.Λ.P := fun c => (c.Λ.near_F (abs_nonneg R) c.mH (c.near.mono fun w hw => hw.trans (le_abs_self R))).2.1
  have eζ : ∀ (c : Pos D R AtF) γ, (c.Λ.gram s c.H).mulVec (ζ c) γ = c.Λ.colAdj s c.H (v c) γ + D.kappa * c.Λ.dAt c.H γ := fun c γ => by
    have e1 : (c.Λ.gram s c.H).mulVec (ζ c) = c.Λ.colAdj s c.H (c.Λ.U c.H) + D.kappa • c.Λ.m s c.H - c.Λ.colAdj s c.H (c.Λ.colMap s c.H b₀) := by
      rw [c.Λ.colAdj_colMap s (m4 c), hζ, Matrix.mulVec_sub, Space.gram_theta hG c.Λ (hG.pos c)]
    have e2 : c.Λ.colAdj s c.H (v c) γ = c.Λ.colAdj s c.H (c.Λ.U c.H) γ - c.Λ.colAdj s c.H (c.Λ.colMap s c.H b₀) γ := by
      have bU : Big (D := D) (R := R) (Q := AtF) (fun c w => c.Λ.U c.H w) 0 := big_U
      have bb : Big (D := D) (R := R) (Q := AtF) (fun c w => c.Λ.colMap s c.H b₀ w) 0 := big_colMap s (b := fun _ => b₀) fun γ => Big.const _
      rw [Space.colAdj, Space.colAdj, Space.colAdj, ← integral_sub (((big_col (γ : Ix J e e')).bdMul bU).integrable c) (((big_col (γ : Ix J e e')).bdMul bb).integrable c)]
      exact integral_congr_ae (ae_of_all _ fun w => by simp only [hv]; ring)
    rw [e1, e2, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Space.m]
    ring
  have dF0 : ∀ (c : Pos D R AtF) (γ : s.idxR), c.Λ.dAt c.H' γ = 0 := fun c γ => by
    have h : c.H' = c.Λ.F := c.res
    rw [h]; exact c.Λ.m_F s γ
  have bζ : ∀ γ, Big (fun c _ => ζ c γ) 1 := big_solve hG.1 hG.pos fun γ => ((big_colAdj s bv γ).add ((big_dAt_diff (γ : Ix J e e')).const_mul D.kappa)).congr fun c _ => by
    rw [eζ, dF0, sub_zero]
  -- the coefficients of the derivative
  set ζ' : (c : Pos D R AtF) → s.idxR → ℝ := fun c => (c.Λ.gram s c.H')⁻¹.mulVec (-c.Λ.colAdj s c.H' (c.Λ.KF (x c))) with hζ'
  have eζ' : ∀ c : Pos D R AtF, (c.Λ.gram s c.H').mulVec (ζ' c) = -c.Λ.colAdj s c.H' (c.Λ.KF (x c)) := fun c => mulVec_inv hG.1 (hG.pos' c) _
  have bd : ∀ γ, Big (fun c _ => (ζ c - ζ' c) γ) 2 := by
    refine big_solve hG.1 hG.pos' fun γ => ((((big_colAdj_diff s bv γ).add (big_colAdj' s bv2 γ)).add ((big_dAt_taylor (γ : Ix J e e')).const_mul D.kappa)).sub (big_gram_mul bζ γ)).congr fun c _ => ?_
    have e1 : c.Λ.colAdj s c.H' (fun w => v c w + D.kappa * x c w + c.Λ.KF (x c) w) γ = c.Λ.colAdj s c.H' (v c) γ + D.kappa * c.Λ.colAdj s c.H' (x c) γ + c.Λ.colAdj s c.H' (c.Λ.KF (x c)) γ := by
      have i1 := ((big_col' (γ : Ix J e e')).bdMul bv).integrable c
      have i2 := (((big_col' (γ : Ix J e e')).bdMul bx).integrable c).const_mul D.kappa
      have i3 := ((big_col' (γ : Ix J e e')).bdMul bK).integrable c
      have i12 : Integrable (fun w => c.Λ.col c.H' γ w * v c w + D.kappa * (c.Λ.col c.H' γ w * x c w)) c.Λ.P := i1.add i2
      rw [Space.colAdj, Space.colAdj, Space.colAdj, Space.colAdj, ← integral_const_mul, ← integral_add i1 i2, ← integral_add i12 i3]
      exact integral_congr_ae (ae_of_all _ fun w => by ring)
    have e2 : ∫ w, c.Λ.col c.H' γ w * (c.H w - c.H' w) ∂c.Λ.P = c.Λ.colAdj s c.H' (x c) γ := rfl
    have e3 := eζ c γ
    have e4 := congrFun (eζ' c) γ
    rw [Pi.neg_apply] at e4
    simp only [hx] at e1
    have e5 : (c.Λ.gram s c.H - c.Λ.gram s c.H').mulVec (ζ c) γ = (c.Λ.gram s c.H).mulVec (ζ c) γ - (c.Λ.gram s c.H').mulVec (ζ c) γ := by rw [Matrix.sub_mulVec, Pi.sub_apply]
    have e6 : (c.Λ.gram s c.H').mulVec (ζ c - ζ' c) γ = (c.Λ.gram s c.H').mulVec (ζ c) γ - (c.Λ.gram s c.H').mulVec (ζ' c) γ := by rw [Matrix.mulVec_sub, Pi.sub_apply]
    rw [e1, e2, dF0, e5, e6, e3, e4]
    ring
  have p2 : Big (fun c w => c.Λ.colMap s c.H (ζ c) w - c.Λ.colMap s c.H' (ζ c) w) 2 := big_colMap_diff s bζ
  refine ((bv2.sub p2).sub (big_colMap' s bd)).congr fun c w => ?_
  have h : c.H' = c.Λ.F := c.res
  have a1 : c.Λ.colMap s c.H (c.Λ.theta s c.H) w = c.Λ.colMap s c.H (ζ c) w + c.Λ.colMap s c.H b₀ w := by
    rw [← c.Λ.colMap_add]; simp only [hζ, sub_add_cancel]
  have a2 : c.Λ.colMap s c.H' (ζ c - ζ' c) w = c.Λ.colMap s c.H' (ζ c) w - c.Λ.colMap s c.H' (ζ' c) w := by
    rw [sub_eq_add_neg, c.Λ.colMap_add, ← neg_one_smul ℝ (ζ' c), c.Λ.colMap_smul]; ring
  have a3 : c.Λ.proj s c.Λ.F (c.Λ.KF (x c)) w = -c.Λ.colMap s c.H' (ζ' c) w := by
    have a4 := c.Λ.colMap_smul s c.H' (-1) ((c.Λ.gram s c.H')⁻¹.mulVec (c.Λ.colAdj s c.H' (c.Λ.KF (x c)))) w
    rw [neg_one_smul] at a4
    simp only [hζ', Matrix.mulVec_neg]
    rw [a4, Space.proj, h]
    ring
  rw [c.Λ.g_eq, Space.Dg, a1, a2, a3]
  ring

end SGF.SlowText.Data
