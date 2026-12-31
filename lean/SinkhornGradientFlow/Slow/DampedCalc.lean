module

public import SinkhornGradientFlow.Slow.Defs
public import SinkhornGradientFlow.Slow.BigCalc
import SinkhornGradientFlow.Slow.Basis
import SinkhornGradientFlow.Slow.GramSolve
import SinkhornGradientFlow.Slow.CurveMoments
import SinkhornGradientFlow.Slow.SignalSplit

/-! # Proposition C.11: the damped field near `F`, Lipschitz bound and first order expansion (l. 18229–18261) -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText.Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

open Classical in
/-- the coefficients of the columns in the damped field -/
def Space.theta (Λ : D.Space) (s : D.Selection) (H : Λ.Ω → ℝ) : s.idxR → ℝ :=
  (Λ.gram s H)⁻¹.mulVec (Λ.colAdj s H (Λ.U H) + D.kappa • Λ.m s H)

/-- the damped field is `U(H)` minus one combination of the columns -/
theorem Space.g_eq (Λ : D.Space) (s : D.Selection) (H : Λ.Ω → ℝ) (w : Λ.Ω) : Λ.g s H w = Λ.U H w - Λ.colMap s H (Λ.theta s H) w := by
  classical
  rw [Space.theta, Matrix.mulVec_add, Matrix.mulVec_smul, Λ.colMap_add, Λ.colMap_smul, Space.g, Space.f, Space.proj]
  ring

theorem Space.curve_one (Λ : D.Space) : (fun w => D.Y 1 (Λ.lab w)) = Λ.F := by
  funext w
  simp [Data.Y, mixY, Space.F, Data.F]

/-- the lower bound of the Gram matrix at `H` for all `H` and `H'` of the family -/
def GramLow (s : D.Selection) (k R : ℝ) : Prop :=
  0 < k ∧ ∀ (Λ : D.Space) (H : Λ.Ω → ℝ), AEStronglyMeasurable H Λ.P → (∀ᵐ w ∂Λ.P, |H w - Λ.F w| ≤ R) →
    ∀ b : s.idxR → ℝ, k * ∑ γ, b γ ^ 2 ≤ ∑ γ, b γ * (Λ.gram s H).mulVec b γ

variable {R : ℝ} {Q : (Λ : D.Space) → (Λ.Ω → ℝ) → Prop} (s : D.Selection)

theorem big_U : Big (D := D) (R := R) (Q := Q) (fun c w => c.Λ.U c.H w) 0 :=
  (Big.sum (f := fun α c w => (2 * D.dF α - c.Λ.dAt c.H α) / fact α * c.Λ.col c.H α w) (orders J e e' 49 49) fun α _ =>
    (((Big.const (2 * D.dF α)).sub (big_dAt α)).div_const (fact α)).mulBd (big_col α)).congr fun _ _ => rfl

theorem big_U' : Big (D := D) (R := R) (Q := Q) (fun c w => c.Λ.U c.H' w) 0 :=
  (Big.sum (f := fun α c w => (2 * D.dF α - c.Λ.dAt c.H' α) / fact α * c.Λ.col c.H' α w) (orders J e e' 49 49) fun α _ =>
    (((Big.const (2 * D.dF α)).sub (big_dAt' α)).div_const (fact α)).mulBd (big_col' α)).congr fun _ _ => rfl

theorem big_U_diff : Big (D := D) (R := R) (Q := Q) (fun c w => c.Λ.U c.H w - c.Λ.U c.H' w) 1 := by
  refine (Big.sum (f := fun α c w => (2 * D.dF α - c.Λ.dAt c.H α) / fact α * (c.Λ.col c.H α w - c.Λ.col c.H' α w) - (c.Λ.dAt c.H α - c.Λ.dAt c.H' α) / fact α * c.Λ.col c.H' α w) (orders J e e' 49 49) fun α _ =>
    ((((Big.const (2 * D.dF α)).sub (big_dAt α)).div_const (fact α)).bdMul (big_col_diff α)).sub (((big_dAt_diff α).div_const (fact α)).mulBd (big_col' α))).congr fun c w => ?_
  rw [Space.U, Space.U, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun α _ => by ring

/-- the right side of the system for the coefficients -/
theorem big_rhs (γ : s.idxR) : Big (D := D) (R := R) (Q := Q) (fun c _ => (c.Λ.colAdj s c.H (c.Λ.U c.H) + D.kappa • c.Λ.m s c.H) γ) 0 :=
  ((big_colAdj s big_U γ).add ((big_dAt (γ : Ix J e e')).const_mul D.kappa)).congr fun _ _ => rfl

theorem big_rhs' (γ : s.idxR) : Big (D := D) (R := R) (Q := Q) (fun c _ => (c.Λ.colAdj s c.H' (c.Λ.U c.H') + D.kappa • c.Λ.m s c.H') γ) 0 :=
  ((big_colAdj' s big_U' γ).add ((big_dAt' (γ : Ix J e e')).const_mul D.kappa)).congr fun _ _ => rfl

theorem big_rhs_diff (γ : s.idxR) : Big (D := D) (R := R) (Q := Q) (fun c _ => (c.Λ.colAdj s c.H (c.Λ.U c.H) + D.kappa • c.Λ.m s c.H) γ - (c.Λ.colAdj s c.H' (c.Λ.U c.H') + D.kappa • c.Λ.m s c.H') γ) 1 := by
  refine (((big_colAdj_diff s big_U γ).add (big_colAdj' s big_U_diff γ)).add ((big_dAt_diff (γ : Ix J e e')).const_mul D.kappa)).congr fun c _ => ?_
  rw [big_colAdj_sub s big_U big_U' γ c]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Space.m]
  ring

variable {s} {k : ℝ} (hG : GramLow s k R)
include hG

theorem GramLow.pos (c : Pos D R Q) (b : s.idxR → ℝ) : k * ∑ γ, b γ ^ 2 ≤ ∑ γ, b γ * (c.Λ.gram s c.H).mulVec b γ := hG.2 _ _ c.mH c.near b

theorem GramLow.pos' (c : Pos D R Q) (b : s.idxR → ℝ) : k * ∑ γ, b γ ^ 2 ≤ ∑ γ, b γ * (c.Λ.gram s c.H').mulVec b γ := hG.2 _ _ c.mH' c.near' b

theorem Space.gram_theta (Λ : D.Space) {H : Λ.Ω → ℝ} (h : ∀ b : s.idxR → ℝ, k * ∑ γ, b γ ^ 2 ≤ ∑ γ, b γ * (Λ.gram s H).mulVec b γ) :
    (Λ.gram s H).mulVec (Λ.theta s H) = Λ.colAdj s H (Λ.U H) + D.kappa • Λ.m s H := by
  classical
  exact mulVec_inv hG.1 h _

theorem big_theta' (γ : s.idxR) : Big (D := D) (R := R) (Q := Q) (fun c _ => c.Λ.theta s c.H' γ) 0 :=
  big_solve hG.1 hG.pos' (fun γ => (big_rhs' s γ).congr fun c _ => by rw [Space.gram_theta hG c.Λ (hG.pos' c)]) γ

omit hG in
/-- the effect of a change of the matrix -/
theorem big_gram_mul {x : (c : Pos D R Q) → s.idxR → ℝ} {n : ℕ} (hx : ∀ γ, Big (fun c _ => x c γ) n) (γ : s.idxR) :
    Big (fun c _ => (c.Λ.gram s c.H - c.Λ.gram s c.H').mulVec (x c) γ) (1 + n) :=
  (Big.sum (f := fun (γ' : s.idxR) c _ => (c.Λ.gram s c.H γ γ' - c.Λ.gram s c.H' γ γ') * x c γ') Finset.univ fun γ' _ => (big_gram_diff s γ γ').mul (hx γ')).congr fun _ _ => rfl

theorem big_theta_diff (γ : s.idxR) : Big (D := D) (R := R) (Q := Q) (fun c _ => (c.Λ.theta s c.H - c.Λ.theta s c.H') γ) 1 := by
  refine big_solve hG.1 hG.pos (fun γ => ((big_rhs_diff s γ).sub (big_gram_mul (big_theta' hG) γ)).congr fun c _ => ?_) γ
  rw [mulVec_sub_solve (Space.gram_theta hG c.Λ (hG.pos c)) (Space.gram_theta hG c.Λ (hG.pos' c))]
  rfl

/-- the damped field is Lipschitz in the supremum norm -/
theorem big_g_diff : Big (D := D) (R := R) (Q := Q) (fun c w => c.Λ.g s c.H w - c.Λ.g s c.H' w) 1 := by
  refine ((big_U_diff.sub (big_colMap s (big_theta_diff hG))).sub (big_colMap_diff s (big_theta' hG))).congr fun c w => ?_
  rw [c.Λ.g_eq, c.Λ.g_eq, sub_eq_add_neg (c.Λ.theta s c.H), c.Λ.colMap_add, ← neg_one_smul ℝ (c.Λ.theta s c.H'), c.Λ.colMap_smul]
  ring

end SGF.SlowText.Data
