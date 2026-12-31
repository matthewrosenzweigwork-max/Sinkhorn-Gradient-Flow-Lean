module

public import SinkhornGradientFlow.Slow.Defs
public import SinkhornGradientFlow.Slow.Basis
public import SinkhornGradientFlow.Slow.Targets
import SinkhornGradientFlow.Slow.Force
import SinkhornGradientFlow.Slow.GramSolve
import SinkhornGradientFlow.Slow.ZeroMean
import SinkhornGradientFlow.Slow.CurveMoments
import SinkhornGradientFlow.Slow.DampedField
import SinkhornGradientFlow.Slow.ForcedDecay
import SinkhornGradientFlow.Slow.MomentLipschitz

/-! # Proposition C.11: the linearized field on functions of the site pair (l. 18262–18284) -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText.Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

variable (D) in
/-- the column `r_α(F)` as a function of the site pair -/
def colF (α : Ix J e e') (j : Fin D.S.n × Fin D.S'.n) : ℝ := dLast α (D.at' j (nodeF D.h D.S D.S' j))

variable (D) in
/-- `⟨r_α(F), y⟩` for a function `y` of the site pair -/
def pairF (α : Ix J e e') : (Fin D.S.n × Fin D.S'.n → ℝ) →ₗ[ℝ] ℝ where
  toFun y := ∑ j, D.wt j * (D.colF α j * y j)
  map_add' y y' := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by rw [Pi.add_apply]; ring
  map_smul' r y := by rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul]; ring

variable (D) in
/-- `K_F` on functions of the site pair -/
def siteK : (Fin D.S.n × Fin D.S'.n → ℝ) →ₗ[ℝ] (Fin D.S.n × Fin D.S'.n → ℝ) :=
  ∑ α ∈ orders J e e' 49 49, (fact α)⁻¹ • (D.pairF α).smulRight (D.colF α)

variable (s : D.Selection)

/-- the Gram matrix at `F` through the site pairs -/
def siteGram : Matrix s.idxR s.idxR ℝ := fun γ γ' => ∑ j, D.wt j * (D.colF γ j * D.colF γ' j)

open Classical in
/-- `P(F)` on functions of the site pair -/
def siteP : (Fin D.S.n × Fin D.S'.n → ℝ) →ₗ[ℝ] (Fin D.S.n × Fin D.S'.n → ℝ) :=
  ∑ γ : s.idxR, ∑ γ' : s.idxR, (siteGram s)⁻¹ γ γ' • (D.pairF γ').smulRight (D.colF γ)

/-- `(I - P(F)) K_F` on functions of the site pair -/
def siteA : (Fin D.S.n × Fin D.S'.n → ℝ) →ₗ[ℝ] (Fin D.S.n × Fin D.S'.n → ℝ) := D.siteK - siteP s ∘ₗ D.siteK

theorem siteA_apply (y : Fin D.S.n × Fin D.S'.n → ℝ) (j) : siteA s y j = D.siteK y j - siteP s (D.siteK y) j := by
  rw [siteA, LinearMap.sub_apply, LinearMap.comp_apply, Pi.sub_apply]

theorem siteK_apply (y : Fin D.S.n × Fin D.S'.n → ℝ) (j) : D.siteK y j = ∑ α ∈ orders J e e' 49 49, D.colF α j * D.pairF α y / fact α := by
  rw [siteK, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smulRight_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

open Classical in
theorem siteP_apply (y : Fin D.S.n × Fin D.S'.n → ℝ) (j) : siteP s y j = ∑ γ : s.idxR, (siteGram s)⁻¹.mulVec (fun γ' => D.pairF γ' y) γ * D.colF γ j := by
  rw [siteP, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [LinearMap.sum_apply, Finset.sum_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun γ' _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smulRight_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- the pairing on the labels -/
theorem Space.integral_colF (Λ : D.Space) (α : Ix J e e') (y : Fin D.S.n × Fin D.S'.n → ℝ) : ∫ w, Λ.col Λ.F α w * y (Λ.lab w).1 ∂Λ.P = D.pairF α y :=
  Λ.integral_site fun j => D.colF α j * y j

theorem Space.gram_F (Λ : D.Space) : Λ.gram s Λ.F = siteGram s := by
  funext γ γ'
  exact Λ.integral_site fun j => D.colF γ j * D.colF γ' j

theorem Space.proj_F (Λ : D.Space) (y : Fin D.S.n × Fin D.S'.n → ℝ) (w : Λ.Ω) : Λ.proj s Λ.F (fun w => y (Λ.lab w).1) w = siteP s y (Λ.lab w).1 := by
  classical
  rw [siteP_apply, Space.proj, Space.colMap, Λ.gram_F]
  have e : Λ.colAdj s Λ.F (fun w => y (Λ.lab w).1) = fun γ' : s.idxR => D.pairF γ' y := funext fun γ => Λ.integral_colF γ y
  rw [e]
  rfl

variable {s}
variable {cs : ℝ} (hcs : IsGramBound s cs)

variable (D) in
/-- the labels themselves as a label space -/
def labSpace : D.Space where
  Ω := D.Lb
  P := labelMeasure D.B D.S D.S'
  lab := id
  law := HasLaw.id

include hcs in
theorem siteGram_form (b : s.idxR → ℝ) : cs * ∑ γ, b γ ^ 2 ≤ ∑ γ, b γ * (siteGram s).mulVec b γ := by
  have h := gram_curve s hcs (ρ := 1) ⟨zero_le_one, le_rfl⟩ D.labSpace b
  have mF : MemLp D.labSpace.F 400 D.labSpace.P := D.memLp_F D.labSpace 400
  rwa [Space.curve_one, ← D.labSpace.gram_form s mF, Space.gram_F] at h

include hcs in
/-- `⟨r_γ(F), P(F) y⟩ = ⟨r_γ(F), y⟩` -/
theorem pairF_siteP (y : Fin D.S.n × Fin D.S'.n → ℝ) (γ : s.idxR) : D.pairF γ (siteP s y) = D.pairF γ y := by
  classical
  have h := congrFun (mulVec_inv hcs.1 (siteGram_form hcs) fun γ' : s.idxR => D.pairF γ' y) γ
  rw [← h, Matrix.mulVec, dotProduct]
  change ∑ j, D.wt j * (D.colF γ j * siteP s y j) = _
  simp only [siteP_apply, siteGram, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun γ' _ => Finset.sum_congr rfl fun j _ => by ring

theorem siteP_congr {y y' : Fin D.S.n × Fin D.S'.n → ℝ} (h : ∀ γ : s.idxR, D.pairF γ y = D.pairF γ y') : siteP s y = siteP s y' := by
  classical
  funext j
  simp only [siteP_apply, h]

include hcs in
theorem siteP_siteP (y : Fin D.S.n × Fin D.S'.n → ℝ) : siteP s (siteP s y) = siteP s y := siteP_congr (pairF_siteP hcs y)

include hcs in
theorem siteP_siteA (y : Fin D.S.n × Fin D.S'.n → ℝ) : siteP s (siteA s y) = 0 := by
  have e : siteA s y = D.siteK y - siteP s (D.siteK y) := by rw [siteA, LinearMap.sub_apply, LinearMap.comp_apply]
  rw [e, map_sub, siteP_siteP hcs, sub_self]

theorem sum_mul_siteP {z : Fin D.S.n × Fin D.S'.n → ℝ} (hz : ∀ γ : s.idxR, D.pairF γ z = 0) (y : Fin D.S.n × Fin D.S'.n → ℝ) :
    ∑ j, D.wt j * (z j * siteP s y j) = 0 := by
  classical
  simp only [siteP_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun γ _ => ?_
  have h1 : ∑ j, D.wt j * (D.colF γ j * z j) = 0 := hz γ
  calc _ = (siteGram s)⁻¹.mulVec (fun γ' : s.idxR => D.pairF γ' y) γ * ∑ j, D.wt j * (D.colF γ j * z j) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ = 0 := by rw [h1, mul_zero]

theorem sum_mul_siteK (z : Fin D.S.n × Fin D.S'.n → ℝ) : ∑ j, D.wt j * (z j * D.siteK z j) = ∑ α ∈ orders J e e' 49 49, D.pairF α z ^ 2 / fact α := by
  simp only [siteK_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  have h : ∑ j, D.wt j * (D.colF α j * z j) = D.pairF α z := rfl
  calc _ = D.pairF α z / fact α * ∑ j, D.wt j * (D.colF α j * z j) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [h]; ring

include hcs in
theorem siteA_nonneg {z : Fin D.S.n × Fin D.S'.n → ℝ} (hz : siteP s z = 0) : 0 ≤ ∑ j, D.wt j * (z j * siteA s z j) := by
  have p0 : ∀ γ : s.idxR, D.pairF γ z = 0 := fun γ => by rw [← pairF_siteP hcs z γ, hz, map_zero]
  have e : ∑ j, D.wt j * (z j * siteA s z j) = ∑ j, D.wt j * (z j * D.siteK z j) - ∑ j, D.wt j * (z j * siteP s (D.siteK z) j) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [siteA_apply]; ring
  rw [e, sum_mul_siteP p0, sub_zero, sum_mul_siteK]
  exact Finset.sum_nonneg fun α _ => div_nonneg (sq_nonneg _) (fact_pos α).le

include hcs in
/-- **l. 18262–18284** on functions of the site pair, with a source -/
theorem site_decay : ∃ C : ℝ, 0 ≤ C ∧ ∀ (T B ε : ℝ) (y f : ℝ → (Fin D.S.n × Fin D.S'.n) → ℝ), 0 ≤ T → 0 ≤ ε →
    (∀ u ∈ Icc 0 T, HasDerivWithinAt y (-siteA s (y u) + f u) (Icc 0 T) u) → (∀ u ∈ Icc 0 T, ‖f u‖ ≤ ε) → ‖y 0‖ ≤ B →
      ‖y T‖ ≤ C * (1 + T) * B + C * (1 + T) ^ 2 * ε :=
  forced_decay D.wt_pos (siteA s) (siteP s) (siteP_siteA hcs) (siteP_siteP hcs) fun _ hz => siteA_nonneg hcs hz

/-- the mean of a function on a site pair -/
def Space.mean (Λ : D.Space) (x : Λ.Ω → ℝ) (j : Fin D.S.n × Fin D.S'.n) : ℝ := (D.wt j)⁻¹ * ∫ w in {w | (Λ.lab w).1 = j}, x w ∂Λ.P

theorem Space.integral_col_mean (Λ : D.Space) (α : Ix J e e') {x : Λ.Ω → ℝ} (hx : Integrable x Λ.P) : ∫ w, Λ.col Λ.F α w * x w ∂Λ.P = D.pairF α (Λ.mean x) := by
  refine (Λ.integral_site_mul (D.colF α) hx).trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [Space.mean]
  have := (D.wt_pos j).ne'
  field_simp

/-- the linearized field through the means on the site pairs -/
theorem Space.Dg_eq (Λ : D.Space) {x : Λ.Ω → ℝ} (hx : Integrable x Λ.P) (w : Λ.Ω) : Λ.Dg s x w = -D.kappa * x w - siteA s (Λ.mean x) (Λ.lab w).1 := by
  have e : Λ.KF x = fun w => D.siteK (Λ.mean x) (Λ.lab w).1 := funext fun w => by
    rw [Space.KF, siteK_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Λ.integral_col_mean α hx]
    rfl
  rw [Space.Dg, e, Λ.proj_F, siteA_apply]

attribute [irreducible] siteA siteK siteP Space.mean

end SGF.SlowText.Data
