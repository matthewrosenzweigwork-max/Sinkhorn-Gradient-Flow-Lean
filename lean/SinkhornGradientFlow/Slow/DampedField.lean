module

public import SinkhornGradientFlow.Slow.Defs
public import SinkhornGradientFlow.Slow.DampedCalc
import SinkhornGradientFlow.Slow.DampedTaylor
import SinkhornGradientFlow.Slow.GramSolve
import SinkhornGradientFlow.Slow.ProjectedIdentity
import SinkhornGradientFlow.Slow.CurveMoments
import SinkhornGradientFlow.Slow.MomentLipschitz
import SinkhornGradientFlow.Slow.RhoCurve

/-! # Proposition C.11: the damped field near `F` (l. 18218–18261) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText.Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'} (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs)

include hcs

/-- the Gram bound on a small ball about `F` -/
theorem exists_gramLow : ∃ R₀ : ℝ, 0 < R₀ ∧ R₀ ≤ 1 / 2 ∧ GramLow s (3 / 2 * cs) R₀ := by
  set B := ∑ ij, |nodeF D.h D.S D.S' ij| with hB
  have B0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨C, C0, hC⟩ := exists_moment_lipschitz D (K := 1 + B) (by linarith)
  have c0 := hcs.1
  set n : ℝ := (Fintype.card s.idxR : ℝ) with hn
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  have p : 0 < 2 * (C * n + 1) := by positivity
  refine ⟨min (1 / 2) (cs / (2 * (C * n + 1))), lt_min (by norm_num) (div_pos c0 p), min_le_left _ _, by positivity, fun Λ H hm hH b => ?_⟩
  set R := min (1 / 2) (cs / (2 * (C * n + 1))) with hR
  have R0 : 0 ≤ R := le_min (by norm_num) (div_pos c0 p).le
  have hR1 : R ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hR2 : C * n * R ≤ cs / 2 := by
    have h1 : R * (2 * (C * n + 1)) ≤ cs := (le_div_iff₀ p).1 (min_le_right _ _)
    nlinarith [mul_nonneg C0 n0]
  obtain ⟨-, m1, b1⟩ := Λ.near_F R0 hm hH
  have mF : MemLp Λ.F 400 Λ.P := D.memLp_F Λ 400
  obtain ⟨-, -, b2⟩ := Λ.near_F (H := Λ.F) le_rfl mF.aestronglyMeasurable (ae_of_all _ fun w => by rw [sub_self, abs_zero])
  have hd := (hC Λ H Λ.F m1 mF (b1.trans (ENNReal.ofReal_le_ofReal (by linarith))) (b2.trans (ENNReal.ofReal_le_ofReal (by linarith)))).1
  have hr : √(∫ w, (H w - Λ.F w) ^ 2 ∂Λ.P) ≤ R := by
    refine Real.sqrt_le_iff.2 ⟨R0, ?_⟩
    have h1 := integral_mono_of_nonneg (μ := Λ.P) (f := fun w => (H w - Λ.F w) ^ 2) (g := fun _ => R ^ 2) (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _)
      (hH.mono fun w hw => by change (H w - Λ.F w) ^ 2 ≤ R ^ 2; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2)
    rwa [integral_const, probReal_univ, one_smul] at h1
  have gF : 2 * cs * ∑ γ, b γ ^ 2 ≤ ∑ γ, b γ * (Λ.gram s Λ.F).mulVec b γ := by
    have h1 := gram_curve_two s hcs (ρ := 1) ⟨zero_le_one, le_rfl⟩ Λ b
    rwa [Λ.curve_one, ← Λ.gram_form s mF] at h1
  have key : |∑ γ, b γ * (Λ.gram s H).mulVec b γ - ∑ γ, b γ * (Λ.gram s Λ.F).mulVec b γ| ≤ C * R * (n * ∑ γ, b γ ^ 2) := by
    have e : ∑ γ, b γ * (Λ.gram s H).mulVec b γ - ∑ γ, b γ * (Λ.gram s Λ.F).mulVec b γ = ∑ γ, ∑ γ', b γ * ((Λ.gram s H γ γ' - Λ.gram s Λ.F γ γ') * b γ') := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [← Finset.mul_sum, ← mul_sub, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, ← Finset.sum_sub_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
    rw [e]
    calc _ ≤ ∑ γ, ∑ γ', C * R * (|b γ| * |b γ'|) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ' _ => ?_))
          rw [abs_mul, abs_mul]
          have h1 := (hd γ γ' (degree_of_idxR s γ) (degree_of_idxR s γ')).trans (mul_le_mul_of_nonneg_left hr C0)
          calc _ ≤ |b γ| * (C * R * |b γ'|) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) (abs_nonneg _)
            _ = _ := by ring
      _ = C * R * (∑ γ, |b γ|) ^ 2 := by
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun γ _ => by rw [Finset.mul_sum]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg C0 R0)
          have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset s.idxR)) (f := fun γ => |b γ|)
          simp only [sq_abs] at h1
          exact h1
  have S0 : 0 ≤ ∑ γ, b γ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : C * R * (n * ∑ γ, b γ ^ 2) ≤ cs / 2 * ∑ γ, b γ ^ 2 := by
    calc _ = C * n * R * ∑ γ, b γ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hR2 S0
  have h3 := (abs_le.1 key).1
  linarith

omit hcs in
/-- the constraint values under the damped field: `C^* g = -κ m` -/
theorem colAdj_g {k R : ℝ} (hG : GramLow s k R) (R0 : 0 ≤ R) (Λ : D.Space) {H : Λ.Ω → ℝ} (hm : AEStronglyMeasurable H Λ.P) (hH : ∀ᵐ w ∂Λ.P, |H w - Λ.F w| ≤ R) (γ : s.idxR) :
    Λ.colAdj s H (Λ.g s H) γ = -D.kappa * Λ.m s H γ := by
  have m1 := (Λ.near_F R0 hm hH).2.1
  have e : Λ.g s H = Λ.U H + (-1 : ℝ) • Λ.colMap s H (Λ.theta s H) := funext fun w => by rw [Λ.g_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e, Λ.colAdj_add s m1 (Λ.memLp_U m1) ((Λ.memLp_colMap s m1 _).const_smul _), Λ.colAdj_smul, Λ.colAdj_colMap s m1, Space.gram_theta hG Λ (hG.2 Λ H hm hH)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit hcs in
/-- the distance of the damped field to the projected field -/
theorem exists_g_sub_f {k R : ℝ} (hG : GramLow s k R) (R0 : 0 ≤ R) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : D.Space) (H : Λ.Ω → ℝ), AEStronglyMeasurable H Λ.P → (∀ᵐ w ∂Λ.P, |H w - Λ.F w| ≤ R) →
    ∀ᵐ w ∂Λ.P, |Λ.g s H w - Λ.f s H w| ≤ C * ∑ γ, |Λ.m s H γ| := by
  classical
  obtain ⟨C₁, h1, hC₁⟩ := exists_col_sup D
  set B := ∑ ij, |nodeF D.h D.S D.S' ij| with hB
  have B0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have k0 := D.kappa_pos
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = C₁ * (1 + (R + B)) ^ 48 := ⟨_, rfl⟩
  have M0 : 0 ≤ M := hM ▸ mul_nonneg (zero_le_one.trans h1) (pow_nonneg (by linarith) _)
  have c0 := hG.1
  refine ⟨D.kappa * ((Fintype.card s.idxR : ℝ) * (M / k)), mul_nonneg k0.le (mul_nonneg (Nat.cast_nonneg _) (div_nonneg M0 c0.le)), fun Λ H hm hH => ?_⟩
  filter_upwards [(Λ.near_F R0 hm hH).1] with w hw
  have e : Λ.g s H w - Λ.f s H w = -(D.kappa * Λ.colMap s H ((Λ.gram s H)⁻¹.mulVec (Λ.m s H)) w) := by rw [Space.g]; ring
  rw [e, abs_neg, abs_mul, abs_of_pos k0, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ k0.le
  rw [Space.colMap]
  calc _ ≤ ∑ γ : s.idxR, (∑ γ, |Λ.m s H γ|) / k * M := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
        rw [abs_mul]
        exact mul_le_mul (abs_inv_mulVec_le c0 (hG.2 Λ H hm hH) _ γ) (hM ▸ hC₁ Λ H w _ hw γ (degree_of_idxR s γ)) (abs_nonneg _) (div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) c0.le)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; ring

/-- **l. 18218–18261**: the damped field near `F`: `C^* g = -κ m`, its distance to `f`, its derivative at `F` and the bounds in
the supremum norm; no constant depends on `t` or on the label space -/
theorem damped_field : ∃ R₀ C : ℝ, 0 < R₀ ∧ ∀ (Λ : D.Space) (H H' : Λ.Ω → ℝ), Measurable H → Measurable H' →
    (∀ᵐ w ∂Λ.P, |H w - Λ.F w| ≤ R₀) → (∀ᵐ w ∂Λ.P, |H' w - Λ.F w| ≤ R₀) →
      (∀ b : s.idxR → ℝ, 3 / 2 * cs * ∑ γ, b γ ^ 2 ≤ ∫ w, Λ.colMap s H b w ^ 2 ∂Λ.P) ∧
      (∀ γ, Λ.colAdj s H (Λ.g s H) γ = -D.kappa * Λ.m s H γ) ∧
      (∀ᵐ w ∂Λ.P, |Λ.g s H w - Λ.f s H w| ≤ C * ∑ γ, |Λ.m s H γ|) ∧ (∀ w, Λ.g s Λ.F w = 0) ∧
      (∀ r, (∀ᵐ w ∂Λ.P, |H w - H' w| ≤ r) → ∀ᵐ w ∂Λ.P, |Λ.g s H w - Λ.g s H' w| ≤ C * r) ∧
      ∀ r, (∀ᵐ w ∂Λ.P, |H w - Λ.F w| ≤ r) →
        ∀ᵐ w ∂Λ.P, |Λ.g s H w - Λ.Dg s (fun w => H w - Λ.F w) w| ≤ C * r ^ 2 := by
  obtain ⟨R₀, R0, R1, hG⟩ := exists_gramLow s hcs
  obtain ⟨C₁, C10, h1⟩ := exists_g_sub_f s hG R0.le
  obtain ⟨-, C₂, C20, h2⟩ := big_g_diff (Q := fun _ _ => True) hG
  obtain ⟨-, C₃, C30, h3⟩ := big_g_taylor s hG
  refine ⟨R₀, C₁ + C₂ + C₃, R0, fun Λ H H' mH mH' hH hH' => ⟨fun b => ?_, colAdj_g s hG R0.le Λ mH.aestronglyMeasurable hH, ?_, g_F s hcs Λ, fun r hr => ?_, fun r hr => ?_⟩⟩
  · rw [← Λ.gram_form s (Λ.near_F R0.le mH.aestronglyMeasurable hH).2.1]
    exact hG.2 Λ H mH.aestronglyMeasurable hH b
  · refine (h1 Λ H mH.aestronglyMeasurable hH).mono fun w hw => hw.trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  · obtain ⟨w₀, hw₀⟩ := hr.exists
    have r0 : 0 ≤ r := (abs_nonneg _).trans hw₀
    have d : ∀ᵐ w ∂Λ.P, |H w - H' w| ≤ min r 1 := by
      filter_upwards [hr, hH, hH'] with w a b c
      refine le_min a ?_
      calc |H w - H' w| = |(H w - Λ.F w) - (H' w - Λ.F w)| := by rw [sub_sub_sub_cancel_right]
        _ ≤ _ := (abs_sub _ _).trans (by linarith)
    refine (h2 ⟨Λ, H, H', min r 1, mH.aestronglyMeasurable, mH'.aestronglyMeasurable, le_min r0 zero_le_one, min_le_right _ _, hH, hH', d, trivial⟩).mono fun w hw => hw.trans ?_
    rw [pow_one]
    exact mul_le_mul (by linarith) (min_le_left _ _) (le_min r0 zero_le_one) (by linarith)
  · obtain ⟨w₀, hw₀⟩ := hr.exists
    have r0 : 0 ≤ r := (abs_nonneg _).trans hw₀
    have d : ∀ᵐ w ∂Λ.P, |H w - Λ.F w| ≤ min r 1 := by
      filter_upwards [hr, hH] with w a b
      exact le_min a (b.trans (R1.trans (by norm_num)))
    refine (h3 ⟨Λ, H, Λ.F, min r 1, mH.aestronglyMeasurable, (D.memLp_F Λ 400).aestronglyMeasurable, le_min r0 zero_le_one, min_le_right _ _, hH,
      ae_of_all _ fun w => by rw [sub_self, abs_zero]; exact R0.le, d, rfl⟩).mono fun w hw => hw.trans ?_
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (le_min r0 zero_le_one) (min_le_left _ _) 2) (pow_nonneg (le_min r0 zero_le_one) _) (by linarith)

end SGF.SlowText.Data
