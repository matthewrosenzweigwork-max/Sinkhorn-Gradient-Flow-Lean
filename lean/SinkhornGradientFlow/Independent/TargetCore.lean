module

public import SinkhornGradientFlow.Independent.TargetAssemble

/-! # Lemma `ng:lem:code-target` (line 16571): densities, Hessian and ratio bounds of `p_t` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Finset SGF
open scoped ENNReal NNReal ContDiff InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.Target

open SGF.CodePair

section scalar

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma abs_log_one_add {x : ℝ} (hx : |x| ≤ 1 / 2) : |Real.log (1 + x)| ≤ 2 * |x| := by
  obtain ⟨l, u⟩ := abs_le.1 hx
  have pos : 0 < 1 + x := by linarith
  have up := Real.log_le_sub_one_of_pos pos
  have low := Real.one_sub_inv_le_log_of_pos pos
  have inv : -(2 * |x|) ≤ 1 - (1 + x)⁻¹ := by
    have e : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
    rw [e, le_div_iff₀ pos]
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]; nlinarith
    · rw [abs_of_nonpos h]; nlinarith
  rw [abs_le]
  refine ⟨inv.trans low, ?_⟩
  have := le_abs_self x
  have := abs_nonneg x
  linarith

/-- the first two derivatives of `log (1 + R)` and every derivative of `1 + R` -/
lemma log_bounds {R : V → ℝ} (sm : ContDiff ℝ ∞ R) (small : ∀ z, |R z| ≤ 1 / 2) {b : ℕ → ℝ}
    (hb : ∀ k z, ‖iteratedFDeriv ℝ k R z‖ ≤ b k) (z : V) (k : ℕ) (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (fun z => Real.log (1 + R z)) z‖ ≤ 2 * b 0 + 2 * b 1 + 2 * b 2 + 4 * b 1 ^ 2 := by
  have pos : ∀ y, 1 / 2 ≤ 1 + R y := fun y => by have := (abs_le.1 (small y)).1; linarith
  have ne : ∀ y, 1 + R y ≠ 0 := fun y => by have := pos y; positivity
  have bn : ∀ k, 0 ≤ b k := fun k => (norm_nonneg _).trans (hb k z)
  have hd : ∀ y, HasFDerivAt R (fderiv ℝ R y) y := fun y => ((sm.differentiable (by simp)) y).hasFDerivAt
  have hd2 : ∀ y, HasFDerivAt (fderiv ℝ R) (fderiv ℝ (fderiv ℝ R) y) y := fun y =>
    (((sm.fderiv_right (m := ∞) (by norm_num)).differentiable (by simp)) y).hasFDerivAt
  have U1 : fderiv ℝ (fun z => Real.log (1 + R z)) = fun y => (1 + R y)⁻¹ • fderiv ℝ R y :=
    funext fun y => (((hd y).const_add 1).log (ne y)).fderiv
  have inv : ‖(1 + R z)⁻¹‖ ≤ 2 := by
    have p := pos z
    rw [Real.norm_of_nonneg (by positivity), inv_le_comm₀ (by positivity) two_pos]
    linarith
  have n1 : ‖fderiv ℝ R z‖ ≤ b 1 := by rw [← norm_iteratedFDeriv_one]; exact hb 1 z
  have n2 : ‖fderiv ℝ (fderiv ℝ R) z‖ ≤ b 2 := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact hb 2 z
  have s := sq_nonneg (b 1)
  have := bn 0
  have := bn 1
  have := bn 2
  interval_cases k
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    have h0 : |R z| ≤ b 0 := by
      have := hb 0 z
      rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    exact (abs_log_one_add (small z)).trans (by linarith)
  · rw [norm_iteratedFDeriv_one, U1]
    rw [norm_smul]
    exact (mul_le_mul inv n1 (norm_nonneg _) zero_le_two).trans (by linarith)
  · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, U1]
    have i : HasFDerivAt (fun y => (1 + R y)⁻¹) (-((1 + R z) ^ 2)⁻¹ • fderiv ℝ R z) z :=
      (hasDerivAt_inv (ne z)).comp_hasFDerivAt z ((hd z).const_add 1)
    have j : HasFDerivAt (fun y => (1 + R y)⁻¹ • fderiv ℝ R y)
        ((1 + R z)⁻¹ • fderiv ℝ (fderiv ℝ R) z
          + (-((1 + R z) ^ 2)⁻¹ • fderiv ℝ R z).smulRight (fderiv ℝ R z)) z := i.smul (hd2 z)
    rw [j.fderiv]
    refine (norm_add_le _ _).trans ?_
    have a : ‖(1 + R z)⁻¹ • fderiv ℝ (fderiv ℝ R) z‖ ≤ 2 * b 2 := by
      refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
      exact mul_le_mul inv n2 (ContinuousLinearMap.opNorm_nonneg _) zero_le_two
    have q : ‖-((1 + R z) ^ 2)⁻¹ • fderiv ℝ R z‖ ≤ 4 * b 1 := by
      rw [norm_smul]
      refine mul_le_mul ?_ n1 (norm_nonneg _) (by norm_num)
      rw [norm_neg, norm_inv, norm_pow, ← inv_pow, ← norm_inv]
      exact (pow_le_pow_left₀ (norm_nonneg _) inv 2).trans (by norm_num)
    have c : ‖(-((1 + R z) ^ 2)⁻¹ • fderiv ℝ R z).smulRight (fderiv ℝ R z)‖ ≤ 4 * b 1 ^ 2 := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact (mul_le_mul q n1 (norm_nonneg _) (by linarith)).trans_eq (by ring)
    exact (add_le_add a c).trans (by linarith)

lemma ratio_bounds {R : V → ℝ} (small : ∀ z, |R z| ≤ 1 / 2) {b : ℕ → ℝ} (sm : ContDiff ℝ ∞ R)
    (hb : ∀ k z, ‖iteratedFDeriv ℝ k R z‖ ≤ b k) (k : ℕ) (z : V) :
    ‖iteratedFDeriv ℝ k (fun z => 1 + R z) z‖ ≤ 2 + b k := by
  have bn : 0 ≤ b k := (norm_nonneg _).trans (hb k z)
  rcases eq_or_ne k 0 with rfl | k0
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    have := small z
    rw [abs_one]; linarith
  · have e : (fun z => 1 + R z) = (fun _ : V => (1 : ℝ)) + R := rfl
    have smk : ContDiff ℝ k R := sm.of_le (m := (k : ℕ∞ω)) (by exact_mod_cast le_top)
    rw [e, iteratedFDeriv_add_apply contDiffAt_const smk.contDiffAt, iteratedFDeriv_const_of_ne k0,
      Pi.zero_apply, zero_add]
    exact (hb k z).trans (by linarith)

end scalar

/-! ## the Hessian -/

variable {σ₁ σ₂ : Type} [Fintype σ₁] [Fintype σ₂]

lemma iF2_comp {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →L[ℝ] W) {U : W → ℝ} (sm : ContDiff ℝ 2 U) (z u : V) :
    iteratedFDeriv ℝ 2 (U ∘ L) z ![u, u] = iteratedFDeriv ℝ 2 U (L z) ![L u, L u] := by
  rw [L.iteratedFDeriv_comp_right sm z (i := 2) le_rfl, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine congrArg _ (funext fun j => ?_)
  fin_cases j <;> rfl

/-- **`0.93 I ≺ D²(-log p_t) ≺ 1.05 I`** -/
lemma hess_target {r₁ : EuclideanSpace ℝ σ₁ → ℝ} {r₂ : EuclideanSpace ℝ σ₂ → ℝ} {B δ : ℝ}
    (a1 : AnalyticOnNhd ℝ r₁ univ) (a2 : AnalyticOnNhd ℝ r₂ univ) (p1 : ∀ x, 0 < r₁ x) (p2 : ∀ x, 0 < r₂ x)
    (g1 : HessianGE (1 - δ) fun x => -Real.log (r₁ x)) (l1 : HessianLE (1 + δ) fun x => -Real.log (r₁ x))
    (g2 : HessianGE (1 - δ) fun x => -Real.log (r₂ x)) (l2 : HessianLE (1 + δ) fun x => -Real.log (r₂ x))
    (δle : δ ≤ 0.01) (B0 : 0 < B) (Bgt : 1 < B ^ 2) (Blt : B ^ 2 < 1.05)
    {R : Joint σ₁ σ₂ → ℝ} (sm : ContDiff ℝ ∞ R) (small : ∀ z, |R z| ≤ 1 / 2) {b1 b2 : ℝ}
    (d1 : ∀ z, ‖fderiv ℝ R z‖ ≤ b1) (d2 : ∀ z, ‖fderiv ℝ (fderiv ℝ R) z‖ ≤ b2) (E : 2 * b2 + 4 * b1 ^ 2 ≤ 0.01)
    (z u : Joint σ₁ σ₂) (u0 : u ≠ 0) :
    0.93 * ‖u‖ ^ 2 < iteratedFDeriv ℝ 2 (fun z => -Real.log ((1 + R z) * base r₁ r₂ B z)) z ![u, u] ∧
      iteratedFDeriv ℝ 2 (fun z => -Real.log ((1 + R z) * base r₁ r₂ B z)) z ![u, u] < 1.05 * ‖u‖ ^ 2 := by
  have pos : ∀ y, 0 < 1 + R y := fun y => by have := (abs_le.1 (small y)).1; linarith
  set φ := fun H => -Real.log (gaussianPDFReal 0 ⟨B ^ 2, sq_nonneg B⟩ H) with hφ
  set U1 := fun x => -Real.log (r₁ x) with hU1
  set U2 := fun x => -Real.log (r₂ x) with hU2
  set W := fun z => -Real.log (1 + R z) with hW
  have s1 : ContDiff ℝ 2 U1 := (a1.contDiff.log fun x => (p1 x).ne').neg
  have s2 : ContDiff ℝ 2 U2 := (a2.contDiff.log fun x => (p2 x).ne').neg
  have s3 : ContDiff ℝ 2 φ := (hess_line B B0 0 0).1
  have s4 : ContDiff ℝ 2 W :=
    ((contDiff_const.add (contDiff_infty.1 sm 2)).log fun x => (pos x).ne').neg
  have e : (fun z => -Real.log ((1 + R z) * base r₁ r₂ B z))
      = (U1 ∘ (L1 : Joint σ₁ σ₂ →L[ℝ] _)) + (U2 ∘ (L2 : Joint σ₁ σ₂ →L[ℝ] _))
        + (φ ∘ (L3 : Joint σ₁ σ₂ →L[ℝ] ℝ)) + W := by
    funext y
    have q : 0 < gaussianPDFReal 0 ⟨B ^ 2, sq_nonneg B⟩ (lastCoord y) := gaussianPDFReal_pos _ _ _ (var_ne B0)
    simp only [Pi.add_apply, Function.comp_apply, L1_apply, L2_apply, L3_apply, hU1, hU2, hφ, hW, base]
    rw [Real.log_mul (pos y).ne' (mul_pos (mul_pos (p1 _) (p2 _)) q).ne',
      Real.log_mul (mul_pos (p1 _) (p2 _)).ne' q.ne', Real.log_mul (p1 _).ne' (p2 _).ne']
    ring
  have c1 : ContDiff ℝ 2 (U1 ∘ (L1 : Joint σ₁ σ₂ →L[ℝ] _)) := s1.comp (ContinuousLinearMap.contDiff _)
  have c2 : ContDiff ℝ 2 (U2 ∘ (L2 : Joint σ₁ σ₂ →L[ℝ] _)) := s2.comp (ContinuousLinearMap.contDiff _)
  have c3 : ContDiff ℝ 2 (φ ∘ (L3 : Joint σ₁ σ₂ →L[ℝ] ℝ)) := s3.comp (ContinuousLinearMap.contDiff _)
  have c12 : ContDiff ℝ 2 (U1 ∘ (L1 : Joint σ₁ σ₂ →L[ℝ] _) + U2 ∘ (L2 : Joint σ₁ σ₂ →L[ℝ] _)) := c1.add c2
  have c123 : ContDiff ℝ 2 (U1 ∘ (L1 : Joint σ₁ σ₂ →L[ℝ] _) + U2 ∘ (L2 : Joint σ₁ σ₂ →L[ℝ] _)
      + φ ∘ (L3 : Joint σ₁ σ₂ →L[ℝ] ℝ)) := c12.add c3
  have val : iteratedFDeriv ℝ 2 (fun z => -Real.log ((1 + R z) * base r₁ r₂ B z)) z ![u, u]
      = iteratedFDeriv ℝ 2 U1 (blockOne z) ![blockOne u, blockOne u]
        + iteratedFDeriv ℝ 2 U2 (blockTwo z) ![blockTwo u, blockTwo u]
        + lastCoord u ^ 2 / B ^ 2 + iteratedFDeriv ℝ 2 W z ![u, u] := by
    rw [e, iteratedFDeriv_add_apply c123.contDiffAt s4.contDiffAt,
      iteratedFDeriv_add_apply c12.contDiffAt c3.contDiffAt,
      iteratedFDeriv_add_apply c1.contDiffAt c2.contDiffAt]
    simp only [add_apply]
    rw [iF2_comp (L1 : Joint σ₁ σ₂ →L[ℝ] EuclideanSpace ℝ σ₁) s1,
      iF2_comp (L2 : Joint σ₁ σ₂ →L[ℝ] EuclideanSpace ℝ σ₂) s2, iF2_comp (L3 : Joint σ₁ σ₂ →L[ℝ] ℝ) s3,
      (hess_line B B0 _ _).2]
    rfl
  have W2 := abs_le.1 (hess_log sm small d1 d2 z u)
  have n : ‖u‖ ^ 2 = ‖blockOne u‖ ^ 2 + ‖blockTwo u‖ ^ 2 + lastCoord u ^ 2 := normSq_split u
  have up : 0 < ‖u‖ ^ 2 := by have := norm_pos_iff.2 u0; positivity
  have h1 := g1 (blockOne z) (blockOne u)
  have h2 := g2 (blockTwo z) (blockTwo u)
  have k1 := l1 (blockOne z) (blockOne u)
  have k2 := l2 (blockTwo z) (blockTwo u)
  have B2 : 0 < B ^ 2 := by positivity
  have low : 0.952 * lastCoord u ^ 2 ≤ lastCoord u ^ 2 / B ^ 2 := by
    rw [le_div_iff₀ B2]
    nlinarith [sq_nonneg (lastCoord u)]
  have high : lastCoord u ^ 2 / B ^ 2 ≤ lastCoord u ^ 2 := by
    rw [div_le_iff₀ B2]
    nlinarith [sq_nonneg (lastCoord u)]
  have E' := mul_le_mul_of_nonneg_right E up.le
  have q1 := mul_le_mul_of_nonneg_right δle (sq_nonneg ‖blockOne u‖)
  have q2 := mul_le_mul_of_nonneg_right δle (sq_nonneg ‖blockTwo u‖)
  have := sq_nonneg ‖blockOne u‖
  have := sq_nonneg ‖blockTwo u‖
  have := sq_nonneg (lastCoord u)
  rw [val]
  refine ⟨?_, ?_⟩
  · linarith [W2.1]
  · linarith [W2.2]

end SGF.Target
