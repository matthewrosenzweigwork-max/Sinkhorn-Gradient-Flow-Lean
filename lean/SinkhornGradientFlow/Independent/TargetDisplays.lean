module

public import SinkhornGradientFlow.Independent.TargetCore

/-! # Lemma `ng:lem:code-target` (line 16596): displayed claims of the proof -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Finset SGF
open scoped ENNReal NNReal ContDiff InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.Target

open SGF.CodePair

/-- **the Gram lower bound** `∫ P² e^{-|x|²} dp_block ≥ c₀ ∫ P² e^{-|x|²} dγ ≥ c' Σ |a_α|²`, for polynomials
`P = Σ a_α x^α` of degree at most `24`; `c' = c₀ λ` with `λ` depending on the block coordinates only -/
theorem gram_block (J e : ℕ) [NeZero J] : ∃ lam > 0, ∀ (S : SiteArray J e) (δ θ₀ t₁ c₀ : ℝ) (Ck : ℕ → ℝ)
    (p : ℝ → PTwo (Blk J e)) (r : ℝ → Blk J e → ℝ), IsBlockFamily S δ θ₀ t₁ c₀ Ck p r → 0 < c₀ →
    ∀ t ∈ Set.Ioo 0 t₁, ∀ a : Ex (Fin (J - 1) ⊕ Fin e) → ℝ,
      c₀ * ∫ x, pol a x ^ 2 * wt x ∂stdGaussian (Blk J e) ≤ ∫ x, pol a x ^ 2 * wt x ∂(p t).meas ∧
        c₀ * lam * ∑ α, a α ^ 2 ≤ c₀ * ∫ x, pol a x ^ 2 * wt x ∂stdGaussian (Blk J e) := by
  obtain ⟨lam, lam0, pd⟩ := gram_gauss (σ := Fin (J - 1) ⊕ Fin e)
  refine ⟨lam, lam0, fun S δ θ₀ t₁ c₀ Ck p r H c0 t ht a => ?_⟩
  obtain ⟨ok, -, -, -⟩ := block_facts H c0 ht
  refine ⟨?_, ?_⟩
  · have le := integral_mono_measure ok.lower
      (.of_forall fun x => mul_nonneg (sq_nonneg (pol a x)) (wt_pos x).le) (gram_form ok.int a).1
    rwa [integral_smul_measure, ENNReal.toReal_ofReal c0.le, smul_eq_mul] at le
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (pd a) c0.le

/-- **uniform `C_b^k` bounds** for the functions `f_{a,t} = P e^{-|x|²}` with bounded coefficients -/
theorem dual_derivs {σ : Type} [Fintype σ] [DecidableEq σ] (k : ℕ) : ∃ M : ℝ, ∀ (g : Ex σ → ℝ) (b : ℝ),
    (∀ α, |g α| ≤ b) → ∀ x : EuclideanSpace ℝ σ, ‖iteratedFDeriv ℝ k (fun x => pol g x * wt x) x‖ ≤ b * M := by
  set P : Ex σ → MvPolynomial σ ℝ := fun α => ∏ s, MvPolynomial.X s ^ ex α s with hP
  have eq : ∀ (α : Ex σ) (x : EuclideanSpace ℝ σ), gp (P α) x = mon (ex α) x * wt x := by
    intro α x
    simp only [gp, hP, map_prod, map_pow, MvPolynomial.eval_X]
    rfl
  choose M hM using fun α : Ex σ => gp_derivs k (P α)
  refine ⟨∑ α, M α, fun g b hg x => ?_⟩
  have sm : ∀ α : Ex σ, ContDiff ℝ k (gp (P α)) := fun α =>
    (contDiff_gp (P α)).of_le (m := (k : ℕ∞ω)) (by exact_mod_cast le_top)
  have e : (fun x => pol g x * wt x) = fun x => ∑ α, (g α • gp (P α)) x := by
    funext y
    rw [pol, sum_mul]
    exact sum_congr rfl fun α _ => by rw [Pi.smul_apply, eq, smul_eq_mul, mul_assoc]
  have sm' : ∀ α : Ex σ, ContDiff ℝ k (g α • gp (P α)) := fun α => (sm α).const_smul (g α)
  rw [e, iteratedFDeriv_sum fun α _ => sm' α, Finset.sum_apply, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun α _ => ?_)
  rw [iteratedFDeriv_const_smul_apply (sm α).contDiffAt, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hg α) (hM α x) (norm_nonneg _) ((abs_nonneg _).trans (hg α))

/-- **`min (0.99, B⁻²) I ≤ D² (-log p_t^0) ≤ 1.01 I`** for blocks within `δ ≤ 0.01` of the identity -/
theorem base_hessian {σ₁ σ₂ : Type} [Fintype σ₁] [Fintype σ₂] {r₁ : EuclideanSpace ℝ σ₁ → ℝ}
    {r₂ : EuclideanSpace ℝ σ₂ → ℝ} {B δ : ℝ} (a1 : AnalyticOnNhd ℝ r₁ univ) (a2 : AnalyticOnNhd ℝ r₂ univ)
    (p1 : ∀ x, 0 < r₁ x) (p2 : ∀ x, 0 < r₂ x)
    (g1 : HessianGE (1 - δ) fun x => -Real.log (r₁ x)) (l1 : HessianLE (1 + δ) fun x => -Real.log (r₁ x))
    (g2 : HessianGE (1 - δ) fun x => -Real.log (r₂ x)) (l2 : HessianLE (1 + δ) fun x => -Real.log (r₂ x))
    (δle : δ ≤ 0.01) (B0 : 0 < B) (Bgt : 1 < B ^ 2) :
    HessianGE (min 0.99 (B ^ 2)⁻¹) (fun z => -Real.log (base r₁ r₂ B z)) ∧
      HessianLE 1.01 (fun z : Joint σ₁ σ₂ => -Real.log (base r₁ r₂ B z)) := by
  have key : ∀ z u : Joint σ₁ σ₂, min 0.99 (B ^ 2)⁻¹ * ‖u‖ ^ 2
        ≤ iteratedFDeriv ℝ 2 (fun z => -Real.log (base r₁ r₂ B z)) z ![u, u] ∧
      iteratedFDeriv ℝ 2 (fun z => -Real.log (base r₁ r₂ B z)) z ![u, u] ≤ 1.01 * ‖u‖ ^ 2 := by
    intro z u
    set φ := fun H => -Real.log (gaussianPDFReal 0 ⟨B ^ 2, sq_nonneg B⟩ H) with hφ
    set U1 := fun x => -Real.log (r₁ x) with hU1
    set U2 := fun x => -Real.log (r₂ x) with hU2
    have s1 : ContDiff ℝ 2 U1 := (a1.contDiff.log fun x => (p1 x).ne').neg
    have s2 : ContDiff ℝ 2 U2 := (a2.contDiff.log fun x => (p2 x).ne').neg
    have s3 : ContDiff ℝ 2 φ := (hess_line B B0 0 0).1
    have e : (fun z => -Real.log (base r₁ r₂ B z))
        = (U1 ∘ (L1 : Joint σ₁ σ₂ →L[ℝ] _)) + (U2 ∘ (L2 : Joint σ₁ σ₂ →L[ℝ] _))
          + (φ ∘ (L3 : Joint σ₁ σ₂ →L[ℝ] ℝ)) := by
      funext y
      have q : 0 < gaussianPDFReal 0 ⟨B ^ 2, sq_nonneg B⟩ (lastCoord y) := gaussianPDFReal_pos _ _ _ (var_ne B0)
      simp only [Pi.add_apply, Function.comp_apply, L1_apply, L2_apply, L3_apply, hU1, hU2, hφ, base]
      rw [Real.log_mul (mul_pos (p1 _) (p2 _)).ne' q.ne', Real.log_mul (p1 _).ne' (p2 _).ne']
      ring
    have c1 : ContDiff ℝ 2 (U1 ∘ (L1 : Joint σ₁ σ₂ →L[ℝ] _)) := s1.comp (ContinuousLinearMap.contDiff _)
    have c2 : ContDiff ℝ 2 (U2 ∘ (L2 : Joint σ₁ σ₂ →L[ℝ] _)) := s2.comp (ContinuousLinearMap.contDiff _)
    have c3 : ContDiff ℝ 2 (φ ∘ (L3 : Joint σ₁ σ₂ →L[ℝ] ℝ)) := s3.comp (ContinuousLinearMap.contDiff _)
    have c12 : ContDiff ℝ 2 (U1 ∘ (L1 : Joint σ₁ σ₂ →L[ℝ] _) + U2 ∘ (L2 : Joint σ₁ σ₂ →L[ℝ] _)) := c1.add c2
    have val : iteratedFDeriv ℝ 2 (fun z => -Real.log (base r₁ r₂ B z)) z ![u, u]
        = iteratedFDeriv ℝ 2 U1 (blockOne z) ![blockOne u, blockOne u]
          + iteratedFDeriv ℝ 2 U2 (blockTwo z) ![blockTwo u, blockTwo u] + lastCoord u ^ 2 / B ^ 2 := by
      rw [e, iteratedFDeriv_add_apply c12.contDiffAt c3.contDiffAt,
        iteratedFDeriv_add_apply c1.contDiffAt c2.contDiffAt]
      simp only [add_apply]
      rw [iF2_comp (L1 : Joint σ₁ σ₂ →L[ℝ] EuclideanSpace ℝ σ₁) s1,
        iF2_comp (L2 : Joint σ₁ σ₂ →L[ℝ] EuclideanSpace ℝ σ₂) s2, iF2_comp (L3 : Joint σ₁ σ₂ →L[ℝ] ℝ) s3,
        (hess_line B B0 _ _).2]
      rfl
    have n : ‖u‖ ^ 2 = ‖blockOne u‖ ^ 2 + ‖blockTwo u‖ ^ 2 + lastCoord u ^ 2 := normSq_split u
    have h1 := g1 (blockOne z) (blockOne u)
    have h2 := g2 (blockTwo z) (blockTwo u)
    have k1 := l1 (blockOne z) (blockOne u)
    have k2 := l2 (blockTwo z) (blockTwo u)
    have B2 : 0 < B ^ 2 := by positivity
    have q1 := mul_le_mul_of_nonneg_right δle (sq_nonneg ‖blockOne u‖)
    have q2 := mul_le_mul_of_nonneg_right δle (sq_nonneg ‖blockTwo u‖)
    have m1 := mul_le_mul_of_nonneg_right (min_le_left 0.99 (B ^ 2)⁻¹) (sq_nonneg ‖blockOne u‖)
    have m2 := mul_le_mul_of_nonneg_right (min_le_left 0.99 (B ^ 2)⁻¹) (sq_nonneg ‖blockTwo u‖)
    have m3 := mul_le_mul_of_nonneg_right (min_le_right 0.99 (B ^ 2)⁻¹) (sq_nonneg (lastCoord u))
    rw [inv_mul_eq_div] at m3
    have high : lastCoord u ^ 2 / B ^ 2 ≤ lastCoord u ^ 2 := by
      rw [div_le_iff₀ B2]
      nlinarith [sq_nonneg (lastCoord u)]
    have := sq_nonneg (lastCoord u)
    rw [val, n, mul_add, mul_add, mul_add, mul_add]
    constructor
    · linarith
    · linarith
  exact ⟨fun z u => (key z u).1, fun z u => (key z u).2⟩

/-- **`D² log (1 + R) = D²R / (1 + R) - ∇R ⊗ ∇R / (1 + R)²`** -/
theorem iteratedFDeriv_log_one_add {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {R : V → ℝ}
    (sm : ContDiff ℝ ∞ R) (pos : ∀ z, 0 < 1 + R z) (z u w : V) :
    iteratedFDeriv ℝ 2 (fun z => Real.log (1 + R z)) z ![u, w]
      = iteratedFDeriv ℝ 2 R z ![u, w] / (1 + R z) - fderiv ℝ R z u * fderiv ℝ R z w / (1 + R z) ^ 2 := by
  have ne : ∀ y, 1 + R y ≠ 0 := fun y => (pos y).ne'
  have hd : ∀ y, HasFDerivAt R (fderiv ℝ R y) y := fun y => ((sm.differentiable (by simp)) y).hasFDerivAt
  have hd2 : ∀ y, HasFDerivAt (fderiv ℝ R) (fderiv ℝ (fderiv ℝ R) y) y := fun y =>
    (((sm.fderiv_right (m := ∞) (by norm_num)).differentiable (by simp)) y).hasFDerivAt
  have U1 : fderiv ℝ (fun z => Real.log (1 + R z)) = fun y => (1 + R y)⁻¹ • fderiv ℝ R y :=
    funext fun y => (((hd y).const_add 1).log (ne y)).fderiv
  have i : HasFDerivAt (fun y => (1 + R y)⁻¹) (-((1 + R z) ^ 2)⁻¹ • fderiv ℝ R z) z :=
    (hasDerivAt_inv (ne z)).comp_hasFDerivAt z ((hd z).const_add 1)
  have j : HasFDerivAt (fun y => (1 + R y)⁻¹ • fderiv ℝ R y)
      ((1 + R z)⁻¹ • fderiv ℝ (fderiv ℝ R) z
        + (-((1 + R z) ^ 2)⁻¹ • fderiv ℝ R z).smulRight (fderiv ℝ R z)) z := i.smul (hd2 z)
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [U1, j.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

end SGF.Target
