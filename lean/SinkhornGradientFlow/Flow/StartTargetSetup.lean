module
public import SinkhornGradientFlow.Independent.EndSetup
public import SinkhornGradientFlow.Independent.TargetJoint
import SinkhornGradientFlow.Flow.LabelProduct
import SinkhornGradientFlow.Flow.JointClass

/-! # The joint targets satisfy the hypotheses of Lemma C.10, l. 18446–18450 -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.EndText

theorem iteratedFDeriv_mul_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : F → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) {A B : ℝ}
    (hA : ∀ k ≤ 2, ∀ z, ‖iteratedFDeriv ℝ k f z‖ ≤ A) (hB : ∀ k ≤ 2, ∀ z, ‖iteratedFDeriv ℝ k g z‖ ≤ B) :
    ∀ k ≤ 2, ∀ z, ‖iteratedFDeriv ℝ k (fun z => f z * g z) z‖ ≤ 4 * A * B := by
  intro k hk z
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by norm_num) z)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by norm_num) z)
  refine (norm_iteratedFDeriv_mul_le hf hg z (by exact_mod_cast hk)).trans ?_
  calc _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * A * B := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi := Finset.mem_range.1 hi
        have h1 := hA i (by omega) z
        have h2 := hB (k - i) (by omega) z
        gcongr
    _ = 2 ^ k * (A * B) := by
        simp only [mul_assoc]
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
    _ ≤ 2 ^ 2 * (A * B) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
    _ = _ := by ring

theorem iteratedFDeriv_comp_bound {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : G → ℝ} (hf : ContDiff ℝ 2 f)
    (L : F →L[ℝ] G) (hL : ‖L‖ ≤ 1) {A : ℝ} (hA : ∀ k ≤ 2, ∀ z, ‖iteratedFDeriv ℝ k f z‖ ≤ A) : ∀ k ≤ 2, ∀ z, ‖iteratedFDeriv ℝ k (fun z => f (L z)) z‖ ≤ A := by
  intro k hk z
  have h1 := L.iteratedFDeriv_comp_right hf z (i := k) (by exact_mod_cast hk)
  have h2 : ‖iteratedFDeriv ℝ k (fun z => f (L z)) z‖ ≤ ‖iteratedFDeriv ℝ k f (L z)‖ * ∏ _i : Fin k, ‖L‖ := by
    rw [show (fun z => f (L z)) = f ∘ L from rfl, h1]
    exact ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
  refine h2.trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hA k hk _))
  rw [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg _) hL

section split
variable {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]

theorem norm_L1_le : ‖(Target.L1 : Joint ι₁ ι₂ →L[ℝ] _)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  rw [one_mul, Target.L1_apply]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [Target.normSq_split z]; nlinarith [sq_nonneg ‖blockTwo z‖, sq_nonneg (lastCoord z)]

theorem norm_L2_le : ‖(Target.L2 : Joint ι₁ ι₂ →L[ℝ] _)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  rw [one_mul, Target.L2_apply]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [Target.normSq_split z]; nlinarith [sq_nonneg ‖blockOne z‖, sq_nonneg (lastCoord z)]

theorem gaussDensity_pos' {ι : Type} [Fintype ι] (x : EuclideanSpace ℝ ι) : 0 < gaussDensity x := by unfold gaussDensity; positivity

theorem contDiff_gauss {ι : Type} [Fintype ι] {n : ℕ∞ω} : ContDiff ℝ n (gaussDensity : EuclideanSpace ℝ ι → ℝ) := by
  unfold gaussDensity
  exact contDiff_const.mul (((contDiff_norm_sq ℝ).neg.div_const _).exp)

theorem analytic_gauss {ι : Type} [Fintype ι] : AnalyticOnNhd ℝ (gaussDensity : EuclideanSpace ℝ ι → ℝ) univ :=
  contDiff_gauss.analyticOnNhd

theorem gaussDensity_blocks (z : Joint ι₁ ι₂) : gaussDensity (firstPart z) = gaussDensity (blockOne z) * gaussDensity (blockTwo z) := by
  have h : ‖firstPart z‖ ^ 2 = ‖blockOne z‖ ^ 2 + ‖blockTwo z‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]; rfl
  simp only [gaussDensity, h, Fintype.card_sum, pow_add]
  rw [show -(‖blockOne z‖ ^ 2 + ‖blockTwo z‖ ^ 2) / 2 = -‖blockOne z‖ ^ 2 / 2 + -‖blockTwo z‖ ^ 2 / 2 by ring, Real.exp_add]
  ring

theorem splitDensity_pos {ι : Type} [Fintype ι] {B : ℝ} (hB : 0 < B) (z : EuclideanSpace ℝ (ι ⊕ Unit)) : 0 < splitDensity B z :=
  mul_pos (gaussDensity_pos' _) (gaussianPDFReal_pos _ _ _ (Target.var_ne hB))

theorem analytic_splitDensity {ι : Type} [Fintype ι] {B : ℝ} : AnalyticOnNhd ℝ (splitDensity B : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ) univ := by
  refine ContDiff.analyticOnNhd ?_
  unfold splitDensity firstPart lastPart gaussianPDFReal
  refine (contDiff_gauss.comp ?_).mul (contDiff_const.mul ?_)
  · exact contDiff_euclidean.2 fun i => contDiff_euclidean.1 contDiff_id _
  · exact ((((contDiff_euclidean.1 contDiff_id (Sum.inr ())).sub contDiff_const).pow 2).neg.div_const _).exp

end split

variable {J e e' : ℕ} [NeZero J]

/-- the joint targets satisfy the hypotheses of Lemma C.10, with constants that do not depend on `t` -/
theorem Setup.exists_isStartTarget (D : Setup J e e') : ∃ c₀ K₀ : ℝ, 0 < c₀ ∧ ∀ t ∈ Ioo 0 D.t₁,
    IsStartTarget D.B D.θ₀ c₀ K₀ t (D.p t) fun z => D.r t z / splitDensity D.B z := by
  set A := max (D.Ck' 0) (max (D.Ck' 1) (D.Ck' 2))
  set A₁ := max (D.Ck 0) (max (D.Ck 1) (D.Ck 2))
  refine ⟨D.c₁ * (D.c₀ * D.c₀), 4 * A * (4 * A₁ * A₁), by have := D.c₁_pos; have := D.c₀_pos; positivity, fun t ht => ?_⟩
  have hT := D.target t ht
  have hB := D.pair.pos
  have s0 := fun z => splitDensity_pos (ι := (Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e')) hB z
  have eq : ∀ z, D.r t z / splitDensity D.B z * splitDensity D.B z = D.r t z := fun z => div_mul_cancel₀ _ (s0 z).ne'
  have hb0 : ∀ z : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e'), 0 < Target.base (D.r₁ t) (D.r₂ t) D.B z := fun z =>
    mul_pos (mul_pos (D.block₁.pos t ht _) (D.block₂.pos t ht _)) (gaussianPDFReal_pos _ _ _ (Target.var_ne hB))
  have fac : ∀ z : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e'), D.r t z / splitDensity D.B z = D.r t z / Target.base (D.r₁ t) (D.r₂ t) D.B z *
      (D.r₁ t (blockOne z) / gaussDensity (blockOne z) * (D.r₂ t (blockTwo z) / gaussDensity (blockTwo z))) := fun z => by
    have g1 := (gaussDensity_pos' (blockOne z)).ne'
    have g2 := (gaussDensity_pos' (blockTwo z)).ne'
    have g3 := (gaussianPDFReal_pos 0 ⟨D.B ^ 2, sq_nonneg D.B⟩ (lastCoord z) (Target.var_ne hB)).ne'
    have g4 := (D.block₁.pos t ht (blockOne z)).ne'
    have g5 := (D.block₂.pos t ht (blockTwo z)).ne'
    rw [splitDensity, gaussDensity_blocks, Target.base, show lastPart z = lastCoord z from rfl]
    field_simp
  have an : AnalyticOnNhd ℝ (fun z => D.r t z / splitDensity D.B z) univ := fun z hz => (hT.analytic z hz).div (analytic_splitDensity z hz) (s0 z).ne'
  have ce : ∀ {ι : Type} [Fintype ι] {f : EuclideanSpace ℝ ι → ℝ}, AnalyticOnNhd ℝ f univ → ContDiff ℝ 2 f := fun h => h.contDiff
  have a1 : AnalyticOnNhd ℝ (fun y => D.r₁ t y / gaussDensity y) univ := fun z hz => (D.block₁.analytic t ht z hz).div (analytic_gauss z hz) (gaussDensity_pos' z).ne'
  have a2 : AnalyticOnNhd ℝ (fun y => D.r₂ t y / gaussDensity y) univ := fun z hz => (D.block₂.analytic t ht z hz).div (analytic_gauss z hz) (gaussDensity_pos' z).ne'
  have three : ∀ {f : ℕ → ℝ} {k : ℕ}, k ≤ 2 → f k ≤ max (f 0) (max (f 1) (f 2)) := fun {f k} hk => by
    interval_cases k
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have c1 : ContDiff ℝ 2 fun z : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') => D.r₁ t (Target.L1 z) / gaussDensity (Target.L1 z) := (ce a1).comp (Target.L1 (σ₁ := Fin (J - 1) ⊕ Fin e) (σ₂ := Fin (J - 1) ⊕ Fin e')).contDiff
  have c2 : ContDiff ℝ 2 fun z : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') => D.r₂ t (Target.L2 z) / gaussDensity (Target.L2 z) := (ce a2).comp (Target.L2 (σ₁ := Fin (J - 1) ⊕ Fin e) (σ₂ := Fin (J - 1) ⊕ Fin e')).contDiff
  have cq : ContDiff ℝ 2 fun z => D.r t z / Target.base (D.r₁ t) (D.r₂ t) D.B z := by
    have h := (ce an).div (c1.mul c2) fun z => (mul_pos (div_pos (D.block₁.pos t ht (blockOne z)) (gaussDensity_pos' _)) (div_pos (D.block₂.pos t ht (blockTwo z)) (gaussDensity_pos' _))).ne'
    have e : (fun z => D.r t z / Target.base (D.r₁ t) (D.r₂ t) D.B z) = fun z : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') => D.r t z / splitDensity D.B z /
        (D.r₁ t (Target.L1 z) / gaussDensity (Target.L1 z) * (D.r₂ t (Target.L2 z) / gaussDensity (Target.L2 z))) := by
      funext z
      exact (eq_div_iff (mul_pos (div_pos (D.block₁.pos t ht (blockOne z)) (gaussDensity_pos' _)) (div_pos (D.block₂.pos t ht (blockTwo z)) (gaussDensity_pos' _))).ne').2 (fac z).symm
    rw [e]; exact h
  refine ⟨?_, hT.last_marginal, hT.cond_mean, hT.cond_cov, an, fun z u => ?_, fun z => ?_, fun k hk z => ?_⟩
  · have : (fun z => D.r t z / splitDensity D.B z * splitDensity D.B z) = D.r t := funext eq
    rw [this]; exact hT.density
  · simp only [eq]
    obtain ⟨U, -, -, -⟩ := hT.isStronglyLogConcave (m := 0.92) (by norm_num)
    rcases eq_or_ne u 0 with rfl | hu
    · have : (![0, 0] : Fin 2 → Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')) = 0 := by ext i; fin_cases i <;> rfl
      rw [this]; simp
    · exact (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)).trans (hT.hessian z u hu).1.le
  · rw [fac]
    have := D.c₁_pos; have := D.c₀_pos
    exact mul_le_mul (hT.ratio_lower z) (mul_le_mul (D.block₁.lower t ht _) (D.block₂.lower t ht _) D.c₀_pos.le (D.c₀_pos.le.trans (D.block₁.lower t ht _)))
      (by positivity) (D.c₁_pos.le.trans (hT.ratio_lower z))
  · have b1 := iteratedFDeriv_comp_bound (ce a1) (Target.L1 (σ₁ := Fin (J - 1) ⊕ Fin e) (σ₂ := Fin (J - 1) ⊕ Fin e')) norm_L1_le
      fun k hk z => (D.block₁.upper t ht k z).trans (three (f := D.Ck) hk)
    have b2 := iteratedFDeriv_comp_bound (ce a2) (Target.L2 (σ₁ := Fin (J - 1) ⊕ Fin e) (σ₂ := Fin (J - 1) ⊕ Fin e')) norm_L2_le
      fun k hk z => (D.block₂.upper t ht k z).trans (three (f := D.Ck) hk)
    have b3 := iteratedFDeriv_mul_bound (c1.of_le le_rfl) (c2.of_le le_rfl) b1 b2
    have b4 := iteratedFDeriv_mul_bound cq (c1.mul c2) (fun k hk z => (hT.ratio_deriv k z).trans (three (f := D.Ck') hk)) b3 k hk z
    rw [show (fun z => D.r t z / splitDensity D.B z) = _ from funext fac]
    exact b4

end SGF.EndText
