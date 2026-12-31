module

public import SinkhornGradientFlow.Independent.StartTrialB

/-! # Proof of Lemma C.10: the fibre estimate (lines 17063 to 17082) -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.CodeArr InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.StartText

variable {ι : Type} [Fintype ι]

variable {σ : ℝ → EuclideanSpace ℝ ι → ℝ} {m : ℝ → EuclideanSpace ℝ ι} {b Cf Cσ : ℝ}

/-- **the fibre estimate**: the three terms of the entropy given `U = u` and `V = s` -/
lemma trial_fibre (h : Fib σ m b Cf Cσ) {t δ c u s R M : ℝ} (ht : 0 < t) (δp : 0 < δ) (R0 : 0 ≤ R)
    (s16 : t * δ ≤ 1 / 16) (tail : Real.exp (-R ^ 2 / 8) ≤ 128 * (t * δ)) {v : ℝ → EuclideanSpace ℝ ι}
    (bv : ∀ u, ‖v u‖ ≤ δ) (hmass : ∫ y, σ s y ∂stdGaussian (EuclideanSpace ℝ ι) = 1)
    (hmean : ∀ e : EuclideanSpace ℝ ι, ∫ y, σ s y * ⟪y, e⟫ ∂stdGaussian (EuclideanSpace ℝ ι) = ⟪m s, e⟫)
    (hmom : ∫ y, σ s y * Real.exp (‖y‖ ^ 2 / 4) ∂stdGaussian (EuclideanSpace ℝ ι) ≤ Cf)
    (hm : ‖m s‖ ≤ M) (hH : Htr σ R s = ∫ y, σ s y • Yr R y ∂stdGaussian (EuclideanSpace ℝ ι)) (Cf0 : 0 < Cf)
    {q : EuclideanSpace ℝ ι → ℝ} (hq : ∀ y, q y =
      (t * ⟪v u - mehler c v s, y⟫ - t * ⟪v u - mehler c v s, Yr R y - Htr σ R s⟫) ^ 2 / 2
        + 4 * |t * ⟪v u - mehler c v s, Yr R y - Htr σ R s⟫| ^ 3
        + |t * ⟪v u - mehler c v s, y⟫| ^ 3 * Real.exp |t * ⟪v u - mehler c v s, y⟫|) :
    ∫ y, σ s y * q y ∂stdGaussian (EuclideanSpace ℝ ι)
      ≤ (6 + 768 * (8 * Cf + 4 * Cf ^ 2) + 128 * (48 * Cf + 8 * Cf ^ 3) + 384 * Cf)
        * ((t * δ) ^ 3 + (t * δ) ^ 2 * M ^ 2) := by
  set s₀ : ℝ := t * δ with hs₀
  have s0 : 0 < s₀ := mul_pos ht δp
  set Δ := v u - mehler c v s with hΔ
  have Δb : ‖Δ‖ ≤ 2 * δ := norm_sub_mehler_le bv u s
  have M0 : 0 ≤ M := (norm_nonneg _).trans hm
  have i1 := h.integrable_mul s (integrable_const (1 : ℝ))
  simp only [mul_one] at i1
  have iE := h.integrable_mul s (integrable_exp_quarter (ι := ι))
  have iY := integrable_sigma_Yr h R0 s
  -- the mean of the tail
  have iy : Integrable (fun y => σ s y • y) (stdGaussian (EuclideanSpace ℝ ι)) := by
    have a : Integrable (fun y : EuclideanSpace ℝ ι => ‖y‖) (stdGaussian (EuclideanSpace ℝ ι)) :=
      (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ ι))).integrable one_le_two |>.norm
    refine (a.const_mul Cσ).mono' ((h.measurable_right s).smul measurable_id).aestronglyMeasurable
      (.of_forall fun y => ?_)
    change ‖σ s y • y‖ ≤ Cσ * ‖y‖
    rw [norm_smul, Real.norm_of_nonneg (h.nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (h.le _ _) (norm_nonneg _)
  have mean : ∫ y, σ s y • y ∂stdGaussian (EuclideanSpace ℝ ι) = m s := by
    refine ext_inner_left ℝ fun e => ?_
    rw [← integral_inner iy, real_inner_comm, ← hmean e]
    exact integral_congr_ae (.of_forall fun y => by
      dsimp only
      rw [real_inner_smul_right, real_inner_comm])
  have normb : ∀ F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι, ∀ K : ℝ, 0 ≤ K →
      (∀ y, ‖F y‖ ≤ K * Real.exp (‖y‖ ^ 2 / 4)) →
      ‖∫ y, σ s y • F y ∂stdGaussian (EuclideanSpace ℝ ι)‖ ≤ K * Cf := by
    intro F K K0 hF
    refine (norm_integral_le_of_norm_le (iE.const_mul K) (.of_forall fun y => ?_)).trans ?_
    · rw [norm_smul, Real.norm_of_nonneg (h.nonneg _ _)]
      refine (mul_le_mul_of_nonneg_left (hF y) (h.nonneg _ _)).trans_eq ?_
      ring
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hmom K0
  set τ : ℝ := Real.exp (-R ^ 2 / 16) with hτ
  have τ2 : τ ^ 2 = Real.exp (-R ^ 2 / 8) := by
    rw [hτ, sq, ← Real.exp_add]
    congr 1
    ring
  have Hm : ‖m s - Htr σ R s‖ ≤ 2 * τ * Cf := by
    have e : m s - Htr σ R s = ∫ y, σ s y • (y - Yr R y) ∂stdGaussian (EuclideanSpace ℝ ι) := by
      rw [hH, ← mean, ← integral_sub iy iY]
      exact integral_congr_ae (.of_forall fun y => (smul_sub _ _ _).symm)
    rw [e]
    exact normb _ _ (by positivity) fun y => norm_tail R0 y
  have Hb2 : ‖Htr σ R s‖ ≤ 2 * Cf := by
    rw [hH]
    refine normb _ 2 (by norm_num) fun y => (norm_Yr_le_norm R y).trans ?_
    have a := Real.add_one_le_exp (‖y‖ ^ 2 / 4)
    nlinarith only [a, sq_nonneg (‖y‖ / 2 - 1), norm_nonneg y]
  -- the pointwise bound
  set A : ℝ := 6 * s₀ ^ 2 * (8 * τ ^ 2) + 4 * (8 * s₀ ^ 3) * (4 * 48) + 8 * s₀ ^ 3 * 48 with hA
  set C0 : ℝ := 6 * s₀ ^ 2 * (M ^ 2 + 4 * τ ^ 2 * Cf ^ 2) + 4 * (8 * s₀ ^ 3) * (4 * (8 * Cf ^ 3)) with hC0
  have τ0 : 0 ≤ τ := (Real.exp_pos _).le
  have pt : ∀ y, q y ≤ A * Real.exp (‖y‖ ^ 2 / 4) + C0 := by
    intro y
    set E := Real.exp (‖y‖ ^ 2 / 4) with hE
    have E0 : 0 < E := Real.exp_pos _
    have ax : |t * ⟪Δ, y⟫| ≤ 2 * s₀ * ‖y‖ := by
      rw [abs_mul, abs_of_pos ht]
      refine (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right Δb (norm_nonneg _))) ht.le).trans_eq ?_
      rw [hs₀]
      ring
    have aW : |t * ⟪Δ, Yr R y - Htr σ R s⟫| ≤ 2 * s₀ * (‖y‖ + 2 * Cf) := by
      rw [abs_mul, abs_of_pos ht]
      have n : ‖Yr R y - Htr σ R s‖ ≤ ‖y‖ + 2 * Cf :=
        (norm_sub_le _ _).trans (add_le_add (norm_Yr_le_norm R y) Hb2)
      refine (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul Δb n (norm_nonneg _) (by positivity))) ht.le).trans_eq ?_
      rw [hs₀]
      ring
    have d : |t * ⟪Δ, y⟫ - t * ⟪Δ, Yr R y - Htr σ R s⟫| ≤ 2 * s₀ * (‖y - Yr R y‖ + M + 2 * τ * Cf) := by
      have e : t * ⟪Δ, y⟫ - t * ⟪Δ, Yr R y - Htr σ R s⟫ = t * ⟪Δ, (y - Yr R y) + Htr σ R s⟫ := by
        rw [← mul_sub, ← inner_sub_right]
        congr 2
        abel
      have n : ‖(y - Yr R y) + Htr σ R s‖ ≤ ‖y - Yr R y‖ + M + 2 * τ * Cf := by
        refine (norm_add_le _ _).trans ?_
        have a : ‖Htr σ R s‖ ≤ M + 2 * τ * Cf := by
          have b := norm_le_norm_add_norm_sub' (Htr σ R s) (m s)
          rw [norm_sub_rev] at b
          linarith [hm, Hm]
        linarith
      rw [e, abs_mul, abs_of_pos ht]
      refine (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul Δb n (norm_nonneg _) (by positivity))) ht.le).trans_eq ?_
      rw [hs₀]
      ring
    have t1 : (t * ⟪Δ, y⟫ - t * ⟪Δ, Yr R y - Htr σ R s⟫) ^ 2 / 2
        ≤ 6 * s₀ ^ 2 * (8 * τ ^ 2 * E + M ^ 2 + 4 * τ ^ 2 * Cf ^ 2) := by
      have a := pow_le_pow_left₀ (abs_nonneg _) d 2
      rw [sq_abs] at a
      have st := sq_tail R0 y
      rw [← τ2, ← hE] at st
      have three : ∀ x y z : ℝ, (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := fun x y z => by
        nlinarith only [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]
      have b := three ‖y - Yr R y‖ M (2 * τ * Cf)
      have c' := mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add st le_rfl) le_rfl) (by norm_num : (0 : ℝ) ≤ 3))) (sq_nonneg (2 * s₀))
      rw [mul_pow (2 * s₀)] at a
      refine le_trans (div_le_div_of_nonneg_right (a.trans c') (by norm_num)) (le_of_eq ?_)
      ring
    have t2 : 4 * |t * ⟪Δ, Yr R y - Htr σ R s⟫| ^ 3 ≤ 4 * (8 * s₀ ^ 3) * (4 * (48 * E + 8 * Cf ^ 3)) := by
      have a := pow_le_pow_left₀ (abs_nonneg _) aW 3
      have cube : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) ^ 3 ≤ 4 * (x ^ 3 + y ^ 3) := fun x y x0 y0 => by
        nlinarith only [mul_nonneg (add_nonneg x0 y0) (sq_nonneg (x - y))]
      have b := cube ‖y‖ (2 * Cf) (norm_nonneg _) (by positivity)
      have c' := pow_le_exp_quarter (norm_nonneg y) (k := 3) le_rfl
      rw [← hE] at c'
      have d' : (‖y‖ + 2 * Cf) ^ 3 ≤ 4 * (48 * E + 8 * Cf ^ 3) := by
        refine b.trans (mul_le_mul_of_nonneg_left (add_le_add c' (le_of_eq (by ring))) (by norm_num))
      rw [mul_pow] at a
      have e' := mul_le_mul_of_nonneg_left d' (pow_nonneg (mul_nonneg zero_le_two s0.le) 3)
      refine (mul_le_mul_of_nonneg_left (a.trans e') (by norm_num : (0 : ℝ) ≤ 4)).trans_eq ?_
      ring
    have t3 : |t * ⟪Δ, y⟫| ^ 3 * Real.exp |t * ⟪Δ, y⟫| ≤ 8 * s₀ ^ 3 * (48 * E) := by
      have a := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ax 3) (Real.exp_le_exp.2 ax) (Real.exp_pos _).le
        (pow_nonneg (by positivity) 3)
      have b := pow_exp_le (norm_nonneg y) (a := 2 * s₀) (by linarith) (k := 3) le_rfl
      rw [← hE] at b
      rw [mul_pow, mul_assoc] at a
      refine a.trans (le_trans (mul_le_mul_of_nonneg_left b (by positivity)) (le_of_eq ?_))
      ring
    rw [hq]
    refine (add_le_add (add_le_add t1 t2) t3).trans_eq ?_
    rw [hA, hC0]
    ring
  have q0 : ∀ y, 0 ≤ q y := fun y => by
    rw [hq]
    positivity
  have maj : Integrable (fun y => A * (σ s y * Real.exp (‖y‖ ^ 2 / 4)) + C0 * σ s y)
      (stdGaussian (EuclideanSpace ℝ ι)) := (iE.const_mul A).add (i1.const_mul C0)
  have A0 : 0 ≤ A := by positivity
  have int : ∫ y, σ s y * q y ∂stdGaussian (EuclideanSpace ℝ ι) ≤ A * Cf + C0 := by
    refine (integral_mono_of_nonneg (.of_forall fun y => mul_nonneg (h.nonneg _ _) (q0 y)) maj
      (.of_forall fun y => ?_)).trans ?_
    · refine (mul_le_mul_of_nonneg_left (pt y) (h.nonneg s y)).trans_eq ?_
      ring
    · rw [integral_add (iE.const_mul A) (i1.const_mul C0), integral_const_mul, integral_const_mul, hmass, mul_one]
      exact add_le_add (mul_le_mul_of_nonneg_left hmom A0) le_rfl
  refine int.trans ?_
  have tl : τ ^ 2 ≤ 128 * s₀ := τ2 ▸ tail
  have e : A * Cf + C0 = 6 * s₀ ^ 2 * M ^ 2 + 6 * s₀ ^ 2 * τ ^ 2 * (8 * Cf + 4 * Cf ^ 2)
      + s₀ ^ 3 * (128 * (48 * Cf + 8 * Cf ^ 3) + 384 * Cf) := by
    rw [hA, hC0]
    ring
  have m2 : 6 * s₀ ^ 2 * τ ^ 2 * (8 * Cf + 4 * Cf ^ 2) ≤ 768 * s₀ ^ 3 * (8 * Cf + 4 * Cf ^ 2) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine (mul_le_mul_of_nonneg_left tl (by positivity)).trans_eq ?_
    ring
  have p1 : 0 ≤ s₀ ^ 3 := by positivity
  have p2 : 0 ≤ s₀ ^ 2 * M ^ 2 := by positivity
  have p3 : 0 ≤ 768 * (8 * Cf + 4 * Cf ^ 2) + 128 * (48 * Cf + 8 * Cf ^ 3) + 384 * Cf := by positivity
  rw [e]
  nlinarith only [m2, mul_nonneg p2 p3, p1]

end SGF.StartText
