module

public import SinkhornGradientFlow.Independent.TargetJoint

/-! # Lemma `ng:lem:code-target` (line 16596): the perturbation `R = p_t / p_t^0 - 1` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Finset SGF
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace SGF.Target

open SGF.CodePair

variable {σ₁ σ₂ : Type} [Fintype σ₁] [Fintype σ₂] [DecidableEq σ₁] [DecidableEq σ₂]
  {A : Type} [Fintype A]

/-- the labels of the monomials of `R` -/
abbrev Qx (σ₁ σ₂ A : Type) [Fintype σ₁] [Fintype σ₂] := (A × A) × (Ex σ₁ × Ex σ₂)

/-- `H x^α x'^β` -/
def Pm (q : Qx σ₁ σ₂ A) : MvPolynomial ((σ₁ ⊕ σ₂) ⊕ Unit) ℝ :=
  MvPolynomial.X (.inr ()) * (∏ s, MvPolynomial.X (.inl (.inl s)) ^ ex q.2.1 s)
    * ∏ s, MvPolynomial.X (.inl (.inr s)) ^ ex q.2.2 s

/-- `H e^{-H²}` -/
def hb (H : ℝ) : ℝ := H * Real.exp (-H ^ 2)

omit [Fintype A] in
lemma gp_Pm (q : Qx σ₁ σ₂ A) (z : Joint σ₁ σ₂) : gp (Pm q) z
    = hb (lastCoord z) * (mon (ex q.2.1) (blockOne z) * wt (blockOne z))
      * (mon (ex q.2.2) (blockTwo z) * wt (blockTwo z)) := by
  have w : Real.exp (-‖z‖ ^ 2)
      = Real.exp (-lastCoord z ^ 2) * wt (blockOne z) * wt (blockTwo z) := by
    rw [wt, wt, normSq_split z, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have e : MvPolynomial.eval (fun i => z i) (Pm q)
      = lastCoord z * mon (ex q.2.1) (blockOne z) * mon (ex q.2.2) (blockTwo z) := by
    simp only [Pm, map_mul, map_prod, map_pow, MvPolynomial.eval_X]
    rfl
  rw [gp, e, w, hb]; ring

/-- the coefficients of `R` -/
def cq (D : A → A → ℝ) (g₁ : A → Ex σ₁ → ℝ) (g₂ : A → Ex σ₂ → ℝ) (κ : ℝ) (q : Qx σ₁ σ₂ A) : ℝ :=
  κ * D q.1.1 q.1.2 * g₁ q.1.1 q.2.1 * g₂ q.1.2 q.2.2

def Rf (c : Qx σ₁ σ₂ A → ℝ) (z : Joint σ₁ σ₂) : ℝ := ∑ q, c q * gp (Pm q) z

/-- `R = κ H e^{-H²} Σ D_{ab} f_a(x) f_b(x')` -/
lemma Rf_eq (D : A → A → ℝ) (g₁ : A → Ex σ₁ → ℝ) (g₂ : A → Ex σ₂ → ℝ) (κ : ℝ) (z : Joint σ₁ σ₂) :
    Rf (cq D g₁ g₂ κ) z = ∑ p : A × A, κ * D p.1 p.2 * ((pol (g₁ p.1) (blockOne z) * wt (blockOne z))
      * (pol (g₂ p.2) (blockTwo z) * wt (blockTwo z)) * hb (lastCoord z)) := by
  rw [Rf, Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  have e : pol (g₁ p.1) (blockOne z) * wt (blockOne z) * (pol (g₂ p.2) (blockTwo z) * wt (blockTwo z))
      = ∑ α, ∑ β, (g₁ p.1 α * mon (ex α) (blockOne z) * wt (blockOne z))
        * (g₂ p.2 β * mon (ex β) (blockTwo z) * wt (blockTwo z)) := by
    rw [pol, pol, show (∑ α, g₁ p.1 α * mon (ex α) (blockOne z)) * wt (blockOne z)
        = ∑ α, g₁ p.1 α * mon (ex α) (blockOne z) * wt (blockOne z) from sum_mul _ _ _,
      show (∑ β, g₂ p.2 β * mon (ex β) (blockTwo z)) * wt (blockTwo z)
        = ∑ β, g₂ p.2 β * mon (ex β) (blockTwo z) * wt (blockTwo z) from sum_mul _ _ _, sum_mul_sum]
  rw [Fintype.sum_prod_type, e, sum_mul, mul_sum]
  refine sum_congr rfl fun α _ => ?_
  rw [sum_mul, mul_sum]
  exact sum_congr rfl fun β _ => by rw [gp_Pm, cq]; ring

lemma analytic_Rf (c : Qx σ₁ σ₂ A → ℝ) : AnalyticOnNhd ℝ (Rf c) univ := by
  have e : Rf c = fun z => ∑ q, c q * gp (Pm q) z := rfl
  rw [e]
  exact Finset.analyticOnNhd_fun_sum _ fun q _ => analyticOnNhd_const.mul (analytic_gp _)

lemma contDiff_Rf (c : Qx σ₁ σ₂ A → ℝ) : ContDiff ℝ ∞ (Rf c) := (analytic_Rf c).contDiff

/-- **bounds for every derivative of `R`**, linear in the coefficients -/
lemma Rf_derivs (k : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (c : Qx σ₁ σ₂ A → ℝ) (b : ℝ), (∀ q, |c q| ≤ b) → ∀ z,
    ‖iteratedFDeriv ℝ k (Rf c) z‖ ≤ b * M := by
  choose M hM using fun q : Qx σ₁ σ₂ A => gp_derivs k (Pm q)
  have M0 : ∀ q, 0 ≤ M q := fun q => (norm_nonneg _).trans (hM q 0)
  refine ⟨∑ q, M q, sum_nonneg fun q _ => M0 q, fun c b hc z => ?_⟩
  have sm : ∀ q : Qx σ₁ σ₂ A, ContDiff ℝ k (gp (Pm q)) := fun q =>
    (contDiff_gp (Pm q)).of_le (m := (k : ℕ∞ω)) (by exact_mod_cast le_top)
  have e : Rf c = fun z => ∑ q, (c q • gp (Pm q)) z := rfl
  have sm' : ∀ q : Qx σ₁ σ₂ A, ContDiff ℝ k (c q • gp (Pm q)) := fun q =>
    (sm q).const_smul (c q)
  rw [e, iteratedFDeriv_sum fun q _ => sm' q, Finset.sum_apply, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
  rw [iteratedFDeriv_const_smul_apply (sm q).contDiffAt, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hc q) (hM q z) (norm_nonneg _) ((abs_nonneg _).trans (hc q))

/-! ## the line -/

variable {B : ℝ}

lemma abs_hb_le (H : ℝ) : |hb H| ≤ 1 := by
  rw [hb, abs_mul, Real.abs_exp, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
  have h1 := Real.add_one_le_exp (H ^ 2)
  nlinarith [sq_abs H, sq_nonneg (|H| - 1)]

lemma continuous_hb : Continuous hb := by unfold hb; fun_prop

lemma hb_neg (H : ℝ) : hb (-H) = -hb H := by rw [hb, hb, neg_sq, neg_mul]

lemma integral_odd_line {f : ℝ → ℝ} (odd : ∀ H, f (-H) = -f H) : ∫ H, f H ∂lineGaussian B = 0 := by
  have inv : (lineGaussian B).map (MeasurableEquiv.neg ℝ) = lineGaussian B := by
    change (lineGaussian B).map (fun H => -H) = _
    rw [line_eq, gaussianReal_map_neg, neg_zero]
  have h1 := integral_map_equiv (MeasurableEquiv.neg ℝ) (μ := lineGaussian B) f
  rw [inv] at h1
  have h3 : (fun x => f (MeasurableEquiv.neg ℝ x)) = fun x => -f x := funext fun x => odd x
  rw [h3, integral_neg] at h1
  linarith

/-- an odd power times `H e^{-H²}` has integral zero when the total is odd -/
lemma line_even (l : ℕ) (h : Even l) : ∫ H, H ^ l * hb H ∂lineGaussian B = 0 :=
  integral_odd_line fun H => by rw [hb_neg, h.neg_pow]; ring

/-- `∫ H² e^{-H²} dγ_{1,B}` -/
def Nb (B : ℝ) : ℝ := ∫ H, H ^ 1 * hb H ∂lineGaussian B

lemma integrable_hb_pow (l : ℕ) : Integrable (fun H => H ^ l * hb H) (lineGaussian B) :=
  (integrable_pow_line B l).mul_bdd (c := 1) continuous_hb.aestronglyMeasurable
    (.of_forall fun H => by rw [Real.norm_eq_abs]; exact abs_hb_le H)

lemma Nb_pos (B0 : 0 < B) : 0 < Nb B := by
  have nn : ∀ H : ℝ, 0 ≤ H ^ 1 * hb H := fun H => by
    have : H ^ 1 * hb H = H ^ 2 * Real.exp (-H ^ 2) := by rw [hb]; ring
    rw [this]; positivity
  refine lt_of_le_of_ne (integral_nonneg nn) fun zero => ?_
  have ae := (integral_eq_zero_iff_of_nonneg nn (integrable_hb_pow 1)).1 zero.symm
  have : NullSingletonClass (lineGaussian B) := by
    rw [line_eq]
    exact nullSingletonClass_gaussianReal (Real.toNNReal_pos.2 (by positivity)).ne'
  have nil := (countable_singleton (0 : ℝ)).ae_notMem (lineGaussian B)
  have : ∀ᵐ _ ∂lineGaussian B, False := by
    filter_upwards [ae, nil] with H h1 h2
    have : H ^ 2 * Real.exp (-H ^ 2) = 0 := by
      rw [← show H ^ 1 * hb H = H ^ 2 * Real.exp (-H ^ 2) by rw [hb]; ring]; exact h1
    exact h2 (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_right (Real.exp_ne_zero _)))
  rw [ae_iff] at this
  simp only [not_false_eq_true, Set.ofPred_true, measure_univ] at this
  exact one_ne_zero this

/-! ## the master formula -/

variable {μ₁ : Measure (EuclideanSpace ℝ σ₁)} {μ₂ : Measure (EuclideanSpace ℝ σ₂)}
  [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]

/-- `p_t` -/
def mu (μ₁ : Measure (EuclideanSpace ℝ σ₁)) (μ₂ : Measure (EuclideanSpace ℝ σ₂)) (B : ℝ)
    (c : Qx σ₁ σ₂ A → ℝ) : Measure (Joint σ₁ σ₂) :=
  ((nu μ₁ μ₂ B).withDensity fun w => ENNReal.ofReal (1 + Rf c (Jm w))).map Jm

/-- **the master formula**: the integral of a product against `p_t - p_t^0` -/
theorem master (D : A → A → ℝ) (g₁ : A → Ex σ₁ → ℝ) (g₂ : A → Ex σ₂ → ℝ) (κ : ℝ)
    (small : ∀ z, |Rf (cq D g₁ g₂ κ) z| ≤ 1 / 2)
    {F : EuclideanSpace ℝ σ₁ → ℝ} {G : EuclideanSpace ℝ σ₂ → ℝ} {h : ℝ → ℝ} (mF : Measurable F)
    (mG : Measurable G) (mh : Measurable h) (iF : Integrable F μ₁) (iG : Integrable G μ₂)
    (ih : Integrable h (lineGaussian B)) :
    ∫ z, F (blockOne z) * G (blockTwo z) * h (lastCoord z) ∂mu μ₁ μ₂ B (cq D g₁ g₂ κ)
      = (∫ x, F x ∂μ₁) * (∫ y, G y ∂μ₂) * (∫ H, h H ∂lineGaussian B)
        + ∑ p : A × A, κ * D p.1 p.2 * ((∫ x, F x * (pol (g₁ p.1) x * wt x) ∂μ₁)
          * (∫ y, G y * (pol (g₂ p.2) y * wt y) ∂μ₂) * ∫ H, h H * hb H ∂lineGaussian B) := by
  set c := cq D g₁ g₂ κ with hc
  have mJ : Measurable (Jm : _ → Joint σ₁ σ₂) := (preserving_Jm (σ₁ := σ₁) (σ₂ := σ₂)).measurable
  have mm : Measurable fun z : Joint σ₁ σ₂ => F (blockOne z) * G (blockTwo z) * h (lastCoord z) :=
    ((mF.comp (L1 (σ₁ := σ₁) (σ₂ := σ₂)).continuous.measurable).mul
      (mG.comp (L2 (σ₁ := σ₁) (σ₂ := σ₂)).continuous.measurable)).mul
      (mh.comp (L3 (σ₁ := σ₁) (σ₂ := σ₂)).continuous.measurable)
  have mR : Measurable fun w : (EuclideanSpace ℝ σ₁ × EuclideanSpace ℝ σ₂) × ℝ =>
      ENNReal.ofReal (1 + Rf c (Jm w)) :=
    (measurable_const.add ((contDiff_Rf c).continuous.measurable.comp mJ)).ennreal_ofReal
  rw [mu, integral_map mJ.aemeasurable mm.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul mR (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have pt : ∀ w : (EuclideanSpace ℝ σ₁ × EuclideanSpace ℝ σ₂) × ℝ,
      (ENNReal.ofReal (1 + Rf c (Jm w))).toReal
        • (F (blockOne (Jm w)) * G (blockTwo (Jm w)) * h (lastCoord (Jm w)))
      = F w.1.1 * G w.1.2 * h w.2 + ∑ p : A × A, κ * D p.1 p.2 *
        ((F w.1.1 * (pol (g₁ p.1) w.1.1 * wt w.1.1)) * (G w.1.2 * (pol (g₂ p.2) w.1.2 * wt w.1.2))
          * (h w.2 * hb w.2)) := by
    intro w
    have pos : 0 ≤ 1 + Rf c (Jm w) := by have := (abs_le.1 (small (Jm w))).1; linarith
    rw [ENNReal.toReal_ofReal pos, smul_eq_mul, add_mul, one_mul]
    have e1 : blockOne (Jm w) = w.1.1 := rfl
    have e2 : blockTwo (Jm w) = w.1.2 := rfl
    have e3 : lastCoord (Jm w) = w.2 := rfl
    rw [hc, Rf_eq, e1, e2, e3, sum_mul]
    exact congrArg _ (sum_congr rfl fun p _ => by ring)
  simp only [pt]
  have if1 : ∀ a, Integrable (fun x => F x * (pol (g₁ a) x * wt x)) μ₁ := fun a => by
    obtain ⟨C, hC⟩ := bdd_pol_wt (g₁ a)
    exact iF.mul_bdd (c := C) (continuous_pol_wt _).aestronglyMeasurable (.of_forall hC)
  have if2 : ∀ a, Integrable (fun y => G y * (pol (g₂ a) y * wt y)) μ₂ := fun a => by
    obtain ⟨C, hC⟩ := bdd_pol_wt (g₂ a)
    exact iG.mul_bdd (c := C) (continuous_pol_wt _).aestronglyMeasurable (.of_forall hC)
  have ih' : Integrable (fun H => h H * hb H) (lineGaussian B) :=
    ih.mul_bdd (c := 1) continuous_hb.aestronglyMeasurable
      (.of_forall fun H => by rw [Real.norm_eq_abs]; exact abs_hb_le H)
  have t : ∀ p : A × A, Integrable (fun w : (EuclideanSpace ℝ σ₁ × EuclideanSpace ℝ σ₂) × ℝ => κ * D p.1 p.2 *
      ((F w.1.1 * (pol (g₁ p.1) w.1.1 * wt w.1.1)) * (G w.1.2 * (pol (g₂ p.2) w.1.2 * wt w.1.2))
        * (h w.2 * hb w.2))) (nu μ₁ μ₂ B) := fun p =>
    (integrable_three (if1 p.1) (if2 p.2) ih').const_mul _
  rw [integral_add (integrable_three iF iG ih) (integrable_finsetSum _ fun p _ => t p),
    integral_three F G h, integral_finsetSum _ fun p _ => t p]
  refine congrArg _ (sum_congr rfl fun p _ => ?_)
  rw [integral_const_mul, integral_three (fun x => F x * (pol (g₁ p.1) x * wt x))
    (fun y => G y * (pol (g₂ p.2) y * wt y)) fun H => h H * hb H]

end SGF.Target
