module

public import SinkhornGradientFlow.Independent.StartPlanA
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Proof of Lemma C.10: integrals against `π₀` and the cross plan (lines 17040 to 17048) -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.CodeArr InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.StartText

variable {ι : Type} [Fintype ι]

/-! ### elementary bounds -/

/-- `r^k e^{ar} ≤ 48 e^{r²/4}` -/
lemma pow_exp_le {r a : ℝ} (r0 : 0 ≤ r) (a1 : a ≤ 1 / 4) {k : ℕ} (hk : k ≤ 3) :
    r ^ k * Real.exp (a * r) ≤ 48 * Real.exp (r ^ 2 / 4) := by
  have p : r ^ k ≤ 6 * Real.exp r := by
    have h := Real.pow_div_factorial_le_exp r r0 k
    have f : ((k ! : ℕ) : ℝ) ≤ 6 := by interval_cases k <;> norm_num [Nat.factorial]
    have f0 : (0 : ℝ) < (k ! : ℕ) := by exact_mod_cast Nat.factorial_pos k
    rw [div_le_iff₀ f0] at h
    refine h.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right f (Real.exp_pos _).le
  have e2 : Real.exp 2 ≤ 8 := by
    have h := Real.exp_one_lt_d9
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    refine (mul_le_mul h.le h.le (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  have q : Real.exp r * Real.exp (a * r) ≤ 8 * Real.exp (r ^ 2 / 4) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right e2 (Real.exp_pos _).le)
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right a1 r0
    nlinarith only [this, sq_nonneg (r - 5 / 2)]
  calc r ^ k * Real.exp (a * r) ≤ 6 * Real.exp r * Real.exp (a * r) :=
        mul_le_mul_of_nonneg_right p (Real.exp_pos _).le
    _ = 6 * (Real.exp r * Real.exp (a * r)) := mul_assoc _ _ _
    _ ≤ 6 * (8 * Real.exp (r ^ 2 / 4)) := mul_le_mul_of_nonneg_left q (by norm_num)
    _ = 48 * Real.exp (r ^ 2 / 4) := by ring

lemma pow_le_exp_quarter {r : ℝ} (r0 : 0 ≤ r) {k : ℕ} (hk : k ≤ 3) : r ^ k ≤ 48 * Real.exp (r ^ 2 / 4) := by
  have h := pow_exp_le r0 (a := 0) (by norm_num) hk
  rwa [zero_mul, Real.exp_zero, mul_one] at h

lemma exp_third_order (x : ℝ) : |Real.exp x - 1 - x - x ^ 2 / 2| ≤ |x| ^ 3 * Real.exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 3
  have e : Complex.exp x - ∑ m ∈ Finset.range 3, (x : ℂ) ^ m / m ! = ((Real.exp x - 1 - x - x ^ 2 / 2 : ℝ) : ℂ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    ring
  rwa [e, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h

lemma mul_log_one_add_le {u : ℝ} (h : |u| ≤ 1 / 2) :
    (1 + u) * Real.log (1 + u) ≤ u + u ^ 2 / 2 + 4 * |u| ^ 3 := by
  have b := abs_le.1 h
  have a := Real.abs_log_sub_add_sum_range_le (x := -u) (by rw [abs_neg]; linarith) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at a
  norm_num at a
  have c : |u| ^ 3 / (1 - |u|) ≤ 2 * |u| ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left h (pow_nonneg (abs_nonneg u) 3)
    nlinarith only [this]
  have l : Real.log (1 + u) ≤ u - u ^ 2 / 2 + 2 * |u| ^ 3 := by
    have := (abs_le.1 (a.trans c)).2
    linarith
  have m := mul_le_mul_of_nonneg_left l (show 0 ≤ 1 + u by linarith)
  have p3 : -(|u| ^ 3) ≤ u ^ 3 := by
    have := neg_abs_le (u ^ 3)
    rwa [abs_pow] at this
  have p4 : u * |u| ^ 3 ≤ |u| ^ 3 / 2 := by
    have := mul_le_mul_of_nonneg_right b.2 (pow_nonneg (abs_nonneg u) 3)
    linarith
  nlinarith only [m, p3, p4, pow_nonneg (abs_nonneg u) 3]

/-! ### integrals on the fibres -/

variable {σ : ℝ → EuclideanSpace ℝ ι → ℝ} {m : ℝ → EuclideanSpace ℝ ι} {b Cf Cσ : ℝ}

lemma Fib.measurable_right (h : Fib σ m b Cf Cσ) (s : ℝ) : Measurable (σ s) :=
  h.meas.comp measurable_prodMk_left

lemma Fib.integrable_mul (h : Fib σ m b Cf Cσ) (s : ℝ) {F : EuclideanSpace ℝ ι → ℝ}
    (iF : Integrable F (stdGaussian (EuclideanSpace ℝ ι))) :
    Integrable (fun y => σ s y * F y) (stdGaussian (EuclideanSpace ℝ ι)) :=
  iF.bdd_mul (c := Cσ) (h.measurable_right s).aestronglyMeasurable (.of_forall fun y => by
    rw [Real.norm_of_nonneg (h.nonneg _ _)]
    exact h.le _ _)

lemma integrable_of_le_exp {F : EuclideanSpace ℝ ι → ℝ} (mF : Measurable F) {K : ℝ}
    (hF : ∀ y, |F y| ≤ K * Real.exp (‖y‖ ^ 2 / 4)) : Integrable F (stdGaussian (EuclideanSpace ℝ ι)) :=
  (integrable_exp_quarter.const_mul K).mono' mF.aestronglyMeasurable (.of_forall fun y => hF y)

/-- `E[F(Y)|V = s] ≤ K Cf` when `F ≤ K e^{|y|²/4}` -/
lemma Fib.integral_le (h : Fib σ m b Cf Cσ) {s : ℝ}
    (hs : ∫ y, σ s y * Real.exp (‖y‖ ^ 2 / 4) ∂stdGaussian (EuclideanSpace ℝ ι) ≤ Cf)
    {F : EuclideanSpace ℝ ι → ℝ} {K : ℝ} (K0 : 0 ≤ K) (F0 : ∀ y, 0 ≤ F y)
    (hF : ∀ y, F y ≤ K * Real.exp (‖y‖ ^ 2 / 4)) :
    ∫ y, σ s y * F y ∂stdGaussian (EuclideanSpace ℝ ι) ≤ K * Cf := by
  have i := (h.integrable_mul s integrable_exp_quarter).const_mul K
  refine (integral_mono_of_nonneg (.of_forall fun y => mul_nonneg (h.nonneg _ _) (F0 y)) i
    (.of_forall fun y => ?_)).trans ?_
  · change σ s y * F y ≤ K * (σ s y * Real.exp (‖y‖ ^ 2 / 4))
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hF y) (h.nonneg _ _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hs K0

/-- the integral against `τ_u` as an iterated integral -/
lemma Fib.integral_tau (h : Fib σ m b Cf Cσ) (c u : ℝ) {F : ℝ × EuclideanSpace ℝ ι → ℝ} (mF : Measurable F)
    {G : ℝ → ℝ} (iG : Integrable G (kap c u)) (hF : ∀ s y, |F (s, y)| ≤ G s * Real.exp (‖y‖ ^ 2 / 4)) :
    Integrable F (tau σ c u) ∧
      ∫ w, F w ∂tau σ c u = ∫ s, ∫ y, σ s y * F (s, y) ∂stdGaussian (EuclideanSpace ℝ ι) ∂kap c u := by
  have mσ : Measurable fun w : ℝ × EuclideanSpace ℝ ι => ENNReal.ofReal (σ w.1 w.2) := h.meas.ennreal_ofReal
  have i : Integrable (fun w => σ w.1 w.2 * F w) ((kap c u).prod (stdGaussian (EuclideanSpace ℝ ι))) := by
    have p := (iG.mul_prod (integrable_exp_quarter (ι := ι))).const_mul Cσ
    refine p.mono' (h.meas.mul mF).aestronglyMeasurable (.of_forall fun w => ?_)
    rw [norm_mul, Real.norm_of_nonneg (h.nonneg _ _), Real.norm_eq_abs]
    exact mul_le_mul (h.le _ _) (hF _ _) (abs_nonneg _) ((h.nonneg w.1 w.2).trans (h.le _ _))
  have e : ∀ w : ℝ × EuclideanSpace ℝ ι, F w * (ENNReal.ofReal (σ w.1 w.2)).toReal = σ w.1 w.2 * F w := fun w => by
    rw [ENNReal.toReal_ofReal (h.nonneg _ _), mul_comm]
  constructor
  · unfold tau
    rw [integrable_withDensity_iff mσ (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact i.congr (.of_forall fun w => (e w).symm)
  · unfold tau
    rw [integral_withDensity_eq_integral_toReal_smul mσ (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have e' : (fun w : ℝ × EuclideanSpace ℝ ι => (ENNReal.ofReal (σ w.1 w.2)).toReal • F w)
        = fun w => σ w.1 w.2 * F w := funext fun w => by
      rw [smul_eq_mul, mul_comm, e]
    rw [e', integral_prod _ i]

/-! ### integrals against `π₀` -/

/-- the integral against `π₀` through the laws `τ_u` -/
lemma integral_base {B c : ℝ} (hB : 0 < B) (hc : c ^ 2 < 1) {ρ' : EuclideanSpace ℝ ι × ℝ → ℝ} (mρ : Measurable ρ')
    (ρ0 : ∀ w, 0 ≤ ρ' w) {p : Measure (EuclideanSpace ℝ (ι ⊕ Unit))} [IsProbabilityMeasure p]
    (pm : p = (dens B ρ').map Lm) {F : ℝ × EuclideanSpace ℝ (ι ⊕ Unit) → ℝ} (mF : Measurable F)
    (iF : Integrable F (basePlan B c p)) :
    Integrable (fun u => ∫ w, F (u, Phi B w) ∂tau (fun s y => ρ' (y, B * s)) c u) (gaussianReal 0 1) ∧
      ∫ z, F z ∂basePlan B c p
        = ∫ u, ∫ w, F (u, Phi B w) ∂tau (fun s y => ρ' (y, B * s)) c u ∂gaussianReal 0 1 := by
  set D : ℝ × EuclideanSpace ℝ (ι ⊕ Unit) → ℝ := fun s => gk c s.1 (lastPart s.2 / B) with hD
  have mD : Measurable D := (measurable_gk c).comp (measurable_fst.prodMk
    ((measurable_lastPart.comp measurable_snd).div_const B))
  have D0 : ∀ s, 0 ≤ D s := fun s => (gk_pos hc _ _).le
  have be : basePlan B c p = ((gaussianReal 0 1).prod p).withDensity fun s => ENNReal.ofReal (D s) := basePlan_eq hc p
  have i : Integrable (fun s => D s * F s) ((gaussianReal 0 1).prod p) := by
    rw [be, integrable_withDensity_iff mD.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)] at iF
    refine iF.congr (.of_forall fun s => ?_)
    change F s * (ENNReal.ofReal (D s)).toReal = D s * F s
    rw [ENNReal.toReal_ofReal (D0 s), mul_comm]
  have inner : ∀ u, ∫ z, D (u, z) * F (u, z) ∂p = ∫ w, F (u, Phi B w) ∂tau (fun s y => ρ' (y, B * s)) c u := by
    intro u
    have mu : Measurable fun z => ENNReal.ofReal (D (u, z)) := (mD.comp measurable_prodMk_left).ennreal_ofReal
    have a : ∫ z, D (u, z) * F (u, z) ∂p = ∫ z, F (u, z) ∂p.withDensity (fun z => ENNReal.ofReal (D (u, z))) := by
      rw [integral_withDensity_eq_integral_toReal_smul mu (.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (.of_forall fun z => ?_)
      change D (u, z) * F (u, z) = (ENNReal.ofReal (D (u, z))).toReal • F (u, z)
      rw [ENNReal.toReal_ofReal (D0 _), smul_eq_mul]
    have w : p.withDensity (fun z => ENNReal.ofReal (D (u, z)))
        = (tau (fun s y => ρ' (y, B * s)) c u).map (Phi B) := by
      rw [pm]
      exact withDensity_gk_eq hB hc mρ ρ0 u
    have m1 : Measurable fun z => F (u, z) := mF.comp measurable_prodMk_left
    rw [a, w, integral_map (measurable_Phi B).aemeasurable m1.aestronglyMeasurable]
  constructor
  · exact i.integral_prod_left.congr (.of_forall inner)
  · rw [be, integral_withDensity_eq_integral_toReal_smul mD.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have e : (fun s => (ENNReal.ofReal (D s)).toReal • F s) = fun s => D s * F s := funext fun s => by
      rw [ENNReal.toReal_ofReal (D0 s), smul_eq_mul]
    rw [e, integral_prod _ i]
    exact integral_congr_ae (.of_forall inner)

/-- `π₀` is a coupling of `γ` and the target -/
lemma isCoupling_basePlan {B c : ℝ} (hB : 0 < B) (hc : c ^ 2 < 1)
    (p : Measure (EuclideanSpace ℝ (ι ⊕ Unit))) [IsProbabilityMeasure p] (line : p.map lastPart = lineGaussian B) :
    IsCoupling (basePlan B c p) (gaussianReal 0 1) p := by
  have mD : Measurable fun s : ℝ × EuclideanSpace ℝ (ι ⊕ Unit) => ENNReal.ofReal (gk c s.1 (lastPart s.2 / B)) :=
    ((measurable_gk c).comp (measurable_fst.prodMk
      ((measurable_lastPart.comp measurable_snd).div_const B))).ennreal_ofReal
  rw [basePlan_eq hc p]
  refine isCoupling_withDensity_prod mD (fun u => ?_) (fun z => ?_)
  · have d := map_div_line hB line
    have mg : Measurable fun s => ENNReal.ofReal (gk c u s) := (continuous_gk c u).measurable.ennreal_ofReal
    change ∫⁻ z, ENNReal.ofReal (gk c u (lastPart z / B)) ∂p = 1
    rw [← lintegral_map mg (measurable_lastPart.div_const B), d, lintegral_gk hc]
  · change ∫⁻ u, ENNReal.ofReal (gk c u (lastPart z / B)) ∂gaussianReal 0 1 = 1
    simp only [gk_symm c _ (lastPart z / B)]
    exact lintegral_gk hc _

end SGF.StartText
