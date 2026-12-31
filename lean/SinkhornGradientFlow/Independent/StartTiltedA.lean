module

public import SinkhornGradientFlow.Independent.StartPlanC
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Proof of Lemma C.10: the rows of the tilt of `π₀` (lines 17084 to 17129) -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.CodeArr InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.StartText

variable {ι : Type} [Fintype ι] {σ : ℝ → EuclideanSpace ℝ ι → ℝ} {m : ℝ → EuclideanSpace ℝ ι} {b Cf Cσ : ℝ}

lemma integrable_exp_sq_eighth : Integrable (fun z : ℝ => Real.exp (z ^ 2 / 8)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff (measurable_gaussianPDF 0 1)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h := (integrable_exp_neg_mul_sq (b := 3 / 8) (by norm_num)).const_mul ((√(2 * Real.pi))⁻¹)
  refine h.congr (.of_forall fun x => ?_)
  unfold gaussianPDF
  dsimp only
  rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
  unfold gaussianPDFReal
  rw [NNReal.coe_one, mul_one, mul_left_comm, ← Real.exp_add]
  congr 2
  ring

/-- the constant `E e^{Z²/8}` -/
def gEighth : ℝ := ∫ z, Real.exp (z ^ 2 / 8) ∂gaussianReal 0 1

lemma gEighth_nonneg : 0 ≤ gEighth := integral_nonneg fun _ => (Real.exp_pos _).le

lemma integral_exp_kap_le {c : ℝ} (h : c ^ 2 < 1) (u : ℝ) :
    Integrable (fun s => Real.exp ((s - c * u) ^ 2 / 8)) (kap c u) ∧
      ∫ s, Real.exp ((s - c * u) ^ 2 / 8) ∂kap c u ≤ gEighth := by
  have p := one_sub_sq_pos h
  have mm : Measurable fun z : ℝ => c * u + √(1 - c ^ 2) * z := by fun_prop
  have mf : Measurable fun s : ℝ => Real.exp ((s - c * u) ^ 2 / 8) := by fun_prop
  have le : ∀ z : ℝ, Real.exp ((c * u + √(1 - c ^ 2) * z - c * u) ^ 2 / 8) ≤ Real.exp (z ^ 2 / 8) := fun z => by
    refine Real.exp_le_exp.2 ?_
    rw [add_sub_cancel_left, mul_pow, Real.sq_sqrt p.le]
    have := mul_le_of_le_one_left (sq_nonneg z) (show 1 - c ^ 2 ≤ 1 by linarith [sq_nonneg c])
    linarith
  have i : Integrable (fun z => Real.exp ((c * u + √(1 - c ^ 2) * z - c * u) ^ 2 / 8)) (gaussianReal 0 1) :=
    integrable_exp_sq_eighth.mono' (mf.comp mm).aestronglyMeasurable (.of_forall fun z => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact le z)
  rw [← kap_eq_map h.le]
  refine ⟨(integrable_map_measure mf.aestronglyMeasurable mm.aemeasurable).2 i, ?_⟩
  rw [integral_map mm.aemeasurable mf.aestronglyMeasurable]
  exact integral_mono i integrable_exp_sq_eighth le

lemma integrable_id_kap (c u : ℝ) : Integrable (fun s : ℝ => s) (kap c u) := by
  unfold kap
  exact (memLp_id_gaussianReal' 1 ENNReal.one_ne_top).integrable le_rfl

lemma integral_sub_kap (c u : ℝ) : ∫ s, (s - c * u) ∂kap c u = 0 := by
  rw [integral_sub (integrable_id_kap c u) (integrable_const _), integral_const, probReal_univ, one_smul]
  unfold kap
  rw [integral_id_gaussianReal, sub_self]

lemma integrable_abs_sub_kap {c : ℝ} (h : c ^ 2 < 1) (u : ℝ) :
    Integrable (fun s => |s - c * u|) (kap c u) ∧ ∫ s, |s - c * u| ∂kap c u ≤ 1 := by
  have i : Integrable (fun s => |s - c * u|) (kap c u) := ((integrable_id_kap c u).sub (integrable_const _)).norm
  refine ⟨i, ?_⟩
  have m2 : Integrable (fun s => (s - c * u) ^ 2) (kap c u) := by
    have a : MemLp (fun s : ℝ => s - c * u) 2 (kap c u) := by
      unfold kap
      exact (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).sub (memLp_const _)
    exact a.integrable_sq
  have v : ∫ s, (s - c * u) ^ 2 ∂kap c u = 1 - c ^ 2 := by
    have e := variance_id_gaussianReal (μ := c * u) (v := vsq c)
    rw [variance_eq_integral measurable_id.aemeasurable] at e
    simp only [id_eq, integral_id_gaussianReal] at e
    unfold kap
    rw [e, coe_vsq h.le]
  have le : ∫ s, |s - c * u| ∂kap c u ≤ ∫ s, (1 + (s - c * u) ^ 2) / 2 ∂kap c u := by
    refine integral_mono i (((integrable_const 1).add m2).div_const 2) fun s => ?_
    nlinarith only [sq_nonneg (|s - c * u| - 1), sq_abs (s - c * u)]
  rw [integral_div, integral_add (integrable_const 1) m2, integral_const, probReal_univ, one_smul, v] at le
  linarith only [le, sq_nonneg c]

/-! ### the fibre estimates -/

lemma exp_second_order (x : ℝ) : |Real.exp x - 1 - x| ≤ x ^ 2 * Real.exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 2
  have e : Complex.exp x - ∑ k ∈ Finset.range 2, (x : ℂ) ^ k / (Nat.factorial k)
      = ((Real.exp x - 1 - x : ℝ) : ℂ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    ring
  rwa [e, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h

section fibre

variable {t δ s : ℝ} {Δ : EuclideanSpace ℝ ι}

lemma abs_x_le (ht : 0 < t) (Δb : ‖Δ‖ ≤ 2 * δ) (y : EuclideanSpace ℝ ι) : |t * ⟪Δ, y⟫| ≤ 2 * (t * δ) * ‖y‖ := by
  rw [abs_mul, abs_of_pos ht]
  refine (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right Δb (norm_nonneg _))) ht.le).trans_eq ?_
  ring

/-- `e^x` is below the Gaussian weight -/
lemma exp_x_mul_pow_le (ht : 0 < t) (Δb : ‖Δ‖ ≤ 2 * δ) (a1 : 2 * (t * δ) ≤ 1 / 4) {k : ℕ} (hk : k ≤ 3)
    (y : EuclideanSpace ℝ ι) : ‖y‖ ^ k * Real.exp |t * ⟪Δ, y⟫| ≤ 48 * Real.exp (‖y‖ ^ 2 / 4) :=
  (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (abs_x_le ht Δb y)) (pow_nonneg (norm_nonneg _) _)).trans
    (pow_exp_le (norm_nonneg y) a1 hk)

/-- the second order remainder against `σ`, with a factor of norm at most `‖y‖^k` -/
lemma integral_remainder (h : Fib σ m b Cf Cσ)
    (hmom : ∫ y, σ s y * Real.exp (‖y‖ ^ 2 / 4) ∂stdGaussian (EuclideanSpace ℝ ι) ≤ Cf)
    (ht : 0 < t) (Δb : ‖Δ‖ ≤ 2 * δ) (a1 : 2 * (t * δ) ≤ 1 / 4) {k : ℕ} (hk : k + 2 ≤ 3)
    {g : EuclideanSpace ℝ ι → ℝ} (gb : ∀ y, |g y| ≤ ‖y‖ ^ k) :
    ∫ y, σ s y * |(Real.exp (t * ⟪Δ, y⟫) - 1 - t * ⟪Δ, y⟫) * g y| ∂stdGaussian (EuclideanSpace ℝ ι)
      ≤ 48 * (2 * (t * δ)) ^ 2 * Cf := by
  refine h.integral_le hmom (by positivity) (fun y => abs_nonneg _) fun y => ?_
  rw [abs_mul]
  have x := abs_x_le ht Δb y
  have r : |Real.exp (t * ⟪Δ, y⟫) - 1 - t * ⟪Δ, y⟫| ≤ (2 * (t * δ)) ^ 2 * (‖y‖ ^ 2 * Real.exp |t * ⟪Δ, y⟫|) := by
    refine (exp_second_order _).trans ?_
    rw [← mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) x 2
  refine (mul_le_mul r (gb y) (abs_nonneg _) (by positivity)).trans ?_
  have p := exp_x_mul_pow_le ht Δb a1 (k := k + 2) hk y
  have e : (2 * (t * δ)) ^ 2 * (‖y‖ ^ 2 * Real.exp |t * ⟪Δ, y⟫|) * ‖y‖ ^ k
      = (2 * (t * δ)) ^ 2 * (‖y‖ ^ (k + 2) * Real.exp |t * ⟪Δ, y⟫|) := by
    rw [pow_add]
    ring
  rw [e]
  refine (mul_le_mul_of_nonneg_left p (sq_nonneg _)).trans_eq ?_
  ring

lemma integrable_fibre (h : Fib σ m b Cf Cσ) (ht : 0 < t) (Δb : ‖Δ‖ ≤ 2 * δ) (a1 : 2 * (t * δ) ≤ 1 / 4) {k : ℕ}
    (hk : k ≤ 3) {g : EuclideanSpace ℝ ι → ℝ} (mg : Measurable g) (gb : ∀ y, |g y| ≤ ‖y‖ ^ k) :
    Integrable (fun y => σ s y * (Real.exp (t * ⟪Δ, y⟫) * g y)) (stdGaussian (EuclideanSpace ℝ ι)) := by
  have me : Measurable fun y : EuclideanSpace ℝ ι => Real.exp (t * ⟪Δ, y⟫) :=
    ((measurable_const.inner measurable_id).const_mul t).exp
  refine h.integrable_mul s (integrable_of_le_exp (me.mul mg) (K := 48) fun y => ?_)
  rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact (mul_le_mul (gb y) (Real.exp_le_exp.2 (le_abs_self _)) (Real.exp_pos _).le
    (pow_nonneg (norm_nonneg _) _)).trans (exp_x_mul_pow_le ht Δb a1 hk y)

/-- `E[e^x | V = s]` to second order -/
lemma fibre_zero (h : Fib σ m b Cf Cσ)
    (hmass : ∫ y, σ s y ∂stdGaussian (EuclideanSpace ℝ ι) = 1)
    (hmean : ∀ e : EuclideanSpace ℝ ι, ∫ y, σ s y * ⟪y, e⟫ ∂stdGaussian (EuclideanSpace ℝ ι) = ⟪m s, e⟫)
    (hmom : ∫ y, σ s y * Real.exp (‖y‖ ^ 2 / 4) ∂stdGaussian (EuclideanSpace ℝ ι) ≤ Cf)
    (ht : 0 < t) (Δb : ‖Δ‖ ≤ 2 * δ) (a1 : 2 * (t * δ) ≤ 1 / 4) :
    |∫ y, σ s y * Real.exp (t * ⟪Δ, y⟫) ∂stdGaussian (EuclideanSpace ℝ ι) - 1 - t * ⟪m s, Δ⟫|
      ≤ 48 * (2 * (t * δ)) ^ 2 * Cf := by
  have i0 := h.integrable_mul s (integrable_const (1 : ℝ))
  simp only [mul_one] at i0
  have i1 : Integrable (fun y => σ s y * ⟪y, Δ⟫) (stdGaussian (EuclideanSpace ℝ ι)) :=
    h.integrable_mul s (((IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ ι))).inner_const Δ).integrable
      one_le_two)
  have ie := integrable_fibre (s := s) h ht Δb a1 (k := 0) (by norm_num) (g := fun _ => 1) measurable_const
    (fun y => by rw [abs_one, pow_zero])
  simp only [mul_one] at ie
  have i1' : Integrable (fun y => t * (σ s y * ⟪y, Δ⟫)) (stdGaussian (EuclideanSpace ℝ ι)) := i1.const_mul t
  have d : Integrable (fun y => σ s y * Real.exp (t * ⟪Δ, y⟫) - σ s y) (stdGaussian (EuclideanSpace ℝ ι)) :=
    ie.sub i0
  have d' : Integrable (fun y => σ s y * Real.exp (t * ⟪Δ, y⟫) - σ s y - t * (σ s y * ⟪y, Δ⟫))
      (stdGaussian (EuclideanSpace ℝ ι)) := d.sub i1'
  have e : ∫ y, σ s y * Real.exp (t * ⟪Δ, y⟫) ∂stdGaussian (EuclideanSpace ℝ ι) - 1 - t * ⟪m s, Δ⟫
      = ∫ y, (σ s y * Real.exp (t * ⟪Δ, y⟫) - σ s y - t * (σ s y * ⟪y, Δ⟫)) ∂stdGaussian (EuclideanSpace ℝ ι) := by
    rw [integral_sub d i1', integral_sub ie i0, integral_const_mul, hmass, hmean]
  rw [e]
  refine abs_integral_le_integral_abs.trans (le_trans (le_of_eq ?_)
    (integral_remainder (s := s) h hmom ht Δb a1 (k := 0) (by norm_num) (g := fun _ => 1)
      fun y => by rw [abs_one, pow_zero]))
  refine integral_congr_ae (.of_forall fun y => ?_)
  have q : σ s y * Real.exp (t * ⟪Δ, y⟫) - σ s y - t * (σ s y * ⟪y, Δ⟫)
      = σ s y * ((Real.exp (t * ⟪Δ, y⟫) - 1 - t * ⟪Δ, y⟫) * 1) := by
    rw [real_inner_comm]
    ring
  dsimp only
  rw [q, abs_mul, abs_of_nonneg (h.nonneg _ _)]

/-- `E[e^x Y | V = s]` to second order -/
lemma fibre_one (h : Fib σ m b Cf Cσ) {e : EuclideanSpace ℝ ι} (he : ‖e‖ = 1)
    (hmean : ∀ e : EuclideanSpace ℝ ι, ∫ y, σ s y * ⟪y, e⟫ ∂stdGaussian (EuclideanSpace ℝ ι) = ⟪m s, e⟫)
    (hsec : ∀ e f : EuclideanSpace ℝ ι,
      ∫ y, σ s y * (⟪y, e⟫ * ⟪y, f⟫) ∂stdGaussian (EuclideanSpace ℝ ι) = b * ⟪e, f⟫)
    (hmom : ∫ y, σ s y * Real.exp (‖y‖ ^ 2 / 4) ∂stdGaussian (EuclideanSpace ℝ ι) ≤ Cf)
    (ht : 0 < t) (Δb : ‖Δ‖ ≤ 2 * δ) (a1 : 2 * (t * δ) ≤ 1 / 4) :
    |∫ y, σ s y * (Real.exp (t * ⟪Δ, y⟫) * ⟪y, e⟫) ∂stdGaussian (EuclideanSpace ℝ ι)
        - (⟪m s, e⟫ + t * b * ⟪Δ, e⟫)| ≤ 48 * (2 * (t * δ)) ^ 2 * Cf := by
  have l2 : ∀ u : EuclideanSpace ℝ ι, MemLp (fun y => ⟪y, u⟫) 2 (stdGaussian (EuclideanSpace ℝ ι)) := fun u =>
    (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ ι))).inner_const u
  have i1 : Integrable (fun y => σ s y * ⟪y, e⟫) (stdGaussian (EuclideanSpace ℝ ι)) :=
    h.integrable_mul s ((l2 e).integrable one_le_two)
  have i2 : Integrable (fun y => σ s y * (⟪y, Δ⟫ * ⟪y, e⟫)) (stdGaussian (EuclideanSpace ℝ ι)) :=
    h.integrable_mul s ((l2 Δ).integrable_mul (l2 e))
  have gb : ∀ y : EuclideanSpace ℝ ι, |⟪y, e⟫| ≤ ‖y‖ ^ 1 := fun y => by
    rw [pow_one]
    refine (abs_real_inner_le_norm _ _).trans_eq ?_
    rw [he, mul_one]
  have ie := integrable_fibre (s := s) h ht Δb a1 (k := 1) (by norm_num) (g := fun y => ⟪y, e⟫)
    (measurable_id.inner measurable_const) gb
  have i2' : Integrable (fun y => t * (σ s y * (⟪y, Δ⟫ * ⟪y, e⟫))) (stdGaussian (EuclideanSpace ℝ ι)) := i2.const_mul t
  have d : Integrable (fun y => σ s y * (Real.exp (t * ⟪Δ, y⟫) * ⟪y, e⟫) - σ s y * ⟪y, e⟫)
      (stdGaussian (EuclideanSpace ℝ ι)) := ie.sub i1
  have d' : Integrable (fun y => σ s y * (Real.exp (t * ⟪Δ, y⟫) * ⟪y, e⟫) - σ s y * ⟪y, e⟫
      - t * (σ s y * (⟪y, Δ⟫ * ⟪y, e⟫))) (stdGaussian (EuclideanSpace ℝ ι)) := d.sub i2'
  have eq : ∫ y, σ s y * (Real.exp (t * ⟪Δ, y⟫) * ⟪y, e⟫) ∂stdGaussian (EuclideanSpace ℝ ι)
        - (⟪m s, e⟫ + t * b * ⟪Δ, e⟫)
      = ∫ y, (σ s y * (Real.exp (t * ⟪Δ, y⟫) * ⟪y, e⟫) - σ s y * ⟪y, e⟫ - t * (σ s y * (⟪y, Δ⟫ * ⟪y, e⟫)))
          ∂stdGaussian (EuclideanSpace ℝ ι) := by
    rw [integral_sub d i2', integral_sub ie i1, integral_const_mul, hmean, hsec]
    ring
  rw [eq]
  refine abs_integral_le_integral_abs.trans (le_trans (le_of_eq ?_)
    (integral_remainder (s := s) h hmom ht Δb a1 (k := 1) (by norm_num) gb))
  refine integral_congr_ae (.of_forall fun y => ?_)
  have q : σ s y * (Real.exp (t * ⟪Δ, y⟫) * ⟪y, e⟫) - σ s y * ⟪y, e⟫ - t * (σ s y * (⟪y, Δ⟫ * ⟪y, e⟫))
      = σ s y * ((Real.exp (t * ⟪Δ, y⟫) - 1 - t * ⟪Δ, y⟫) * ⟪y, e⟫) := by
    rw [real_inner_comm Δ y]
    ring
  dsimp only
  rw [q, abs_mul, abs_of_nonneg (h.nonneg _ _)]

/-- the Gaussian moment of the tilted fibre -/
lemma fibre_exp (h : Fib σ m b Cf Cσ)
    (hmom : ∫ y, σ s y * Real.exp (‖y‖ ^ 2 / 4) ∂stdGaussian (EuclideanSpace ℝ ι) ≤ Cf)
    (ht : 0 < t) (Δb : ‖Δ‖ ≤ 2 * δ) (a1 : 2 * (t * δ) ≤ 1 / 4) :
    ∫ y, σ s y * (Real.exp (t * ⟪Δ, y⟫) * Real.exp (‖y‖ ^ 2 / 8)) ∂stdGaussian (EuclideanSpace ℝ ι) ≤ 2 * Cf := by
  refine h.integral_le hmom (by norm_num) (fun y => by positivity) fun y => ?_
  have x := (le_abs_self _).trans (abs_x_le (Δ := Δ) ht Δb y)
  have two : Real.exp (2 * (2 * (t * δ)) ^ 2) ≤ 2 := by
    have a0 : 0 ≤ 2 * (t * δ) := by
      have d : 0 ≤ δ := by linarith [(norm_nonneg Δ).trans Δb]
      positivity
    have q : 2 * (2 * (t * δ)) ^ 2 ≤ 1 / 8 := by
      have := pow_le_pow_left₀ a0 a1 2
      linarith
    have e := Real.abs_exp_sub_one_le (x := 1 / 8) (by rw [abs_of_nonneg] <;> norm_num)
    rw [abs_of_nonneg (show (0 : ℝ) ≤ 1 / 8 by norm_num)] at e
    have := (le_abs_self _).trans e
    exact (Real.exp_le_exp.2 q).trans (by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right two (Real.exp_pos _).le)
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  nlinarith only [x, sq_nonneg (‖y‖ - 4 * (2 * (t * δ)))]

end fibre

end SGF.StartText
