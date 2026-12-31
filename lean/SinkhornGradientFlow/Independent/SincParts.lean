module
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Four integrations by parts for `(c-r)³ h(r) e^{br²/2}`

Manuscript, l. 9913–9925: the product rule on the pieces of the profile, with the dependence `(1+b)⁴ e^{8b}` of the constant. -/

public section
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace SGF.CancelText

/-- a polynomial of degree at most `n` in `b` with smooth coefficients in `r` -/
def Cls (n : ℕ) (Q : ℝ → ℝ → ℝ) : Prop :=
  ∃ a : ℕ → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (a i)) ∧ ∀ b r, Q b r = ∑ i ∈ Finset.range (n + 1), b ^ i * a i r

theorem Cls.zero {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) : Cls 0 fun _ r => h r := ⟨fun _ => h, fun _ => hh, fun b r => by simp⟩

theorem Cls.add {n : ℕ} {Q R : ℝ → ℝ → ℝ} (hQ : Cls n Q) (hR : Cls n R) : Cls n fun b r => Q b r + R b r := by
  obtain ⟨a, ha, ea⟩ := hQ
  obtain ⟨c, hc, ec⟩ := hR
  refine ⟨fun i r => a i r + c i r, fun i => (ha i).add (hc i), fun b r => ?_⟩
  dsimp only
  rw [ea, ec, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Cls.mul {n : ℕ} {Q : ℝ → ℝ → ℝ} (hQ : Cls n Q) {α : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) : Cls n fun b r => α r * Q b r := by
  obtain ⟨a, ha, ea⟩ := hQ
  refine ⟨fun i r => α r * a i r, fun i => hα.mul (ha i), fun b r => ?_⟩
  dsimp only
  rw [ea, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Cls.succ {n : ℕ} {Q : ℝ → ℝ → ℝ} (hQ : Cls n Q) : Cls (n + 1) Q := by
  obtain ⟨a, ha, ea⟩ := hQ
  refine ⟨fun i r => if i = n + 1 then 0 else a i r, fun i => ?_, fun b r => ?_⟩
  · by_cases h : i = n + 1
    · simp only [h, ite_true]; exact contDiff_const
    · simp only [h, ite_false]; exact ha i
  · rw [Finset.sum_range_succ, ea]
    simp only [ite_true, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ite_eq_right (by have := Finset.mem_range.1 hi; omega)]

theorem Cls.mulb {n : ℕ} {Q : ℝ → ℝ → ℝ} (hQ : Cls n Q) : Cls (n + 1) fun b r => b * Q b r := by
  obtain ⟨a, ha, ea⟩ := hQ
  refine ⟨fun i => match i with | 0 => fun _ => 0 | i + 1 => a i, fun i => ?_, fun b r => ?_⟩
  · match i with
    | 0 => exact contDiff_const
    | i + 1 => exact ha i
  · rw [Finset.sum_range_succ']
    simp only [mul_zero, add_zero]
    rw [ea, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem Cls.hasDerivAt {n : ℕ} {Q : ℝ → ℝ → ℝ} (hQ : Cls n Q) (b r : ℝ) : HasDerivAt (Q b) (deriv (Q b) r) r := by
  obtain ⟨a, ha, ea⟩ := hQ
  have : Q b = fun r => ∑ i ∈ Finset.range (n + 1), b ^ i * a i r := funext (ea b)
  have hd : DifferentiableAt ℝ (Q b) r := by
    rw [this]
    exact DifferentiableAt.fun_sum fun i _ => ((ha i).differentiable (by simp) r).const_mul _
  exact hd.hasDerivAt

theorem Cls.deriv {n : ℕ} {Q : ℝ → ℝ → ℝ} (hQ : Cls n Q) : Cls n fun b r => deriv (Q b) r := by
  obtain ⟨a, ha, ea⟩ := hQ
  refine ⟨fun i => _root_.deriv (a i), fun i => ?_, fun b r => ?_⟩
  · exact (contDiff_infty_iff_deriv.1 (ha i)).2
  · have : Q b = fun r => ∑ i ∈ Finset.range (n + 1), b ^ i * a i r := funext (ea b)
    dsimp only
    rw [this]
    refine HasDerivAt.deriv (HasDerivAt.fun_sum fun i _ => ?_)
    exact ((ha i).differentiable (by simp) r).hasDerivAt.const_mul _

theorem Cls.continuous {n : ℕ} {Q : ℝ → ℝ → ℝ} (hQ : Cls n Q) (b : ℝ) : Continuous (Q b) := by
  obtain ⟨a, ha, ea⟩ := hQ
  have : Q b = fun r => ∑ i ∈ Finset.range (n + 1), b ^ i * a i r := funext (ea b)
  rw [this]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (ha i).continuous

theorem Cls.bound {n : ℕ} {Q : ℝ → ℝ → ℝ} (hQ : Cls n Q) : ∃ C, 0 ≤ C ∧ ∀ b r, 0 ≤ b → r ∈ Icc (0 : ℝ) 4 → |Q b r| ≤ C * (1 + b) ^ n := by
  obtain ⟨a, ha, ea⟩ := hQ
  have hex : ∀ i, ∃ K, ∀ r ∈ Icc (0 : ℝ) 4, ‖a i r‖ ≤ K := fun i => isCompact_Icc.exists_bound_of_continuousOn (ha i).continuous.continuousOn
  choose K hK using hex
  have K0 : ∀ i, 0 ≤ K i := fun i => (norm_nonneg _).trans (hK i 0 ⟨le_rfl, by norm_num⟩)
  refine ⟨∑ i ∈ Finset.range (n + 1), K i, Finset.sum_nonneg fun i _ => K0 i, fun b r hb hr => ?_⟩
  rw [ea, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_of_nonneg (pow_nonneg hb i), mul_comm]
  refine mul_le_mul (hK i r hr) ?_ (pow_nonneg hb i) (K0 i)
  exact (pow_le_pow_left₀ hb (by linarith) i).trans (pow_le_pow_right₀ (by linarith) (by have := Finset.mem_range.1 hi; omega))

/-- one step: the factor in `d/dr ((c-r)^(k+1) Q e^{br²/2}) = (c-r)^k (next Q) e^{br²/2}` -/
def next (c k : ℝ) (Q : ℝ → ℝ → ℝ) (b r : ℝ) : ℝ := -k * Q b r + (c - r) * (deriv (Q b) r + b * (r * Q b r))

/-- the last step, without the factor `c - r` -/
def last (Q : ℝ → ℝ → ℝ) (b r : ℝ) : ℝ := deriv (Q b) r + b * (r * Q b r)

theorem Cls.last {n : ℕ} {Q : ℝ → ℝ → ℝ} (hQ : Cls n Q) : Cls (n + 1) (CancelText.last Q) :=
  hQ.deriv.succ.add (hQ.mul contDiff_id).mulb

theorem Cls.next {n : ℕ} {Q : ℝ → ℝ → ℝ} (hQ : Cls n Q) (c k : ℝ) : Cls (n + 1) (CancelText.next c k Q) :=
  (hQ.succ.mul (α := fun _ => -k) contDiff_const).add (hQ.last.mul (α := fun r => c - r) (contDiff_const.sub contDiff_id))

theorem hasDerivAt_exp_sq (b r : ℝ) : HasDerivAt (fun r : ℝ => Real.exp (b * r ^ 2 / 2)) (b * r * Real.exp (b * r ^ 2 / 2)) r := by
  have h : HasDerivAt (fun r : ℝ => b * r ^ 2 / 2) (b * r) r := by
    have := ((hasDerivAt_pow 2 r).const_mul b).div_const 2
    refine this.congr_deriv ?_
    push_cast; ring
  refine h.exp.congr_deriv ?_
  ring

theorem hasDerivAt_next {n : ℕ} {Q : ℝ → ℝ → ℝ} (hQ : Cls n Q) (c b r : ℝ) (k : ℕ) :
    HasDerivAt (fun r => (c - r) ^ (k + 1) * Q b r * Real.exp (b * r ^ 2 / 2)) ((c - r) ^ k * next c (k + 1) Q b r * Real.exp (b * r ^ 2 / 2)) r := by
  have h1 : HasDerivAt (fun r => (c - r) ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * (c - r) ^ k * (-1)) r := by
    have h0 : HasDerivAt (fun r : ℝ => c - r) (-1) r := by simpa using (hasDerivAt_id r).const_sub c
    exact (h0.fun_pow (k + 1)).congr_deriv (by rw [Nat.add_sub_cancel])
  refine ((h1.mul (hQ.hasDerivAt b r)).mul (hasDerivAt_exp_sq b r)).congr_deriv ?_
  simp only [next, Pi.mul_apply]
  push_cast; ring

theorem hasDerivAt_last {n : ℕ} {Q : ℝ → ℝ → ℝ} (hQ : Cls n Q) (b r : ℝ) :
    HasDerivAt (fun r => Q b r * Real.exp (b * r ^ 2 / 2)) (last Q b r * Real.exp (b * r ^ 2 / 2)) r := by
  refine ((hQ.hasDerivAt b r).mul (hasDerivAt_exp_sq b r)).congr_deriv ?_
  simp only [last]
  ring

/-- the integral of a piece -/
@[expose] def piece (c : ℝ) (h : ℝ → ℝ) (b x : ℝ) : ℝ := ∫ r in (0 : ℝ)..c, (c - r) ^ 3 * h r * Real.exp (b * r ^ 2 / 2) * Real.cos (x * r)

/-- four integrations by parts -/
theorem piece_bound {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (h0 : deriv h 0 = 0) {c : ℝ} (hc0 : 0 ≤ c) (hc4 : c ≤ 4) :
    ∃ C, 0 ≤ C ∧ ∀ b x : ℝ, 0 ≤ b → |x ^ 4 * piece c h b x - 3 * c ^ 2 * h 0 * x ^ 2| ≤ C * (1 + b) ^ 4 * Real.exp (8 * b) := by
  obtain ⟨Q₀, e₀⟩ : ∃ Q₀ : ℝ → ℝ → ℝ, Q₀ = fun _ r => h r := ⟨_, rfl⟩
  have k₀ : Cls 0 Q₀ := e₀ ▸ Cls.zero hh
  obtain ⟨Q₁, e₁⟩ : ∃ Q₁ : ℝ → ℝ → ℝ, Q₁ = next c ((2 : ℕ) + 1) Q₀ := ⟨_, rfl⟩
  have k₁ : Cls 1 Q₁ := e₁ ▸ k₀.next c _
  obtain ⟨Q₂, e₂⟩ : ∃ Q₂ : ℝ → ℝ → ℝ, Q₂ = next c ((1 : ℕ) + 1) Q₁ := ⟨_, rfl⟩
  have k₂ : Cls 2 Q₂ := e₂ ▸ k₁.next c _
  obtain ⟨Q₃, e₃⟩ : ∃ Q₃ : ℝ → ℝ → ℝ, Q₃ = next c ((0 : ℕ) + 1) Q₂ := ⟨_, rfl⟩
  have k₃ : Cls 3 Q₃ := e₃ ▸ k₂.next c _
  obtain ⟨Q₄, e₄⟩ : ∃ Q₄ : ℝ → ℝ → ℝ, Q₄ = last Q₃ := ⟨_, rfl⟩
  have k₄ : Cls 4 Q₄ := e₄ ▸ k₃.last
  obtain ⟨C₃, C₃0, h₃⟩ := k₃.bound
  obtain ⟨C₄, C₄0, h₄⟩ := k₄.bound
  refine ⟨2 * C₃ + 4 * C₄, by positivity, fun b x hb => ?_⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun r => Real.exp (b * r ^ 2 / 2) := ⟨_, rfl⟩
  have d₀ (r : ℝ) : HasDerivAt (fun r => (c - r) ^ 3 * Q₀ b r * E r) ((c - r) ^ 2 * Q₁ b r * E r) r := by rw [e₁, hE]; exact hasDerivAt_next k₀ c b r 2
  have d₁ (r : ℝ) : HasDerivAt (fun r => (c - r) ^ 2 * Q₁ b r * E r) ((c - r) ^ 1 * Q₂ b r * E r) r := by rw [e₂, hE]; exact hasDerivAt_next k₁ c b r 1
  have d₂ (r : ℝ) : HasDerivAt (fun r => (c - r) ^ 1 * Q₂ b r * E r) ((c - r) ^ 0 * Q₃ b r * E r) r := by rw [e₃, hE]; exact hasDerivAt_next k₂ c b r 0
  have d₃ (r : ℝ) : HasDerivAt (fun r => Q₃ b r * E r) (Q₄ b r * E r) r := by rw [e₄, hE]; exact hasDerivAt_last k₃ b r
  have ds (r : ℝ) : HasDerivAt (fun r => Real.sin (x * r)) (x * Real.cos (x * r)) r := by
    have := ((hasDerivAt_id r).const_mul x).sin
    exact this.congr_deriv (by simp [mul_comm])
  have dc (r : ℝ) : HasDerivAt (fun r => Real.cos (x * r)) (-(x * Real.sin (x * r))) r := by
    have := ((hasDerivAt_id r).const_mul x).cos
    exact this.congr_deriv (by simp [mul_comm])
  obtain ⟨B, hB⟩ : ∃ B : ℝ → ℝ, B = fun r => x ^ 3 * (((c - r) ^ 3 * Q₀ b r * E r) * Real.sin (x * r)) + x ^ 2 * (((c - r) ^ 2 * Q₁ b r * E r) * Real.cos (x * r)) -
      x * (((c - r) ^ 1 * Q₂ b r * E r) * Real.sin (x * r)) - (Q₃ b r * E r) * Real.cos (x * r) := ⟨_, rfl⟩
  have dB (r : ℝ) : HasDerivAt B (x ^ 4 * ((c - r) ^ 3 * h r * E r * Real.cos (x * r)) - Q₄ b r * E r * Real.cos (x * r)) r := by
    rw [hB]
    refine (((((d₀ r).mul (ds r)).const_mul (x ^ 3)).add (((d₁ r).mul (dc r)).const_mul (x ^ 2))).sub (((d₂ r).mul (ds r)).const_mul x)).sub ((d₃ r).mul (dc r)) |>.congr_deriv ?_
    simp only [e₀]
    ring
  have cE : Continuous E := by rw [hE]; fun_prop
  have c4 := k₄.continuous b
  have ch := hh.continuous
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := c) (fun r _ => dB r) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul] at ftc
  have ep : ∫ r in (0 : ℝ)..c, (c - r) ^ 3 * h r * E r * Real.cos (x * r) = piece c h b x := by rw [piece, hE]
  have E0 : E 0 = 1 := by rw [hE]; simp
  have q1 : Q₁ b 0 = -3 * h 0 := by
    rw [e₁]; simp only [next, e₀, h0]; push_cast; ring
  have b0 : B 0 = -3 * c ^ 2 * h 0 * x ^ 2 - Q₃ b 0 := by
    rw [hB]; simp only [mul_zero, Real.sin_zero, Real.cos_zero, E0, q1]; ring
  have bc : B c = -(Q₃ b c * E c * Real.cos (x * c)) := by
    rw [hB]; simp only [sub_self]; ring
  rw [ep, b0, bc] at ftc
  have hexp (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 4) : E r ≤ Real.exp (8 * b) := by
    rw [hE]; refine Real.exp_le_exp.2 ?_
    have : r ^ 2 ≤ 16 := by nlinarith [hr.1, hr.2]
    nlinarith
  have E0' (r : ℝ) : 0 < E r := by rw [hE]; exact Real.exp_pos _
  have pw : (1 + b) ^ 3 ≤ (1 + b) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have ex1 : 1 ≤ Real.exp (8 * b) := Real.one_le_exp (by positivity)
  have t1 : |Q₃ b c * E c * Real.cos (x * c)| ≤ C₃ * (1 + b) ^ 4 * Real.exp (8 * b) := by
    rw [abs_mul, abs_mul, abs_of_pos (E0' c)]
    refine (mul_le_of_le_one_right (by have := E0' c; positivity) (Real.abs_cos_le_one _)).trans ?_
    exact mul_le_mul ((h₃ b c hb ⟨hc0, hc4⟩).trans (mul_le_mul_of_nonneg_left pw C₃0)) (hexp c ⟨hc0, hc4⟩) (E0' c).le (by positivity)
  have t2 : |Q₃ b 0| ≤ C₃ * (1 + b) ^ 4 * Real.exp (8 * b) :=
    ((h₃ b 0 hb ⟨le_rfl, by norm_num⟩).trans (mul_le_mul_of_nonneg_left pw C₃0)).trans (le_mul_of_one_le_right (by positivity) ex1)
  have t3 : |∫ r in (0 : ℝ)..c, Q₄ b r * E r * Real.cos (x * r)| ≤ 4 * C₄ * (1 + b) ^ 4 * Real.exp (8 * b) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := c) (f := fun r => Q₄ b r * E r * Real.cos (x * r)) (C := C₄ * (1 + b) ^ 4 * Real.exp (8 * b)) fun r hr => by
      rw [uIoc_of_le hc0] at hr
      have hr' : r ∈ Icc (0 : ℝ) 4 := ⟨hr.1.le, hr.2.trans hc4⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (E0' r)]
      refine (mul_le_of_le_one_right (by have := E0' r; positivity) (Real.abs_cos_le_one _)).trans ?_
      exact mul_le_mul (h₄ b r hb hr') (hexp r hr') (E0' r).le (by positivity)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hc0] at this
    refine this.trans ?_
    have p : 0 ≤ C₄ * (1 + b) ^ 4 * Real.exp (8 * b) := by positivity
    nlinarith
  have e : x ^ 4 * piece c h b x - 3 * c ^ 2 * h 0 * x ^ 2 = -(Q₃ b c * E c * Real.cos (x * c)) + Q₃ b 0 + ∫ r in (0 : ℝ)..c, Q₄ b r * E r * Real.cos (x * r) := by linarith
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_neg]
  linarith

end SGF.CancelText
