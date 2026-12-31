module

public import SinkhornGradientFlow.Slow.Defs
import SinkhornGradientFlow.Independent.PairMoments

/-! # Proposition C.11: the choice of `C_cut` (l. 17789–17790) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText

/-- the square of the cutoff radius -/
theorem cutL_sq (Ccut : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : EndText.cutL Ccut t ^ 2 = Ccut ^ 2 * -Real.log t := by
  rw [EndText.cutL, mul_pow, Real.sq_sqrt (Real.log_nonneg ((one_le_div ht.1).2 ht.2.le)), one_div, Real.log_inv]

variable {J e e' : ℕ} [NeZero J]

namespace Data

/-- the tail of the Gaussian with any power of `t` -/
theorem tail_bound (B : ℝ) (N : ℕ) : ∃ a K : ℝ, 0 < a ∧ 0 ≤ K ∧ ∀ L ≥ (0 : ℝ), Integrable (fun g : ℝ => 1 + |g| ^ N) (lineGaussian B) ∧
    ∫ g in {g : ℝ | L < |g|}, (1 + |g| ^ N) ∂lineGaussian B ≤ K * Real.exp (-a * L ^ 2) := by
  have gl : IsGaussian (lineGaussian B) := by rw [CodePair.line_eq]; infer_instance
  obtain ⟨a, a0, ia⟩ := IsGaussian.exists_integrable_exp_sq (lineGaussian B)
  set a' := a / 2 with ha'
  have a'0 : 0 < a' := half_pos a0
  -- `1 + |g|^N ≤ C e^{a' g²}`
  obtain ⟨C, C0, hC⟩ : ∃ C ≥ 0, ∀ g : ℝ, 1 + |g| ^ N ≤ C * Real.exp (a' * g ^ 2) := by
    refine ⟨2 + N ! / a' ^ N, by positivity, fun g => ?_⟩
    have h2 : |g| ^ N ≤ 1 + (g ^ 2) ^ N := by
      rw [← sq_abs, ← pow_mul, mul_comm 2 N, pow_mul]
      nlinarith [sq_nonneg (|g| ^ N - 1), sq_nonneg (|g| ^ N)]
    have h3 := Real.pow_div_factorial_le_exp (a' * g ^ 2) (by positivity) N
    have h4 : (g ^ 2) ^ N ≤ N ! / a' ^ N * Real.exp (a' * g ^ 2) := by
      rw [div_le_iff₀ (by positivity), mul_pow] at h3
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have h5 : (1 : ℝ) ≤ Real.exp (a' * g ^ 2) := Real.one_le_exp (by positivity)
    linarith
  have ia' : Integrable (fun g : ℝ => Real.exp (a * g ^ 2)) (lineGaussian B) := by simpa only [Real.norm_eq_abs, sq_abs] using ia
  have i0 : Integrable (fun g : ℝ => 1 + |g| ^ N) (lineGaussian B) := by
    refine (ia'.const_mul C).mono' (by fun_prop) (.of_forall fun g => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    refine (hC g).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) C0)
    nlinarith [sq_nonneg g]
  refine ⟨a', C * ∫ g, Real.exp (a * g ^ 2) ∂lineGaussian B, a'0, mul_nonneg C0 (integral_nonneg fun _ => (Real.exp_pos _).le), fun L hL => ⟨i0, ?_⟩⟩
  have m : MeasurableSet {g : ℝ | L < |g|} := measurableSet_lt measurable_const measurable_norm
  rw [← integral_indicator m]
  have b : ∀ g : ℝ, ({g : ℝ | L < |g|}.indicator (fun g => 1 + |g| ^ N) g) ≤ C * Real.exp (-a' * L ^ 2) * Real.exp (a * g ^ 2) := fun g => by
    by_cases h : L < |g|
    · rw [indicator_of_mem (show g ∈ {g : ℝ | L < |g|} from h)]
      have h1 : L ^ 2 ≤ g ^ 2 := by rw [← sq_abs g]; exact pow_le_pow_left₀ hL h.le 2
      refine (hC g).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) C0
      nlinarith
    · rw [indicator_of_notMem (show g ∉ {g : ℝ | L < |g|} from h)]
      positivity
  refine (integral_mono (i0.indicator m) (ia'.const_mul _) b).trans (le_of_eq ?_)
  rw [integral_const_mul]
  ring

/-- **l. 17789–17790**: the choice of `C_cut` -/
theorem cut_tail (D : Data J e e') : ∃ Cc : ℝ, ∀ Ccut ≥ Cc, Tendsto (fun t : ℝ =>
    (t ^ 120)⁻¹ * ∫ g in {g : ℝ | D.L Ccut t < |g|}, (1 + |g| ^ 400) ∂lineGaussian D.B) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨a, K, a0, K0, h⟩ := tail_bound D.B 400
  refine ⟨√(121 / a), fun Ccut hC => ?_⟩
  have hC2 : 121 ≤ a * Ccut ^ 2 := by
    have h1 : 121 / a ≤ Ccut ^ 2 := by
      rw [← Real.sq_sqrt (show 0 ≤ 121 / a by positivity)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hC 2
    rwa [div_le_iff₀ a0, mul_comm] at h1
  have hC0 : 0 ≤ Ccut := (Real.sqrt_nonneg _).trans hC
  have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have lim : Tendsto (fun t : ℝ => K * t) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => K * t) (𝓝 0) (𝓝 (K * 0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (ev.mono fun t ht => ?_) (ev.mono fun t ht => ?_) lim
  · exact mul_nonneg (inv_nonneg.2 (pow_nonneg ht.1.le _)) (setIntegral_nonneg (measurableSet_lt measurable_const measurable_norm) fun g _ => by positivity)
  · have hL : 0 ≤ D.L Ccut t := mul_nonneg hC0 (Real.sqrt_nonneg _)
    have h1 := (h _ hL).2
    have h2 : Real.exp (-a * D.L Ccut t ^ 2) ≤ t ^ 121 := by
      rw [cutL_sq Ccut ht, ← Real.exp_log (pow_pos ht.1 121), Real.exp_le_exp, Real.log_pow]
      have := Real.log_nonpos ht.1.le ht.2.le
      push_cast
      nlinarith
    calc _ ≤ (t ^ 120)⁻¹ * (K * t ^ 121) := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 K0)) (inv_nonneg.2 (pow_nonneg ht.1.le _))
      _ = K * t := by
        have := (pow_pos ht.1 120).ne'
        field_simp

end Data

end SGF.SlowText
