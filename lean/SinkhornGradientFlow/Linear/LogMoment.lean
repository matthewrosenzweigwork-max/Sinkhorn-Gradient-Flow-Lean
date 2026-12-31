module
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Second-order expansion of a logarithmic moment

Manuscript, l. 5310–5318: `log ∫ e^{δX + δ²E} dμ - ∫ (δX + δ²E) dμ = δ²/2 Var X + O(δ³)`, and the expansion of `(1+t) log(1+t)` used in l. 5325–5331. -/

public section
open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
noncomputable section
namespace SGF.Lin

theorem log_one_add_bigO : (fun t : ℝ => Real.log (1 + t) - t + t ^ 2 / 2) =O[𝓝 0] fun t => t ^ 3 := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at ht
  have h := Real.abs_log_sub_add_sum_range_le (x := -t) (by rw [abs_neg]; linarith) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg] at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  have e : Real.log (1 + t) - t + t ^ 2 / 2 = 0 + (-t) ^ (0 + 1) / ((0 : ℕ) + 1) + (-t) ^ (1 + 1) / ((1 : ℕ) + 1) + Real.log (1 - -t) := by
    push_cast; rw [sub_neg_eq_add]; ring
  rw [e]
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have := mul_nonneg (pow_nonneg (abs_nonneg t) 3) (by linarith : (0 : ℝ) ≤ 1 / 2 - |t|)
  linear_combination 2 * this

/-- the entropy density at `1 + t` -/
theorem entropy_bigO : (fun t : ℝ => (1 + t) * Real.log (1 + t) - t - t ^ 2 / 2) =O[𝓝 0] fun t => t ^ 3 := by
  have h1 : (fun t : ℝ => (1 + t) * (Real.log (1 + t) - t + t ^ 2 / 2)) =O[𝓝 0] fun t => t ^ 3 := by
    have : (fun t : ℝ => 1 + t) =O[𝓝 0] fun _ => (1 : ℝ) := (Continuous.tendsto (by fun_prop) 0).isBigO_one ℝ
    simpa using this.mul log_one_add_bigO
  have h2 : (fun t : ℝ => -(1 / 2) * t ^ 3) =O[𝓝 0] fun t => t ^ 3 := isBigO_const_mul_self _ _ _
  refine (h1.add h2).congr_left fun t => ?_
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X E : Ω → ℝ} {C : ℝ}

theorem cube_mul_exp_le {G : ℝ} (hG : 0 ≤ G) : G ^ 3 * Real.exp G ≤ 6 * Real.exp (2 * G) := by
  have h := Real.pow_div_factorial_le_exp G hG 3
  norm_num [Nat.factorial] at h
  have : Real.exp (2 * G) = Real.exp G * Real.exp G := by rw [← Real.exp_add]; ring_nf
  rw [this]
  nlinarith [Real.exp_pos G]

theorem abs_exp_sub_le (x : ℝ) : |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ |x| ^ 3 * Real.exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  refine le_trans (le_of_eq ?_) h
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  congr 1
  push_cast
  norm_num [Nat.factorial]

theorem log_moment_bigO (hX : AEStronglyMeasurable X μ) (hE : AEStronglyMeasurable E μ) (hC : ∀ ω, |E ω| ≤ C) (hexp : Integrable (fun ω => Real.exp (2 * |X ω|)) μ) :
    (fun δ : ℝ => Real.log (∫ ω, Real.exp (δ * X ω + δ ^ 2 * E ω) ∂μ) - (∫ ω, (δ * X ω + δ ^ 2 * E ω) ∂μ) - 2⁻¹ * δ ^ 2 * variance X μ) =O[𝓝 0] fun δ => δ ^ 3 := by
  have C0 : 0 ≤ C := by
    obtain ⟨ω⟩ : Nonempty Ω := μ.nonempty_of_neZero
    exact (abs_nonneg _).trans (hC ω)
  -- integrability
  have x1 : ∀ ω, |X ω| ≤ Real.exp (2 * |X ω|) := fun ω => by nlinarith [Real.add_one_le_exp (2 * |X ω|), abs_nonneg (X ω)]
  have x2 : ∀ ω, |X ω ^ 2| ≤ Real.exp (2 * |X ω|) := fun ω => by
    have := Real.quadratic_le_exp_of_nonneg (x := 2 * |X ω|) (by positivity)
    rw [abs_pow]; nlinarith [abs_nonneg (X ω)]
  have iX : Integrable X μ := hexp.mono' hX (ae_of_all _ x1)
  have iX2 : Integrable (fun ω => X ω ^ 2) μ := hexp.mono' (hX.pow 2) (ae_of_all _ x2)
  have mX : MemLp X 2 μ := (memLp_two_iff_integrable_sq hX).2 iX2
  have iE : Integrable E μ := Integrable.of_bound hE C (ae_of_all _ hC)
  have iXE : Integrable (fun ω => X ω * E ω) μ := iX.mul_bdd hE (ae_of_all _ hC)
  have iE2 : Integrable (fun ω => E ω ^ 2) μ := Integrable.of_bound (hE.pow 2) (C ^ 2) (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC ω) 2)
  obtain ⟨M, hM⟩ : ∃ M, M = ∫ ω, 6 * Real.exp (2 * C) * Real.exp (2 * |X ω|) ∂μ := ⟨_, rfl⟩
  have iM : Integrable (fun ω => 6 * Real.exp (2 * C) * Real.exp (2 * |X ω|)) μ := hexp.const_mul _
  -- the pointwise expansion
  have pt : ∀ δ : ℝ, |δ| ≤ 1 → ∀ ω, |Real.exp (δ * X ω + δ ^ 2 * E ω) - (1 + (δ * X ω + δ ^ 2 * E ω) + (δ * X ω + δ ^ 2 * E ω) ^ 2 / 2)| ≤
      |δ| ^ 3 * (6 * Real.exp (2 * C) * Real.exp (2 * |X ω|)) := fun δ hδ ω => by
    have G0 : 0 ≤ |X ω| + C := by positivity
    have b : |δ * X ω + δ ^ 2 * E ω| ≤ |δ| * (|X ω| + C) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_pow, mul_add]
      have : |δ| ^ 2 * |E ω| ≤ |δ| * C := mul_le_mul (by nlinarith [abs_nonneg δ]) (hC ω) (abs_nonneg _) (abs_nonneg _)
      linarith
    have b' : |δ * X ω + δ ^ 2 * E ω| ≤ |X ω| + C := b.trans (mul_le_of_le_one_left G0 hδ)
    calc _ ≤ _ := abs_exp_sub_le _
      _ ≤ (|δ| * (|X ω| + C)) ^ 3 * Real.exp (|X ω| + C) := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) b 3) (Real.exp_le_exp.2 b') (Real.exp_pos _).le (by positivity)
      _ = |δ| ^ 3 * ((|X ω| + C) ^ 3 * Real.exp (|X ω| + C)) := by ring
      _ ≤ |δ| ^ 3 * (6 * Real.exp (2 * (|X ω| + C))) := mul_le_mul_of_nonneg_left (cube_mul_exp_le G0) (by positivity)
      _ = _ := by rw [mul_add, Real.exp_add]; ring
  obtain ⟨m, hm⟩ : ∃ m : ℝ → ℝ, m = fun δ => (∫ ω, Real.exp (δ * X ω + δ ^ 2 * E ω) ∂μ) - 1 := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : ℝ → ℝ, I = fun δ => ∫ ω, (δ * X ω + δ ^ 2 * E ω) ∂μ := ⟨_, rfl⟩
  have eI : ∀ δ, I δ = δ * ∫ ω, X ω ∂μ + δ ^ 2 * ∫ ω, E ω ∂μ := fun δ => by
    rw [hI]; dsimp only
    rw [integral_add (iX.const_mul _) (iE.const_mul _), integral_const_mul, integral_const_mul]
  have iF : ∀ δ : ℝ, Integrable (fun ω => δ * X ω + δ ^ 2 * E ω) μ := fun δ => (iX.const_mul _).add (iE.const_mul _)
  have iF2 : ∀ δ : ℝ, Integrable (fun ω => (δ * X ω + δ ^ 2 * E ω) ^ 2) μ := fun δ =>
    (((iX2.const_mul (δ ^ 2)).add (iXE.const_mul (2 * δ ^ 3))).add (iE2.const_mul (δ ^ 4))).congr (ae_of_all _ fun ω => by simp only [Pi.add_apply]; ring)
  have eF2 : ∀ δ : ℝ, ∫ ω, (δ * X ω + δ ^ 2 * E ω) ^ 2 ∂μ = δ ^ 2 * ∫ ω, X ω ^ 2 ∂μ + 2 * δ ^ 3 * ∫ ω, X ω * E ω ∂μ + δ ^ 4 * ∫ ω, E ω ^ 2 ∂μ := fun δ => by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add (iX2.const_mul _) (iXE.const_mul _)]
    refine Eq.trans ?_ (integral_add ((iX2.const_mul _).add (iXE.const_mul _)) (iE2.const_mul _))
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  have ie : ∀ δ : ℝ, |δ| ≤ 1 → Integrable (fun ω => Real.exp (δ * X ω + δ ^ 2 * E ω)) μ := fun δ hδ => by
    refine (hexp.const_mul (Real.exp C)).mono' (Real.continuous_exp.comp_aestronglyMeasurable (iF δ).1) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp, ← Real.exp_add, Real.exp_le_exp]
    have h1 : δ * X ω ≤ |X ω| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hδ)
    have h2 : δ ^ 2 * E ω ≤ C := (le_abs_self _).trans (by
      rw [abs_mul, abs_pow]; exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hδ)).trans (hC ω))
    linarith [abs_nonneg (X ω)]
  obtain ⟨m₂, h2⟩ : ∃ m₂, m₂ = ∫ ω, X ω ^ 2 ∂μ := ⟨_, rfl⟩
  obtain ⟨μ₁, h1⟩ : ∃ μ₁, μ₁ = ∫ ω, X ω ∂μ := ⟨_, rfl⟩
  have near : ∀ᶠ δ : ℝ in 𝓝 0, |δ| ≤ 1 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with δ hδ
    rwa [mem_closedBall_zero_iff, Real.norm_eq_abs] at hδ
  have pw {j k : ℕ} (h : k ≤ j) (c : ℝ) : (fun δ : ℝ => c * δ ^ j) =O[𝓝 0] fun δ => δ ^ k := by
    refine IsBigO.of_bound |c| (near.mono fun δ hδ => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (abs_nonneg _) hδ h) (abs_nonneg _)
  have r1 : (fun δ => m δ - I δ - 2⁻¹ * ∫ ω, (δ * X ω + δ ^ 2 * E ω) ^ 2 ∂μ) =O[𝓝 0] fun δ => δ ^ 3 := by
    refine IsBigO.of_bound M (near.mono fun δ hδ => ?_)
    have e : m δ - I δ - 2⁻¹ * ∫ ω, (δ * X ω + δ ^ 2 * E ω) ^ 2 ∂μ =
        ∫ ω, (Real.exp (δ * X ω + δ ^ 2 * E ω) - (1 + (δ * X ω + δ ^ 2 * E ω) + (δ * X ω + δ ^ 2 * E ω) ^ 2 / 2)) ∂μ := by
      have k1 : Integrable (fun ω => 1 + (δ * X ω + δ ^ 2 * E ω)) μ := (integrable_const 1).add (iF δ)
      have k2 : Integrable (fun ω => 1 + (δ * X ω + δ ^ 2 * E ω) + (δ * X ω + δ ^ 2 * E ω) ^ 2 / 2) μ := k1.add ((iF2 δ).div_const 2)
      rw [integral_sub (ie δ hδ) k2, integral_add k1 ((iF2 δ).div_const 2), integral_add (integrable_const 1) (iF δ), integral_div, hm, hI]
      simp only [integral_const, probReal_univ, smul_eq_mul]
      ring
    rw [e, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    refine (norm_integral_le_of_norm_le (iM.const_mul (|δ| ^ 3)) (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact pt δ hδ ω)).trans ?_
    rw [integral_const_mul, ← hM, mul_comm]
  have r2 : (fun δ => m δ - I δ - 2⁻¹ * δ ^ 2 * m₂) =O[𝓝 0] fun δ => δ ^ 3 := by
    refine ((r1.add (pw (j := 3) (k := 3) le_rfl (∫ ω, X ω * E ω ∂μ))).add (pw (j := 4) (k := 3) (by norm_num) (2⁻¹ * ∫ ω, E ω ^ 2 ∂μ))).congr_left fun δ => ?_
    rw [eF2, h2]; ring
  have r3 : (fun δ => m δ - δ * μ₁) =O[𝓝 0] fun δ => δ ^ 2 := by
    have : (fun δ : ℝ => δ ^ 3) =O[𝓝 0] fun δ => δ ^ 2 := by simpa using pw (j := 3) (k := 2) (by norm_num) 1
    refine ((r2.trans this).add (pw (j := 2) (k := 2) le_rfl (∫ ω, E ω ∂μ + 2⁻¹ * m₂))).congr_left fun δ => ?_
    rw [eI, h1]; ring
  have r4 : m =O[𝓝 0] fun δ => δ := by
    have : (fun δ : ℝ => δ ^ 2) =O[𝓝 0] fun δ => δ := by simpa using pw (j := 2) (k := 1) (by norm_num) 1
    refine ((r3.trans this).add (isBigO_const_mul_self μ₁ (fun δ : ℝ => δ) _)).congr_left fun δ => ?_
    ring
  have r5 : (fun δ => m δ ^ 2 - δ ^ 2 * μ₁ ^ 2) =O[𝓝 0] fun δ => δ ^ 3 := by
    refine (r3.mul (r4.add (isBigO_const_mul_self μ₁ (fun δ : ℝ => δ) _))).congr (fun δ => ?_) fun δ => ?_ <;> ring
  have t0 : Tendsto m (𝓝 0) (𝓝 0) := r4.trans_tendsto tendsto_id
  have r6 : (fun δ => Real.log (1 + m δ) - m δ + m δ ^ 2 / 2) =O[𝓝 0] fun δ => δ ^ 3 := (log_one_add_bigO.comp_tendsto t0).trans (r4.pow 3)
  refine ((r6.add r2).sub (r5.const_mul_left 2⁻¹)).congr_left fun δ => ?_
  have v : variance X μ = m₂ - μ₁ ^ 2 := by rw [variance_eq_sub mX, h1, h2]; rfl
  have l : ∫ ω, Real.exp (δ * X ω + δ ^ 2 * E ω) ∂μ = 1 + m δ := by rw [hm]; ring
  rw [v, l, show ∫ ω, (δ * X ω + δ ^ 2 * E ω) ∂μ = I δ by rw [hI]]
  ring
end SGF.Lin
