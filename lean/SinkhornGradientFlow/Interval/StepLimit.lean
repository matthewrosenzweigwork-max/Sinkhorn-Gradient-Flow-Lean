module
public import SinkhornGradientFlow.Interval.TestFlow
import Mathlib.Tactic

/-! # One short heat step: domination and limits

For (sc:kernel), manuscript lines 11031-11094. With `y = z + √h ξ` the quantities below are the increments that enter
the difference between `f_{t+h}` and the heat step of `e^{h 𝒱_t} f_t`; they are bounded uniformly in `t`, and they
converge as `h ↓ 0`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace SGF

/-- polynomials are dominated by `e^{δ x²}` -/
theorem exists_pow_le_exp_sq (n : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, (1 + |x|) ^ n ≤ M * Real.exp (δ * x ^ 2) := by
  refine ⟨n.factorial * Real.exp (1 + 1 / (4 * δ)), by positivity, fun x => ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (1 + |x|) (by positivity) n
  rw [div_le_iff₀ (by positivity), mul_comm] at h1
  refine h1.trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h2 : δ * x ^ 2 + 1 / (4 * δ) - |x| = δ * (|x| - 1 / (2 * δ)) ^ 2 := by
    rw [← sq_abs x]; field_simp; ring
  have : 0 ≤ δ * (|x| - 1 / (2 * δ)) ^ 2 := by positivity
  linarith

/-- the dominating function -/
def stepG (ξ : ℝ) : ℝ := Real.exp (1 / 2 * ξ ^ 2 / 2)

theorem integrable_stepG : Integrable stepG (gaussianReal 0 1) := integrable_exp_sq_gaussianReal (by norm_num)

theorem one_add_abs_add_le (z ξ : ℝ) {a : ℝ} (ha : |a| ≤ |ξ|) : 1 + |z| + |a| ≤ (1 + |z|) * (1 + |ξ|) := by
  nlinarith [abs_nonneg z, abs_nonneg ξ, abs_nonneg a, mul_nonneg (abs_nonneg z) (abs_nonneg ξ)]

theorem abs_sqrt_mul_le {h : ℝ} (h1 : h ≤ 1) (ξ : ℝ) : |√h * ξ| ≤ |ξ| := by
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.sqrt_le_one.2 h1)

/-- the limit of a difference quotient with moving base point -/
theorem tendsto_quotient {F F' : ℝ → ℝ → ℝ} (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, HasDerivAt (F t) (F' t x) x)
    (hc : ContinuousOn (Function.uncurry F') (Icc 0 1 ×ˢ univ)) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (z₀ ξ : ℝ) :
    Tendsto (fun p : ℝ × ℝ × ℝ => (F p.2.1 (p.2.2 + √p.1 * ξ) - F p.2.1 p.2.2) / √p.1)
      (𝓝[>] 0 ×ˢ 𝓝[Icc 0 1 ×ˢ univ] (t₀, z₀)) (𝓝 (F' t₀ z₀ * ξ)) := by
  have hex (p : ℝ × ℝ × ℝ) : ∃ c ∈ uIcc p.2.2 (p.2.2 + √p.1 * ξ), p.2.1 ∈ Icc (0 : ℝ) 1 →
      F p.2.1 (p.2.2 + √p.1 * ξ) - F p.2.1 p.2.2 = F' p.2.1 c * (√p.1 * ξ) := by
    by_cases ht : p.2.1 ∈ Icc (0 : ℝ) 1
    · set a := p.2.2
      set b := p.2.2 + √p.1 * ξ with hb
      have hb' : √p.1 * ξ = b - a := by rw [hb]; ring
      rcases lt_trichotomy a b with hab | hab | hab
      · obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (F p.2.1) (F' p.2.1) hab
          (fun x _ => (hd _ ht x).continuousAt.continuousWithinAt) fun x _ => hd _ ht x
        refine ⟨c, Ioo_subset_Icc_self.trans Icc_subset_uIcc hc, fun _ => ?_⟩
        rw [he, hb', div_mul_cancel₀ _ (sub_pos.2 hab).ne']
      · exact ⟨a, left_mem_uIcc, fun _ => by rw [hb', ← hab]; simp⟩
      · obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (F p.2.1) (F' p.2.1) hab
          (fun x _ => (hd _ ht x).continuousAt.continuousWithinAt) fun x _ => hd _ ht x
        refine ⟨c, Ioo_subset_Icc_self.trans Icc_subset_uIcc' hc, fun _ => ?_⟩
        rw [he, hb', div_mul_eq_mul_div, eq_div_iff (sub_pos.2 hab).ne']; ring
    · exact ⟨p.2.2, left_mem_uIcc, fun h => absurd h ht⟩
  choose c hcm hce using hex
  set l : Filter (ℝ × ℝ × ℝ) := 𝓝[>] 0 ×ˢ 𝓝[Icc 0 1 ×ˢ univ] (t₀, z₀) with hl
  have hmem : ∀ᶠ p in l, 0 < p.1 ∧ p.2.1 ∈ Icc (0 : ℝ) 1 := by
    have a1 : ∀ᶠ p in l, p.1 ∈ Ioi (0 : ℝ) := tendsto_fst.eventually self_mem_nhdsWithin
    have a2 : ∀ᶠ p in l, p.2 ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := tendsto_snd.eventually self_mem_nhdsWithin
    filter_upwards [a1, a2] with p h1 h2 using ⟨h1, h2.1⟩
  have t1 : Tendsto (fun p : ℝ × ℝ × ℝ => p.2.1) l (𝓝 t₀) :=
    (continuous_fst.tendsto (t₀, z₀)).comp (tendsto_snd.mono_right nhdsWithin_le_nhds)
  have t2 : Tendsto (fun p : ℝ × ℝ × ℝ => p.2.2) l (𝓝 z₀) :=
    (continuous_snd.tendsto (t₀, z₀)).comp (tendsto_snd.mono_right nhdsWithin_le_nhds)
  have t3 : Tendsto (fun p : ℝ × ℝ × ℝ => p.2.2 + √p.1 * ξ) l (𝓝 z₀) := by
    have h0 : Tendsto (fun p : ℝ × ℝ × ℝ => p.1) l (𝓝 0) := tendsto_fst.mono_right nhdsWithin_le_nhds
    have := t2.add (((Real.continuous_sqrt.tendsto 0).comp h0).mul_const ξ)
    simpa using this
  have t4 : Tendsto c l (𝓝 z₀) := by
    have hd0 : Tendsto (fun p => c p - p.2.2) l (𝓝 0) := by
      have h5 : Tendsto (fun p : ℝ × ℝ × ℝ => |p.2.2 + √p.1 * ξ - p.2.2|) l (𝓝 0) := by
        simpa using (t3.sub t2).abs
      exact squeeze_zero_norm (fun p => by rw [Real.norm_eq_abs]; exact abs_sub_left_of_mem_uIcc (hcm p)) h5
    simpa using hd0.add t2
  have t5 : Tendsto (fun p => F' p.2.1 (c p)) l (𝓝 (F' t₀ z₀)) := by
    have h6 : Tendsto (fun p => (p.2.1, c p)) l (𝓝[Icc 0 1 ×ˢ univ] (t₀, z₀)) :=
      tendsto_nhdsWithin_iff.2 ⟨t1.prodMk_nhds t4, hmem.mono fun p hp => ⟨hp.2, mem_univ _⟩⟩
    exact (hc (t₀, z₀) ⟨ht₀, mem_univ _⟩).tendsto.comp h6
  refine (t5.mul_const ξ).congr' (hmem.mono fun p hp => ?_)
  have e := hce p hp.2
  change _ = (F p.2.1 (p.2.2 + √p.1 * ξ) - F p.2.1 p.2.2) / √p.1
  rw [e]
  have : √p.1 ≠ 0 := (Real.sqrt_pos.2 hp.1).ne'
  field_simp

namespace IsHeatWeight
variable {W : ℝ → ℝ} {m C : ℝ} (h : IsHeatWeight W m C)
include h

/-- comparison of `u_t(z + √h ξ)` with `u_t(z)`: the constants of the domination -/
theorem exists_u_step : ∃ c δ : ℝ, 0 ≤ c ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ s ∈ Ioc 0 δ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ξ : ℝ,
    gaussAvg (heatWeight W) t (z + √s * ξ) ≤
        gaussAvg (heatWeight W) t z * Real.exp (c * s * (1 + |z|) ^ 2) * Real.exp (1 / 8 * ξ ^ 2) ∧
      gaussAvg (heatWeight W) t z * Real.exp (-(c * s * (1 + |z|) ^ 2)) * Real.exp (-(1 / 8 * ξ ^ 2)) ≤
        gaussAvg (heatWeight W) t (z + √s * ξ) := by
  obtain ⟨K, hK0, hK⟩ := exists_weightB_le h.convex.pos h.C_nonneg
  refine ⟨4 * K ^ 2, min 1 (1 / (16 * (K + 1))), by positivity, by positivity, min_le_left _ _, fun s hs t ht z ξ => ?_⟩
  have hs1 : s ≤ 1 := hs.2.trans (min_le_left _ _)
  have hs2 : K * s ≤ 1 / 16 := by
    have h1 : s ≤ 1 / (16 * (K + 1)) := hs.2.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [hs.1]
  have h1 := abs_sub_le_of_growth (n := 1) (fun x => h.hasDerivAt_logU ht.2 x) hK0
    (fun x => by rw [pow_one]; exact hK W h t ht x) z (z + √s * ξ)
  have hsq : √s ^ 2 = s := Real.sq_sqrt hs.1.le
  have h2 : K * (1 + |z| + |z + √s * ξ - z|) ^ 1 * |z + √s * ξ - z| ≤ 4 * K ^ 2 * s * (1 + |z|) ^ 2 + 1 / 8 * ξ ^ 2 := by
    rw [pow_one, add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg s)]
    have e1 : K * (1 + |z| + √s * |ξ|) * (√s * |ξ|) = K * √s * (1 + |z|) * |ξ| + K * (√s ^ 2) * |ξ| ^ 2 := by ring
    rw [e1, hsq, sq_abs]
    have e2 : 4 * K ^ 2 * s * (1 + |z|) ^ 2 = (2 * (K * √s * (1 + |z|))) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, hsq]; ring
    rw [e2]
    have h3 := sq_nonneg (2 * (K * √s * (1 + |z|)) - |ξ| / 4)
    have h4 : K * s * ξ ^ 2 ≤ 1 / 16 * ξ ^ 2 := by gcongr
    have h5 := sq_abs ξ
    nlinarith
  have h3 := abs_le.1 (h1.trans h2)
  have p1 := h.u_pos ht.2 z
  have p2 := h.u_pos ht.2 (z + √s * ξ)
  constructor
  · rw [mul_assoc, ← Real.exp_add]
    calc _ = Real.exp (Real.log (gaussAvg (heatWeight W) t (z + √s * ξ))) := (Real.exp_log p2).symm
      _ ≤ Real.exp (Real.log (gaussAvg (heatWeight W) t z) + (4 * K ^ 2 * s * (1 + |z|) ^ 2 + 1 / 8 * ξ ^ 2)) :=
        Real.exp_le_exp.2 (by linarith [h3.2])
      _ = _ := by rw [Real.exp_add, Real.exp_log p1]
  · rw [mul_assoc, ← Real.exp_add]
    calc _ = Real.exp (Real.log (gaussAvg (heatWeight W) t z) +
          (-(4 * K ^ 2 * s * (1 + |z|) ^ 2) + -(1 / 8 * ξ ^ 2))) := by rw [Real.exp_add _ (_ + _), Real.exp_log p1]
      _ ≤ Real.exp (Real.log (gaussAvg (heatWeight W) t (z + √s * ξ))) := Real.exp_le_exp.2 (by linarith [h3.1])
      _ = _ := Real.exp_log p2

end IsHeatWeight
end SGF
