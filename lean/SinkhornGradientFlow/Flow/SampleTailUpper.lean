module
public import SinkhornGradientFlow.DefsB.Rest3
public import SinkhornGradientFlow.DefsB.Rest4
import SinkhornGradientFlow.Flow.TailLevels
import SinkhornGradientFlow.Flow.SampleExcess
import SinkhornGradientFlow.Flow.GridErrors
import SinkhornGradientFlow.Plans.Moments
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The largest observation

Manuscript, lines 12303–12345: the largest rescaled target observation, and the interpolation between the levels of the grid. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF.IterationText

/-- a finite grid in `[a, b]` with spacing `h`, with both end points -/
theorem exists_grid {a b h : ℝ} (hab : a ≤ b) (hh : 0 < h) : ∃ G : Finset ℝ, (∀ g ∈ G, a ≤ g ∧ g ≤ b) ∧ (G.card : ℝ) ≤ (b - a) / h + 2 ∧
    ∀ z ∈ Icc a b, ∃ g ∈ G, ∃ g' ∈ G, g ≤ z ∧ z ≤ g' ∧ g' - g ≤ h := by
  have q0 : 0 ≤ (b - a) / h := div_nonneg (sub_nonneg.2 hab) hh.le
  refine ⟨(Finset.range (⌊(b - a) / h⌋₊ + 2)).image fun k : ℕ => min (a + k * h) b, fun g hg => ?_, ?_, fun z hz => ?_⟩
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hg
    exact ⟨le_min (le_add_of_nonneg_right (by positivity)) hab, min_le_right _ _⟩
  · refine (Nat.cast_le.2 Finset.card_image_le).trans ?_
    rw [Finset.card_range]; push_cast
    linarith [Nat.floor_le q0]
  · have z0 : 0 ≤ (z - a) / h := div_nonneg (sub_nonneg.2 hz.1) hh.le
    have kl : ⌊(z - a) / h⌋₊ ≤ ⌊(b - a) / h⌋₊ := Nat.floor_le_floor (by gcongr; exact hz.2)
    have f1 := Nat.floor_le z0
    have f2 := Nat.lt_floor_add_one ((z - a) / h)
    rw [le_div_iff₀ hh] at f1
    rw [div_lt_iff₀ hh] at f2
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega : ⌊(z - a) / h⌋₊ < _)), _,
      Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega : ⌊(z - a) / h⌋₊ + 1 < _)), (min_le_left _ _).trans (by linarith), le_min (by push_cast; linarith) hz.2, ?_⟩
    rw [sub_le_iff_le_add, ← min_add_add_left]
    refine le_min ((min_le_left _ _).trans (by push_cast; linarith)) ((min_le_right _ _).trans (by linarith))

/-- interpolation between two adjacent levels (l. 12341–12345) -/
theorem interpolate {P ν : PTwo ℝ} {τ C z g g' : ℝ} (hτ : 0 < τ) (h1 : g ≤ z) (h2 : z ≤ g') (r : P.meas.real (Ici g) ≤ 3 / 2 * P.meas.real (Ici g'))
    (e1 : |ν.meas.real (Ici g') - P.meas.real (Ici g')| ≤ P.meas.real (Ici g') / 4)
    (e2 : |∫ t, τ * max (t - g) 0 ∂ν.meas - ∫ t, τ * max (t - g) 0 ∂P.meas| ≤ P.meas.real (Ici g) / 4)
    (e3 : ∫ t, τ * max (t - g) 0 ∂P.meas ≤ C * P.meas.real (Ici g)) (hC : 0 ≤ C) :
    P.meas.real (Ici z) / 2 ≤ ν.meas.real (Ici z) ∧ ∫ t, max (t - z) 0 ∂ν.meas ≤ 3 / 2 * (C + 1 / 4) * P.meas.real (Ici z) / τ := by
  have a1 : P.meas.real (Ici z) ≤ P.meas.real (Ici g) := measureReal_mono (Ici_subset_Ici.2 h1)
  have a2 : P.meas.real (Ici g') ≤ P.meas.real (Ici z) := measureReal_mono (Ici_subset_Ici.2 h2)
  have a3 : ν.meas.real (Ici g') ≤ ν.meas.real (Ici z) := measureReal_mono (Ici_subset_Ici.2 h2)
  have b1 := (abs_le.1 e1).1
  have b2 := (abs_le.1 e2).2
  refine ⟨by linarith, ?_⟩
  have i : ∀ x : ℝ, Integrable (fun t => max (t - x) 0) ν.meas := fun x => (ν.integrable_id.sub (integrable_const x)).pos_part
  have m : ∫ t, max (t - z) 0 ∂ν.meas ≤ ∫ t, max (t - g) 0 ∂ν.meas := integral_mono (i z) (i g) fun t => max_le_max_right _ (by linarith)
  rw [integral_const_mul] at b2
  rw [le_div_iff₀ hτ]
  nlinarith [mul_le_mul_of_nonneg_left m hτ.le, mul_le_mul_of_nonneg_left (r.trans (mul_le_mul_of_nonneg_left a2 (by norm_num))) (by linarith : 0 ≤ C + 1 / 4)]

/-- the level with tail `1/M` -/
theorem exists_level : ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ (U : ℝ → ℝ) (p P : PTwo ℝ) (τ : ℝ), IsRankTarget U p → 0 < τ → IsRescaled τ p P → ∀ M : ℕ, M₀ ≤ M →
    ∃ bM : ℝ, P.meas.real (Ici bM) = 1 / M := by
  obtain ⟨q, hq, Hq⟩ := tail_lower 14 le_rfl
  obtain ⟨M₁, hM₁⟩ := exists_nat_ge (1 / q)
  refine ⟨max M₁ 1, le_max_right _ _, fun U p P τ h hτ hP M hM => ?_⟩
  have M1 : 1 ≤ M := (le_max_right _ _).trans hM
  have M0 : (0 : ℝ) < M := by exact_mod_cast M1
  have c : Continuous fun t => p.meas.real (Ici t) := continuous_iff_continuousAt.2 fun t => (hasDerivAt_target_tail h t).continuousAt
  have a1 : 1 / (M : ℝ) ≤ p.meas.real (Ici 14) := by
    refine le_trans ?_ (Hq U p h).le
    rw [div_le_iff₀ M0]
    have : 1 / q ≤ M := hM₁.trans (by exact_mod_cast (le_max_left _ _).trans hM)
    rwa [div_le_iff₀ hq, mul_comm] at this
  have L0 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast M1)
  have a2 : p.meas.real (Ici (14 + Real.log M)) ≤ 1 / M := by
    refine (tail_ratio h le_rfl (by linarith : (14 : ℝ) ≤ 14 + Real.log M)).1.trans ?_
    calc _ ≤ Real.exp (-Real.log M) * 1 := by
          gcongr
          · linarith
          · exact measureReal_le_one
      _ = _ := by rw [mul_one, Real.exp_neg, Real.exp_log M0, one_div]
  obtain ⟨y, -, hy⟩ := intermediate_value_Icc' (by linarith : (14 : ℝ) ≤ 14 + Real.log M) c.continuousOn ⟨a2, a1⟩
  refine ⟨y / τ, ?_⟩
  rw [rescaled_real_Ici hτ hP, mul_div_cancel₀ _ hτ.ne']; exact hy

/-- powers of the logarithm against a power -/
theorem tendsto_level_probability (A : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun M : ℕ => Real.exp (-(M : ℝ) ^ a) + (M : ℝ) ^ (-a) + A * (√(Real.log M) ^ 3 * (M : ℝ) ^ (-a))) atTop (𝓝 0) := by
  have t1 : Tendsto (fun x : ℝ => x ^ a) atTop atTop := tendsto_rpow_atTop ha
  have t2 : Tendsto (fun x : ℝ => x ^ (-a)) atTop (𝓝 0) := tendsto_rpow_neg_atTop ha
  have t3 : Tendsto (fun x : ℝ => √(Real.log x) ^ 3 * x ^ (-a)) atTop (𝓝 0) := by
    have o := (isLittleO_log_rpow_rpow_atTop (3 / 2) ha).tendsto_div_nhds_zero
    refine o.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    have L := Real.log_nonneg hx
    rw [Real.rpow_neg (by linarith), div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul L]
    norm_num
  have t := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp t1).add t2).add (t3.const_mul A)
  simp only [mul_zero, add_zero] at t
  exact t.comp tendsto_natCast_atTop_atTop

end SGF.IterationText
