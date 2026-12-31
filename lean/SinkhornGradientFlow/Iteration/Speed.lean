module
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.Strict.MomentCompact
import SinkhornGradientFlow.Iteration.CommonMoment
import SinkhornGradientFlow.Iteration.Descent
import SinkhornGradientFlow.Iteration.Tail
import SinkhornGradientFlow.Flow.StationaryDensity
import SinkhornGradientFlow.Plans.Payoff
import SinkhornGradientFlow.Plans.SelfFactor

/-! # The average squared speed of the iteration

Manuscript, Section 7.3, lines 9086–9158: (ng:inc) along the iteration and (ng:speed). The constants are chosen from the
dimension and `ε`, before the target. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF

section General
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {a : ℝ} {M : ℝ≥0}

/-- l. 9333: testing with the product gives the lower bound, Cauchy–Schwarz the upper bound -/
theorem abs_payoff_le (ε : Coeff) (q ν : PTwo V) :
    |payoff ε q ν| ≤ (∫ x, ‖x‖ ^ 2 ∂q.meas + ∫ y, ‖y‖ ^ 2 ∂ν.meas) / 2 := by
  have hb (π : Measure (V × V)) (hπ : IsCoupling π q.meas ν.meas) :
      |∫ z, ⟪z.1, z.2⟫ ∂π| ≤ (∫ x, ‖x‖ ^ 2 ∂q.meas + ∫ y, ‖y‖ ^ 2 ∂ν.meas) / 2 := by
    have n1 : Integrable (fun z : V × V => ‖z.1‖ ^ 2) π := hπ.integrable_comp_fst q.integrable_sq
    have n2 : Integrable (fun z : V × V => ‖z.2‖ ^ 2) π := hπ.integrable_comp_snd ν.integrable_sq
    have e1 : ∫ z : V × V, ‖z.1‖ ^ 2 ∂π = ∫ x, ‖x‖ ^ 2 ∂q.meas := hπ.integral_comp_fst q.integrable_sq.aestronglyMeasurable
    have e2 : ∫ z : V × V, ‖z.2‖ ^ 2 ∂π = ∫ x, ‖x‖ ^ 2 ∂ν.meas := hπ.integral_comp_snd ν.integrable_sq.aestronglyMeasurable
    rw [← e1, ← e2, ← integral_add n1 n2, ← integral_div]
    refine abs_integral_le_integral_abs.trans (integral_mono (integrable_inner_of_isCoupling hπ).abs
      ((n1.add n2).div_const 2) fun z => ?_)
    have h1 := abs_real_inner_le_norm z.1 z.2
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖z.1‖ - ‖z.2‖)]
  obtain ⟨⟨π, hπ, -, e⟩, hub⟩ := (payoff_spec ε q ν).2
  refine abs_le.2 ⟨?_, ?_⟩
  · have hp : IsCoupling (q.meas.prod ν.meas) q.meas ν.meas := ⟨by simp, by simp⟩
    have h1 := hub ⟨_, hp, by simp, rfl⟩
    simp only [InformationTheory.klDiv_self, ENNReal.toReal_zero, mul_zero, sub_zero] at h1
    linarith [(abs_le.1 (hb _ hp)).1]
  · rw [e]
    have := mul_nonneg ε.2.le (ENNReal.toReal_nonneg (a := InformationTheory.klDiv π (q.meas.prod ν.meas)))
    linarith [(abs_le.1 (hb π hπ)).2]

theorem exists_second_moment_bound (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (ha : 0 < a) (M : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ gaussianSet V a M, ∫ x, ‖x‖ ^ 2 ∂q.meas ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_moment_bound (V := V) ha M 1
  refine ⟨C, hC, fun q hq => le_trans (integral_mono q.integrable_sq (h q hq).1 fun x => ?_) (h q hq).2⟩
  simp

theorem exists_payoff_bound (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (ha : 0 < a) (M : ℝ≥0) : ∃ C : ℝ, 0 < C ∧ ∀ ε : Coeff,
      ∀ q ∈ gaussianSet V a M, ∀ ν ∈ gaussianSet V a M, |payoff ε q ν| ≤ C ∧ sinkhornDiv ε q ν ≤ 2 * C := by
  obtain ⟨C, hC, h⟩ := exists_second_moment_bound V ha M
  have h1 : ∀ ε : Coeff, ∀ q ∈ gaussianSet V a M, ∀ ν ∈ gaussianSet V a M, |payoff ε q ν| ≤ C := fun ε q hq ν hν =>
    (abs_payoff_le ε q ν).trans (by linarith [h q hq, h ν hν])
  refine ⟨C, hC, fun ε q hq ν hν => ⟨h1 ε q hq ν hν, ?_⟩⟩
  rw [sinkhornDiv_eq_payoff]
  linarith [(abs_le.1 (h1 ε q hq q hq)).2, (abs_le.1 (h1 ε ν hν ν hν)).2, (abs_le.1 (h1 ε q hq ν hν)).1]

/-- summation of (ng:inc) from `m` to `n` -/
theorem sum_descent {S v : ℕ → ℝ} {h E : ℝ} (hS : ∀ j, S (j + 1) - S j ≤ -(h / 2) * v j + E) {m n : ℕ} (hmn : m ≤ n) :
    S n + h / 2 * ∑ j ∈ Finset.Ico m n, v j ≤ S m + (n - m) * E := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn]
    have := hS n
    push_cast
    linarith

end General

/-- **(ng:inc)** along the iteration, l. 9086, and **(ng:speed)**, l. 9154 -/
theorem iteration_descent_speed (d : ℕ) (ε : Coeff) : ∃ c₁ C h₀ : ℝ, 0 < c₁ ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧
    ∀ (γ p : PTwo (E d)) (U : E d → ℝ), γ.meas = stdGaussian (E d) → IsMatchedTarget ε p U → ∀ h ∈ Ioc 0 h₀,
      (∀ j, sinkhornDiv ε (iterate ε p (fun _ => h) γ (j + 1)) p - sinkhornDiv ε (iterate ε p (fun _ => h) γ j) p ≤
        -(h / 2) * ∫ x, ‖velocity ε (iterate ε p (fun _ => h) γ j) p x‖ ^ 2 ∂(iterate ε p (fun _ => h) γ j).meas +
          C * h ^ 2 * Real.exp (-c₁ / h)) ∧
      ∀ n : ℕ, 1 ≤ n → (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
        ∫ x, ‖velocity ε (iterate ε p (fun _ => h) γ j) p x‖ ^ 2 ∂(iterate ε p (fun _ => h) γ j).meas ≤
          2 * sinkhornDiv ε γ p / (n * h) + C * h * Real.exp (-c₁ / h) := by
  obtain ⟨a, M, ha, H⟩ := common_gaussian_moment d ε
  obtain ⟨c₁, C, h₀, h1, h2, h3, h4, hd⟩ := descent_step (E d) ε ha M
  refine ⟨c₁, 2 * C, h₀, h1, by positivity, h3, h4, fun γ p U hγ hp h hh => ?_⟩
  obtain ⟨m1, m2, -⟩ := H p U hp
  have m3 := m2 γ hγ (fun _ => h) fun _ => ⟨hh.1.le, hh.2.trans h4⟩
  have h0 := hh.1
  have hX := Real.exp_pos (-c₁ / h)
  have inc (j : ℕ) := hd _ (m3 j) p m1 h hh
  refine ⟨fun j => (inc j).trans (by gcongr; linarith), fun n hn => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key := sum_descent (S := fun j => sinkhornDiv ε (iterate ε p (fun _ => h) γ j) p) inc (Nat.zero_le n)
  have h5 := sinkhornDiv_nonneg ε (iterate ε p (fun _ => h) γ n) p
  rw [← Finset.range_eq_Ico] at key
  set S := ∑ j ∈ Finset.range n,
    ∫ x, ‖velocity ε (iterate ε p (fun _ => h) γ j) p x‖ ^ 2 ∂(iterate ε p (fun _ => h) γ j).meas
  have e0 : iterate ε p (fun _ => h) γ 0 = γ := rfl
  simp only [e0, Nat.cast_zero, sub_zero] at key
  have h6 : S ≤ (2 * sinkhornDiv ε γ p + 2 * (n * (C * h ^ 2 * Real.exp (-c₁ / h)))) / h := by
    rw [le_div_iff₀ h0]; linarith
  calc (n : ℝ)⁻¹ * S ≤ (n : ℝ)⁻¹ * ((2 * sinkhornDiv ε γ p + 2 * (n * (C * h ^ 2 * Real.exp (-c₁ / h)))) / h) := by gcongr
    _ = _ := by field_simp

end SGF
