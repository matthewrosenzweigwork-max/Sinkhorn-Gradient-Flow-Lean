module
public import SinkhornGradientFlow.Empirical.SelfSystem
import SinkhornGradientFlow.Plans.SelfPlan
import Mathlib.MeasureTheory.Integral.ExpDecay

/-! # Conditional second moments of the self plan of labelled points, for Proposition 3.5

The bound (eq:subgauss) for the self plan gives a bound for each of its `N` rows at the price of a factor `N`,
and integration of the tails gives `2ε(1 + log(2N))`; manuscript lines 3427–3442. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

/-- second moment from the exponential moments `K e^{c l²/2}` -/
theorem sum_mul_sq_le_of_exp {ι : Type*} [Fintype ι] {p a : ι → ℝ} (hp : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
    {c K : ℝ} (hc : 0 < c) (hK : 1 ≤ K)
    (h : ∀ l : ℝ, ∑ j, p j * Real.exp (l * a j) ≤ K * Real.exp (c * l ^ 2 / 2)) :
    ∑ j, p j * a j ^ 2 ≤ 2 * c * (1 + Real.log (2 * K)) := by
  set s₀ : ℝ := 2 * c * Real.log (2 * K) with hs₀
  have hs0 : 0 ≤ s₀ := mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  -- the tails
  have htail : ∀ s, 0 ≤ s → ∑ j, p j * (Iio (a j ^ 2)).indicator (fun _ => (1 : ℝ)) s ≤
      2 * K * Real.exp (-(2 * c)⁻¹ * s) := by
    intro s hs
    set l := √s / c with hl
    have h1 : ∀ j, (Iio (a j ^ 2)).indicator (fun _ => (1 : ℝ)) s ≤
        Real.exp (-(s / c)) * (Real.exp (l * a j) + Real.exp (-l * a j)) := by
      intro j
      have h0 : 0 ≤ Real.exp (-(s / c)) * (Real.exp (l * a j) + Real.exp (-l * a j)) := by positivity
      by_cases hj : s < a j ^ 2
      · rw [indicator_of_mem (by exact hj)]
        have h2 : √s ≤ |a j| := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hj.le
        have h3 : s / c ≤ l * |a j| := by
          rw [hl, div_mul_eq_mul_div]
          gcongr
          calc s = √s * √s := (Real.mul_self_sqrt hs).symm
            _ ≤ _ := by gcongr
        have h4 : Real.exp (l * |a j|) ≤ Real.exp (l * a j) + Real.exp (-l * a j) := by
          rcases abs_cases (a j) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
          · linarith [Real.exp_pos (-l * a j)]
          · rw [mul_neg, ← neg_mul]; linarith [Real.exp_pos (l * a j)]
        calc (1 : ℝ) = Real.exp (-(s / c)) * Real.exp (s / c) := by rw [← Real.exp_add]; simp
          _ ≤ Real.exp (-(s / c)) * Real.exp (l * |a j|) := by gcongr
          _ ≤ _ := by gcongr
      · rw [indicator_of_notMem (by exact hj)]; exact h0
    have hl2 : c * l ^ 2 / 2 = s / (2 * c) := by
      rw [hl, div_pow, Real.sq_sqrt hs]; field_simp
    calc _ ≤ ∑ j, p j * (Real.exp (-(s / c)) * (Real.exp (l * a j) + Real.exp (-l * a j))) := by
          gcongr with j _
          · exact hp j
          · exact h1 j
      _ = Real.exp (-(s / c)) * (∑ j, p j * Real.exp (l * a j) + ∑ j, p j * Real.exp (-l * a j)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ Real.exp (-(s / c)) * (K * Real.exp (s / (2 * c)) + K * Real.exp (s / (2 * c))) := by
          have h5 := h l
          have h6 := h (-l)
          rw [neg_sq] at h6
          rw [hl2] at h5 h6
          gcongr
      _ = 2 * K * (Real.exp (-(s / c)) * Real.exp (s / (2 * c))) := by ring
      _ = _ := by
          rw [← Real.exp_add]; congr 2; field_simp; ring
  have h2 : ∀ j, ENNReal.ofReal (a j ^ 2) ≤ ENNReal.ofReal s₀ +
      ∫⁻ s in Ioi s₀, ENNReal.ofReal ((Iio (a j ^ 2)).indicator (fun _ => (1 : ℝ)) s) := by
    intro j
    have e : ∀ s, ENNReal.ofReal ((Iio (a j ^ 2)).indicator (fun _ => (1 : ℝ)) s) =
        (Iio (a j ^ 2)).indicator (fun _ => (1 : ℝ≥0∞)) s := fun s => by
      by_cases hs : s ∈ Iio (a j ^ 2) <;> simp [hs]
    simp_rw [e]
    rw [lintegral_indicator_const measurableSet_Iio, one_mul, Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioi,
      Real.volume_Ioo]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
    linarith
  have h3 : ENNReal.ofReal (∑ j, p j * a j ^ 2) ≤ ENNReal.ofReal (2 * c * (1 + Real.log (2 * K))) := by
    calc ENNReal.ofReal (∑ j, p j * a j ^ 2) = ∑ j, ENNReal.ofReal (p j) * ENNReal.ofReal (a j ^ 2) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (hp j) (sq_nonneg _)]
          exact Finset.sum_congr rfl fun j _ => ENNReal.ofReal_mul (hp j)
      _ ≤ ∑ j, ENNReal.ofReal (p j) * (ENNReal.ofReal s₀ +
            ∫⁻ s in Ioi s₀, ENNReal.ofReal ((Iio (a j ^ 2)).indicator (fun _ => (1 : ℝ)) s)) := by
          gcongr with j _; exact h2 j
      _ = ENNReal.ofReal s₀ + ∫⁻ s in Ioi s₀, ENNReal.ofReal (∑ j, p j * (Iio (a j ^ 2)).indicator (fun _ => (1 : ℝ)) s) := by
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun j _ => hp j, hp1,
            ENNReal.ofReal_one, one_mul]
          congr 1
          have m : ∀ j, Measurable fun s => ENNReal.ofReal ((Iio (a j ^ 2)).indicator (fun _ => (1 : ℝ)) s) := fun j =>
            (measurable_const.indicator measurableSet_Iio).ennreal_ofReal
          have e : ∀ s, ENNReal.ofReal (∑ j, p j * (Iio (a j ^ 2)).indicator (fun _ => (1 : ℝ)) s) =
              ∑ j, ENNReal.ofReal (p j) * ENNReal.ofReal ((Iio (a j ^ 2)).indicator (fun _ => (1 : ℝ)) s) := fun s => by
            rw [ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (hp j) (indicator_nonneg (fun _ _ => zero_le_one) _)]
            exact Finset.sum_congr rfl fun j _ => ENNReal.ofReal_mul (hp j)
          simp_rw [e]
          rw [lintegral_finsetSum _ fun j _ => (m j).const_mul _]
          exact Finset.sum_congr rfl fun j _ => (lintegral_const_mul _ (m j)).symm
      _ ≤ ENNReal.ofReal s₀ + ∫⁻ s in Ioi s₀, ENNReal.ofReal (2 * K * Real.exp (-(2 * c)⁻¹ * s)) := by
          refine add_le_add le_rfl ?_
          refine setLIntegral_mono (by fun_prop) fun s hs => ENNReal.ofReal_le_ofReal (htail s ?_)
          exact hs0.trans (le_of_lt (mem_Ioi.1 hs))
      _ = ENNReal.ofReal s₀ + ENNReal.ofReal (2 * c) := by
          congr 1
          have hneg : -(2 * c)⁻¹ < 0 := by have := inv_pos.2 (mul_pos two_pos hc); linarith
          rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_mul_Ioi hneg s₀).const_mul _)
            (ae_of_all _ fun s => by positivity), integral_const_mul, integral_exp_mul_Ioi hneg]
          congr 1
          have e : Real.exp (-(2 * c)⁻¹ * s₀) = (2 * K)⁻¹ := by
            rw [hs₀, ← mul_assoc, neg_mul, inv_mul_cancel₀ (by positivity), neg_one_mul, Real.exp_neg,
              Real.exp_log (by positivity)]
          rw [e]
          field_simp
      _ = _ := by
          rw [← ENNReal.ofReal_add hs0 (by positivity), hs₀]; congr 1; ring
  refine (ENNReal.ofReal_le_ofReal_iff ?_).1 h3
  exact mul_nonneg (by positivity) (by linarith [Real.log_nonneg (show 1 ≤ 2 * K by linarith)])

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {N : ℕ} [NeZero N] {ε : Coeff}

/-- (eq:subgauss) for the self table -/
theorem average_selfTable_exp_le {Z : Fin N → V} {u : Fin N → ℝ} (hu : selfRow ε Z u = 1) (v : V) :
    (N : ℝ)⁻¹ * ∑ i, (N : ℝ)⁻¹ * ∑ j, selfTable ε Z u i j * Real.exp ⟪v, Z i - Z j⟫ ≤
      Real.exp (ε.1 * ‖v‖ ^ 2 / 2) := by
  obtain ⟨f, h, hf⟩ := exists_isDualPair_of_selfRow hu
  have hfm := h.measurable_left
  have h1 := lintegral_exp_inner_sub_le ε (empirical Z) v
  have mF : Measurable fun z : V × V => ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - f z.1 - f z.2) / ε.1)) *
      ENNReal.ofReal (Real.exp ⟪v, z.1 - z.2⟫) := by fun_prop
  rw [h.optimalPlan_eq, lintegral_withDensity_eq_lintegral_mul _ h.measurable_density.ennreal_ofReal (by fun_prop)] at h1
  have h2 : ∫⁻ z, ((fun z : V × V => ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - f z.1 - f z.2) / ε.1))) *
      fun z : V × V => ENNReal.ofReal (Real.exp ⟪v, z.1 - z.2⟫)) z ∂((empirical Z).meas.prod (empirical Z).meas) =
      ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i, (N : ℝ)⁻¹ * ∑ j, selfTable ε Z u i j * Real.exp ⟪v, Z i - Z j⟫) := by
    refine (lintegral_prod _ mF.aemeasurable).trans ?_
    rw [lintegral_empirical Z (Measurable.lintegral_prod_right' mF), ← ofReal_average _ fun i => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ => mul_nonneg (selfTable_pos _ _ _ _).le (Real.exp_pos _).le)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (lintegral_empirical Z (F := fun y => ENNReal.ofReal (Real.exp ((⟪Z i, y⟫ - f (Z i) - f y) / ε.1)) *
      ENNReal.ofReal (Real.exp ⟪v, Z i - y⟫)) (by fun_prop)).trans ?_
    rw [← ofReal_average _ fun j => mul_nonneg (selfTable_pos _ _ _ _).le (Real.exp_pos _).le]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, hf, hf, selfTable]
  rw [h2] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 h1

/-- the second moment of `v·(Z_J - Z_i)` in each row -/
theorem row_sq_le {Z : Fin N → V} {u : Fin N → ℝ} (hu : selfRow ε Z u = 1) (v : V) (i : Fin N) :
    (N : ℝ)⁻¹ * ∑ j, selfTable ε Z u i j * ⟪v, Z i - Z j⟫ ^ 2 ≤ 2 * ε.1 * (1 + Real.log (2 * N)) * ‖v‖ ^ 2 := by
  have hε := ε.2
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv2 : 0 < ‖v‖ ^ 2 := by positivity
  have h1 : ∑ j, (N : ℝ)⁻¹ * selfTable ε Z u i j = 1 := by
    rw [← Finset.mul_sum]; exact congrFun hu i
  have h2 := sum_mul_sq_le_of_exp (p := fun j => (N : ℝ)⁻¹ * selfTable ε Z u i j) (a := fun j => ⟪v, Z i - Z j⟫)
    (fun j => mul_nonneg (by positivity) (selfTable_pos _ _ _ _).le) h1 (c := ε.1 * ‖v‖ ^ 2) (K := N) (by positivity)
    (Nat.one_le_cast.2 (NeZero.pos N)) (fun l => by
      have h3 := average_selfTable_exp_le hu (l • v)
      have h4 : (N : ℝ)⁻¹ * ∑ j, selfTable ε Z u i j * Real.exp ⟪l • v, Z i - Z j⟫ ≤
          ∑ i, (N : ℝ)⁻¹ * ∑ j, selfTable ε Z u i j * Real.exp ⟪l • v, Z i - Z j⟫ :=
        Finset.single_le_sum (f := fun i => (N : ℝ)⁻¹ * ∑ j, selfTable ε Z u i j * Real.exp ⟪l • v, Z i - Z j⟫)
          (fun i _ => mul_nonneg (by positivity)
          (Finset.sum_nonneg fun j _ => mul_nonneg (selfTable_pos _ _ _ _).le (Real.exp_pos _).le)) (Finset.mem_univ i)
      rw [inv_mul_le_iff₀ hN] at h3
      have e1 : ε.1 * ‖l • v‖ ^ 2 / 2 = ε.1 * ‖v‖ ^ 2 * l ^ 2 / 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
      rw [e1] at h3
      refine le_trans (le_of_eq ?_) (h4.trans h3)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [real_inner_smul_left, mul_assoc])
  calc _ = ∑ j, (N : ℝ)⁻¹ * selfTable ε Z u i j * ⟪v, Z i - Z j⟫ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
    _ ≤ _ := h2
    _ = _ := by ring

end SGF
