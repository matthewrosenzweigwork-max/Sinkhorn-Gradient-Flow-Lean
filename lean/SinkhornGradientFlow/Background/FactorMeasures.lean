module
public import SinkhornGradientFlow.Background.Critical
public import SinkhornGradientFlow.Background.FactorPair
import SinkhornGradientFlow.Plans.DensityCoupling

/-! # The two factors of the arrays

Support for Proposition 5.5 (manuscript, Section 5.4, line 6260). The factor `β` is the image under `T`
of the density `(2π)^{-d/2} e^{-|w|²/2} c(w) κ(Aw)/ρ(Aw)`, the factor `σ` consists of the retained sites, and the quotient of
their Laplace transforms is the quotient studied before. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V]

theorem gauss_sub_eq (y w : V) : gauss (y - w) = Real.exp (-(‖y‖ ^ 2 / 2)) * (Real.exp ⟪y, w⟫ * gauss w) := by
  rw [gauss, gauss, ← Real.exp_add, ← Real.exp_add, norm_sub_sq_real]; congr 1; ring

/-- the density of the continuous factor in the coordinate `w` -/
def factorDens (A : V →L[ℝ] V) (c κ ρ : V → ℝ) (w : V) : ℝ := gaussConst V * truncFactor A c κ ρ w * gauss w

/-- the continuous factor -/
def factorMeas (T A : V →L[ℝ] V) (c κ ρ : V → ℝ) : Measure V :=
  (volume.withDensity fun w => ENNReal.ofReal (factorDens A c κ ρ w)).map T

section factor
variable {A T : V →L[ℝ] V} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hA : ∀ w, ‖A w‖ ≤ α * ‖w‖) {c κ ρ : V → ℝ}
  (hc : Continuous c) (hκ : Continuous κ) (hρ : Continuous ρ) (hc0 : ∀ w, 0 < c w) (hκ0 : ∀ w, 0 < κ w)
  {C m R : ℝ} (hR : 0 ≤ R) (hm : 0 < m) (hcC : ∀ w, |c w| ≤ C) (hκC : ∀ w, |κ w| ≤ C)
  (hlow : ∀ y, m * Real.exp (-((max (‖y‖ - R) 0 + 1) ^ 2 / 2)) ≤ ρ y)

include hm hlow in
omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem pos_of_low (y : V) : 0 < ρ y := lt_of_lt_of_le (mul_pos hm (Real.exp_pos _)) (hlow y)

include hc0 hκ0 hm hlow in
theorem factorDens_pos (w : V) : 0 < factorDens A c κ ρ w :=
  mul_pos (mul_pos gaussConst_pos (mul_pos (hc0 w) (div_pos (hκ0 _) (pos_of_low hm hlow _)))) (gauss_pos _)

include hc hκ hρ hm hlow in
theorem continuous_factorDens : Continuous (factorDens A c κ ρ) := by
  unfold factorDens truncFactor
  have := continuous_gauss (V := V)
  exact (continuous_const.mul (hc.mul (Continuous.div (by fun_prop) (by fun_prop) fun w =>
    (pos_of_low hm hlow _).ne'))).mul this

include hα0 hA hR hm hcC hκC hlow in
theorem abs_truncFactor_le (w : V) : |truncFactor A c κ ρ w| ≤ C * (C / m) * Real.exp ((α * ‖w‖ + 1) ^ 2 / 2) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hcC 0)
  have hp := pos_of_low hm hlow (A w)
  have h1 : |κ (A w) / ρ (A w)| ≤ C / m * Real.exp ((α * ‖w‖ + 1) ^ 2 / 2) := by
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    have h2 : max (‖A w‖ - R) 0 ≤ α * ‖w‖ := max_le (by linarith [hA w]) (by positivity)
    have h3 : (0 : ℝ) ≤ max (‖A w‖ - R) 0 := le_max_right _ _
    have h4 : m * Real.exp (-((α * ‖w‖ + 1) ^ 2 / 2)) ≤ ρ (A w) := le_trans (by gcongr) (hlow (A w))
    calc _ ≤ C := hκC _
      _ = C / m * Real.exp ((α * ‖w‖ + 1) ^ 2 / 2) * (m * Real.exp (-((α * ‖w‖ + 1) ^ 2 / 2))) := by
        rw [Real.exp_neg]; field_simp
      _ ≤ _ := by gcongr
  rw [truncFactor, abs_mul, mul_assoc]
  gcongr
  exact hcC w

include hα0 hα1 hA hc hκ hρ hc0 hκ0 hR hm hcC hκC hlow in
/-- the continuous factor has a Gaussian moment -/
theorem exists_gaussian_moment : ∃ b > 0, Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) (factorMeas T A c κ ρ) := by
  have hcont := continuous_factorDens (A := A) hc hκ hρ hm hlow
  set M := ‖T‖
  set α' := (1 + α) / 2 with hα'
  have h1 : α < α' := by rw [hα']; linarith
  have h2 : 0 < α' ^ 2 - α ^ 2 := by nlinarith
  refine ⟨(α' ^ 2 - α ^ 2) / (2 * (M ^ 2 + 1)), by positivity, ?_⟩
  set b := (α' ^ 2 - α ^ 2) / (2 * (M ^ 2 + 1)) with hb
  have hb0 : 0 < b := by positivity
  have hbM : 2 * b * M ^ 2 ≤ α' ^ 2 - α ^ 2 := by
    rw [hb]
    have : 2 * ((α' ^ 2 - α ^ 2) / (2 * (M ^ 2 + 1))) * M ^ 2 = (α' ^ 2 - α ^ 2) * (M ^ 2 / (M ^ 2 + 1)) := by field_simp
    rw [this]
    exact mul_le_of_le_one_right h2.le ((div_le_one (by positivity)).2 (by linarith))
  have hpos := factorDens_pos (A := A) hc0 hκ0 hm hlow
  rw [factorMeas, integrable_map_measure (by fun_prop) (by fun_prop),
    integrable_withDensity_ofReal_iff hcont.measurable fun w => (hpos w).le]
  have hC : 0 ≤ C := (abs_nonneg _).trans (hcC 0)
  have ht : HasTail (volume : Measure V) (fun w => w)
      (fun w => gaussConst V * truncFactor A c κ ρ w * Real.exp (b * ‖T w‖ ^ 2)) := by
    have hcont' : Continuous (truncFactor A c κ ρ) := by
      unfold truncFactor
      exact hc.mul (Continuous.div (by fun_prop) (by fun_prop) fun w => (pos_of_low hm hlow _).ne')
    refine hasTail_volume (a := α') (by linarith) (by rw [hα']; linarith) (by fun_prop)
      (B := gaussConst V * (C * (C / m))) fun w => ?_
    have hg := gaussConst_pos (V := V)
    rw [abs_mul, abs_mul, abs_of_pos hg, abs_of_pos (Real.exp_pos _)]
    have h3 := abs_truncFactor_le (A := A) hα0 hA hR hm hcC hκC hlow w
    have h4 : ‖T w‖ ^ 2 ≤ M ^ 2 * ‖w‖ ^ 2 := by rw [← mul_pow]; gcongr; exact T.le_opNorm w
    have h5 : (α * ‖w‖ + 1) ^ 2 / 2 + b * ‖T w‖ ^ 2 ≤ (α' * ‖w‖ + 1) ^ 2 / 2 := by
      nlinarith [mul_le_mul_of_nonneg_left h4 hb0.le, mul_le_mul_of_nonneg_right hbM (sq_nonneg ‖w‖),
        mul_le_mul_of_nonneg_right h1.le (norm_nonneg w)]
    calc _ ≤ gaussConst V * (C * (C / m) * Real.exp ((α * ‖w‖ + 1) ^ 2 / 2)) * Real.exp (b * ‖T w‖ ^ 2) := by gcongr
      _ = gaussConst V * (C * (C / m)) * Real.exp ((α * ‖w‖ + 1) ^ 2 / 2 + b * ‖T w‖ ^ 2) := by rw [Real.exp_add]; ring
      _ ≤ _ := by gcongr
  have h6 := ht.integrable 0 0
  refine h6.mono' (by fun_prop) (ae_of_all _ fun w => le_of_eq ?_)
  have h7 := hpos w
  have h8 : 0 < gaussConst V * truncFactor A c κ ρ w := by
    rw [factorDens] at h7; exact pos_of_mul_pos_left h7 (gauss_pos w).le
  rw [Function.comp_apply, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), factorDens, zero_mul, Real.exp_zero, one_mul, zero_sub, gauss_neg]
  ring

include hc hκ hρ hc0 hκ0 hm hlow in
theorem factorMeas_ne_zero : NeZero (factorMeas T A c κ ρ) := ⟨fun h => by
  have hcont := continuous_factorDens (A := A) hc hκ hρ hm hlow
  rw [factorMeas, Measure.map_eq_zero_iff (by fun_prop), withDensity_eq_zero_iff (by fun_prop)] at h
  obtain ⟨w, hw⟩ := h.exists
  exact (ENNReal.ofReal_pos.2 (factorDens_pos (A := A) hc0 hκ0 hm hlow w)).ne' hw⟩

include hc hκ hρ hc0 hκ0 hm hlow in
/-- the Laplace transform of the continuous factor -/
theorem lap_factorMeas {ε : Coeff} (hT : ∀ z w, ⟪T z, T w⟫ = ε.1 * ⟪A z, w⟫) (z : V) :
    lap ε (factorMeas T A c κ ρ) (T z) = Real.exp (‖A z‖ ^ 2 / 2) * heat 1 (truncFactor A c κ ρ) (A z) := by
  have hε := ε.2
  have hcont := continuous_factorDens (A := A) hc hκ hρ hm hlow
  rw [lap, laplace_smul_one, factorMeas, integral_map (by fun_prop) (by fun_prop),
    integral_withDensity_ofReal hcont.measurable fun w => (factorDens_pos (A := A) hc0 hκ0 hm hlow w).le,
    heat_eq_gconv, gconv, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only
  rw [hT, mul_div_cancel_left₀ _ hε.ne', gauss_sub_eq, factorDens]
  have : Real.exp (‖A z‖ ^ 2 / 2) * Real.exp (-(‖A z‖ ^ 2 / 2)) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (-(Real.exp ⟪A z, w⟫ * gauss w * (gaussConst V * truncFactor A c κ ρ w))) * this
end factor
end SGF
