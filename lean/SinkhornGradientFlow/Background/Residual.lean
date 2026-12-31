module
public import SinkhornGradientFlow.Background.Exterior
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-! # The difference of the two Laplace factors

Support for Proposition 5.5 (manuscript, Section 5.4, (eq:residual), line 6560). In the variable `y = A z` the factor `F` is
`e^{|y|²/2}` times the heat integral of `c · κ(A·)/ρ(A·)`, and `G` is `e^{|y|²/2} ρ(y)`. If `H c = κ + ℓ Q Ψ`, the
difference is `ℓ Q ρ` up to three errors: `κ - ρ`, `ℓ Q (Ψ - ρ)` and the heat integral of `c (κ - ρ)(A·)/ρ(A·)`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V]

/-- the normalising constant of the standard Gaussian density -/
def gaussConst (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : ℝ :=
  (2 * π) ^ (-(Module.finrank ℝ V : ℝ) / 2)

theorem gaussConst_pos : 0 < gaussConst V := by unfold gaussConst; positivity

theorem heat_eq_gconv (f : V → ℝ) (y : V) :
    heat 1 f y = gconv (volume : Measure V) (fun w => w) (fun w => gaussConst V * f w) y := by
  have h := TauCeti.Probability.integral_comp_add_right_stdGaussian f y
  have h1 : heat 1 f y = ∫ z, f (z + y) ∂stdGaussian V := by
    unfold heat; congr 1; funext g; rw [Real.sqrt_one, one_smul, add_comm]
  rw [h1, h, TauCeti.Probability.stdGaussian_eq_withDensity_norm V,
    TauCeti.MeasureTheory.integral_withDensity_ofReal (by fun_prop) (.of_forall fun _ => by positivity), gconv]
  congr 1; funext w
  rw [smul_eq_mul, smul_eq_mul, gauss, gaussConst, mul_assoc, ← mul_assoc (Real.exp _), ← Real.exp_add,
    mul_left_comm]
  congr 3
  rw [norm_sub_sq_real, real_inner_comm]; ring

/-- the weight that replaces the band-limited factor `c` after truncation -/
def truncFactor (A : V →L[ℝ] V) (c κ ρ : V → ℝ) (w : V) : ℝ := c w * (κ (A w) / ρ (A w))

/-- the numerator of the residual, in the variable `y = A z` -/
def residualNum (A : V →L[ℝ] V) (c κ ρ Q : V → ℝ) (l : ℝ) (y : V) : ℝ :=
  heat 1 (truncFactor A c κ ρ) y - ρ y - l * (Q y * ρ y)

/-- the weight of the exterior error -/
def truncError (A : V →L[ℝ] V) (c κ ρ : V → ℝ) (w : V) : ℝ :=
  gaussConst V * (c w * ((κ (A w) - ρ (A w)) / ρ (A w)))

theorem exists_abs_truncError_le {A : V →L[ℝ] V} {α : ℝ} (hα1 : α < 1) (hA : ∀ w, ‖A w‖ ≤ α * ‖w‖)
    {c κ ρ : V → ℝ} {C₁ m₀ e₀ R : ℝ} (hC₁ : 0 ≤ C₁) (hm₀ : 0 < m₀) (he₀ : 0 ≤ e₀) (hα0 : 0 ≤ α)
    (hc : ∀ w, |c w| ≤ C₁) (hκ : ∀ w, |κ w| ≤ C₁)
    (hρ : ∀ y, m₀ * Real.exp (-((max (‖y‖ - R) 0 + 1) ^ 2 / 2)) ≤ ρ y)
    (hin : ∀ y, ‖y‖ ≤ α * R → |κ y - ρ y| ≤ e₀) (w : V) :
    (‖w‖ ≤ R → |truncError A c κ ρ w| ≤ gaussConst V * (C₁ * (e₀ * (Real.exp (1 / 2) / m₀)))) ∧
    |truncError A c κ ρ w| ≤ gaussConst V * (C₁ * (C₁ / m₀ + 1)) *
      Real.exp ((max (α * ‖w‖ - R) 0 + 1) ^ 2 / 2) := by
  have hg := gaussConst_pos (V := V)
  have hpos : ∀ y, 0 < ρ y := fun y => lt_of_lt_of_le (by positivity) (hρ y)
  have h1 : |truncError A c κ ρ w| = gaussConst V * (|c w| * (|κ (A w) - ρ (A w)| / ρ (A w))) := by
    rw [truncError, abs_mul, abs_mul, abs_div, abs_of_pos hg, abs_of_pos (hpos _)]
  have h2 : 1 / ρ (A w) ≤ Real.exp ((max (α * ‖w‖ - R) 0 + 1) ^ 2 / 2) / m₀ := by
    rw [div_le_div_iff₀ (hpos _) hm₀, one_mul]
    have h3 := hρ (A w)
    have h4 : max (‖A w‖ - R) 0 ≤ max (α * ‖w‖ - R) 0 := max_le_max (by linarith [hA w]) le_rfl
    have h5 : 0 ≤ max (‖A w‖ - R) 0 := le_max_right _ _
    have h6 : m₀ * Real.exp (-((max (α * ‖w‖ - R) 0 + 1) ^ 2 / 2)) ≤ ρ (A w) := le_trans (by gcongr) h3
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h6
    linarith
  constructor
  · intro hw
    have h3 : max (α * ‖w‖ - R) 0 = 0 := max_eq_right (by nlinarith [norm_nonneg w])
    rw [h3, zero_add, one_pow] at h2
    have h4 : |κ (A w) - ρ (A w)| ≤ e₀ := hin _ ((hA w).trans (by gcongr))
    rw [h1, div_eq_mul_one_div]
    have := (one_div_pos.2 (hpos (A w))).le
    gcongr
    exact hc w
  · set X := Real.exp ((max (α * ‖w‖ - R) 0 + 1) ^ 2 / 2)
    have hX : 1 ≤ X := Real.one_le_exp (by positivity)
    have h3 : |κ (A w) - ρ (A w)| / ρ (A w) ≤ (C₁ / m₀ + 1) * X := by
      calc _ ≤ (|κ (A w)| + ρ (A w)) / ρ (A w) := by
            have := hpos (A w)
            gcongr
            refine (abs_sub _ _).trans_eq ?_
            rw [abs_of_pos this]
        _ = |κ (A w)| * (1 / ρ (A w)) + 1 := by have := (hpos (A w)).ne'; field_simp
        _ ≤ C₁ * (X / m₀) + 1 * X := by
            have := (one_div_pos.2 (hpos (A w))).le
            gcongr
            · exact hκ _
            · linarith
        _ = _ := by ring
    rw [h1]
    calc _ ≤ gaussConst V * (C₁ * ((C₁ / m₀ + 1) * X)) := by
          gcongr
          · exact div_nonneg (abs_nonneg _) (hpos _).le
          · exact hc w
      _ = _ := by ring

/-- the four-term form of the residual -/
theorem residualNum_eq {A : V →L[ℝ] V} {c κ Ψ ρ Q : V → ℝ} {l : ℝ} (hcm : Continuous c) {C₁ : ℝ} (hc : ∀ w, |c w| ≤ C₁)
    (hρ : ∀ y, 0 < ρ y) (htail : HasTail (volume : Measure V) (fun w => w) (truncError A c κ ρ))
    (hH : ∀ y, heat 1 c y = κ y + l * (Q y * Ψ y)) (y : V) :
    residualNum A c κ ρ Q l y = (κ y - ρ y) + l * (Q y * (Ψ y - ρ y)) +
      gconv (volume : Measure V) (fun w => w) (truncError A c κ ρ) y := by
  have hi : ∀ χ : V → ℝ, HasTail (volume : Measure V) (fun w => w) χ →
      Integrable fun w => gauss (y - w) * χ w := fun χ h => by
    have h1 := h.integrable y 0
    simp only [zero_mul, Real.exp_zero, one_mul] at h1
    refine h1.mono' ((continuous_gauss.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.sub h.1)).mul h.2.1) (ae_of_all _ fun j => ?_)
    rw [norm_mul, Real.norm_of_nonneg (gauss_pos _).le]
  have hg := gaussConst_pos (V := V)
  have htc : HasTail (volume : Measure V) (fun w => w) fun w => gaussConst V * c w := by
    refine hasTail_volume (a := 0) le_rfl zero_lt_one (by fun_prop) (B := gaussConst V * C₁) fun w => ?_
    rw [abs_mul, abs_of_pos hg]
    have h1 : 1 ≤ Real.exp ((0 * ‖w‖ + 1) ^ 2 / 2) := Real.one_le_exp (by positivity)
    have h2 : 0 ≤ C₁ := (abs_nonneg _).trans (hc 0)
    calc _ ≤ gaussConst V * C₁ := by gcongr; exact hc w
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h1
  have h1 : heat 1 (truncFactor A c κ ρ) y = heat 1 c y +
      gconv (volume : Measure V) (fun w => w) (truncError A c κ ρ) y := by
    rw [heat_eq_gconv, heat_eq_gconv, gconv, gconv, gconv, ← integral_add (hi _ htc) (hi _ htail)]
    congr 1; funext w
    have := (hρ (A w)).ne'
    rw [truncFactor, truncError]; field_simp; ring
  rw [residualNum, h1, hH]; ring
end SGF
