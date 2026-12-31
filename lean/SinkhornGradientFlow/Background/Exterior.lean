module
public import SinkhornGradientFlow.Background.Truncation

/-! # The heat integral with a truncated denominator

Support for Proposition 5.5 (manuscript, Section 5.4, "Truncation of the self factor", from line 6510). The weight `χ` is
small for `|w| ≤ R` and grows at most like `exp ((|a w| - R)_+ + 1)²/2` outside, with `a < 1`. Its heat integral at points
`y` well inside the ball is small, together with all derivatives. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF

/-- a quadratic with slope `a < 1` in the exponent is beaten by the Gaussian -/
theorem exists_pow_mul_exp_le (n : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha : a < 1) : ∃ C > 0, ∀ x ≥ (0 : ℝ),
    (1 + x) ^ n * (Real.exp (-(x ^ 2 / 2)) * Real.exp ((a * x + 1) ^ 2 / 2)) ≤
      C * Real.exp (-((1 - a ^ 2) / 4 * x ^ 2)) := by
  have h1 : 0 < 1 - a ^ 2 := by nlinarith
  set e := (1 - a ^ 2) / 8 with he
  have he0 : 0 < e := by positivity
  refine ⟨Real.exp (n ^ 2 / (4 * e)) * Real.exp (a ^ 2 / (4 * e) + 1 / 2), by positivity, fun x hx => ?_⟩
  have h2 := one_add_pow_le_exp n he0 hx
  have h3 : a * x ≤ a ^ 2 / (4 * e) + e * x ^ 2 := by
    rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (a - 2 * e * x)]
  have h4 : Real.exp (e * x ^ 2) * (Real.exp (-(x ^ 2 / 2)) * Real.exp ((a * x + 1) ^ 2 / 2)) ≤
      Real.exp (a ^ 2 / (4 * e) + 1 / 2) * Real.exp (-((1 - a ^ 2) / 4 * x ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    nlinarith
  calc _ ≤ (Real.exp (n ^ 2 / (4 * e)) * Real.exp (e * x ^ 2)) *
        (Real.exp (-(x ^ 2 / 2)) * Real.exp ((a * x + 1) ^ 2 / 2)) := by gcongr
    _ = Real.exp (n ^ 2 / (4 * e)) * (Real.exp (e * x ^ 2) *
        (Real.exp (-(x ^ 2 / 2)) * Real.exp ((a * x + 1) ^ 2 / 2))) := by ring
    _ ≤ Real.exp (n ^ 2 / (4 * e)) * (Real.exp (a ^ 2 / (4 * e) + 1 / 2) *
        Real.exp (-((1 - a ^ 2) / 4 * x ^ 2))) := by gcongr
    _ = _ := by ring

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V]

theorem integrable_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) : Integrable fun x : V => Real.exp (-(c * ‖x‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V) (b := c) (by simpa using hc) 0 0).norm
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [Complex.norm_exp]
  congr 1
  simp [← Complex.ofReal_pow]

/-- a weight that grows at most like `exp ((a|w| + 1)²/2)` with `a < 1` has all moments relative to the Gaussian -/
theorem hasTail_volume {a : ℝ} (ha0 : 0 ≤ a) (ha : a < 1) {χ : V → ℝ} (hχ : Measurable χ) {B : ℝ}
    (h : ∀ w, |χ w| ≤ B * Real.exp ((a * ‖w‖ + 1) ^ 2 / 2)) : HasTail (volume : Measure V) (fun w => w) χ := by
  refine ⟨measurable_id.aestronglyMeasurable, hχ.aestronglyMeasurable, fun r => ?_⟩
  have hB : 0 ≤ B := by
    have := (abs_nonneg _).trans (h 0)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  obtain ⟨n, hn⟩ := exists_nat_ge |r|
  set e := (1 - a ^ 2) / 8 with he
  have he0 : 0 < e := by have : 0 < 1 - a ^ 2 := by nlinarith
                         positivity
  obtain ⟨C, hC, hc⟩ := exists_pow_mul_exp_le 0 ha0 ha
  refine ((integrable_exp_neg_mul_sq (V := V) he0).const_mul (Real.exp (r ^ 2 / (4 * e)) * C * B)).mono' ?_
    (ae_of_all _ fun w => ?_)
  · have := (continuous_gauss (V := V)).measurable
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · have hg := gauss_pos w
    rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    have h1 := hc ‖w‖ (norm_nonneg _)
    rw [pow_zero, one_mul] at h1
    have h2 : Real.exp (r * ‖w‖) ≤ Real.exp (r ^ 2 / (4 * e)) * Real.exp (e * ‖w‖ ^ 2) := by
      rw [← Real.exp_add, Real.exp_le_exp, ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (r - 2 * e * ‖w‖)]
    have h3 : Real.exp (e * ‖w‖ ^ 2) * Real.exp (-((1 - a ^ 2) / 4 * ‖w‖ ^ 2)) = Real.exp (-(e * ‖w‖ ^ 2)) := by
      rw [← Real.exp_add]; congr 1; rw [he]; ring
    calc _ ≤ Real.exp (r ^ 2 / (4 * e)) * Real.exp (e * ‖w‖ ^ 2) *
          (gauss w * (B * Real.exp ((a * ‖w‖ + 1) ^ 2 / 2))) := by gcongr; exact h w
      _ = Real.exp (r ^ 2 / (4 * e)) * Real.exp (e * ‖w‖ ^ 2) * B *
          (Real.exp (-(‖w‖ ^ 2 / 2)) * Real.exp ((a * ‖w‖ + 1) ^ 2 / 2)) := by rw [gauss]; ring
      _ ≤ Real.exp (r ^ 2 / (4 * e)) * Real.exp (e * ‖w‖ ^ 2) * B *
          (C * Real.exp (-((1 - a ^ 2) / 4 * ‖w‖ ^ 2))) := by gcongr
      _ = Real.exp (r ^ 2 / (4 * e)) * C * B *
          (Real.exp (e * ‖w‖ ^ 2) * Real.exp (-((1 - a ^ 2) / 4 * ‖w‖ ^ 2))) := by ring
      _ = _ := by rw [h3]

/-- the heat integral of a weight that is small in a ball and controlled outside -/
theorem exists_exterior_le (n : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha : a < 1) : ∃ B > 0, ∀ (χ : V → ℝ), Measurable χ →
    ∀ (b₁ b₂ R δ : ℝ), 0 ≤ b₁ → 0 ≤ b₂ → 0 ≤ δ → (∀ w, ‖w‖ ≤ R → |χ w| ≤ b₁) →
      (∀ w, R < ‖w‖ → |χ w| ≤ b₂ * Real.exp ((max (a * ‖w‖ - R) 0 + 1) ^ 2 / 2)) → ∀ y : V, ‖y‖ + δ ≤ R →
        ‖iteratedFDeriv ℝ n (gconv (volume : Measure V) (fun w => w) χ) y‖ ≤
          B * (b₁ + b₂ * Real.exp (-((1 - a ^ 2) / 8 * δ ^ 2))) := by
  have h1a : 0 < 1 - a ^ 2 := by nlinarith
  obtain ⟨C, hC, hc⟩ := exists_pow_mul_exp_le n ha0 ha
  set e := (1 - a ^ 2) / 8 with he
  have he0 : 0 < e := by positivity
  set G := ∫ v : V, Real.exp (-(e * ‖v‖ ^ 2)) with hG
  have hG0 : 0 ≤ G := integral_nonneg fun v => (Real.exp_pos _).le
  refine ⟨2 ^ n * n ! * (C * (G + 1)), by positivity, fun χ hχ b₁ b₂ R δ hb₁ hb₂ hδ hin hout y hy => ?_⟩
  have hR : 0 ≤ R := by linarith [norm_nonneg y]
  have hyR : ‖y‖ ≤ R := by linarith
  -- a bound valid everywhere
  have hall : ∀ w, |χ w| ≤ (b₁ + b₂) * Real.exp ((a * ‖w‖ + 1) ^ 2 / 2) := fun w => by
    have h1 : 1 ≤ Real.exp ((a * ‖w‖ + 1) ^ 2 / 2) := Real.one_le_exp (by positivity)
    rcases le_or_gt ‖w‖ R with h | h
    · calc _ ≤ b₁ := hin w h
        _ ≤ (b₁ + b₂) * 1 := by linarith
        _ ≤ _ := by gcongr
    · have h2 : 0 ≤ max (a * ‖w‖ - R) 0 := le_max_right _ _
      have h3 : max (a * ‖w‖ - R) 0 ≤ a * ‖w‖ := max_le (by linarith) (by positivity)
      have h4 : (max (a * ‖w‖ - R) 0 + 1) ^ 2 ≤ (a * ‖w‖ + 1) ^ 2 := by gcongr
      calc _ ≤ b₂ * Real.exp ((max (a * ‖w‖ - R) 0 + 1) ^ 2 / 2) := hout w h
        _ ≤ _ := by gcongr; linarith
  have htail := hasTail_volume ha0 ha hχ hall
  refine (norm_iteratedFDeriv_gconv_le htail n y).trans ?_
  have hpt : ∀ w, (1 + ‖w - y‖) ^ n * (gauss (y - w) * ‖χ w‖) ≤
      C * (b₁ + b₂ * Real.exp (-(e * δ ^ 2))) * Real.exp (-(e * ‖w - y‖ ^ 2)) := by
    intro w
    set x := ‖w - y‖ with hx
    have hx0 : 0 ≤ x := norm_nonneg _
    have h2 := hc x hx0
    have hgx : gauss (y - w) = Real.exp (-(x ^ 2 / 2)) := by rw [gauss_sub_comm, gauss]
    rw [hgx, Real.norm_eq_abs]
    have h3 : Real.exp (-((1 - a ^ 2) / 4 * x ^ 2)) = Real.exp (-(e * x ^ 2)) * Real.exp (-(e * x ^ 2)) := by
      rw [← Real.exp_add]; congr 1; rw [he]; ring
    have h4 : Real.exp (-(e * x ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by simp; positivity)
    rcases le_or_gt ‖w‖ R with h | h
    · have h5 : 1 ≤ Real.exp ((a * x + 1) ^ 2 / 2) := Real.one_le_exp (by positivity)
      calc _ ≤ (1 + x) ^ n * (Real.exp (-(x ^ 2 / 2)) * (Real.exp ((a * x + 1) ^ 2 / 2) * b₁)) := by
            gcongr; exact (hin w h).trans (le_mul_of_one_le_left hb₁ h5)
        _ = (1 + x) ^ n * (Real.exp (-(x ^ 2 / 2)) * Real.exp ((a * x + 1) ^ 2 / 2)) * b₁ := by ring
        _ ≤ C * Real.exp (-((1 - a ^ 2) / 4 * x ^ 2)) * b₁ := by gcongr
        _ ≤ C * (Real.exp (-(e * x ^ 2)) * 1) * b₁ := by rw [h3]; gcongr
        _ ≤ _ := by
          have : 0 ≤ b₂ * Real.exp (-(e * δ ^ 2)) := by positivity
          have h6 := (Real.exp_pos (-(e * x ^ 2))).le
          nlinarith [mul_nonneg (mul_nonneg hC.le h6) this]
    · have hwx : ‖w‖ ≤ x + ‖y‖ := by
        have := norm_add_le (w - y) y; rwa [sub_add_cancel] at this
      have hδx : δ ≤ x := by linarith
      have h5 : max (a * ‖w‖ - R) 0 ≤ a * x := by
        refine max_le ?_ (by positivity)
        nlinarith [mul_le_mul_of_nonneg_left hwx ha0]
      have h7 : Real.exp (-(e * x ^ 2)) ≤ Real.exp (-(e * δ ^ 2)) := by gcongr
      calc _ ≤ (1 + x) ^ n * (Real.exp (-(x ^ 2 / 2)) * (b₂ * Real.exp ((a * x + 1) ^ 2 / 2))) := by
            gcongr
            refine (hout w h).trans ?_
            have : 0 ≤ max (a * ‖w‖ - R) 0 := le_max_right _ _
            gcongr
        _ = (1 + x) ^ n * (Real.exp (-(x ^ 2 / 2)) * Real.exp ((a * x + 1) ^ 2 / 2)) * b₂ := by ring
        _ ≤ C * Real.exp (-((1 - a ^ 2) / 4 * x ^ 2)) * b₂ := by gcongr
        _ ≤ C * (Real.exp (-(e * x ^ 2)) * Real.exp (-(e * δ ^ 2))) * b₂ := by rw [h3]; gcongr
        _ ≤ _ := by
          have h6 := (Real.exp_pos (-(e * x ^ 2))).le
          nlinarith [mul_nonneg (mul_nonneg hC.le h6) hb₁]
  have hint : Integrable fun w : V => C * (b₁ + b₂ * Real.exp (-(e * δ ^ 2))) * Real.exp (-(e * ‖w - y‖ ^ 2)) :=
    ((integrable_exp_neg_mul_sq (V := V) he0).comp_sub_right y).const_mul _
  have h8 := integral_mono_of_nonneg (ae_of_all _ fun w => by have := gauss_pos (y - w); positivity) hint
    (ae_of_all _ hpt)
  rw [integral_const_mul, integral_sub_right_eq_self (fun v : V => Real.exp (-(e * ‖v‖ ^ 2))) y] at h8
  calc _ ≤ 2 ^ n * n ! * (C * (b₁ + b₂ * Real.exp (-(e * δ ^ 2))) * G) := by gcongr
    _ ≤ 2 ^ n * n ! * (C * (b₁ + b₂ * Real.exp (-(e * δ ^ 2))) * (G + 1)) := by gcongr; linarith
    _ = _ := by ring
end SGF
