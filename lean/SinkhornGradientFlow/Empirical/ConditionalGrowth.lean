module
public import SinkhornGradientFlow.Plans.BasePoint
public import Mathlib.MeasureTheory.Measure.Tight
import SinkhornGradientFlow.Plans.SelfPlan
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Growth of the conditional moments

`∫ |y|^j dπ_{q,r}(y|x) ≤ C_j (1 + |x|^j)` uniformly for `q` in a tight family, `ν` with a common Gaussian moment bound and
`ε` in a compact subinterval of `(0,∞)`; manuscript line 2756 (`rowgrowth`). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q ν : PTwo V} {f g : V → ℝ} {μ : Measure V} {b D : ℝ}

/-- powers are dominated by a Gaussian weight -/
theorem pow_le_mul_exp_sq (hb : 0 < b) (j : ℕ) (s : ℝ) :
    s ^ j ≤ (1 + j ! * (2 / b) ^ j) * Real.exp (b / 2 * s ^ 2) := by
  have h1 : 1 ≤ Real.exp (b / 2 * s ^ 2) := Real.one_le_exp (by positivity)
  have h2 := Real.pow_div_factorial_le_exp (x := b / 2 * s ^ 2) (by positivity) j
  rw [div_le_iff₀ (by positivity), mul_pow] at h2
  have h3 : (s ^ 2) ^ j ≤ j ! * (2 / b) ^ j * Real.exp (b / 2 * s ^ 2) := by
    have h4 : (2 / b) ^ j * ((b / 2) ^ j * (s ^ 2) ^ j) = (s ^ 2) ^ j := by
      rw [← mul_assoc, ← mul_pow, div_mul_div_comm, mul_comm 2 b, div_self (by positivity), one_pow, one_mul]
    rw [← h4]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq (by ring))
  have h5 : s ^ j ≤ 1 + (s ^ 2) ^ j := by
    rw [← pow_mul, mul_comm, pow_mul]; nlinarith [sq_nonneg (s ^ j - 1), sq_nonneg (s ^ j)]
  rw [add_mul, one_mul]
  linarith

/-- the moments of an exponential tilt grow like the powers of the parameter -/
theorem tilted_moment_le [IsProbabilityMeasure μ] (hb : 0 < b) (hμ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) μ)
    (hD : ∫ y, Real.exp (b * ‖y‖ ^ 2) ∂μ ≤ D) (j : ℕ) (t : V) :
    Integrable (fun y => ‖y‖ ^ j) (μ.tilted fun y => ⟪t, y⟫) ∧
      ∫ y, ‖y‖ ^ j ∂(μ.tilted fun y => ⟪t, y⟫) ≤
        (1 + 2 * (1 + (1 + 2 / b) * D) / b * ‖t‖) ^ j + (1 + j ! * (2 / b) ^ j) * D := by
  have hE := integrable_exp_inner_of_gaussian hb hμ t
  have hP := isProbabilityMeasure_tilted hE
  set A := (1 + 2 / b) * D with hA
  have hD0 : 0 ≤ D := (integral_nonneg fun y => (Real.exp_pos _).le).trans hD
  have hA0 : 0 ≤ A := by positivity
  set s := 1 + 2 * (1 + A) / b * ‖t‖ with hs
  have hs1 : 1 ≤ s := by rw [hs]; exact le_add_of_nonneg_right (by positivity)
  -- the first moment
  have w : ∀ (j : ℕ) (y : V), ‖y‖ ^ j * Real.exp (b / 2 * ‖y‖ ^ 2) ≤ (1 + j ! * (2 / b) ^ j) * Real.exp (b * ‖y‖ ^ 2) := fun j y => by
    refine (mul_le_mul_of_nonneg_right (pow_le_mul_exp_sq hb j ‖y‖) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have w0 : ∀ (j : ℕ) (y : V), ‖y‖ ^ j ≤ ‖y‖ ^ j * Real.exp (b / 2 * ‖y‖ ^ 2) := fun j y =>
    le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  have i1 : Integrable (fun y : V => ‖y‖) μ := (hμ.const_mul (1 + 1 ! * (2 / b) ^ 1)).mono' (by fun_prop)
    (ae_of_all _ fun y => by rw [norm_norm]; simpa using (w0 1 y).trans (w 1 y))
  have m1 : ∫ y, ‖y‖ ∂μ ≤ A := by
    refine (integral_mono i1 (hμ.const_mul (1 + 1 ! * (2 / b) ^ 1)) fun y => by simpa using (w0 1 y).trans (w 1 y)).trans ?_
    rw [integral_const_mul, hA]
    simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one]
    exact mul_le_mul_of_nonneg_left hD (by positivity)
  -- the normalizing integral, by Jensen's inequality
  set Z := ∫ y, Real.exp ⟪t, y⟫ ∂μ with hZ
  have i2 : Integrable (fun y : V => ⟪t, y⟫) μ := ((integrable_norm_iff (by fun_prop)).1 i1).const_inner t
  have hZ1 : Real.exp (-(‖t‖ * A)) ≤ Z := by
    refine le_trans (Real.exp_le_exp.2 ?_) (convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ => mem_univ _) i2 hE)
    have h1 : ∫ y, -(‖t‖ * ‖y‖) ∂μ ≤ ∫ y, ⟪t, y⟫ ∂μ :=
      integral_mono (i1.const_mul _).neg i2 fun y => (abs_le.1 (abs_real_inner_le_norm t y)).1
    rw [integral_neg, integral_const_mul] at h1
    linarith [mul_le_mul_of_nonneg_left m1 (norm_nonneg t)]
  have hZ0 : 0 < Z := (Real.exp_pos _).trans_le hZ1
  -- the density far from the origin
  have far : ∀ y : V, s ≤ ‖y‖ → Real.exp ⟪t, y⟫ / Z ≤ Real.exp (b / 2 * ‖y‖ ^ 2) := fun y hy => by
    rw [div_le_iff₀ hZ0]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hZ1 (Real.exp_pos _).le)
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 := real_inner_le_norm t y
    have h2 : 1 ≤ ‖y‖ := hs1.trans hy
    have h3 : (1 + A) * ‖t‖ ≤ b / 2 * ‖y‖ := by
      have : 2 * (1 + A) / b * ‖t‖ ≤ ‖y‖ := by linarith
      have := mul_le_mul_of_nonneg_left this (half_pos hb).le
      refine le_trans (le_of_eq ?_) this
      field_simp
    have h4 : ‖t‖ * A ≤ ‖t‖ * A * ‖y‖ := le_mul_of_one_le_right (by positivity) h2
    have h5 := mul_le_mul_of_nonneg_right h3 (norm_nonneg y)
    nlinarith
  have key : ∀ y : V, Real.exp ⟪t, y⟫ / Z * ‖y‖ ^ j ≤
      s ^ j * (Real.exp ⟪t, y⟫ / Z) + (1 + j ! * (2 / b) ^ j) * Real.exp (b * ‖y‖ ^ 2) := fun y => by
    have hr : 0 ≤ Real.exp ⟪t, y⟫ / Z := by positivity
    rcases le_total ‖y‖ s with h | h
    · have h1 : ‖y‖ ^ j ≤ s ^ j := pow_le_pow_left₀ (norm_nonneg y) h j
      have h2 := mul_le_mul_of_nonneg_left h1 hr
      have h3 : 0 ≤ (1 + j ! * (2 / b) ^ j) * Real.exp (b * ‖y‖ ^ 2) := by positivity
      linarith
    · have h1 := mul_le_mul_of_nonneg_right (far y h) (pow_nonneg (norm_nonneg y) j)
      have h2 : 0 ≤ s ^ j * (Real.exp ⟪t, y⟫ / Z) := by positivity
      linarith [w j y]
  have i3 : Integrable (fun y => s ^ j * (Real.exp ⟪t, y⟫ / Z) + (1 + j ! * (2 / b) ^ j) * Real.exp (b * ‖y‖ ^ 2)) μ :=
    ((hE.div_const Z).const_mul _).add (hμ.const_mul _)
  have i4 : Integrable (fun y => Real.exp ⟪t, y⟫ / Z * ‖y‖ ^ j) μ := i3.mono' (by fun_prop) (ae_of_all _ fun y => by
    rw [Real.norm_of_nonneg (by positivity)]; exact key y)
  refine ⟨(integrable_tilted_iff hE _).2 ((i4.const_mul Z).congr (ae_of_all _ fun y => ?_)), ?_⟩
  · simp only [smul_eq_mul]; field_simp
  · rw [integral_tilted]
    refine (integral_mono i4 i3 key).trans ?_
    rw [integral_add ((hE.div_const Z).const_mul _) (hμ.const_mul _), integral_const_mul, integral_const_mul,
      integral_div, ← hZ, div_self hZ0.ne', mul_one]
    gcongr

/-- the growth from a base point with a Gaussian moment -/
theorem exists_rowLaw_moment_le_of_base (hb : 0 < b) {C₀ : ℝ≥0∞} (hC₀ : C₀ ≠ ∞) {R e₀ : ℝ} (he : 0 < e₀) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : Coeff) (ν : PTwo V) (g : V → ℝ) (x₀ : V), e₀ ≤ ε.1 → ‖x₀‖ ≤ R →
      Integrable (fun y => Real.exp ((⟪x₀, y⟫ - g y) / ε.1)) ν.meas →
      ∫⁻ y, ENNReal.ofReal (Real.exp (b * ‖y‖ ^ 2)) ∂(rowLaw ε ν g x₀) ≤ C₀ →
      ∀ x, Integrable (fun y => ‖y‖ ^ j) (rowLaw ε ν g x) ∧ ∫ y, ‖y‖ ^ j ∂(rowLaw ε ν g x) ≤ C * (1 + ‖x‖ ^ j) := by
  set D := C₀.toReal with hD
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  set k := 2 * (1 + (1 + 2 / b) * D) / b * e₀⁻¹ with hk
  have hk0 : 0 ≤ k := by positivity
  set E := (1 + j ! * (2 / b) ^ j) * D with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨2 ^ (j - 1) * ((1 + k * |R|) ^ j + k ^ j) + E, by positivity, fun ε ν g x₀ hε hx₀ hx hG x => ?_⟩
  have hP : IsProbabilityMeasure (rowLaw ε ν g x₀) := isProbabilityMeasure_tilted hx
  have hi := (integrable_iff_lintegral_ne_top (μ := rowLaw ε ν g x₀) b).2 (hG.trans_lt (lt_top_iff_ne_top.2 hC₀)).ne
  have hDi : ∫ y, Real.exp (b * ‖y‖ ^ 2) ∂(rowLaw ε ν g x₀) ≤ D := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (Real.exp_pos _).le) hi.1]
    exact ENNReal.toReal_mono hC₀ hG
  rw [rowLaw_eq_tilted hx]
  obtain ⟨h1, h2⟩ := tilted_moment_le hb hi hDi j ((ε.1)⁻¹ • (x - x₀))
  refine ⟨h1, h2.trans ?_⟩
  have h3 : ‖(ε.1)⁻¹ • (x - x₀)‖ ≤ e₀⁻¹ * (‖x‖ + |R|) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 ε.2).le]
    gcongr
    exact (norm_sub_le _ _).trans (by gcongr; exact hx₀.trans (le_abs_self R))
  have h4 : 1 + 2 * (1 + (1 + 2 / b) * D) / b * ‖(ε.1)⁻¹ • (x - x₀)‖ ≤ (1 + k * |R|) + k * ‖x‖ := by
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 (by positivity))).trans (le_of_eq ?_)
    rw [hk]; ring
  have h5 := (pow_le_pow_left₀ (by positivity) h4 j).trans
    (add_pow_le (show 0 ≤ 1 + k * |R| by positivity) (show 0 ≤ k * ‖x‖ by positivity) j)
  rw [mul_pow] at h5
  have h6 : 0 ≤ ‖x‖ ^ j := by positivity
  have h7 : 0 ≤ (1 + k * |R|) ^ j := by positivity
  have h8 : 0 ≤ k ^ j := by positivity
  have h9 : (1 + k * |R|) ^ j + k ^ j * ‖x‖ ^ j ≤ ((1 + k * |R|) ^ j + k ^ j) * (1 + ‖x‖ ^ j) := by nlinarith [mul_nonneg h7 h6]
  have h10 := mul_le_mul_of_nonneg_left h9 (show (0 : ℝ) ≤ 2 ^ (j - 1) by positivity)
  have h11 : E ≤ E * (1 + ‖x‖ ^ j) := le_mul_of_one_le_right hE0 (by linarith)
  calc _ ≤ 2 ^ (j - 1) * ((1 + k * |R|) ^ j + k ^ j * ‖x‖ ^ j) + E := add_le_add h5 le_rfl
    _ ≤ _ := by rw [add_mul _ E, mul_assoc (2 ^ (j - 1))]; exact add_le_add h10 h11

/-- **`rowgrowth`**: `∫ |y|^j dπ_{q,r}(y|x) ≤ C (1 + |x|^j)` for `r = ν` and `r = q`. The family `K` is tight, the laws `ν` have
the common Gaussian moment bound `M`, and `ε ∈ [e₀,e₁]`; the constant depends on these data and on `j` only. -/
theorem exists_rowLaw_moment_le {K : Set (PTwo V)} (hK : IsTightMeasureSet ((fun q : PTwo V => q.meas) '' K)) {a : ℝ}
    (ha : 0 < a) {M : ℝ≥0∞} (hM : M ≠ ∞) {e₀ e₁ : ℝ} (he : 0 < e₀) (j : ℕ) :
    ∃ C : ℝ, ∀ ε : Coeff, ε.1 ∈ Icc e₀ e₁ → ∀ q ∈ K,
      (∀ ν : PTwo V, ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂ν.meas ≤ M → ∀ f g, IsDualPair ε q ν f g → ∀ x,
        Integrable (fun y => ‖y‖ ^ j) (rowLaw ε ν g x) ∧ ∫ y, ‖y‖ ^ j ∂(rowLaw ε ν g x) ≤ C * (1 + ‖x‖ ^ j)) ∧
      ∀ f g, IsDualPair ε q q f g → ∀ x,
        Integrable (fun y => ‖y‖ ^ j) (rowLaw ε q g x) ∧ ∫ y, ‖y‖ ^ j ∂(rowLaw ε q g x) ≤ C * (1 + ‖x‖ ^ j) := by
  rcases lt_or_ge e₁ e₀ with h01 | h01
  · exact ⟨0, fun ε h => absurd (h.1.trans h.2) (not_le.2 h01)⟩
  have he₁ : 0 < e₁ := he.trans_le h01
  -- a common ball
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ q ∈ K, q.meas (Metric.closedBall 0 R)ᶜ ≤ 4⁻¹ := by
    obtain ⟨S, hS, hSK⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 hK 4⁻¹ (by simp)
    obtain ⟨R, hR⟩ := hS.isBounded.exists_norm_le
    refine ⟨R, fun q hq => (measure_mono ?_).trans (hSK _ ⟨q, hq, rfl⟩)⟩
    exact compl_subset_compl.2 fun x hx => by simpa using hR x hx
  -- the two families of base points
  set c := 1 / (4 * e₁) with hc
  have hc0 : 0 < c := by positivity
  set S := ENNReal.ofReal ((1 / 2 : ℝ) ^ (-(Module.finrank ℝ V : ℝ) / 2)) with hS
  have hS0 : S ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hM1 : M + 1 ≠ ∞ := by simp [hM]
  obtain ⟨C₁, hC₁, H₁⟩ := exists_rowLaw_moment_le_of_base (V := V) (R := R) ha (ENNReal.mul_ne_top (by simp) hM1 : 4 * (M + 1) ≠ ∞) he j
  obtain ⟨C₂, hC₂, H₂⟩ := exists_rowLaw_moment_le_of_base (V := V) (R := R) (half_pos hc0)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) :
      ENNReal.ofReal (Real.exp (c * R ^ 2)) * (4 * S) ≠ ∞) he j
  have hj : ∀ x : V, 0 ≤ 1 + ‖x‖ ^ j := fun x => by positivity
  refine ⟨C₁ + C₂, fun ε hε q hq => ⟨fun ν hν f g h x => ?_, fun f g h x => ?_⟩⟩
  · obtain ⟨x₀, hx₀, hx, hG⟩ := h.exists_base_le (F := fun z => ENNReal.ofReal (Real.exp (a * ‖z.2‖ ^ 2))) (by fun_prop)
      (C := M + 1) (by simp) hM1 (by
        rw [(isCoupling_optimalPlan ε q ν).lintegral_comp_snd (f := fun y => ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2))) (by fun_prop)]
        exact hν.trans le_self_add) (hR q hq)
    obtain ⟨h1, h2⟩ := H₁ ε ν g x₀ hε.1 hx₀ hx hG x
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂) (hj x))⟩
  · have hε0 := ε.2
    have h1 : c * ε.1 ≤ 1 / 4 := by
      rw [hc, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [hε.2]
    have h2 : ∫⁻ z, ENNReal.ofReal (Real.exp (c * ‖z.1 - z.2‖ ^ 2)) ∂optimalPlan ε q q ≤ S := by
      refine (lintegral_exp_sq_sub_le ε q hc0 (by rw [lt_div_iff₀ (by positivity)]; linarith)).trans ?_
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) ?_)
      have : (0 : ℝ) ≤ Module.finrank ℝ V := by positivity
      linarith
    obtain ⟨x₀, hx₀, hx, hG⟩ := h.exists_base_le
      (F := fun z => ENNReal.ofReal (Real.exp (c * ‖z.1 - z.2‖ ^ 2))) (by fun_prop) hS0 ENNReal.ofReal_ne_top h2 (hR q hq)
    obtain ⟨h3, h4⟩ := H₂ ε q g x₀ hε.1 hx₀ hx ((lintegral_exp_sq_le_of_shift _ hc0.le hx₀).trans (by gcongr)) x
    exact ⟨h3, h4.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁) (hj x))⟩

end SGF
