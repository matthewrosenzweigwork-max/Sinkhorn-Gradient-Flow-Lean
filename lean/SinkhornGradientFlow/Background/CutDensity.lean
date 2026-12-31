module
public import SinkhornGradientFlow.Background.CutGradient
public import SinkhornGradientFlow.Background.CutDefs
public import SinkhornGradientFlow.Plans.Tilt

/-! # A Gaussian above the second density

Support for Section 5.4 (manuscript, l. 6494-6500, N139) and Section 8.2 (l. 10096-10112, N217). The quotient `κ/ρ` grows at most as
`e^{(|y| + R)²/2}`; evaluated at `A x` with `‖A x‖ ≤ α ‖x‖`, `α < 1`, it is absorbed by the Gaussian `g`. A density below a
Gaussian has a Gaussian moment, and its Laplace transform is analytic. -/

public section
open MeasureTheory Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Cut
open SGF.Arr
variable {d : ℕ}

/-- the bound, with the constants -/
theorem abs_density_le {c κ ρ : E d → ℝ} {A : E d →L[ℝ] E d} {α C C' m R : ℝ} (hα0 : 0 ≤ α) (hα : α < 1) (hA : ∀ x, ‖A x‖ ≤ α * ‖x‖) (hm : 0 < m)
    (hR : 0 ≤ R) (hc : ∀ x, |c x| ≤ C) (hκ : ∀ x, |κ x| ≤ C') (hρ : ∀ y, m * Real.exp (-((‖y‖ + R) ^ 2 / 2)) ≤ ρ y) (x : E d) :
    |g x * c x * (κ (A x) / ρ (A x))| ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * C * (C' / m) * Real.exp (R ^ 2 / 2 + α ^ 2 * R ^ 2 / (1 - α ^ 2)) *
      Real.exp (-((1 - α ^ 2) / 4 * ‖x‖ ^ 2)) := by
  have hα2 : 0 < 1 - α ^ 2 := by nlinarith
  have hC : 0 ≤ C := (abs_nonneg _).trans (hc 0)
  have hC' : 0 ≤ C' := (abs_nonneg _).trans (hκ 0)
  have h0 : 0 < ρ (A x) := lt_of_lt_of_le (by positivity) (hρ _)
  have h1 : |κ (A x) / ρ (A x)| ≤ C' / m * Real.exp ((α * ‖x‖ + R) ^ 2 / 2) := by
    rw [abs_div, abs_of_pos h0, div_le_iff₀ h0]
    have h2 : m * Real.exp (-((α * ‖x‖ + R) ^ 2 / 2)) ≤ ρ (A x) := le_trans (by gcongr; exact hA x) (hρ (A x))
    calc _ ≤ C' := hκ _
      _ = C' / m * Real.exp ((α * ‖x‖ + R) ^ 2 / 2) * (m * Real.exp (-((α * ‖x‖ + R) ^ 2 / 2))) := by rw [Real.exp_neg]; field_simp
      _ ≤ _ := by gcongr
  have h3 : Real.exp (-‖x‖ ^ 2 / 2) * Real.exp ((α * ‖x‖ + R) ^ 2 / 2) ≤
      Real.exp (R ^ 2 / 2 + α ^ 2 * R ^ 2 / (1 - α ^ 2)) * Real.exp (-((1 - α ^ 2) / 4 * ‖x‖ ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h4 : R ^ 2 / 2 + α ^ 2 * R ^ 2 / (1 - α ^ 2) + -((1 - α ^ 2) / 4 * ‖x‖ ^ 2) - (-‖x‖ ^ 2 / 2 + (α * ‖x‖ + R) ^ 2 / 2) =
        ((1 - α ^ 2) * ‖x‖ - 2 * α * R) ^ 2 / (4 * (1 - α ^ 2)) := by field_simp; ring
    have h5 : 0 ≤ ((1 - α ^ 2) * ‖x‖ - 2 * α * R) ^ 2 / (4 * (1 - α ^ 2)) := by positivity
    linarith
  have hg : 0 < (2 * Real.pi) ^ (-(d : ℝ) / 2) := by positivity
  rw [abs_mul, abs_mul, abs_of_pos (g_pos x), g]
  calc _ ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) * C * (C' / m * Real.exp ((α * ‖x‖ + R) ^ 2 / 2)) := by
        gcongr; exact hc x
    _ = (2 * Real.pi) ^ (-(d : ℝ) / 2) * C * (C' / m) * (Real.exp (-‖x‖ ^ 2 / 2) * Real.exp ((α * ‖x‖ + R) ^ 2 / 2)) := by ring
    _ ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * C * (C' / m) * (Real.exp (R ^ 2 / 2 + α ^ 2 * R ^ 2 / (1 - α ^ 2)) * Real.exp (-((1 - α ^ 2) / 4 * ‖x‖ ^ 2))) := by gcongr
    _ = _ := by ring

section general
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {β : V → ℝ} {C b : ℝ}
  (hb : 0 < b) (hm : Measurable β) (hbd : ∀ x, |β x| ≤ C * Real.exp (-(b * ‖x‖ ^ 2)))
include hb hm hbd

/-- the Laplace transform of a density below a Gaussian is analytic -/
theorem analyticOnNhd_laplace_density (A : V →L[ℝ] V) : AnalyticOnNhd ℝ (fun y => ∫ x, β x * Real.exp ⟪A y, x⟫) univ := by
  set μ : Measure V := volume.withDensity fun x => ENNReal.ofReal (Real.exp (-(b * ‖x‖ ^ 2)))
  have hG : Measurable fun x : V => Real.exp (-(b * ‖x‖ ^ 2)) := by fun_prop
  have hμ : Integrable (fun x => Real.exp (b / 2 * ‖x‖ ^ 2)) μ := by
    rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine (integrable_gauss_exp (V := V) (half_pos hb) 0).congr (ae_of_all _ fun x => ?_)
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ← Real.exp_add]
    congr 1; ring
  have hw : ∀ x, ‖β x * Real.exp (b * ‖x‖ ^ 2)‖ ≤ C := fun x => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc _ ≤ C * Real.exp (-(b * ‖x‖ ^ 2)) * Real.exp (b * ‖x‖ ^ 2) := by gcongr; exact hbd x
      _ = C := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h := analyticOnNhd_laplace (half_pos hb) hμ (w := fun x => β x * Real.exp (b * ‖x‖ ^ 2)) (Measurable.aestronglyMeasurable (by fun_prop)) hw
  have e : (fun y => ∫ x, β x * Real.exp ⟪A y, x⟫) = fun y => laplace (fun x => β x * Real.exp (b * ‖x‖ ^ 2)) μ (A y) := funext fun y => by
    rw [laplace, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
    have : Real.exp (-(b * ‖x‖ ^ 2)) * Real.exp (b * ‖x‖ ^ 2) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination (-(β x * Real.exp ⟪A y, x⟫)) * this
  rw [e]
  exact fun y _ => (h (A y) (mem_univ _)).comp (A.analyticAt y)

theorem laplace_density_pos (h0 : ∀ x, 0 < β x) (t : V) : 0 < ∫ x, β x * Real.exp ⟪t, x⟫ := by
  have hp : ∀ x, 0 < β x * Real.exp ⟪t, x⟫ := fun x => mul_pos (h0 x) (Real.exp_pos _)
  refine (integral_pos_iff_support_of_nonneg (fun x => (hp x).le) (integrable_weight hb hm hbd _).1).2 ?_
  rw [show Function.support (fun x => β x * Real.exp ⟪t, x⟫) = univ from eq_univ_of_forall fun x => (hp x).ne']
  exact Measure.measure_univ_pos.2 (NeZero.ne _)

/-- the second factor, the image of the density under a linear map, has a Gaussian moment -/
theorem exists_gaussian_moment_map (T : V →L[ℝ] V) : ∃ b' > 0, Integrable (fun y => Real.exp (b' * ‖y‖ ^ 2)) ((volume.withDensity fun x => ENNReal.ofReal (β x)).map T) := by
  set M := ‖T‖ + 1
  have hM : 0 < M := by positivity
  refine ⟨b / (2 * M ^ 2), by positivity, ?_⟩
  rw [integrable_map_measure (by fun_prop) (by fun_prop), integrable_withDensity_iff_integrable_smul' (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine ((integrable_gauss_exp (V := V) (half_pos hb) 0).const_mul C).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x => ?_)
  have h1 : ‖T x‖ ≤ M * ‖x‖ := (T.le_opNorm x).trans (by gcongr; exact le_add_of_nonneg_right zero_le_one)
  have h2 : (ENNReal.ofReal (β x)).toReal ≤ C * Real.exp (-(b * ‖x‖ ^ 2)) := by
    rw [ENNReal.toReal_ofReal']; exact (max_le (le_abs_self _) (abs_nonneg _)).trans (hbd x)
  have h3 : b / (2 * M ^ 2) * ‖T x‖ ^ 2 ≤ b / 2 * ‖x‖ ^ 2 := by
    calc _ ≤ b / (2 * M ^ 2) * (M * ‖x‖) ^ 2 := by gcongr
      _ = _ := by field_simp
  have h4 : 0 ≤ C * Real.exp (-(b * ‖x‖ ^ 2)) := (abs_nonneg _).trans (hbd x)
  rw [smul_eq_mul, norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg, Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc _ ≤ C * Real.exp (-(b * ‖x‖ ^ 2)) * Real.exp (b / 2 * ‖x‖ ^ 2) := mul_le_mul h2 (Real.exp_le_exp.2 h3) (Real.exp_pos _).le h4
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
end general
end SGF.Cut
