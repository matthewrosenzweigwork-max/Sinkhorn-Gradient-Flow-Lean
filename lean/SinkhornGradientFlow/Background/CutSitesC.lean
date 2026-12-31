module
public import SinkhornGradientFlow.Background.CutEntire
public import SinkhornGradientFlow.Background.ComplexSites
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # N153: sums of Gaussians over the sites at complex points

Manuscript, l. 7846-7848. The sum `∑ m_j u(z_j) g(y - z_j)` over a countable family of sites has an entire extension. At the
point `x + iθ` it is a unimodular factor times `e^{|θ|²/2}` times the same sum at `x` with `u e^{i⟨θ,·⟩}` for `u`, and the heat
operator has the same property. So the estimates on the real space, for the factors `u cos⟨θ,·⟩` and `u sin⟨θ,·⟩`, give those on
bounded complex sets. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set SGF
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace
noncomputable section
namespace SGF.Cut
open SGF.Arr
open SGF.Strip (imC reC pt heatC)
variable {d : ℕ} {ι : Type} {m : ι → ℝ} {z : ι → E d} {u : E d → ℝ} {U : ℝ}

theorem g_eq_gaussConst (x : E d) : g x = gaussConst (E d) * gauss x := by
  rw [g_eq_gauss, gaussConst, finrank_euclideanSpace_fin]

/-- the Gaussian at a complex point -/
theorem gaussC_pt (y θ : E d) : gaussC (pt y θ) = Complex.exp (((‖θ‖ ^ 2 / 2 : ℝ) : ℂ) - Complex.I * (⟪θ, y⟫ : ℝ)) * (gauss y : ℝ) := by
  rw [gauss, Complex.ofReal_exp, ← Complex.exp_add, gaussC]
  congr 1
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, PiLp.inner_apply]
  simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial, Strip.pt_apply]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination (-((θ i : ℂ) ^ 2) / 2) * Complex.I_mul_I

/-- the extension of `∑ m_j u(z_j) g(y - z_j)` -/
def sumC (m : ι → ℝ) (z : ι → E d) (u : E d → ℝ) (w : CE d) : ℂ :=
  ∑' j, (m j : ℂ) * ((u (z j) : ℂ) * ((gaussConst (E d) : ℂ) * gaussC (w - toC (z j))))

theorem sumC_toC (m : ι → ℝ) (z : ι → E d) (u : E d → ℝ) (x : E d) : sumC m z u (toC x) = ((∑' j, m j * (u (z j) * g (x - z j)) : ℝ) : ℂ) := by
  rw [sumC, Complex.ofReal_tsum]
  refine tsum_congr fun j => ?_
  rw [toC_sub, gaussC_toC, g_eq_gaussConst]; push_cast; ring

/-- the elementary bound behind all convergence questions -/
theorem exp_mul_gauss_le (R : ℝ) (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ p : E d, Real.exp (R * ‖p‖) * gauss p ≤ C * (1 + ‖p‖)⁻¹ ^ n := by
  refine ⟨n.factorial * Real.exp (1 + (R + 1) ^ 2 / 2), by positivity, fun p => ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (1 + ‖p‖) (by positivity) n
  rw [div_le_iff₀ (by positivity)] at h1
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), gauss, ← Real.exp_add]
  calc _ ≤ Real.exp (R * ‖p‖ + -(‖p‖ ^ 2 / 2)) * (Real.exp (1 + ‖p‖) * n.factorial) := by gcongr
    _ = n.factorial * Real.exp (R * ‖p‖ + -(‖p‖ ^ 2 / 2) + (1 + ‖p‖)) := by rw [Real.exp_add _ (1 + ‖p‖)]; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Nat.cast_nonneg _)
      nlinarith [sq_nonneg (‖p‖ - (R + 1))]

theorem summable_exp (hm : ∀ j, 0 ≤ m j) (hs : Summable fun j => m j * (1 + ‖z j‖)⁻¹ ^ (d + 1)) (R : ℝ) :
    Summable fun j => m j * (Real.exp (R * ‖z j‖) * gauss (z j)) := by
  obtain ⟨C, hC, h⟩ := exp_mul_gauss_le (d := d) R (d + 1)
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (hm j) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)) (fun j => ?_) (hs.mul_left C)
  calc _ ≤ m j * (C * (1 + ‖z j‖)⁻¹ ^ (d + 1)) := mul_le_mul_of_nonneg_left (h _) (hm j)
    _ = _ := by ring

/-- **the sum over the sites is the restriction of an entire function** -/
theorem isEntireExt_sumC [Countable ι] (hm : ∀ j, 0 ≤ m j) (hs : Summable fun j => m j * (1 + ‖z j‖)⁻¹ ^ (d + 1)) (hU : ∀ x, |u x| ≤ U) :
    IsEntireExt (fun y => ∑' j, m j * (u (z j) * g (y - z j))) (sumC m z u) := by
  refine ⟨?_, sumC_toC m z u⟩
  let _ : MeasurableSpace ι := ⊤
  let C : ι → ℂ := fun j => ((m j * (u (z j) * gaussConst (E d)) * gauss (z j) : ℝ) : ℂ)
  have hc := gaussConst_pos (V := E d)
  have hint (R : ℝ) : Integrable (fun j => Real.exp (R * ‖z j‖) * ‖C j‖) (Measure.count : Measure ι) := by
    rw [integrable_count_iff]
    refine Summable.of_norm_bounded ((summable_exp hm hs R).mul_left (U * gaussConst (E d))) fun j => ?_
    have hg : 0 < gauss (z j) := Real.exp_pos _
    have e : ‖C j‖ = m j * (|u (z j)| * gaussConst (E d)) * gauss (z j) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hm j), abs_of_pos hc, abs_of_pos hg]
    have hj := hm j
    have h0 : 0 ≤ Real.exp (R * ‖z j‖) * (m j * (|u (z j)| * gaussConst (E d)) * gauss (z j)) := by positivity
    rw [norm_norm, e, Real.norm_of_nonneg h0]
    have h1 : 0 ≤ m j * (Real.exp (R * ‖z j‖) * gauss (z j)) * gaussConst (E d) :=
      mul_nonneg (mul_nonneg (hm j) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)) hc.le
    calc _ = |u (z j)| * (m j * (Real.exp (R * ‖z j‖) * gauss (z j)) * gaussConst (E d)) := by ring
      _ ≤ U * (m j * (Real.exp (R * ‖z j‖) * gauss (z j)) * gaussConst (E d)) := mul_le_mul_of_nonneg_right (hU _) h1
      _ = _ := by ring
  have hd := differentiable_cwave (M := (Measure.count : Measure ι)) (S := z) (C := C) (measurable_from_top.aestronglyMeasurable)
    (measurable_from_top.aestronglyMeasurable) hint
  have e : sumC m z u = fun w => gaussC w * cwave (Measure.count : Measure ι) z C ((-Complex.I) • w) := by
    funext w
    rw [cwave, integral_countable (integrable_cwave_integrand measurable_from_top.aestronglyMeasurable measurable_from_top.aestronglyMeasurable (hint _) le_rfl),
      sumC, ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [Strip.gaussC_sub_toC]
    simp only [C, Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
    push_cast; ring
  rw [e]
  exact differentiable_gaussC.mul (hd.comp (by fun_prop))

/-! ### the values at `x + iθ` -/

/-- the common factor at `x + iθ` -/
def twist (x θ : E d) : ℂ := Complex.exp (((‖θ‖ ^ 2 / 2 : ℝ) : ℂ) - Complex.I * (⟪θ, x⟫ : ℝ))

theorem norm_twist (x θ : E d) : ‖twist x θ‖ = Real.exp (‖θ‖ ^ 2 / 2) := by
  rw [twist, Complex.norm_exp, Complex.sub_re, Complex.ofReal_re, mul_comm Complex.I, Complex.re_ofReal_mul, Complex.I_re, mul_zero, sub_zero]

theorem gaussC_pt_sub (x θ y : E d) : gaussC (pt x θ - toC y) =
    twist x θ * (((Real.cos ⟪θ, y⟫ * gauss (x - y) : ℝ) : ℂ) + Complex.I * ((Real.sin ⟪θ, y⟫ * gauss (x - y) : ℝ) : ℂ)) := by
  have h1 : pt x θ - toC y = pt (x - y) θ := by ext i; simp [Strip.pt_apply]; ring
  have h2 : Complex.exp (((‖θ‖ ^ 2 / 2 : ℝ) : ℂ) - Complex.I * (⟪θ, x - y⟫ : ℝ)) = twist x θ * Complex.exp ((⟪θ, y⟫ : ℝ) * Complex.I) := by
    rw [twist, ← Complex.exp_add]; congr 1; rw [inner_sub_right]; push_cast; ring
  rw [h1, gaussC_pt, h2, Complex.exp_mul_I]; push_cast; ring

theorem norm_gaussC_sub (w : CE d) (y : E d) : ‖gaussC (w - toC y)‖ = Real.exp (‖imC w‖ ^ 2 / 2) * gauss (reC w - y) := by
  rw [Strip.norm_gaussC, map_sub, map_sub, Strip.imC_toC, Strip.reC_toC, sub_zero]

theorem summable_sites (hm : ∀ j, 0 ≤ m j) {x : E d} (hs : Summable fun j => m j * (1 + ‖x - z j‖)⁻¹ ^ (d + 1)) (hU : ∀ x, |u x| ≤ U) :
    Summable fun j => m j * (u (z j) * g (x - z j)) := by
  obtain ⟨C, hC, h⟩ := exp_mul_gauss_le (d := d) 0 (d + 1)
  have hc := gaussConst_pos (V := E d)
  refine Summable.of_norm_bounded (hs.mul_left (U * (gaussConst (E d) * C))) fun j => ?_
  have h1 := h (x - z j)
  rw [zero_mul, Real.exp_zero, one_mul] at h1
  have hg : 0 < gaussConst (E d) * gauss (x - z j) := mul_pos hc (Real.exp_pos _)
  rw [g_eq_gaussConst, norm_mul, norm_mul, Real.norm_of_nonneg (hm j), Real.norm_eq_abs, Real.norm_of_nonneg hg.le]
  calc _ ≤ m j * (U * (gaussConst (E d) * (C * (1 + ‖x - z j‖)⁻¹ ^ (d + 1)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (hU _) (mul_le_mul_of_nonneg_left h1 hc.le) hg.le ((abs_nonneg _).trans (hU 0))) (hm j)
    _ = _ := by ring

theorem sumC_pt (hm : ∀ j, 0 ≤ m j) {x : E d} (hs : Summable fun j => m j * (1 + ‖x - z j‖)⁻¹ ^ (d + 1)) (hU : ∀ x, |u x| ≤ U) (θ : E d) :
    sumC m z u (pt x θ) = twist x θ * (((∑' j, m j * (u (z j) * Real.cos ⟪θ, z j⟫ * g (x - z j)) : ℝ) : ℂ) +
      Complex.I * ((∑' j, m j * (u (z j) * Real.sin ⟪θ, z j⟫ * g (x - z j)) : ℝ) : ℂ)) := by
  have hU' (f : ℝ → ℝ) (hf : ∀ t, |f t| ≤ 1) (x : E d) : |u x * f ⟪θ, x⟫| ≤ U := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hf _)).trans (hU x)
  have s1 := (Complex.hasSum_ofReal.2 (summable_sites (u := fun x => u x * Real.cos ⟪θ, x⟫) hm hs (hU' _ Real.abs_cos_le_one)).hasSum).summable
  have s2 := (Complex.hasSum_ofReal.2 (summable_sites (u := fun x => u x * Real.sin ⟪θ, x⟫) hm hs (hU' _ Real.abs_sin_le_one)).hasSum).summable
  rw [Complex.ofReal_tsum, Complex.ofReal_tsum, ← tsum_mul_left, ← s1.tsum_add (s2.mul_left _), ← tsum_mul_left, sumC]
  refine tsum_congr fun j => ?_
  rw [gaussC_pt_sub, g_eq_gaussConst]; push_cast; ring

theorem heatC_pt {u : E d → ℝ} (hc : Continuous u) (hU : ∀ x, |u x| ≤ U) (x θ : E d) :
    heatC u (pt x θ) = twist x θ * (((heat 1 (fun y => u y * Real.cos ⟪θ, y⟫) x : ℝ) : ℂ) +
      Complex.I * ((heat 1 (fun y => u y * Real.sin ⟪θ, y⟫) x : ℝ) : ℂ)) := by
  have hU' (f : ℝ → ℝ) (hf : ∀ t, |f t| ≤ 1) (x : E d) : |u x * f ⟪θ, x⟫| ≤ U := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hf _)).trans (hU x)
  have i1 := Strip.integrable_heatC (f := fun y => u y * Real.cos ⟪θ, y⟫) (by fun_prop) (hU' _ Real.abs_cos_le_one) (toC x)
  have i2 := Strip.integrable_heatC (f := fun y => u y * Real.sin ⟪θ, y⟫) (by fun_prop) (hU' _ Real.abs_sin_le_one) (toC x)
  rw [← Strip.heatC_toC, ← Strip.heatC_toC, heatC, heatC, heatC, ← integral_const_mul, ← integral_add i1 (i2.const_mul _), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [gaussC_pt_sub, toC_sub, gaussC_toC]
  push_cast; ring

/-- **the comparison at complex points** from the comparison on the real space for the two modulated factors -/
theorem norm_sumC_sub_heatC_le (hm : ∀ j, 0 ≤ m j) (hs : ∀ y, Summable fun j => m j * (1 + ‖y - z j‖)⁻¹ ^ (d + 1)) (hc : Continuous u) (hU : ∀ x, |u x| ≤ U)
    (w : CE d) {δ : ℝ} (h1 : |∑' j, m j * (u (z j) * Real.cos ⟪imC w, z j⟫ * g (reC w - z j)) - heat 1 (fun y => u y * Real.cos ⟪imC w, y⟫) (reC w)| ≤ δ)
    (h2 : |∑' j, m j * (u (z j) * Real.sin ⟪imC w, z j⟫ * g (reC w - z j)) - heat 1 (fun y => u y * Real.sin ⟪imC w, y⟫) (reC w)| ≤ δ) :
    ‖sumC m z u w - heatC u w‖ ≤ Real.exp (‖imC w‖ ^ 2 / 2) * (2 * δ) := by
  conv_lhs => rw [← Strip.pt_eq w]
  rw [sumC_pt hm (hs _) hU, heatC_pt hc hU, ← mul_sub, norm_mul, norm_twist, add_sub_add_comm, ← mul_sub, ← Complex.ofReal_sub, ← Complex.ofReal_sub]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (Real.exp_pos _).le
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith

/-- the size of the sum at a complex point -/
theorem norm_sumC_le (hm : ∀ j, 0 ≤ m j) (w : CE d) (hs : Summable fun j => m j * (1 + ‖reC w - z j‖)⁻¹ ^ (d + 1)) (hU : ∀ x, |u x| ≤ U) :
    ‖sumC m z u w‖ ≤ Real.exp (‖imC w‖ ^ 2 / 2) * ∑' j, m j * (|u (z j)| * g (reC w - z j)) := by
  have hc := gaussConst_pos (V := E d)
  have h1 := summable_sites (u := fun x => |u x|) hm hs (fun x => by rw [abs_abs]; exact hU x)
  rw [← tsum_mul_left]
  refine tsum_of_norm_bounded (h1.mul_left _).hasSum fun j => le_of_eq ?_
  rw [norm_mul, norm_mul, norm_mul, norm_gaussC_sub, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hm j),
    Real.norm_of_nonneg hc.le, Real.norm_eq_abs, g_eq_gaussConst]
  ring

/-- the sites of a set and the omitted ones -/
theorem sumC_eq_add (hm : ∀ j, 0 ≤ m j) (w : CE d) (hs : Summable fun j => m j * (1 + ‖reC w - z j‖)⁻¹ ^ (d + 1)) (hU : ∀ x, |u x| ≤ U) (O : Set ι) :
    sumC m z u w = sumC (fun j : O => m j) (fun j : O => z j) u w + sumC (fun j : ↥Oᶜ => m j) (fun j : ↥Oᶜ => z j) u w := by
  have h1 : Summable fun j => (m j : ℂ) * ((u (z j) : ℂ) * ((gaussConst (E d) : ℂ) * gaussC (w - toC (z j)))) := by
    have h2 := summable_sites (u := fun x => |u x|) hm hs (fun x => by rw [abs_abs]; exact hU x)
    refine Summable.of_norm_bounded (h2.mul_left (Real.exp (‖imC w‖ ^ 2 / 2))) fun j => le_of_eq ?_
    rw [norm_mul, norm_mul, norm_mul, norm_gaussC_sub, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hm j),
      Real.norm_of_nonneg (gaussConst_pos (V := E d)).le, Real.norm_eq_abs, g_eq_gaussConst]
    ring
  exact (h1.tsum_subtype_add_tsum_subtype_compl O).symm

end SGF.Cut
