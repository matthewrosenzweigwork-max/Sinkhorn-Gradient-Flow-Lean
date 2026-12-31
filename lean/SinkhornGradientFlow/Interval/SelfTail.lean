module
public import SinkhornGradientFlow.Interval.SiteFactors
import SinkhornGradientFlow.Plans.SelfFactor
import Mathlib.Tactic

/-! # The Gaussian tail of `a`

(sc:atail), manuscript lines 10827-10843, with the bound `e^{-1/2} a(I_j)² ≤ s(I_j)` for `I_j = [j, j+1)`. -/

public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace SGF
variable {s p : PTwo ℝ} {fs : ℝ → ℝ}

theorem sfinite_selfA (s : PTwo ℝ) (fs : ℝ → ℝ) : SFinite (selfA s fs) := by
  rw [selfA_eq]; infer_instance

/-- `e^{-1/2} a(I_j)² ≤ s(I_j) ≤ e^{-b (|j|-1)₊²} E e^{bX²}` -/
theorem selfA_cell_le (hs : IsDualPair unitCoeff s s fs fs) {b : ℝ} (hb : 0 < b) (j : ℤ) :
    ENNReal.ofReal (Real.exp (-(1 / 2))) * selfA s fs (Ico (j : ℝ) (j + 1)) ^ 2 ≤ s.meas (Ico (j : ℝ) (j + 1)) ∧
      s.meas (Ico (j : ℝ) (j + 1)) ≤ ENNReal.ofReal (Real.exp (-(b * max (|(j : ℝ)| - 1) 0 ^ 2))) *
        ∫⁻ x, ENNReal.ofReal (Real.exp (b * x ^ 2)) ∂s.meas := by
  set I := Ico (j : ℝ) (j + 1) with hI
  have hIm : MeasurableSet I := measurableSet_Ico
  constructor
  · conv_rhs => rw [hs.eq_withDensity_factor]
    rw [withDensity_apply _ hIm]
    change _ ≤ ∫⁻ x in I, ∫⁻ y, gaussK unitCoeff x y ∂selfA s fs ∂selfA s fs
    have h1 (x : ℝ) (hx : x ∈ I) : ENNReal.ofReal (Real.exp (-(1 / 2))) * selfA s fs I ≤ ∫⁻ y, gaussK unitCoeff x y ∂selfA s fs := by
      rw [← setLIntegral_const]
      refine (setLIntegral_mono' hIm fun y hy => ?_).trans (setLIntegral_le_lintegral I _)
      rw [gaussK]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have h2 : |x - y| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
      have h3 : (x - y) ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h2
      simp only [unitCoeff, Real.norm_eq_abs, sq_abs]
      linarith
    calc _ = ∫⁻ _x in I, ENNReal.ofReal (Real.exp (-(1 / 2))) * selfA s fs I ∂selfA s fs := by rw [setLIntegral_const]; ring
      _ ≤ _ := setLIntegral_mono' hIm h1
  · rw [← lintegral_const_mul _ (by fun_prop)]
    calc s.meas I = ∫⁻ _x in I, 1 ∂s.meas := by simp
      _ ≤ ∫⁻ x in I, ENNReal.ofReal (Real.exp (-(b * max (|(j : ℝ)| - 1) 0 ^ 2))) * ENNReal.ofReal (Real.exp (b * x ^ 2)) ∂s.meas := by
          refine setLIntegral_mono' hIm fun x hx => ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
          have h1 : max (|(j : ℝ)| - 1) 0 ≤ |x| := by
            refine max_le ?_ (abs_nonneg x)
            have h2 := abs_sub_abs_le_abs_sub (j : ℝ) x
            have h3 : |(j : ℝ) - x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
            linarith
          have h2 : max (|(j : ℝ)| - 1) 0 ^ 2 ≤ x ^ 2 := by rw [← sq_abs x]; gcongr
          nlinarith
      _ ≤ _ := setLIntegral_le_lintegral I _

theorem summable_cells {b c : ℝ} (hc : 0 < c) (hcb : c < b / 2) :
    Summable fun j : ℤ => Real.exp (c * (|(j : ℝ)| + 1) ^ 2 - b * max (|(j : ℝ)| - 1) 0 ^ 2 / 2) := by
  have hη : 0 < b / 2 - c := by linarith
  set A := (2 * c + b + 1) ^ 2 / (4 * (b / 2 - c)) + c with hA
  have h1 : Summable fun j : ℤ => Real.exp A * Real.exp (-|(j : ℝ)|) := by
    refine Summable.mul_left _ (.of_nat_of_neg ?_ ?_)
    · simpa using Real.summable_exp_neg_nat
    · simpa using Real.summable_exp_neg_nat
  refine h1.of_nonneg_of_le (fun j => (Real.exp_pos _).le) fun j => ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  set t := |(j : ℝ)| with ht
  have h2 : (t - 1) ^ 2 - 1 ≤ max (t - 1) 0 ^ 2 := by
    rcases le_total (t - 1) 0 with h | h
    · rw [max_eq_right h]; have : 0 ≤ t := abs_nonneg _; nlinarith
    · rw [max_eq_left h]; linarith
  have h3 : (2 * c + b + 1) * t - (b / 2 - c) * t ^ 2 ≤ (2 * c + b + 1) ^ 2 / (4 * (b / 2 - c)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * (b / 2 - c) * t - (2 * c + b + 1))]
  have hb : 0 < b := by linarith
  have h4 := mul_le_mul_of_nonneg_left h2 hb.le
  rw [hA]
  nlinarith

/-- **(sc:atail)**: for `0 < c < b/2`, where `E e^{bX²} < ∞`, `X ∼ s` -/
theorem selfA_gaussian_tail (hs : IsDualPair unitCoeff s s fs fs) {b c : ℝ} (hb : Integrable (fun x => Real.exp (b * x ^ 2)) s.meas)
    (hc : 0 < c) (hcb : c < b / 2) :
    (∃ C : ℝ, ∫ y, Real.exp (c * y ^ 2) ∂selfA s fs ≤
      C * ∑' j : ℤ, Real.exp (c * (|(j : ℝ)| + 1) ^ 2 - b * max (|(j : ℝ)| - 1) 0 ^ 2 / 2)) ∧
    (Summable fun j : ℤ => Real.exp (c * (|(j : ℝ)| + 1) ^ 2 - b * max (|(j : ℝ)| - 1) 0 ^ 2 / 2)) ∧
    Integrable (fun y => Real.exp (c * y ^ 2)) (selfA s fs) := by
  have hb0 : 0 < b := by linarith
  have hsum := summable_cells hc hcb
  set D := ∫ x, Real.exp (b * x ^ 2) ∂s.meas with hD
  have hD0 : 0 ≤ D := integral_nonneg fun x => (Real.exp_pos _).le
  have hDe : ∫⁻ x, ENNReal.ofReal (Real.exp (b * x ^ 2)) ∂s.meas = ENNReal.ofReal D :=
    (ofReal_integral_eq_lintegral_ofReal hb (.of_forall fun x => (Real.exp_pos _).le)).symm
  set C := √(Real.exp (1 / 2) * D) with hC
  -- the cells
  have hcell (j : ℤ) : selfA s fs (Ico (j : ℝ) (j + 1)) ≤ ENNReal.ofReal (C * Real.exp (-(b * max (|(j : ℝ)| - 1) 0 ^ 2 / 2))) := by
    obtain ⟨h1, h2⟩ := selfA_cell_le hs hb0 j
    have h3 := h1.trans h2
    rw [hDe, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at h3
    have h4 : selfA s fs (Ico (j : ℝ) (j + 1)) ^ 2 ≤ ENNReal.ofReal (C * Real.exp (-(b * max (|(j : ℝ)| - 1) 0 ^ 2 / 2))) ^ 2 := by
      calc _ = ENNReal.ofReal (Real.exp (1 / 2)) * (ENNReal.ofReal (Real.exp (-(1 / 2))) * selfA s fs (Ico (j : ℝ) (j + 1)) ^ 2) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal (Real.exp (1 / 2)) * ENNReal.ofReal (Real.exp (-(b * max (|(j : ℝ)| - 1) 0 ^ 2)) * D) := by gcongr
        _ = _ := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_pow (by positivity), mul_pow, hC, Real.sq_sqrt (by positivity),
              ← Real.exp_nat_mul]
            congr 1
            rw [show ((2 : ℕ) : ℝ) * -(b * max (|(j : ℝ)| - 1) 0 ^ 2 / 2) = -(b * max (|(j : ℝ)| - 1) 0 ^ 2) by push_cast; ring]
            ring
    exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h4
  have hlin : ∫⁻ y, ENNReal.ofReal (Real.exp (c * y ^ 2)) ∂selfA s fs ≤
      ENNReal.ofReal (C * ∑' j : ℤ, Real.exp (c * (|(j : ℝ)| + 1) ^ 2 - b * max (|(j : ℝ)| - 1) 0 ^ 2 / 2)) := by
    rw [← setLIntegral_univ, ← iUnion_Ico_intCast ℝ, lintegral_iUnion (fun j => measurableSet_Ico) (pairwise_disjoint_Ico_intCast ℝ),
      ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (hsum.mul_left C)]
    refine ENNReal.tsum_le_tsum fun j => ?_
    calc _ ≤ ∫⁻ _y in Ico (j : ℝ) (j + 1), ENNReal.ofReal (Real.exp (c * (|(j : ℝ)| + 1) ^ 2)) ∂selfA s fs := by
          refine setLIntegral_mono' measurableSet_Ico fun y hy => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          have h1 : |y| ≤ |(j : ℝ)| + 1 := by
            have h2 := abs_sub_abs_le_abs_sub y (j : ℝ)
            have h3 : |y - (j : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
            linarith
          rw [← sq_abs y]; gcongr
      _ = ENNReal.ofReal (Real.exp (c * (|(j : ℝ)| + 1) ^ 2)) * selfA s fs (Ico (j : ℝ) (j + 1)) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (Real.exp (c * (|(j : ℝ)| + 1) ^ 2)) * ENNReal.ofReal (C * Real.exp (-(b * max (|(j : ℝ)| - 1) 0 ^ 2 / 2))) := by
          gcongr; exact hcell j
      _ = _ := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, sub_eq_add_neg (c * _), Real.exp_add]; congr 1; ring
  have hi : Integrable (fun y => Real.exp (c * y ^ 2)) (selfA s fs) := by
    refine (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (.of_forall fun y => (Real.exp_pos _).le)).1 ?_
    exact (hlin.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨⟨C, ?_⟩, hsum, hi⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun y => (Real.exp_pos _).le) (by fun_prop)]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (Real.sqrt_nonneg _) (tsum_nonneg fun j => (Real.exp_pos _).le)) hlin

/-- (sc:atail) under the standing hypotheses of Appendix A -/
theorem IsLineStationary.exists_selfA_tail {U : ℝ → ℝ} (h : IsLineStationary U s p) :
    ∃ c : ℝ, 0 < c ∧ ∀ fs, IsDualPair unitCoeff s s fs fs → Integrable (fun y => Real.exp (c * y ^ 2)) (selfA s fs) := by
  obtain ⟨b, hb, hi⟩ := h.hasGaussianMoment_source
  simp only [Real.norm_eq_abs, sq_abs] at hi
  exact ⟨b / 4, by positivity, fun fs hs => (selfA_gaussian_tail hs hi (by positivity) (by linarith)).2.2⟩

end SGF
