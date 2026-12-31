module
public import SinkhornGradientFlow.Scales.Tail
import SinkhornGradientFlow.Generic.LogRatio
import SinkhornGradientFlow.Flow.IsometryFlow
import SinkhornGradientFlow.Flow.Isometry
public import TauCeti.Probability.Quantile.Map

/-! # Orders of the density at the quantiles

Manuscript, (sc:mills), (sc:gausslip) and lines 12185–12213, 12741: both tails, the density at the quantiles, and the
comparison of the derivatives of the quantile functions of the target and of the standard Gaussian. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace SGF

/-- the reflected target -/
theorem IsRankTarget.exists_neg {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsRankTarget U p) :
    ∃ p' : PTwo ℝ, p'.meas = p.meas.map Neg.neg ∧ IsRankTarget (fun x => U (-x)) p' := by
  let T : ℝ ≃ᵃⁱ[ℝ] ℝ := (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv
  have e (q : PTwo ℝ) : (PTwo.mapIso T q).meas = q.meas.map Neg.neg := PTwo.mapIso_meas T q
  refine ⟨PTwo.mapIso T p, e p, h.contDiff.comp (contDiff_isometry T.symm), hessianGE_comp_isometry_symm T h.contDiff h.ge,
    hessianLE_comp_isometry_symm T h.contDiff h.le, hasPotential_mapIso T h.contDiff.continuous.measurable h.potential, ?_⟩
  rw [e, integral_map measurable_neg.aemeasurable (by fun_prop), integral_neg, h.centered, neg_zero]

theorem deriv_comp_neg' (U : ℝ → ℝ) (y : ℝ) : deriv (fun x => U (-x)) y = -deriv U (-y) := deriv_comp_neg U y

theorem lineDensity_neg (U : ℝ → ℝ) (y : ℝ) : lineDensity (fun x => U (-x)) y = lineDensity U (-y) := by
  rw [lineDensity, lineDensity, integral_neg_eq_self (fun y => Real.exp (-U y))]

/-- the standard Gaussian is an admissible target -/
theorem isRankTarget_gaussian {γ : PTwo ℝ} (hγ : γ.meas = gaussianReal 0 1) : IsRankTarget (fun x => x ^ 2 / 2) γ := by
  have hc : ContDiff ℝ 2 fun x : ℝ => x ^ 2 / 2 := by fun_prop
  have e (x : ℝ) : iteratedDeriv 2 (fun x : ℝ => x ^ 2 / 2) x = 1 := by
    have e1 : deriv (fun x : ℝ => x ^ 2 / 2) = fun x => x := by
      funext x
      exact (((hasDerivAt_id' x).fun_pow 2).div_const 2).deriv.trans (by simp)
    rw [iteratedDeriv_succ, iteratedDeriv_one, e1]; exact congrFun deriv_id'' x
  have e' (x v : ℝ) : iteratedFDeriv ℝ 2 (fun x : ℝ => x ^ 2 / 2) x ![v, v] = v ^ 2 := by
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Fin.prod_univ_two, e]; simp; ring
  refine ⟨hc, fun x v => ?_, fun x v => ?_, ?_, ?_⟩
  · rw [e', Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg v]
  · rw [e', Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg v]
  · refine hasPotential_of_density (c := (√(2 * Real.pi))⁻¹) (by positivity) (by fun_prop) ?_
    rw [hγ, gaussianReal_of_var_ne_zero _ one_ne_zero]
    refine withDensity_congr_ae (ae_of_all _ fun x => ?_)
    simp only [gaussianPDF, gaussianPDFReal]; congr 2
    · simp
    · simp only [sub_zero, NNReal.coe_one, mul_one]; ring_nf
  · rw [hγ]; exact integral_id_gaussianReal

namespace IsRankTarget
variable {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsRankTarget U p)
include h

theorem mode_neg {p' : PTwo ℝ} (h' : IsRankTarget (fun x => U (-x)) p') : mode (fun x => U (-x)) = -mode U := by
  have h1 := h'.deriv_mode
  rw [deriv_comp_neg', neg_eq_zero] at h1
  have h2 := (h.abs_deriv (-mode fun x => U (-x))).1
  rw [h1, abs_zero] at h2
  have := abs_nonpos_iff.1 (by linarith : |-mode (fun x => U (-x)) - mode U| ≤ 0)
  linarith

/-- the tail below a position in terms of the reflected target -/
theorem real_Iio_neg {p' : PTwo ℝ} (e : p'.meas = p.meas.map Neg.neg) (y : ℝ) : p'.meas.real (Ioi (-y)) = p.meas.real (Iio y) := by
  rw [e, map_measureReal_apply measurable_neg measurableSet_Ioi]; congr 1; ext x; simp

theorem real_Iic_add (y : ℝ) : p.meas.real (Iic y) + p.meas.real (Ioi y) = 1 := by
  have := probReal_add_probReal_compl (μ := p.meas) (measurableSet_Iic (a := y))
  rwa [compl_Iic] at this

theorem real_Iio (y : ℝ) : p.meas.real (Iio y) = p.meas.real (Iic y) := by
  have := h.potential.nullSingleton_line
  exact measureReal_congr Iio_ae_eq_Iic

theorem real_Iic_quantile {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : p.meas.real (Iic (p.meas.quantile s)) = s := by
  rw [← rankOf_coe]; exact h.potential.rankOf_quantile hs.1 hs.2

theorem real_Ioi_quantile {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : p.meas.real (Ioi (p.meas.quantile s)) = 1 - s := by
  have := h.real_Iic_add (p.meas.quantile s); rw [h.real_Iic_quantile hs] at this; linarith

theorem quantile_neg_target {p' : PTwo ℝ} (e : p'.meas = p.meas.map Neg.neg) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    p'.meas.quantile s = -p.meas.quantile (1 - s) := by
  have h1 := h.potential.quantile_rankOf (p.meas.quantile (1 - s))
  obtain ⟨p'', e'', h''⟩ := h.exists_neg
  have hpp : p' = p'' := PTwo.ext_meas (by rw [e, e''])
  subst hpp
  rw [← h''.potential.quantile_rankOf (-p.meas.quantile (1 - s)), rankOf_coe]
  congr 1
  have h2 := h''.real_Iic_add (-p.meas.quantile (1 - s))
  rw [h.real_Iio_neg e, h.real_Iio, h.real_Iic_quantile ⟨by linarith [hs.2], by linarith [hs.1]⟩] at h2
  linarith

/-- the mass on either side of the mode is bounded below -/
theorem mass_mode : 1 / 32 ≤ p.meas.real (Ioi (mode U)) ∧ 1 / 32 ≤ p.meas.real (Iic (mode U)) := by
  have key {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsRankTarget U p) : 1 / 32 ≤ p.meas.real (Ioi (mode U)) := by
    have := (h.tail_mass le_rfl).1
    rw [h.deriv_mode, add_zero, div_one] at this
    have h4 : 1 / 8 ≤ Real.exp (-2) := by
      have := Real.exp_one_lt_d9
      have e : Real.exp (-2) = (Real.exp 1 * Real.exp 1)⁻¹ := by rw [← Real.exp_add, ← Real.exp_neg]; norm_num
      rw [e, one_div]; gcongr; nlinarith [Real.exp_pos 1]
    nlinarith [h.density_mode.1]
  refine ⟨key h, ?_⟩
  obtain ⟨p', e, h'⟩ := h.exists_neg
  have := key h'
  rwa [h.mode_neg h', h.real_Iio_neg e, h.real_Iio] at this

end IsRankTarget

/-- the function `m ↦ m √(1 + log(1/m))` -/
@[expose] def millsFun (m : ℝ) : ℝ := m * √(1 + Real.log (1 / m))

theorem le_millsFun {m : ℝ} (h0 : 0 < m) (h1 : m ≤ 1) : m ≤ millsFun m := by
  have : 1 ≤ √(1 + Real.log (1 / m)) := Real.one_le_sqrt.2 (by linarith [Real.log_nonneg (one_le_one_div h0 h1)])
  exact le_mul_of_one_le_right h0.le this

theorem millsFun_le {m : ℝ} (h0 : 1 / 32 ≤ m) (h1 : m ≤ 1) : millsFun m ≤ 6 := by
  have h2 : Real.log (1 / m) ≤ 31 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 / m by positivity)
    have : 1 / m ≤ 32 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have h3 : √(1 + Real.log (1 / m)) ≤ 6 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  unfold millsFun
  nlinarith [Real.sqrt_nonneg (1 + Real.log (1 / m))]

/-- lines 12200–12209 at all ranks: the density at the rank `s` has the order `m √(1 + log(1/m))`, `m = min(s, 1 - s)` -/
theorem density_order : ∃ C : ℝ, 0 < C ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsRankTarget U p → ∀ s ∈ Ioo (0 : ℝ) 1,
    C⁻¹ * millsFun (min s (1 - s)) ≤ lineDensity U (p.meas.quantile s) ∧
      lineDensity U (p.meas.quantile s) ≤ C * millsFun (min s (1 - s)) := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have he2 : 1 ≤ Real.exp 2 := Real.one_le_exp zero_le_two
  set C := 6 * Real.exp 2 * (3 * Real.exp 1) * 192 with hC
  have hC0 : 0 < C := by positivity
  have hC1 : 6 * Real.exp 2 ≤ C := by rw [hC]; nlinarith [mul_le_mul he2 he zero_le_one (Real.exp_pos 2).le]
  have hC2 : 3 * Real.exp 1 * 192 ≤ C := by rw [hC]; nlinarith [mul_le_mul he2 he zero_le_one (Real.exp_pos 2).le]
  have key (U : ℝ → ℝ) (p : PTwo ℝ) (h : IsRankTarget U p) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) (hx : mode U ≤ p.meas.quantile s) :
      C⁻¹ * millsFun (min s (1 - s)) ≤ lineDensity U (p.meas.quantile s) ∧
      lineDensity U (p.meas.quantile s) ≤ C * millsFun (min s (1 - s)) := by
    obtain ⟨k1, k2⟩ := h.density_tail hx
    rw [h.real_Ioi_quantile hs] at k1 k2
    change _ * millsFun (1 - s) ≤ _ at k1
    change _ ≤ _ * millsFun (1 - s) at k2
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    have m0 := hs1.trans_le (le_millsFun hs1 (by linarith [hs.1]))
    have hs32 : 1 / 32 ≤ s := by
      have := measureReal_mono (μ := p.meas) (Iic_subset_Iic.2 hx)
      rw [h.real_Iic_quantile hs] at this
      exact h.mass_mode.2.trans this
    rw [inv_mul_le_iff₀ (by positivity)] at k1
    have hd := h.density_pos (p.meas.quantile s)
    rw [inv_mul_le_iff₀ hC0]
    rcases le_total (1 - s) s with hle | hle
    · rw [min_eq_right hle]
      constructor
      · refine k1.trans ?_; gcongr; linarith [Real.exp_pos 1]
      · refine k2.trans ?_; gcongr
    · rw [min_eq_left hle]
      have m1 := millsFun_le hs32 hs.2.le
      have m2 := le_millsFun hs.1 hs.2.le
      have m3 := le_millsFun hs1 (by linarith [hs.1])
      have hp1 := h.density_le_one (p.meas.quantile s)
      constructor
      · calc millsFun s ≤ 192 * (1 / 32) := by linarith
          _ ≤ 192 * millsFun (1 - s) := by gcongr; linarith
          _ ≤ 192 * (3 * Real.exp 1 * lineDensity U (p.meas.quantile s)) := by gcongr
          _ = 3 * Real.exp 1 * 192 * lineDensity U (p.meas.quantile s) := by ring
          _ ≤ _ := by gcongr
      · have : 32 ≤ C := by linarith
        nlinarith
  refine ⟨C, hC0, fun U p h s hs => ?_⟩
  rcases le_total (mode U) (p.meas.quantile s) with hx | hx
  · exact key U p h s hs hx
  · obtain ⟨p', e, h'⟩ := h.exists_neg
    have hs' : 1 - s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have e1 := h.quantile_neg_target e hs'
    rw [sub_sub_cancel] at e1
    have := key _ p' h' (1 - s) hs' (by rw [e1, h.mode_neg h']; linarith)
    rwa [e1, lineDensity_neg, neg_neg, sub_sub_cancel, min_comm] at this

end SGF
