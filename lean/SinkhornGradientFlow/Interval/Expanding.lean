module
public import SinkhornGradientFlow.Interval.IntervalReal
import SinkhornGradientFlow.Interval.SelfTail
import SinkhornGradientFlow.Interval.ColumnUniform
import SinkhornGradientFlow.Flow.StationaryDensity
import Mathlib.Tactic

/-! # An expanding atom of a stationary law

(sc:expanding), manuscript lines 8016 and 11941-11957: the conclusion of Appendix A for finite or infinite support. -/

public section
open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace SGF

/-- outside `[-R,R]`, `R` large, the weight of Lemma A.3 is at most `e^{c y²/2}` -/
theorem outerWeight_le {C c R y : ℝ} (hc : 0 < c) (hR : 2 ≤ R) (hRc : 48 * C ^ 2 / c ^ 2 ≤ R) (hy : R ≤ |y|) :
    outerWeight C R y ≤ Real.exp (c / 2 * y ^ 2) := by
  refine Real.exp_le_exp.2 ?_
  set t := |y| with ht
  have ht2 : 2 ≤ t := hR.trans hy
  have h1 : Real.log (2 + R + t) ≤ 3 * t := by
    have := Real.log_le_sub_one_of_pos (show 0 < 2 + R + t by linarith)
    linarith
  have h2 : |C| * √(Real.log (2 + R + t)) ≤ c / 4 * t := by
    have h3 : C ^ 2 * (3 * t) ≤ (c / 4 * t) ^ 2 := by
      have h4 : 48 * C ^ 2 ≤ t * c ^ 2 := by
        have := hRc.trans hy
        rwa [div_le_iff₀ (by positivity)] at this
      nlinarith
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) (abs_nonneg C)).trans ?_
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, sq_abs, Real.sq_sqrt (by linarith)]; exact h3
  have hs := Real.sqrt_nonneg (Real.log (2 + R + t))
  calc C * (R + t) * √(Real.log (2 + R + t)) ≤ |C| * (2 * t) * √(Real.log (2 + R + t)) := by
        gcongr
        · exact le_abs_self C
        · linarith
    _ = (|C| * √(Real.log (2 + R + t))) * (2 * t) := by ring
    _ ≤ (c / 4 * t) * (2 * t) := by gcongr
    _ = c / 2 * y ^ 2 := by rw [ht, ← sq_abs y]; ring

/-- if `V' ≤ 0` at every site then `z_1` vanishes identically -/
theorem heatZ_eq_zero_of_deriv_nonpos {U : ℝ → ℝ} {s p : PTwo ℝ} (h : IsLineStationary U s p) {f g fs : ℝ → ℝ}
    (hd : IsDualPair unitCoeff s p f g) (hs : IsDualPair unitCoeff s s fs fs)
    (hV : ∀ x ∈ s.meas.support, deriv (velocity unitCoeff s p) x ≤ 0) (x : ℝ) : heatZ U s f fs x = 0 := by
  obtain ⟨C, hC⟩ := interval_estimate_real h
  obtain ⟨c, hc, hi⟩ := h.exists_selfA_tail
  have hi' : Integrable (fun y => Real.exp (c / 2 * y ^ 2)) (selfA s fs) :=
    (hi fs hs).mono' (by fun_prop) (.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; gcongr; linarith)
  have hle : ∀ᶠ R : ℝ in atTop, |heatZ U s f fs x| ≤ ∫ y in (Icc (-R) R)ᶜ, Real.exp (c / 2 * y ^ 2) ∂selfA s fs := by
    filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (48 * C ^ 2 / c ^ 2), eventually_ge_atTop |x|] with R h1 h2 h3
    have hb : ∀ y ∈ (Icc (-R) R)ᶜ, outerWeight C R y ≤ Real.exp (c / 2 * y ^ 2) := fun y hy =>
      outerWeight_le hc h1 h2 (by by_contra hcon; exact hy (abs_le.1 (not_le.1 hcon).le))
    have hm : Measurable (outerWeight C R) := by unfold outerWeight; fun_prop
    have hint : IntegrableOn (outerWeight C R) (Icc (-R) R)ᶜ (selfA s fs) := by
      refine Integrable.mono' hi'.integrableOn hm.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Icc.compl).2 (.of_forall fun y hy => ?_))
      rw [Real.norm_eq_abs, abs_of_pos (show 0 < outerWeight C R y from Real.exp_pos _)]; exact hb y hy
    exact (hC f g fs hd hs R h1 (fun x hx => hV x hx.1) hint x (abs_le.1 h3)).trans
      (setIntegral_mono_on hint hi'.integrableOn measurableSet_Icc.compl hb)
  have h0 := ge_of_tendsto (tendsto_tail hi') hle
  exact abs_nonpos_iff.1 h0

/-- **(sc:expanding)**: a stationary law `s ≠ p` has an atom at which the velocity is increasing -/
theorem IsLineStationary.exists_expanding {U : ℝ → ℝ} {s p : PTwo ℝ} (h : IsLineStationary U s p) :
    ∃ x ∈ s.meas.support, 0 < s.meas {x} ∧ 0 < deriv (velocity unitCoeff s p) x := by
  obtain ⟨f, g, hd⟩ := exists_isDualPair unitCoeff s p
  obtain ⟨fs, hs⟩ := exists_isDualPair_self unitCoeff s
  by_contra hcon
  push Not at hcon
  have h1 := heatZ_eq_zero_of_deriv_nonpos h hd hs fun x hx => hcon x hx (site_isolated h hs hx).2.1
  refine h.ne (eq_of_velocity_eq_zero (ε := unitCoeff) h.hasGaussianMoment_target fun x => ?_)
  have h2 := h1 x
  rw [heatZ_eq h hd hs, neg_eq_zero] at h2
  exact (mul_eq_zero.1 h2).resolve_left (heatOne_pos hs x).ne'

end SGF
