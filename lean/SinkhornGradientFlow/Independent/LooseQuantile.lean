module
public import SinkhornGradientFlow.Independent.LooseLimits
import SinkhornGradientFlow.Scales.QuantileOrders
import SinkhornGradientFlow.Quantizer.Balanced
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! # N300, l. 13493: the derivative of the quantile function in the wider class (sc:gausslip)

The derivative is computed for a continuous potential. Its comparison with the Gaussian quantile is a weak inequality between numbers that converge. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section

namespace SGF.LimitText
open SGF.RankData

theorem IsLoose.continuous_density {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsLoose U p) : Continuous (lineDensity U) := by
  have := h.contDiff.continuous
  exact (by fun_prop : Continuous fun x => Real.exp (-U x)).congr fun x => (h.density x).symm

theorem IsLoose.hasDerivAt_quantile {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsLoose U p) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun u => p.meas.quantile u) (lineDensity U (p.meas.quantile s))⁻¹ s := by
  have hp := h.potential
  have hc := h.continuous_density
  have ii : Integrable (lineDensity U) := by
    have := (hp.integrable_density_iff fun _ => (1 : ℝ)).1 (integrable_const _)
    simpa only [one_mul] using this
  have hF (x : ℝ) : HasDerivAt (fun x : ℝ => rankOf p.meas x) (lineDensity U x) x := by
    have k : HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, lineDensity U t) (lineDensity U x) x := (hc.integral_hasStrictDerivAt 0 x).hasDerivAt
    refine (k.const_add (∫ t in Iic (0 : ℝ), lineDensity U t)).congr_of_eventuallyEq (.of_forall fun y => ?_)
    simp only
    rw [rankOf_coe, hp.real_density measurableSet_Iic, ← intervalIntegral.integral_Iic_sub_Iic ii.integrableOn ii.integrableOn]; ring
  have hq : ContinuousAt (fun u => p.meas.quantile u) s := by
    have := (Conv.tendstoUniformlyOn_quantile (U := fun _ => U) (p := fun _ => p) ⟨fun _ => h, h, fun _ hu _ => ⟨univ, univ_mem, .of_forall fun _ _ _ => refl_mem_uniformity hu⟩,
      by simp only [wassersteinEDist_self]; exact tendsto_const_nhds⟩ (α := s / 2) (β := (1 + s) / 2) (by linarith [hs.1]) (by linarith [hs.2])).2
    exact this.continuousAt (Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2]))
  refine HasDerivAt.of_local_left_inverse hq (hF _) (h.density_pos _).ne' ?_
  filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu using hp.rankOf_quantile hu.1 hu.2

/-- **l. 12209–12213, (sc:gausslip)**; for the targets of the text: `quantile_derivatives` -/
theorem loose_quantile_derivatives : ∃ c C : ℝ, 0 < c ∧ ∀ (U : ℝ → ℝ) (p P γ : PTwo ℝ) (τ : ℝ), IsLoose U p → 0 < τ →
    IsRescaled τ p P → γ.meas = gaussianReal 0 1 → ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun u => P.meas.quantile u) (τ * lineDensity U (p.meas.quantile s))⁻¹ s ∧
      ∃ a : ℝ, HasDerivAt (fun u => τ⁻¹ * γ.meas.quantile u) a s ∧
        c * (τ * lineDensity U (p.meas.quantile s))⁻¹ ≤ a ∧ a ≤ C * (τ * lineDensity U (p.meas.quantile s))⁻¹ := by
  obtain ⟨c, C, hc, H⟩ := quantile_derivatives
  refine ⟨c, C, hc, fun U p P γ τ h hτ hP hγ s hs => ?_⟩
  constructor
  · have k : HasDerivAt (fun u => p.meas.quantile u / τ) ((lineDensity U (p.meas.quantile s))⁻¹ / τ) s := (h.hasDerivAt_quantile hs).div_const τ
    rw [mul_inv, mul_comm, ← div_eq_mul_inv]
    refine k.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu using quantile_rescaled hτ hP hu.1 hu.2
  · obtain ⟨V, q, hV, l⟩ := exists_approx h
    have r1 (r : PTwo ℝ) : IsRescaled 1 r r := by simp [IsRescaled]
    choose a ha hb using fun i => (H (V i) (q i) (q i) γ 1 (hV i) one_pos (r1 _) hγ s hs).2
    have e (i : ℕ) : a i = a 0 := (ha i).unique (ha 0)
    simp only [e, inv_one, one_mul] at ha hb
    have k := (l.tendsto_density (l.conv.tendsto_quantile (tendsto_const_nhds (x := s)) hs)).inv₀ (h.density_pos _).ne'
    have k1 := le_of_tendsto' (k.const_mul c) fun i => (hb i).1
    have k2 := ge_of_tendsto' (k.const_mul C) fun i => (hb i).2
    refine ⟨τ⁻¹ * a 0, (ha 0).const_mul _, ?_, ?_⟩
    · rw [mul_inv, mul_left_comm]; gcongr
    · rw [mul_inv, mul_left_comm]; gcongr

end SGF.LimitText
