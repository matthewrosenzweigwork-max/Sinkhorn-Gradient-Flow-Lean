module
public import SinkhornGradientFlow.Independent.LooseApprox
public import SinkhornGradientFlow.Independent.LooseScales
import SinkhornGradientFlow.Independent.UniformLimits
public import SinkhornGradientFlow.Scales.Potential
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # N300, l. 13493: limits of the quantities in the estimates on the potential

If the targets converge in `C¹_loc` within the class, then the slope, the density, the mode, the quantiles and the integrals of the powers of the density
converge, also at points that converge. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section

namespace SGF.LimitText

namespace IsLoose
variable {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsLoose U p)
include h

theorem density (x : ℝ) : lineDensity U x = Real.exp (-U x) := by rw [lineDensity, h.mass, div_one]

theorem density_pos (x : ℝ) : 0 < lineDensity U x := lineDensity_pos h.potential x

theorem deriv_mode : deriv U (mode U) = 0 := by rw [mode, dite_eq_left h.exists_mode]; exact h.exists_mode.choose_spec

theorem continuous_deriv : Continuous (deriv U) := h.lipschitz.continuous

theorem abs_deriv_sub (x y : ℝ) : |x - y| / 2 ≤ |deriv U x - deriv U y| ∧ |deriv U x - deriv U y| ≤ 2 * |x - y| := by
  have key {x y : ℝ} (hxy : x ≤ y) : |x - y| / 2 ≤ |deriv U x - deriv U y| ∧ |deriv U x - deriv U y| ≤ 2 * |x - y| := by
    have := h.deriv_sub hxy
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy), abs_sub_comm, abs_of_nonneg (by linarith [this.1])]; exact this
  rcases le_total x y with hxy | hxy
  · exact key hxy
  · have := key hxy; rwa [abs_sub_comm y, abs_sub_comm (deriv U y)] at this

theorem abs_deriv (y : ℝ) : |y - mode U| / 2 ≤ |deriv U y| ∧ |deriv U y| ≤ 2 * |y - mode U| := by
  have := h.abs_deriv_sub y (mode U)
  rwa [h.deriv_mode, sub_zero] at this

theorem sub_mode (y : ℝ) : (y - mode U) ^ 2 / 4 ≤ U y - U (mode U) ∧ U y - U (mode U) ≤ (y - mode U) ^ 2 := by
  have := h.taylor (mode U) (y - mode U)
  rwa [h.deriv_mode, mul_zero, sub_zero, add_sub_cancel] at this

theorem mode_unique {m : ℝ} (hm : deriv U m = 0) : m = mode U := by
  have := (h.abs_deriv m).1
  rw [hm, abs_zero] at this
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (by linarith))

end IsLoose

namespace Conv₁
variable {V : ℕ → ℝ → ℝ} {q : ℕ → PTwo ℝ} {U : ℝ → ℝ} {p : PTwo ℝ} (h : Conv₁ V q U p)
include h

theorem tendsto_value {x : ℕ → ℝ} {x₀ : ℝ} (hx : Tendsto x atTop (𝓝 x₀)) : Tendsto (fun i => V i (x i)) atTop (𝓝 (U x₀)) :=
  h.conv.potential.tendsto_comp h.conv.limit.contDiff.continuous.continuousAt hx

theorem tendsto_slope {x : ℕ → ℝ} {x₀ : ℝ} (hx : Tendsto x atTop (𝓝 x₀)) : Tendsto (fun i => _root_.deriv (V i) (x i)) atTop (𝓝 (_root_.deriv U x₀)) :=
  h.deriv.tendsto_comp h.conv.limit.continuous_deriv.continuousAt hx

theorem tendsto_density {x : ℕ → ℝ} {x₀ : ℝ} (hx : Tendsto x atTop (𝓝 x₀)) : Tendsto (fun i => lineDensity (V i) (x i)) atTop (𝓝 (lineDensity U x₀)) := by
  rw [h.conv.limit.density]
  exact ((Real.continuous_exp.tendsto _).comp (h.tendsto_value hx).neg).congr fun i => ((h.conv.loose i).density _).symm

theorem tendsto_mode : Tendsto (fun i => mode (V i)) atTop (𝓝 (mode U)) := by
  have k := (h.tendsto_slope (tendsto_const_nhds (x := mode U))).abs.const_mul 2
  rw [h.conv.limit.deriv_mode, abs_zero, mul_zero] at k
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) k)
  rw [Real.norm_eq_abs, abs_sub_comm]
  linarith [((h.conv.loose i).abs_deriv (mode U)).1]

omit h in
theorem _root_.SGF.LimitText.Conv.tendsto_quantile (h : Conv V q U p) {s : ℕ → ℝ} {s₀ : ℝ} (hs : Tendsto s atTop (𝓝 s₀)) (h0 : s₀ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun i => (q i).meas.quantile (s i)) atTop (𝓝 (p.meas.quantile s₀)) := by
  obtain ⟨α, a1, a2⟩ := exists_between h0.1
  obtain ⟨β, b1, b2⟩ := exists_between h0.2
  obtain ⟨k1, k2⟩ := h.tendstoUniformlyOn_quantile a1 b2
  exact k1.tendstoLocallyUniformlyOn.tendsto_comp (k2 s₀ ⟨a2.le, b1.le⟩) ⟨a2.le, b1.le⟩
    (tendsto_nhdsWithin_iff.2 ⟨hs, by filter_upwards [hs.eventually (lt_mem_nhds a2), hs.eventually (gt_mem_nhds b1)] with i h1 h2 using ⟨h1.le, h2.le⟩⟩)

/-- the integrals of the tails of `p^α` on the two sides (`σ = ± 1`) -/
theorem tendsto_tail (j : ℕ) {α : ℝ} (hα : 0 < α) {σ : ℝ} (hσ : σ ^ 2 = 1) {y : ℕ → ℝ} {y₀ : ℝ} (hy : Tendsto y atTop (𝓝 y₀)) :
    Tendsto (fun i => ∫ t in Ioi (0 : ℝ), t ^ j * lineDensity (V i) (y i + σ * t) ^ α) atTop (𝓝 (∫ t in Ioi (0 : ℝ), t ^ j * lineDensity U (y₀ + σ * t) ^ α)) := by
  obtain ⟨c, C, hc, hC, hB⟩ := loose_bounds
  set Y := |y₀| + 1 with hY
  have hyb : ∀ᶠ i in atTop, |y i| ≤ Y := (hy.abs.eventually (gt_mem_nhds (by linarith : |y₀| < Y))).mono fun i hi => hi.le
  have ib : Integrable fun t : ℝ => C ^ α * Real.exp (α * (c * Y ^ 2)) * (t ^ j * Real.exp (-(α * c / 2 * t ^ 2))) :=
    (integrable_pow_gauss (by positivity) j).const_mul _
  have mm {W : ℝ → ℝ} {r : PTwo ℝ} (hW : IsLoose W r) (x : ℝ) : Continuous fun t : ℝ => t ^ j * lineDensity W (x + σ * t) ^ α := by
    simp only [hW.density, ← Real.exp_mul]
    have := hW.contDiff.continuous
    fun_prop
  refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun i => (mm (h.conv.loose i) _).aestronglyMeasurable) ?_ ib.integrableOn ?_
  · filter_upwards [hyb] with i hi
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have d0 := (h.conv.loose i).density_pos (y i + σ * t)
    rw [Real.norm_of_nonneg (by positivity)]
    have k1 : lineDensity (V i) (y i + σ * t) ^ α ≤ (C * Real.exp (-(c * (y i + σ * t) ^ 2))) ^ α := by
      refine Real.rpow_le_rpow d0.le ?_ hα.le
      rw [(h.conv.loose i).density]; exact (hB _ _ (h.conv.loose i)).2.2 _
    have k2 : t ^ 2 / 2 - Y ^ 2 ≤ (y i + σ * t) ^ 2 := by
      have k3 : y i ^ 2 ≤ Y ^ 2 := by rw [← sq_abs]; gcongr
      nlinarith [sq_nonneg (2 * y i + σ * t)]
    rw [Real.mul_rpow hC.le (Real.exp_pos _).le, ← Real.exp_mul] at k1
    calc _ ≤ t ^ j * (C ^ α * Real.exp (-(c * (y i + σ * t) ^ 2) * α)) := by gcongr
      _ ≤ t ^ j * (C ^ α * Real.exp (α * (c * Y ^ 2) + -(α * c / 2 * t ^ 2))) := by
          have : α * c * (t ^ 2 / 2 - Y ^ 2) ≤ α * c * (y i + σ * t) ^ 2 := by gcongr
          gcongr; linarith
      _ = _ := by rw [Real.exp_add]; ring
  · refine .of_forall fun t => ((h.tendsto_density (hy.add_const (σ * t))).rpow_const (.inl (h.conv.limit.density_pos _).ne')).const_mul _

/-- the integrals of `p^α` over the cells -/
theorem tendsto_cell_rpow {α : ℝ} (hα : 0 < α) {u v : ℕ → EReal} {u₀ v₀ : EReal} (hu : Tendsto u atTop (𝓝 u₀)) (hv : Tendsto v atTop (𝓝 v₀))
    (huv : ∀ᶠ i in atTop, u i ≤ v i) (h0 : u₀ ≤ v₀) :
    Tendsto (fun i => ∫ y in cell (u i) (v i), lineDensity (V i) y ^ α) atTop (𝓝 (∫ y in cell u₀ v₀, lineDensity U y ^ α)) := by
  obtain ⟨c, C, hc, hC, hB⟩ := loose_bounds
  have ib : Integrable fun x : ℝ => C ^ α * (x ^ 0 * Real.exp (-(α * c * x ^ 2))) := (integrable_pow_gauss (by positivity) 0).const_mul _
  have mm {W : ℝ → ℝ} {r : PTwo ℝ} (hW : IsLoose W r) : Continuous fun x : ℝ => lineDensity W x ^ α := by
    simp only [hW.density, ← Real.exp_mul]
    have := hW.contDiff.continuous
    fun_prop
  have bd {W : ℝ → ℝ} {r : PTwo ℝ} (hW : IsLoose W r) (x : ℝ) : 0 ≤ lineDensity W x ^ α ∧ lineDensity W x ^ α ≤ C ^ α * (x ^ 0 * Real.exp (-(α * c * x ^ 2))) := by
    refine ⟨(Real.rpow_pos_of_pos (hW.density_pos x) _).le, ?_⟩
    have k1 : lineDensity W x ^ α ≤ (C * Real.exp (-(c * x ^ 2))) ^ α := by
      refine Real.rpow_le_rpow (hW.density_pos x).le ?_ hα.le
      rw [hW.density]; exact (hB _ _ hW).2.2 _
    refine k1.trans (le_of_eq ?_)
    rw [Real.mul_rpow hC.le (Real.exp_pos _).le, ← Real.exp_mul, pow_zero, one_mul]; congr 2; ring
  have ii {W : ℝ → ℝ} {r : PTwo ℝ} (hW : IsLoose W r) : Integrable fun x => lineDensity W x ^ α :=
    ib.mono' (mm hW).aestronglyMeasurable (.of_forall fun x => by rw [Real.norm_of_nonneg (bd hW x).1]; exact (bd hW x).2)
  have gap : Tendsto (fun i => ∫ x, |lineDensity (V i) x ^ α - lineDensity U x ^ α|) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (F := fun i x => |lineDensity (V i) x ^ α - lineDensity U x ^ α|) (f := fun _ => (0 : ℝ)) _
      (fun i => ((mm (h.conv.loose i)).sub (mm h.conv.limit)).abs.aestronglyMeasurable) ib (fun i => .of_forall fun x => ?_) (.of_forall fun x => ?_)
    · simpa only [integral_zero] using this
    · have b1 := bd (h.conv.loose i) x
      have b2 := bd h.conv.limit x
      rw [Real.norm_eq_abs, abs_abs, abs_le]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
    · have k := (((h.tendsto_density (tendsto_const_nhds (x := x))).rpow_const (p := α) (.inl (h.conv.limit.density_pos _).ne')).sub_const (lineDensity U x ^ α)).abs
      rwa [sub_self, abs_zero] at k
  have hp := h.conv.limit.potential
  have e (a b : EReal) : ∫ y in cell a b, lineDensity U y ^ α / lineDensity U y ∂p.meas = ∫ y in cell a b, lineDensity U y ^ α := by
    rw [hp.setIntegral_density (measurableSet_cell _ _)]
    congr 1; funext y; exact div_mul_cancel₀ _ (h.conv.limit.density_pos y).ne'
  have i0 : Integrable (fun y => lineDensity U y ^ α / lineDensity U y) p.meas := by
    rw [hp.integrable_density_iff]
    refine (ii h.conv.limit).congr (.of_forall fun y => (div_mul_cancel₀ _ (h.conv.limit.density_pos y).ne').symm)
  have k1 := (hp.continuousOn_setIntegral_cell i0 (u₀, v₀) h0).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hu.prodMk_nhds hv, huv⟩)
  simp only [Function.comp_def, e] at k1
  have k2 : Tendsto (fun i => ∫ y in cell (u i) (v i), (lineDensity (V i) y ^ α - lineDensity U y ^ α)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun i => (norm_integral_le_integral_norm _).trans ?_) gap
    exact setIntegral_le_integral ((ii (h.conv.loose i)).sub (ii h.conv.limit)).norm (.of_forall fun _ => norm_nonneg _)
  refine ((k2.add k1).congr' (.of_forall fun i => ?_)).trans (by rw [zero_add])
  rw [integral_sub (ii (h.conv.loose i)).integrableOn (ii h.conv.limit).integrableOn, sub_add_cancel]

end Conv₁

end SGF.LimitText
