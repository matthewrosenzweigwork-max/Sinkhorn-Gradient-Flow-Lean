module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
import SinkhornGradientFlow.Ranks.QuantileMap
import SinkhornGradientFlow.Ranks.Expansion
import SinkhornGradientFlow.Flow.CharacteristicFlow
import SinkhornGradientFlow.Flow.Field

/-! Lemma 6.1 of the manuscript (`sc:ranks-atom`, lines 8045–8135). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- the quantile function of `r₀` is constant on the interval of ranks if no gap can persist -/
theorem rank_conclusion {s r₀ : PTwo ℝ} {x : ℝ} (hx : 0 < s.meas {x})
    (h : ∀ u ∈ Ioo (s.meas.real (Iio x)) (s.meas.real (Iic x)), ∀ v ∈ Ioo (s.meas.real (Iio x)) (s.meas.real (Iic x)),
      ¬ r₀.meas.quantile u < r₀.meas.quantile v) :
    (∃ c, ∀ u ∈ Ioo (s.meas.real (Iio x)) (s.meas.real (Iic x)), r₀.meas.quantile u = c) ∧ s.meas {x} ≤ ⨆ y, r₀.meas {y} := by
  have hne : s.meas.real (Iio x) < s.meas.real (Iic x) := by
    rw [← Iio_union_right, measureReal_union (by simp) (measurableSet_singleton x)]
    have : 0 < s.meas.real {x} := ENNReal.toReal_pos hx.ne' (measure_ne_top _ _)
    linarith
  obtain ⟨w, hw⟩ := nonempty_Ioo.2 hne
  have hc : ∀ u ∈ Ioo (s.meas.real (Iio x)) (s.meas.real (Iic x)), r₀.meas.quantile u = r₀.meas.quantile w :=
    fun u hu => le_antisymm (not_lt.1 (h w hw u hu)) (not_lt.1 (h u hu w hw))
  exact ⟨⟨_, hc⟩, (mass_le_of_quantile_const hc).trans (le_iSup (fun y => r₀.meas {y}) _)⟩

/-- **Lemma 6.1** -/
theorem rank_atom (ε : Coeff) {ν : PTwo ℝ} (hν : HasGaussianMoment ν.meas) {s : PTwo ℝ} {x : ℝ}
    (hx : 0 < s.meas {x}) (hV : 0 < deriv (velocity ε s ν) x) :
    let Conclusion (r₀ : PTwo ℝ) : Prop :=
      (∃ c, ∀ u ∈ Ioo (s.meas.real (Iio x)) (s.meas.real (Iic x)), r₀.meas.quantile u = c) ∧
        s.meas {x} ≤ ⨆ y, r₀.meas {y}
    (∀ r : ℝ → PTwo ℝ, IsFlow (fun _ => ε) ν r →
      Tendsto (fun t => (r t : ProbabilityMeasure ℝ)) atTop (𝓝 s) → Conclusion (r 0)) ∧
    ∀ (h : ℝ) (r : ℕ → PTwo ℝ), 0 < h → (∀ k, r (k + 1) = step ε ν h (r k)) →
      (∀ k, StrictMonoOn (fun y => y + h * velocity ε (r k) ν y) (r k).meas.support) →
      Tendsto (fun k => (r k : ProbabilityMeasure ℝ)) atTop (𝓝 s) → Conclusion (r 0) := by
  have hJ {u : ℝ} (hu : u ∈ Ioo (s.meas.real (Iio x)) (s.meas.real (Iic x))) : u ∈ Ioo (0 : ℝ) 1 :=
    ⟨measureReal_nonneg.trans_lt hu.1, hu.2.trans_le measureReal_le_one⟩
  refine ⟨fun r hr hlim => rank_conclusion hx fun u hu v hv hlt => ?_, fun h r hh hstep hmono hlim => rank_conclusion hx fun u hu v hv hlt => ?_⟩
  · -- continuous time
    obtain ⟨κ, hκ, δ, hδ, hexp⟩ := exists_eventually_le_deriv_velocity ε hν hV hlim
    obtain ⟨-, Φ, h0, h1, -, -, h4, -, h5, -, h6, -⟩ := characteristic_flow.{0} continuous_const hν hr
    have hsm {t : ℝ} (ht : 0 ≤ t) : StrictMono (Φ t) := by
      refine strictMono_of_deriv_pos fun y => ?_
      have := h5 t ht y
      have e : (fderiv ℝ (Φ t) y).det = fderiv ℝ (Φ t) y 1 := LinearMap.det_ring _
      rw [← fderiv_apply_one_eq_deriv, ← e, this]
      exact Real.exp_pos _
    have hq {t w : ℝ} (ht : 0 ≤ t) (hw : w ∈ Ioo (0 : ℝ) 1) : (r t).meas.quantile w = Φ t ((r 0).meas.quantile w) := by
      rw [h6 t ht]
      exact quantile_map_of_monotoneOn (h4 t ht).1.continuous ((hsm ht).monotone.monotoneOn _) hw
    set a := (r 0).meas.quantile u
    set b := (r 0).meas.quantile v
    have ha := tendsto_quantile_atom hlim hu
    have hb := tendsto_quantile_atom hlim hv
    have hI : Icc (x - δ) (x + δ) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
    obtain ⟨T, hT⟩ := eventually_atTop.1 ((hexp.and ((ha.eventually hI).and (hb.eventually hI))).and (eventually_ge_atTop (0 : ℝ)))
    have hT0 : 0 ≤ T := (hT T le_rfl).2
    have hmonoD : MonotoneOn (fun t => Φ t b - Φ t a) (Ici T) := by
      have hd {t : ℝ} (ht : T ≤ t) := (h1 t (hT0.trans ht) b).fun_sub (h1 t (hT0.trans ht) a)
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T) (fun t ht => ((hd ht).mono (Ici_subset_Ici.2 hT0)).continuousWithinAt)
        (fun t ht => (hd (interior_subset ht)).mono (interior_subset.trans (Ici_subset_Ici.2 hT0))) fun t ht => ?_
      obtain ⟨⟨e1, e2, e3⟩, e4⟩ := hT t (interior_subset ht)
      rw [hq e4 (hJ hu)] at e2
      rw [hq e4 (hJ hv)] at e3
      have hab := (hsm e4).monotone hlt.le
      have := sub_le_velocity_sub ε hν e1 e2 e3 hab
      exact (mul_nonneg hκ.le (sub_nonneg.2 hab)).trans this
    have hlim0 : Tendsto (fun t => Φ t b - Φ t a) atTop (𝓝 0) := by
      have := hb.sub ha
      rw [sub_self] at this
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [hq ht (hJ hu), hq ht (hJ hv)]
    have hpos : 0 < Φ T b - Φ T a := sub_pos.2 (hsm hT0 hlt)
    have := ge_of_tendsto hlim0 (eventually_atTop.2 ⟨T, fun t ht => hmonoD (mem_Ici.2 le_rfl) ht ht⟩)
    linarith
  · -- discrete time
    obtain ⟨κ, hκ, δ, hδ, hexp⟩ := exists_eventually_le_deriv_velocity ε hν hV hlim
    have hcont (k : ℕ) : Continuous fun y => y + h * velocity ε (r k) ν y :=
      continuous_id.add ((differentiable_velocity ε (r k) hν).continuous.const_mul h)
    have hq (k : ℕ) {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) : (r (k + 1)).meas.quantile w =
        (r k).meas.quantile w + h * velocity ε (r k) ν ((r k).meas.quantile w) := by
      rw [hstep k, step_meas]
      exact quantile_map_of_monotoneOn (hcont k) (hmono k).monotoneOn hw
    have hord (k : ℕ) : (r k).meas.quantile u < (r k).meas.quantile v := by
      induction k with
      | zero => exact hlt
      | succ k ih =>
        rw [hq k (hJ hu), hq k (hJ hv)]
        exact hmono k (quantile_mem_support _ (hJ hu)) (quantile_mem_support _ (hJ hv)) ih
    have ha := tendsto_quantile_atom hlim hu
    have hb := tendsto_quantile_atom hlim hv
    have hI : Icc (x - δ) (x + δ) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hexp.and ((ha.eventually hI).and (hb.eventually hI)))
    have hmonoD (k : ℕ) (hk : K ≤ k) : (r K).meas.quantile v - (r K).meas.quantile u ≤ (r k).meas.quantile v - (r k).meas.quantile u := by
      induction k, hk using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih =>
        obtain ⟨e1, e2, e3⟩ := hK k hk
        have := sub_le_velocity_sub ε hν e1 e2 e3 (hord k).le
        have h2 : 0 ≤ κ * ((r k).meas.quantile v - (r k).meas.quantile u) := mul_nonneg hκ.le (sub_nonneg.2 (hord k).le)
        have h3 := mul_nonneg hh.le (h2.trans this)
        rw [hq k (hJ hu), hq k (hJ hv)]
        linarith
    have hlim0 := hb.sub ha
    rw [sub_self] at hlim0
    have := ge_of_tendsto hlim0 (eventually_atTop.2 ⟨K, hmonoD⟩)
    linarith [hord K]

end SGF
