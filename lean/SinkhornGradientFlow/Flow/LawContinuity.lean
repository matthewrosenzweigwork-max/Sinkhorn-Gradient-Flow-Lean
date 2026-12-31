module
public import SinkhornGradientFlow.Dense.Class
public import SinkhornGradientFlow.Flow.MollifyClass
import SinkhornGradientFlow.Flow.ConditionalMeanL2
import SinkhornGradientFlow.Generic.LogRatio
import SinkhornGradientFlow.Strict.TargetBounds

/-! # The law depends continuously on the potential

Manuscript, l. 10319–10321: the map taking a potential to its probability measure is continuous into `W₂` by Gaussian domination. The version of
`Dense.tendsto_of_local` for potentials with a common quadratic lower bound, hence for the classes `C^k`, `2 ≤ k ≤ ∞`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.Dense
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m L : ℝ}

/-- the expectation of a bounded function with respect to the law of a potential -/
theorem integral_of_density {q : PTwo V} {W : V → ℝ} (hW : Continuous W) (hq : HasPotential q W) (φ : V → ℝ) :
    ∫ x, φ x ∂q.meas = (∫ x, Real.exp (-W x))⁻¹ * ∫ x, Real.exp (-W x) * φ x := by
  obtain ⟨hW0, hq⟩ := hq.density
  rw [hq, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun x => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (mul_pos (inv_pos.2 hW0) (Real.exp_pos (-W x))).le, smul_eq_mul]; ring

/-- **Gaussian domination**: pointwise convergence of potentials with a common quadratic lower bound gives convergence of the laws in `W₂` -/
theorem tendsto_of_growth {Uj : ℕ → V → ℝ} {U : V → ℝ} (cj : ∀ j, Continuous (Uj j)) (cU : Continuous U) {a K : ℝ} (ha : 0 < a)
    (hgr : ∀ᶠ j in atTop, ∀ x, a * ‖x‖ ^ 2 - K ≤ Uj j x) (hpt : ∀ x, Tendsto (fun j => Uj j x) atTop (𝓝 (U x)))
    {pj : ℕ → PTwo V} {p : PTwo V} (hpj : ∀ j, HasPotential (pj j) (Uj j)) (hp : HasPotential p U) : Tendsto pj atTop (𝓝 p) := by
  have hgrow : ∀ᶠ j in atTop, ∀ x, Real.exp (-Uj j x) ≤ Real.exp K * Real.exp (-a * ‖x‖ ^ 2) := hgr.mono fun j hj x => by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [hj x])
  have hdom : ∀ {c : ℝ}, 0 < c → Integrable fun x : V => Real.exp (-c * ‖x‖ ^ 2) := fun hc => integrable_exp_neg_mul_sq_norm hc
  have h5 (φ : BoundedContinuousFunction V ℝ) : Tendsto (fun j => ∫ x, Real.exp (-Uj j x) * φ x) atTop (𝓝 (∫ x, Real.exp (-U x) * φ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => Real.exp K * Real.exp (-a * ‖x‖ ^ 2) * ‖φ‖) (.of_forall fun j => ?_) ?_
      (((hdom ha).const_mul _).mul_const _) (ae_of_all _ fun x => ?_)
    · have := cj j; fun_prop
    · filter_upwards [hgrow] with j hj
      refine ae_of_all _ fun x => ?_
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul (hj x) (φ.norm_coe_le_norm x) (norm_nonneg _) (by positivity)
    · exact ((Real.continuous_exp.tendsto _).comp (hpt x).neg).mul_const _
  have hZ : Tendsto (fun j => ∫ x, Real.exp (-Uj j x)) atTop (𝓝 (∫ x, Real.exp (-U x))) := by simpa using h5 (BoundedContinuousFunction.const V 1)
  have hZ0 := hp.density.1
  set Z := ∫ x, Real.exp (-U x) with hZd
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 (hgrow.and (hZ.eventually (lt_mem_nhds (half_lt_self hZ0))))
  refine (tendsto_add_atTop_iff_nat j₀).1 (tendsto_of_weak_of_gaussian ?_ ?_)
  · refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun φ => ?_
    change Tendsto (fun n => ∫ x, φ x ∂(pj (n + j₀)).meas) atTop (𝓝 (∫ x, φ x ∂p.meas))
    rw [integral_of_density cU hp]
    simp_rw [fun j => integral_of_density (cj j) (hpj j)]
    exact ((hZ.inv₀ hZ0.ne').mul (h5 φ)).comp (tendsto_add_atTop_nat j₀)
  · set B := ∫ x : V, Real.exp (-(a / 2) * ‖x‖ ^ 2) with hB
    refine ⟨a / 2, by positivity, ((Z / 2)⁻¹ * Real.exp K * B).toNNReal, fun j => ?_⟩
    obtain ⟨h2, h3⟩ := hj₀ (j + j₀) (Nat.le_add_left _ _)
    have c1 := cj (j + j₀)
    have hZ2 := (hpj (j + j₀)).density.1
    rw [(hpj (j + j₀)).density.2, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    have h4 : ∀ x : V, (((fun x => ENNReal.ofReal ((∫ x, Real.exp (-Uj (j + j₀) x))⁻¹ * Real.exp (-Uj (j + j₀) x))) * fun y => ENNReal.ofReal (Real.exp (a / 2 * ‖y‖ ^ 2)) : V → ℝ≥0∞)) x ≤
        ENNReal.ofReal ((Z / 2)⁻¹ * Real.exp K * Real.exp (-(a / 2) * ‖x‖ ^ 2)) := fun x => by
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h5 : Real.exp (-a * ‖x‖ ^ 2) * Real.exp (a / 2 * ‖x‖ ^ 2) = Real.exp (-(a / 2) * ‖x‖ ^ 2) := by rw [← Real.exp_add]; congr 1; ring
      calc _ ≤ (Z / 2)⁻¹ * (Real.exp K * Real.exp (-a * ‖x‖ ^ 2)) * Real.exp (a / 2 * ‖x‖ ^ 2) := by
            gcongr
            exact h2 x
        _ = (Z / 2)⁻¹ * Real.exp K * (Real.exp (-a * ‖x‖ ^ 2) * Real.exp (a / 2 * ‖x‖ ^ 2)) := by ring
        _ = _ := by rw [h5]
    refine (lintegral_mono h4).trans (le_of_eq ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal ((hdom (by positivity)).const_mul _) (ae_of_all _ fun x => by positivity), integral_const_mul]
    rfl

/-- **l. 10319–10321** for `C²` potentials with `D²U ≥ m > 0`: local uniform convergence of the potentials gives convergence of the laws in `W₂` -/
theorem tendsto_law_of_local (hm : 0 < m) {Uj : ℕ → V → ℝ} {U : V → ℝ} (cj : ∀ j, ContDiff ℝ 2 (Uj j)) (hj : ∀ j, HessianGE m (Uj j)) (cU : Continuous U)
    (h : TendstoLocallyUniformly Uj U atTop) {pj : ℕ → PTwo V} {p : PTwo V} (hpj : ∀ j, HasPotential (pj j) (Uj j)) (hp : HasPotential p U) :
    Tendsto pj atTop (𝓝 p) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : V) 1).exists_bound_of_continuousOn cU.continuousOn
  refine tendsto_of_growth (fun j => (cj j).continuous) cU (a := m / 4) (K := (M + 1) + (2 * (M + 1) + m) ^ 2 / m) (by positivity) ?_ (fun x => h.tendsto_at x) hpj hp
  have h2 := Metric.tendstoUniformlyOn_iff.1 ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall (0 : V) 1)).1
    (h.tendstoLocallyUniformlyOn (s := Metric.closedBall 0 1))) 1 one_pos
  filter_upwards [h2] with j h3
  refine growth_of_ball (cj j) (hj j) hm fun x hx => ?_
  have h4 := h3 x (mem_closedBall_zero_iff.2 hx)
  have h5 := hM x (mem_closedBall_zero_iff.2 hx)
  rw [Real.dist_eq] at h4
  rw [Real.norm_eq_abs] at h5
  have := abs_sub_abs_le_abs_sub (Uj j x) (U x)
  rw [abs_sub_comm] at this
  linarith

end SGF
