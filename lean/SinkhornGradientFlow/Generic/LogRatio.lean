module
public import SinkhornGradientFlow.DefsB.Rest1
import SinkhornGradientFlow.Flow.ConditionalMeanL2
import SinkhornGradientFlow.Functional.Moments

/-! # Small log ratios

Used in the proofs of Theorems 2.6 and 2.7 (l. 7381–7395, 7640–7650): a target whose log ratio to `b` is small with two derivatives stays in
the curvature class of `b`, up to the error, and is close to `b` in `W₂`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {p b : PTwo V} {U v : V → ℝ} {m L δ : ℝ}

/-- a law with density `c e^{-U}` has potential `U` -/
theorem hasPotential_of_density {c : ℝ} (hc : 0 < c) (hU : Measurable U)
    (h : p.meas = volume.withDensity fun x => ENNReal.ofReal (c * Real.exp (-U x))) : HasPotential p U := by
  have h1 : ∫⁻ x, ENNReal.ofReal (c * Real.exp (-U x)) = 1 := by
    have : p.meas univ = 1 := measure_univ
    rwa [h, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at this
  have h2 : c * ∫ x, Real.exp (-U x) = 1 := by
    rw [← integral_const_mul, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => by positivity) (by fun_prop), h1, ENNReal.toReal_one]
  have h3 : (∫ x, Real.exp (-U x)) = c⁻¹ := by field_simp; linarith
  rw [HasPotential, h, Measure.tilted]
  refine withDensity_congr_ae (ae_of_all _ fun x => ?_)
  beta_reduce
  rw [h3, div_inv_eq_mul, mul_comm]

theorem HasPotential.density (hU : HasPotential p U) : 0 < ∫ x, Real.exp (-U x) ∧
    p.meas = volume.withDensity fun x => ENNReal.ofReal ((∫ x, Real.exp (-U x))⁻¹ * Real.exp (-U x)) := by
  have h1 : Integrable fun x => Real.exp (-U x) := by
    by_contra h
    have h2 : p.meas = 0 := by rw [hU]; exact tilted_of_not_integrable h
    have : p.meas univ = 1 := measure_univ
    simp [h2] at this
  refine ⟨integral_exp_pos h1, ?_⟩
  rw [hU, Measure.tilted]
  refine withDensity_congr_ae (ae_of_all _ fun x => ?_)
  beta_reduce
  rw [div_eq_inv_mul]

theorem HasLogRatio.hasPotential (h : HasLogRatio p b v) (hU : HasPotential b U) (hUm : Measurable U) : HasPotential p fun x => U x - v x := by
  obtain ⟨hZ, hd⟩ := hU.density
  have hv := h.1.continuous.measurable
  refine hasPotential_of_density (inv_pos.2 hZ) (by fun_prop) ?_
  rw [h.2, hd, ← withDensity_mul₀ (by fun_prop) (by fun_prop)]
  refine withDensity_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
  congr 3; ring

theorem abs_iteratedFDeriv_two_le {v : V → ℝ} {x : V} (h : ‖iteratedFDeriv ℝ 2 v x‖ ≤ δ) (w : V) : |iteratedFDeriv ℝ 2 v x ![w, w]| ≤ δ * ‖w‖ ^ 2 := by
  refine ((iteratedFDeriv ℝ 2 v x).le_opNorm ![w, w]).trans ?_
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← sq]
  gcongr

theorem hessian_sub (hU : ContDiff ℝ 2 U) (hv : ContDiff ℝ 2 v) (x w : V) :
    iteratedFDeriv ℝ 2 (fun x => U x - v x) x ![w, w] = iteratedFDeriv ℝ 2 U x ![w, w] - iteratedFDeriv ℝ 2 v x ![w, w] :=
  congrArg (fun F => F ![w, w]) (iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := 2) (x := x) hU.contDiffAt hv.contDiffAt)

theorem HessianGE.sub_small (hU : ContDiff ℝ 2 U) (hv : ContDiff ℝ 2 v) (h : HessianGE m U) (hd : ∀ x, ‖iteratedFDeriv ℝ 2 v x‖ ≤ δ) :
    HessianGE (m - δ) fun x => U x - v x := fun x w => by
  rw [hessian_sub hU hv, sub_mul]
  linarith [h x w, le_abs_self (iteratedFDeriv ℝ 2 v x ![w, w]), abs_iteratedFDeriv_two_le (hd x) w]

theorem HessianLE.sub_small (hU : ContDiff ℝ 2 U) (hv : ContDiff ℝ 2 v) (h : HessianLE L U) (hd : ∀ x, ‖iteratedFDeriv ℝ 2 v x‖ ≤ δ) :
    HessianLE (L + δ) fun x => U x - v x := fun x w => by
  rw [hessian_sub hU hv, add_mul]
  linarith [h x w, neg_abs_le (iteratedFDeriv ℝ 2 v x ![w, w]), abs_iteratedFDeriv_two_le (hd x) w]

/-- the curvature margins lose at most the size of `D²v` -/
theorem HasLogRatio.mem_targetClass (h : HasLogRatio p b v) (hb : b ∈ targetClass ⊤ m L) (hd : ∀ x, ‖iteratedFDeriv ℝ 2 v x‖ ≤ δ) :
    p ∈ targetClass ⊤ (m - δ) (L + δ) := by
  obtain ⟨U, hU, h1, h2, h3⟩ := hb
  have hU2 : ContDiff ℝ 2 U := hU.of_le (by simp)
  have hv2 : ContDiff ℝ 2 v := h.1.of_le (by simp)
  exact ⟨fun x => U x - v x, hU.sub h.1, h1.sub_small hU2 hv2 hd, h2.sub_small hU2 hv2 hd, h.hasPotential h3 hU.continuous.measurable⟩

theorem targetClass_mono {m' L' : ℝ} (h : p ∈ targetClass ⊤ m L) (hm : m' ≤ m) (hL : L ≤ L') : p ∈ targetClass ⊤ m' L' := by
  obtain ⟨U, hU, h1, h2, h3⟩ := h
  exact ⟨U, hU, fun x v => (by gcongr : m' * ‖v‖ ^ 2 ≤ m * ‖v‖ ^ 2).trans (h1 x v), fun x v => (h2 x v).trans (by gcongr), h3⟩

/-- a bounded log ratio keeps the Gaussian moments -/
theorem HasLogRatio.hasGaussianMoment (h : HasLogRatio p b v) (hb : HasGaussianMoment b.meas) {C : ℝ} (hv : ∀ x, ‖iteratedFDeriv ℝ 0 v x‖ ≤ C) :
    HasGaussianMoment p.meas := by
  obtain ⟨a, ha, hi⟩ := hb
  have hc := h.1.continuous
  refine ⟨a, ha, ?_⟩
  rw [h.2, integrable_withDensity_iff_integrable_smul' (by fun_prop) (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine (hi.const_mul (Real.exp C)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x => ?_)
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, Real.norm_of_nonneg (by positivity)]
  gcongr
  have := hv x
  rw [norm_iteratedFDeriv_zero] at this
  exact (le_abs_self _).trans this

/-- **uniformly small log ratios give `W₂` convergence** (domination) -/
theorem tendsto_of_logRatio {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {P : ι → PTwo V} {w : ι → V → ℝ} (hb : HasGaussianMoment b.meas)
    (h : ∀ᶠ i in l, HasLogRatio (P i) b (w i)) (hw : ∀ δ > 0, ∀ᶠ i in l, ∀ x, |w i x| ≤ δ) : Tendsto P l (𝓝 b) := by
  classical
  refine tendsto_iff_seq_tendsto.2 fun σ hσ => ?_
  have h1 : ∀ᶠ n in atTop, HasLogRatio (P (σ n)) b (w (σ n)) ∧ ∀ x, |w (σ n) x| ≤ 1 := (hσ.eventually h).and (hσ.eventually (hw 1 one_pos))
  -- change finitely many terms
  let P' : ℕ → PTwo V := fun n => if HasLogRatio (P (σ n)) b (w (σ n)) ∧ ∀ x, |w (σ n) x| ≤ 1 then P (σ n) else b
  have hP' : ∀ᶠ n in atTop, P' n = P (σ n) := h1.mono fun n h => ite_eq_left h
  refine Tendsto.congr' hP' (tendsto_of_weak_of_gaussian ?_ ?_)
  · refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun φ => ?_
    refine Metric.tendsto_atTop.2 fun δ hδ => ?_
    set B := ‖φ‖ + 1
    have hB : 0 < B := by positivity
    obtain ⟨η, hη, hη1⟩ : ∃ η > 0, ∀ t : ℝ, |t| ≤ η → |Real.exp t - 1| < δ / B := by
      have := Real.continuous_exp.tendsto 0
      rw [Real.exp_zero, Metric.tendsto_nhds_nhds] at this
      obtain ⟨η, hη, h2⟩ := this (δ / B) (by positivity)
      refine ⟨η / 2, by positivity, fun t ht => ?_⟩
      exact h2 (by rw [Real.dist_eq, sub_zero]; linarith)
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hP'.and (h1.and (hσ.eventually (hw η hη))))
    refine ⟨n₀, fun n hn => ?_⟩
    obtain ⟨e, ⟨h2, -⟩, h3⟩ := hn₀ n hn
    have cw := h2.1.continuous
    have hi : Integrable (fun x => Real.exp (w (σ n) x) * φ x) b.meas := by
      refine Integrable.of_bound (by fun_prop) (Real.exp η * ‖φ‖) (ae_of_all _ fun x => ?_)
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul (Real.exp_le_exp.2 (abs_le.1 (h3 x)).2) (φ.norm_coe_le_norm x) (norm_nonneg _) (Real.exp_pos _).le
    have e2 : ∫ x, φ x ∂((P' n : ProbabilityMeasure V) : Measure V) = ∫ x, Real.exp (w (σ n) x) * φ x ∂b.meas := by
      rw [e]
      change ∫ x, φ x ∂(P (σ n)).meas = _
      rw [h2.2, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
    rw [e2, Real.dist_eq, ← integral_sub hi (φ.integrable _)]
    have h4 : ∀ x, ‖Real.exp (w (σ n) x) * φ x - φ x‖ ≤ δ / B * ‖φ‖ := fun x => by
      rw [show Real.exp (w (σ n) x) * φ x - φ x = (Real.exp (w (σ n) x) - 1) * φ x by ring, norm_mul]
      exact mul_le_mul (hη1 _ (h3 x)).le (φ.norm_coe_le_norm x) (norm_nonneg _) (by positivity)
    have h5 := norm_integral_le_of_norm_le_const (μ := b.meas) (ae_of_all _ h4)
    rw [probReal_univ, mul_one] at h5
    refine h5.trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ hB]
    nlinarith [norm_nonneg φ]
  · obtain ⟨a, ha, hi⟩ := hb
    refine ⟨a, ha, (ENNReal.ofReal (Real.exp 1) * ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂b.meas).toNNReal, fun n => ?_⟩
    rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hi.lintegral_lt_top.ne)]
    by_cases hn : HasLogRatio (P (σ n)) b (w (σ n)) ∧ ∀ x, |w (σ n) x| ≤ 1
    · have := hn.1.1.continuous
      rw [show P' n = P (σ n) from ite_eq_left hn, hn.1.2, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_mono fun x => ?_
      simp only [Pi.mul_apply]
      gcongr
      exact (abs_le.1 (hn.2 x)).2
    · rw [show P' n = b from ite_eq_right hn]
      exact le_mul_of_one_le_left bot_le (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp zero_le_one))

end SGF
