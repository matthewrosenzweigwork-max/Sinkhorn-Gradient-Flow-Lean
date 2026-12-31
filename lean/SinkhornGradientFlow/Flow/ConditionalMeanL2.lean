module
public import SinkhornGradientFlow.Flow.Tracking
public import SinkhornGradientFlow.Plans.LaplaceConvergence
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment

/-! # `L²` continuity of the conditional means

(rowL2) of the manuscript (line 2792), in the form of the text, and joint continuity of one step of the population
iteration in the initial law and the target. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- weak convergence with a uniform Gaussian moment is convergence in `W₂` -/
theorem tendsto_of_weak_of_gaussian {νn : ℕ → PTwo V} {ν : PTwo V}
    (hν : Tendsto (fun n => (νn n : ProbabilityMeasure V)) atTop (𝓝 ν))
    (hmom : ∃ a > 0, ∃ C : ℝ≥0, ∀ n, ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂(νn n).meas ≤ C) :
    Tendsto νn atTop (𝓝 ν) := by
  obtain ⟨a, ha, C, hC⟩ := hmom
  have h0 : ∀ y : V, 0 ≤ Real.exp (a * ‖y‖ ^ 2) := fun y => (Real.exp_pos _).le
  have hG : ∀ n, Integrable (fun y => Real.exp (a * ‖y‖ ^ 2)) (νn n).meas := fun n =>
    ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)).2 ((hC n).trans_lt ENNReal.coe_lt_top)⟩
  have hC' : ∀ n, ∫ y, Real.exp (a * ‖y‖ ^ 2) ∂(νn n).meas ≤ C := fun n => by
    have h1 := hC n
    rw [← ofReal_integral_eq_lintegral_ofReal (hG n) (ae_of_all _ h0), ← ENNReal.ofReal_coe_nnreal] at h1
    exact (ENNReal.ofReal_le_ofReal_iff C.2).1 h1
  have h1 := tendsto_integral_of_sq_le hν hG hC' (φ := fun y => ‖y‖ ^ 2) (by fun_prop) (K := 2 / a ^ 2) (by positivity)
    fun y => by
      have h2 := Real.pow_div_factorial_le_exp (a * ‖y‖ ^ 2) (by positivity) 2
      rw [show ((2 : ℕ).factorial : ℝ) = 2 by norm_num [Nat.factorial], div_le_iff₀ two_pos] at h2
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
  refine (WassersteinSpace.tendsto_iff_tendsto_toProbabilityMeasure_and_lintegral (p := 2) ENNReal.ofNat_ne_top (0 : V)).2 ⟨hν, ?_⟩
  have e (q : PTwo V) : ∫⁻ y, edist (0 : V) y ^ (2 : ℝ≥0∞).toReal ∂((q : ProbabilityMeasure V) : Measure V) =
      ENNReal.ofReal (∫ y, ‖y‖ ^ 2 ∂q.meas) := by
    rw [ofReal_integral_eq_lintegral_ofReal (q.memLp_id.integrable_norm_pow two_ne_zero) (ae_of_all _ fun _ => sq_nonneg _)]
    refine lintegral_congr fun y => ?_
    rw [edist_zero_left, ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rfl
  simp only [e]
  exact ENNReal.tendsto_ofReal h1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- (rowL2) for targets converging in `W₂`, along any filter -/
theorem tendsto_eLpNorm_condMean {ι : Type*} {L : Filter ι} {εn : ι → Coeff} {ε : Coeff} {qn νn : ι → PTwo V} {q ν : PTwo V}
    (hε : Tendsto εn L (𝓝 ε)) (hν : Tendsto νn L (𝓝 ν)) {X : ι → Ω → V} {X₀ : Ω → V}
    (hX : ∀ i, HasLaw (X i) (qn i).meas P) (hX₀ : HasLaw X₀ q.meas P)
    (h : Tendsto (fun i => eLpNorm (fun w => X i w - X₀ w) 2 P) L (𝓝 0)) :
    Tendsto (fun i => eLpNorm (fun w => condMean (εn i) (qn i) (νn i) (X i w) - condMean ε q ν (X₀ w)) 2 P) L (𝓝 0) ∧
      Tendsto (fun i => eLpNorm (fun w => condMean (εn i) (qn i) (qn i) (X i w) - condMean ε q q (X₀ w)) 2 P) L (𝓝 0) := by
  have m (i : ι) : MemLp (X i) 2 P := (hX i).memLp (qn i).memLp_id
  have m₀ : MemLp X₀ 2 P := hX₀.memLp q.memLp_id
  have e (i : ι) : lawOf (m i).toLp = qn i :=
    PTwo.ext_meas ((lawOf_meas _).trans ((Measure.map_congr (m i).coeFn_toLp).trans (hX i).map_eq))
  have e₀ : lawOf m₀.toLp = q :=
    PTwo.ext_meas ((lawOf_meas _).trans ((Measure.map_congr m₀.coeFn_toLp).trans hX₀.map_eq))
  have dX : Tendsto (fun i => ‖m₀.toLp - (m i).toLp‖) L (𝓝 0) := by
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).congr fun i => ?_
    rw [norm_sub_rev, ← MemLp.toLp_sub, Lp.norm_toLp]; rfl
  choose π hπ Y Y' _ _ _ hY hY' hd using fun i => exists_isCoupling_norm_eq_dist ν (νn i)
  have dY : Tendsto (fun i => ‖Y i - Y' i‖) L (𝓝 0) := by
    simp only [hd]
    simpa using (tendsto_const_nhds (x := ν)).dist hν
  have h1 := tendsto_eLpNorm_condMean_sub (l₁ := fun _ => P) (l₂ := π) hε (X := fun _ => m₀.toLp) (X' := fun i => (m i).toLp)
    (fun _ => e₀) hY dX dY
  have h2 := tendsto_eLpNorm_condMean_sub (l₁ := fun _ => P) (l₂ := fun _ => P) hε (X := fun _ => m₀.toLp)
    (X' := fun i => (m i).toLp) (Y := fun _ => m₀.toLp) (Y' := fun i => (m i).toLp) (fun _ => e₀) (fun _ => e₀) dX dX
  refine ⟨h1.congr fun i => ?_, h2.congr fun i => ?_⟩
  · rw [e, hY', ← eLpNorm_neg]
    refine eLpNorm_congr_ae ?_
    filter_upwards [m₀.coeFn_toLp, (m i).coeFn_toLp] with w w1 w2
    rw [Pi.neg_apply, w1, w2, neg_sub]
  · rw [e, ← eLpNorm_neg]
    refine eLpNorm_congr_ae ?_
    filter_upwards [m₀.coeFn_toLp, (m i).coeFn_toLp] with w w1 w2
    rw [Pi.neg_apply, w1, w2, neg_sub]

/-- **(rowL2)**: under the hypotheses of Lemma 3.2, if the positions converge in `L²`, then so do both conditional means
at the positions. The hypothesis `q_n ⇀ q` of the lemma follows from the convergence of the positions. -/
theorem conditional_means_tendsto_L2 {εn : ℕ → Coeff} {ε : Coeff} {qn νn : ℕ → PTwo V} {q ν : PTwo V}
    (hε : Tendsto εn atTop (𝓝 ε)) (hν : Tendsto (fun n => (νn n : ProbabilityMeasure V)) atTop (𝓝 ν))
    (hmom : ∃ a > 0, ∃ C : ℝ≥0, ∀ n, ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂(νn n).meas ≤ C)
    {X : ℕ → Ω → V} {X₀ : Ω → V} (hX : ∀ n, HasLaw (X n) (qn n).meas P) (hX₀ : HasLaw X₀ q.meas P)
    (h : Tendsto (fun n => eLpNorm (fun w => X n w - X₀ w) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun w => condMean (εn n) (qn n) (νn n) (X n w) - condMean ε q ν (X₀ w)) 2 P) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun w => condMean (εn n) (qn n) (qn n) (X n w) - condMean ε q q (X₀ w)) 2 P) atTop (𝓝 0) :=
  tendsto_eLpNorm_condMean hε (tendsto_of_weak_of_gaussian hν hmom) hX hX₀ h

/-! ## Continuity of the population iteration -/

/-- one step of the iteration is continuous in the target and the law together -/
theorem continuous_step (ε : Coeff) (h : ℝ) : Continuous fun z : PTwo V × PTwo V => step ε z.1 h z.2 := by
  refine continuous_iff_continuousAt.2 fun z₀ => tendsto_iff_dist_tendsto_zero.2 ?_
  choose π hπ X X' _ _ _ hX hX' hd using fun z : PTwo V × PTwo V => exists_isCoupling_norm_eq_dist z₀.2 z.2
  choose π₂ hπ₂ Y Y' _ _ _ hY hY' hd' using fun z : PTwo V × PTwo V => exists_isCoupling_norm_eq_dist z₀.1 z.1
  have dX : Tendsto (fun z => ‖X z - X' z‖) (𝓝 z₀) (𝓝 0) := by
    simp only [hd]
    simpa using (tendsto_const_nhds (x := z₀.2)).dist (continuous_snd.tendsto z₀)
  have dY : Tendsto (fun z => ‖Y z - Y' z‖) (𝓝 z₀) (𝓝 0) := by
    simp only [hd']
    simpa using (tendsto_const_nhds (x := z₀.1)).dist (continuous_fst.tendsto z₀)
  have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_eLpNorm_condMean_sub (l₁ := π) (l₂ := π₂) (tendsto_const_nhds (x := ε) (f := 𝓝 z₀)) hX hY dX dY)
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_eLpNorm_condMean_sub (l₁ := π) (l₂ := π) (tendsto_const_nhds (x := ε) (f := 𝓝 z₀)) hX hX dX dX)
  have hlim := dX.add ((h1.add h2).const_mul |h|)
  simp only [ENNReal.toReal_zero, add_zero, mul_zero] at hlim
  refine squeeze_zero (fun _ => dist_nonneg) (fun z => ?_) hlim
  have n1 : ‖condMeanLp ε z₀.1 (X z) - condMeanLp ε z.1 (X' z)‖ =
      (eLpNorm (fun w => condMean ε z₀.2 z₀.1 (X z w) - condMean ε (lawOf (X' z)) (lawOf (Y' z)) (X' z w)) 2 (π z)).toReal := by
    rw [Lp.norm_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (condMeanLp ε z₀.1 (X z)) (condMeanLp ε z.1 (X' z)), coeFn_condMeanLp ε z₀.1 (X z),
      coeFn_condMeanLp ε z.1 (X' z)] with w w1 w2 w3
    rw [w1, Pi.sub_apply, w2, w3, hX, hY']
  have n2 : ‖condMeanLp ε (lawOf (X z)) (X z) - condMeanLp ε (lawOf (X' z)) (X' z)‖ =
      (eLpNorm (fun w => condMean ε z₀.2 z₀.2 (X z w) - condMean ε (lawOf (X' z)) (lawOf (X' z)) (X' z w)) 2 (π z)).toReal := by
    rw [Lp.norm_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (condMeanLp ε (lawOf (X z)) (X z)) (condMeanLp ε (lawOf (X' z)) (X' z)),
      coeFn_condMeanLp ε (lawOf (X z)) (X z), coeFn_condMeanLp ε (lawOf (X' z)) (X' z)] with w w1 w2 w3
    rw [w1, Pi.sub_apply, w2, w3, hX]
  have e : dist (step ε z.1 h z.2) (step ε z₀.1 h z₀.2) ≤
      ‖(X' z + h • drift ε z.1 (X' z)) - (X z + h • drift ε z₀.1 (X z))‖ := by
    have := dist_lawOf_le (X' z + h • drift ε z.1 (X' z)) (X z + h • drift ε z₀.1 (X z))
    rwa [lawOf_add_smul_drift, lawOf_add_smul_drift, hX, hX'] at this
  refine e.trans ?_
  have e2 : (X' z + h • drift ε z.1 (X' z)) - (X z + h • drift ε z₀.1 (X z)) = -(X z - X' z) +
      h • (-(condMeanLp ε z₀.1 (X z) - condMeanLp ε z.1 (X' z)) +
        (condMeanLp ε (lawOf (X z)) (X z) - condMeanLp ε (lawOf (X' z)) (X' z))) := by
    rw [drift, drift]; module
  rw [e2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_smul, Real.norm_eq_abs]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (abs_nonneg h))
  rw [norm_neg, n1, n2]; rfl

/-- a fixed number of steps of the iteration is continuous in the target and the initial law together -/
theorem continuous_iterate (ε : Coeff) (h : ℕ → ℝ) (k : ℕ) :
    Continuous fun z : PTwo V × PTwo V => iterate ε z.1 h z.2 k := by
  induction k with
  | zero => exact continuous_snd
  | succ k ih => exact (continuous_step ε (h k)).comp (continuous_fst.prodMk ih)

end SGF
