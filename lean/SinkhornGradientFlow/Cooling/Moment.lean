module
public import SinkhornGradientFlow.Cooling.Coefficient
public import SinkhornGradientFlow.Flow.Duhamel
public import SinkhornGradientFlow.Flow.Orbit

/-! # The Duhamel formula and the Gaussian moment for a coefficient with jumps (l. 10485–10498) -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.CoolStart
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- averages with exponential weights of an integrable curve stay in a closed convex set containing zero -/
theorem exp_average_mem_of_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {K : Set E}
    (hK : Convex ℝ K) (hc : IsClosed K) (h0 : (0 : E) ∈ K) {B : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hB : IntegrableOn (fun s => Real.exp s • B s) (Ioc 0 t)) (hBK : ∀ s ∈ Icc 0 t, B s ∈ K) :
    Real.exp (-t) • ∫ s in (0 : ℝ)..t, Real.exp s • B s ∈ K := by
  rcases ht.eq_or_lt with rfl | ht0
  · simpa using h0
  let w : ℝ → ℝ≥0 := fun s => (Real.exp s).toNNReal
  have hw : Measurable w := Real.measurable_exp.real_toNNReal
  have hws (s : ℝ) (x : E) : w s • x = Real.exp s • x := by
    rw [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_pos s).le]
  set μ := (volume.restrict (Ioc 0 t)).withDensity fun s => (w s : ℝ≥0∞) with hμ
  have hexp : IntegrableOn Real.exp (Ioc 0 t) :=
    (Real.continuous_exp.integrableOn_Icc (a := 0) (b := t)).mono_set Ioc_subset_Icc_self
  have hfin : IsFiniteMeasure μ := by
    refine isFiniteMeasure_withDensity ?_
    have := hexp.2
    rw [hasFiniteIntegral_iff_eNorm] at this
    refine (lt_of_le_of_lt (lintegral_mono fun s => ?_) this).ne
    rw [Real.eNorm_eq_ofReal (Real.exp_pos s).le]
    exact le_rfl
  have hmass : μ.real univ = Real.exp t - 1 := by
    have h1 := integral_withDensity_eq_integral_smul (μ := volume.restrict (Ioc 0 t)) hw (fun _ => (1 : ℝ))
    rw [integral_const, smul_eq_mul, mul_one] at h1
    have h2 : ∀ s, w s • (1 : ℝ) = Real.exp s := fun s => by
      rw [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_pos s).le, smul_eq_mul, mul_one]
    simp only [h2] at h1
    rw [hμ, h1, ← intervalIntegral.integral_of_le ht, integral_exp, Real.exp_zero]
  have hm0 : 0 < Real.exp t - 1 := by linarith [Real.add_one_lt_exp ht0.ne']
  have hne : NeZero μ := ⟨fun h => by rw [h] at hmass; simp at hmass; linarith⟩
  have hmem := hK.average_mem (μ := μ) hc (f := B) ?_ ?_
  · rw [average_eq, hmass, hμ, integral_withDensity_eq_integral_smul hw] at hmem
    simp only [hws] at hmem
    have h2 := hK.smul_mem_of_zero_mem h0 hmem (t := 1 - Real.exp (-t))
      ⟨by linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 ht)], by linarith [Real.exp_pos (-t)]⟩
    rw [smul_smul] at h2
    have e : (1 - Real.exp (-t)) * (Real.exp t - 1)⁻¹ = Real.exp (-t) := by
      rw [← div_eq_mul_inv, div_eq_iff hm0.ne', mul_sub, ← Real.exp_add]; simp
    rw [e] at h2
    rw [intervalIntegral.integral_of_le ht]
    exact h2
  · refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hBK s ⟨hs.1.le, hs.2⟩
  · rw [hμ, integrable_withDensity_iff_integrable_smul hw]
    simp only [hws]
    exact hB

variable {p : PTwo V} {e : ℝ → Coeff} {X : ℝ → Lp V 2 P}

/-- the Duhamel formula with the weight `e^s` -/
theorem duhamel_exp (he : AntitoneOn (fun t => (e t).1) (Ici 0)) (hX : IsCharacteristicCurve e p X) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => Real.exp s • (X s + drift (e s) p (X s))) volume 0 t ∧
      ∫ s in (0 : ℝ)..t, Real.exp s • (X s + drift (e s) p (X s)) = Real.exp t • X t - X 0 := by
  have hXc : ContinuousOn X (Icc 0 t) := hX.continuousOn.mono Icc_subset_Ici_self
  have hi : IntervalIntegrable (fun s => Real.exp s • (X s + drift (e s) p (X s))) volume 0 t :=
    ((ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le ht])).add
      (intervalIntegrable_drift he p hX.continuousOn le_rfl ht)).continuousOn_smul Real.continuous_exp.continuousOn
  refine ⟨hi, ?_⟩
  have h := integral_eq_sub_of_curve he hX (f := fun s => Real.exp s • X s) le_rfl ht (Real.continuous_exp.continuousOn.smul hXc)
    (fun s _ hd => ((Real.hasDerivAt_exp s).fun_smul hd).congr_deriv (by rw [smul_add, add_comm])) hi
  simpa using h

/-- an admissible exponent -/
theorem exists_moment_const (c : Coeff) {p : PTwo V} (hp : HasGaussianMoment p.meas) :
    ∃ b : ℝ, 0 < b ∧ 8 * b * c.1 < 1 ∧ Integrable (fun y => Real.exp (4 * b * ‖y‖ ^ 2)) p.meas := by
  obtain ⟨a, ha, hi⟩ := hp
  have he0 := c.2
  refine ⟨min (a / 4) (1 / (16 * c.1)), by positivity, ?_, ?_⟩
  · have : min (a / 4) (1 / (16 * c.1)) ≤ 1 / (16 * c.1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  · refine hi.mono' (by fun_prop) (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    gcongr
    linarith [min_le_left (a / 4) (1 / (16 * c.1))]

/-- **l. 10485–10498, (sh:tail) and (sh:uniform)**: the Duhamel formula for a coefficient with jumps, the Gaussian moment uniform in time, and the bound of the second moments -/
theorem cooling_moment {p : PTwo V} (hp : HasGaussianMoment p.meas) (e : ℝ → Coeff) (he : AntitoneOn (fun t => (e t).1) (Ici 0)) {X : ℝ → Lp V 2 P}
    (hX : IsCharacteristicCurve e p X) :
    (∀ t ≥ 0, IntervalIntegrable (fun s => Real.exp (s - t) • (condMeanLp (e s) p (X s) + X s - condMeanLp (e s) (lawOf (X s)) (X s))) volume 0 t ∧
      X t = Real.exp (-t) • X 0 + ∫ s in (0 : ℝ)..t, Real.exp (s - t) • (condMeanLp (e s) p (X s) + X s - condMeanLp (e s) (lawOf (X s)) (X s))) ∧
    (∀ b : ℝ, 0 < b → 8 * b * (e 0).1 < 1 → Integrable (fun y => Real.exp (4 * b * ‖y‖ ^ 2)) p.meas → ∀ t ≥ 0,
      Integrable (fun w => Real.exp (b * ‖(X t - Real.exp (-t) • X 0 : Lp V 2 P) w‖ ^ 2)) P ∧
      ∫ w, Real.exp (b * ‖(X t - Real.exp (-t) • X 0 : Lp V 2 P) w‖ ^ 2) ∂P ≤
        1 + 1 / 2 * (∫ y, Real.exp (4 * b * ‖y‖ ^ 2) ∂p.meas + (1 - 8 * b * (e 0).1) ^ (-(Module.finrank ℝ V : ℝ) / 2))) ∧
    ∃ M : ℝ, ∀ t ≥ 0, ‖X t‖ ≤ M := by
  have hd (t : ℝ) (s : ℝ) : Real.exp (s - t) • (condMeanLp (e s) p (X s) + X s - condMeanLp (e s) (lawOf (X s)) (X s)) =
      Real.exp (-t) • Real.exp s • (X s + drift (e s) p (X s)) := by
    rw [condMeanLp_add_sub_eq, smul_smul, ← Real.exp_add]; congr 2; ring
  have hD (t : ℝ) (ht : 0 ≤ t) : X t - Real.exp (-t) • X 0 = Real.exp (-t) • ∫ s in (0 : ℝ)..t, Real.exp s • (X s + drift (e s) p (X s)) := by
    rw [(duhamel_exp he hX ht).2, smul_sub, smul_smul, ← Real.exp_add]; simp
  have hB : ∀ b : ℝ, 0 < b → 8 * b * (e 0).1 < 1 → Integrable (fun y => Real.exp (4 * b * ‖y‖ ^ 2)) p.meas → ∀ t ≥ 0,
      Integrable (fun w => Real.exp (b * ‖(X t - Real.exp (-t) • X 0 : Lp V 2 P) w‖ ^ 2)) P ∧
      ∫ w, Real.exp (b * ‖(X t - Real.exp (-t) • X 0 : Lp V 2 P) w‖ ^ 2) ∂P ≤
        1 + 1 / 2 * (∫ y, Real.exp (4 * b * ‖y‖ ^ 2) ∂p.meas + (1 - 8 * b * (e 0).1) ^ (-(Module.finrank ℝ V : ℝ) / 2)) := by
    intro b hb hb' hpb t ht
    set c : ℝ := (1 - 8 * b * (e 0).1) ^ (-(Module.finrank ℝ V : ℝ) / 2) with hc
    have hc0 : 0 ≤ c := Real.rpow_nonneg (by linarith) _
    set I := ∫ y, Real.exp (4 * b * ‖y‖ ^ 2) ∂p.meas
    have hI0 : 0 ≤ I := integral_nonneg fun _ => (Real.exp_pos _).le
    set M : ℝ≥0∞ := ENNReal.ofReal (1 + 1 / 2 * (I + c)) with hM
    have hsrc : ∀ s ∈ Icc 0 t, X s + drift (e s) p (X s) ∈ expBall P b M := fun s hs => by
      have hes : (e s).1 ≤ (e 0).1 := he (mem_Ici.2 le_rfl) (mem_Ici.2 hs.1) hs.1
      have hes0 := (e s).2
      have h1 : 8 * b * (e s).1 ≤ 8 * b * (e 0).1 := by gcongr
      rw [mem_expBall]
      refine (lintegral_exp_sq_add_drift_le' (e s) p (X s) hb (by rw [lt_div_iff₀ (by positivity)]; linarith)).trans ?_
      have h2 : (1 - 2 * (4 * b) * (e s).1) ^ (-(Module.finrank ℝ V : ℝ) / 2) ≤ c :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith)
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _)) (by norm_num))
      rw [← ofReal_integral_eq_lintegral_ofReal hpb (ae_of_all _ fun _ => (Real.exp_pos _).le),
        ← ENNReal.ofReal_add hI0 (Real.rpow_nonneg (by linarith) _), ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have h1M : 1 ≤ M := by
      rw [hM, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    have hmem : X t - Real.exp (-t) • X 0 ∈ expBall P b M := by
      rw [hD t ht]
      exact exp_average_mem_of_integrable (E := Lp V 2 P) (convex_expBall hb.le M) (isClosed_expBall b M) (zero_mem_expBall b h1M) ht
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1 (duhamel_exp he hX ht).1) hsrc
    rw [mem_expBall] at hmem
    have hmeas : AEStronglyMeasurable (fun w => Real.exp (b * ‖(X t - Real.exp (-t) • X 0 : Lp V 2 P) w‖ ^ 2)) P :=
      (((Lp.stronglyMeasurable _).measurable.norm.pow_const 2).const_mul b).exp.aestronglyMeasurable
    have hi : Integrable (fun w => Real.exp (b * ‖(X t - Real.exp (-t) • X 0 : Lp V 2 P) w‖ ^ 2)) P :=
      (lintegral_ofReal_ne_top_iff_integrable hmeas (ae_of_all _ fun _ => (Real.exp_pos _).le)).1
        (hmem.trans_lt ENNReal.ofReal_lt_top).ne
    refine ⟨hi, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)] at hmem
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hmem
  refine ⟨fun t ht => ⟨?_, ?_⟩, hB, ?_⟩
  · simp only [hd]
    exact (duhamel_exp he hX ht).1.smul (Real.exp (-t))
  · simp only [hd]
    rw [intervalIntegral.integral_smul, ← hD t ht]; abel
  obtain ⟨b, hb0, hb1, hb2⟩ := exists_moment_const (e 0) hp
  set A := 1 + 1 / 2 * (∫ y, Real.exp (4 * b * ‖y‖ ^ 2) ∂p.meas + (1 - 8 * b * (e 0).1) ^ (-(Module.finrank ℝ V : ℝ) / 2))
  refine ⟨‖X 0‖ + √(b⁻¹ * A), fun t ht => ?_⟩
  obtain ⟨h1, h2⟩ := hB b hb0 hb1 hb2 t ht
  set Z := X t - Real.exp (-t) • X 0 with hZ
  have h3 : ‖Z‖ ^ 2 ≤ b⁻¹ * A := by
    rw [norm_sq_eq_integral]
    calc ∫ w, ‖Z w‖ ^ 2 ∂P ≤ ∫ w, b⁻¹ * Real.exp (b * ‖Z w‖ ^ 2) ∂P := by
          refine integral_mono (Lp.memLp Z).integrable_norm_pow' (h1.const_mul _) fun w => ?_
          rw [le_inv_mul_iff₀ hb0]
          linarith [Real.add_one_le_exp (b * ‖Z w‖ ^ 2)]
      _ ≤ _ := by rw [integral_const_mul]; gcongr
  have h4 : ‖Z‖ ≤ √(b⁻¹ * A) := Real.le_sqrt_of_sq_le h3
  have h5 : ‖Real.exp (-t) • X 0‖ ≤ ‖X 0‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (neg_nonpos.2 ht))
  have h6 : X t = Real.exp (-t) • X 0 + Z := by rw [hZ]; abel
  rw [h6]
  exact (norm_add_le _ _).trans (add_le_add h5 h4)

end SGF.CoolStart
