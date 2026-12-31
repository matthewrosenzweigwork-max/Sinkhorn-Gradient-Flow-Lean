module
public import SinkhornGradientFlow.Flow.Orbit
public import SinkhornGradientFlow.Flow.Wellposed
public import SinkhornGradientFlow.Flow.MeanDivergence

/-! # The Duhamel formula and the uniform Gaussian moment

(duhamel) and (moment:integral) of the manuscript as displayed (lines 3110–3140), and the statement that stationary
measures have a Gaussian moment and the mean of the target (lines 3183–3187). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {m : ℝ} {p s : PTwo V} {ε : Coeff}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ → Lp V 2 P}

/-- the source `N_p(X) + X - M(X)` -/
theorem condMeanLp_add_sub_eq (ε : Coeff) (p : PTwo V) (X : Lp V 2 P) :
    condMeanLp ε p X + X - condMeanLp ε (lawOf X) X = X + drift ε p X := by rw [drift]; abel

/-- **(duhamel)**, in `L²` of the label space -/
theorem IsCharacteristicCurve.duhamel (hX : IsCharacteristicCurve (fun _ => ε) p X) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => Real.exp (s - t) • (condMeanLp ε p (X s) + X s - condMeanLp ε (lawOf (X s)) (X s)))
        volume 0 t ∧
      X t = Real.exp (-t) • X 0 +
        ∫ s in (0 : ℝ)..t, Real.exp (s - t) • (condMeanLp ε p (X s) + X s - condMeanLp ε (lawOf (X s)) (X s)) := by
  have hF : ContinuousOn (fun s => drift ε p (X s)) (Icc 0 t) :=
    (hX.continuousOn_drift continuous_const).mono Icc_subset_Ici_self
  have hXc : ContinuousOn X (Icc 0 t) := hX.continuousOn.mono Icc_subset_Ici_self
  have h1 := sub_exp_smul_eq (E := Lp V 2 P) (X := X) (F := fun s => drift ε p (X s)) ht hF fun s hs =>
    hX.hasDerivWithinAt continuous_const hs.1
  have e (s : ℝ) : Real.exp (s - t) • (condMeanLp ε p (X s) + X s - condMeanLp ε (lawOf (X s)) (X s)) =
      Real.exp (-t) • Real.exp s • (X s + drift ε p (X s)) := by
    rw [condMeanLp_add_sub_eq, smul_smul, ← Real.exp_add]; congr 2; ring
  simp only [e]
  refine ⟨?_, ?_⟩
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    have c1 : ContinuousOn (fun s => Real.exp s • (X s + drift ε p (X s))) (Icc 0 t) :=
      Real.continuous_exp.continuousOn.smul (hXc.add hF)
    exact c1.const_smul (Real.exp (-t))
  · rw [intervalIntegral.integral_smul, ← h1]; abel

/-- (moment:jensen) at one time, with the constant `1/2` -/
theorem lintegral_exp_sq_add_drift_le' (ε : Coeff) (p : PTwo V) (X : Lp V 2 P) {b : ℝ} (hb : 0 < b)
    (hb' : 4 * b < 1 / (2 * ε.1)) :
    ∫⁻ w, ENNReal.ofReal (Real.exp (b * ‖(X + drift ε p X : Lp V 2 P) w‖ ^ 2)) ∂P ≤ ENNReal.ofReal (1 / 2) *
      (∫⁻ y, ENNReal.ofReal (Real.exp (4 * b * ‖y‖ ^ 2)) ∂p.meas +
        ENNReal.ofReal ((1 - 2 * (4 * b) * ε.1) ^ (-(Module.finrank ℝ V : ℝ) / 2))) := by
  have hX := measurePreserving_lawOf X
  have m1 : Measurable fun x => ENNReal.ofReal (Real.exp (4 * b * ‖condMean ε (lawOf X) p x‖ ^ 2)) :=
    (measurable_expSq (4 * b)).comp (measurable_condMean ε (lawOf X) p)
  have m2 : Measurable fun x => ENNReal.ofReal (Real.exp (4 * b * ‖x - condMean ε (lawOf X) (lawOf X) x‖ ^ 2)) :=
    (measurable_expSq (4 * b)).comp (measurable_id.sub (measurable_condMean ε (lawOf X) (lawOf X)))
  refine le_trans ?_ (mul_le_mul_right (add_le_add
    (lintegral_exp_sq_condMean_le ε (lawOf X) p (a := 4 * b) (by positivity))
    (lintegral_exp_sq_sub_condMean_self_le ε (lawOf X) (a := 4 * b) (by positivity) hb')) _)
  have m3 : Measurable fun w => ENNReal.ofReal (Real.exp (4 * b * ‖condMean ε (lawOf X) p (X w)‖ ^ 2)) :=
    m1.comp hX.measurable
  rw [← hX.lintegral_comp m1, ← hX.lintegral_comp m2, ← lintegral_add_left m3,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [Lp.coeFn_add X (drift ε p X), Lp.coeFn_sub (condMeanLp ε p X) (condMeanLp ε (lawOf X) X),
    coeFn_condMeanLp ε p X, coeFn_condMeanLp ε (lawOf X) X] with w h1 h2 h3 h4
  rw [h1, Pi.add_apply, drift, h2, Pi.sub_apply, h3, h4, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  set u := condMean ε (lawOf X) p (X w)
  set v := X w - condMean ε (lawOf X) (lawOf X) (X w)
  have e : X w + (u - condMean ε (lawOf X) (lawOf X) (X w)) = u + v := by simp only [v]; abel
  rw [e]
  have h5 : b * ‖u + v‖ ^ 2 ≤ 2 * b * ‖u‖ ^ 2 + 2 * b * ‖v‖ ^ 2 := by
    have : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := by gcongr; exact norm_add_le u v
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  have h6 : Real.exp (2 * b * ‖u‖ ^ 2) ^ 2 = Real.exp (4 * b * ‖u‖ ^ 2) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have h7 : Real.exp (2 * b * ‖v‖ ^ 2) ^ 2 = Real.exp (4 * b * ‖v‖ ^ 2) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  refine (Real.exp_le_exp.2 h5).trans ?_
  rw [Real.exp_add, ← h6, ← h7]
  nlinarith [sq_nonneg (Real.exp (2 * b * ‖u‖ ^ 2) - Real.exp (2 * b * ‖v‖ ^ 2))]

/-- **(moment:integral)**: the integral `Z_t` in the Duhamel formula has a Gaussian moment bounded uniformly in time -/
theorem IsCharacteristicCurve.integral_exp_sq_duhamel_le (hX : IsCharacteristicCurve (fun _ => ε) p X) {b : ℝ}
    (hb : 0 < b) (hb' : 8 * b * ε.1 < 1) (hp : Integrable (fun y => Real.exp (4 * b * ‖y‖ ^ 2)) p.meas) {t : ℝ}
    (ht : 0 ≤ t) :
    let Z : Lp V 2 P := ∫ s in (0 : ℝ)..t,
      Real.exp (s - t) • (condMeanLp ε p (X s) + X s - condMeanLp ε (lawOf (X s)) (X s))
    Integrable (fun w => Real.exp (b * ‖Z w‖ ^ 2)) P ∧
      ∫ w, Real.exp (b * ‖Z w‖ ^ 2) ∂P ≤ 1 + 1 / 2 * ∫ y, Real.exp (4 * b * ‖y‖ ^ 2) ∂p.meas +
        1 / 2 * (1 - 8 * b * ε.1) ^ (-(Module.finrank ℝ V : ℝ) / 2) := by
  intro Z
  have hε := ε.2
  have hb'' : 4 * b < 1 / (2 * ε.1) := by rw [lt_div_iff₀ (by positivity)]; linarith
  set c : ℝ := (1 - 8 * b * ε.1) ^ (-(Module.finrank ℝ V : ℝ) / 2) with hc
  have hc0 : 0 ≤ c := Real.rpow_nonneg (by linarith) _
  set I := ∫ y, Real.exp (4 * b * ‖y‖ ^ 2) ∂p.meas
  have hI0 : 0 ≤ I := integral_nonneg fun _ => (Real.exp_pos _).le
  set M : ℝ≥0∞ := ENNReal.ofReal (1 + 1 / 2 * I + 1 / 2 * c) with hM
  have hsrc (s) : ∫⁻ w, ENNReal.ofReal (Real.exp (b * ‖(X s + drift ε p (X s) : Lp V 2 P) w‖ ^ 2)) ∂P ≤ M := by
    refine (lintegral_exp_sq_add_drift_le' ε p (X s) hb hb'').trans ?_
    have e : 1 - 2 * (4 * b) * ε.1 = 1 - 8 * b * ε.1 := by ring
    rw [e, ← hc, ← ofReal_integral_eq_lintegral_ofReal hp (ae_of_all _ fun _ => (Real.exp_pos _).le),
      ← ENNReal.ofReal_add hI0 hc0, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hF : ContinuousOn (fun s => drift ε p (X s)) (Icc 0 t) :=
    (hX.continuousOn_drift continuous_const).mono Icc_subset_Ici_self
  have h1M : 1 ≤ M := by
    rw [hM, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hmem : X t - Real.exp (-t) • X 0 ∈ expBall P b M :=
    SGF.sub_exp_smul_mem (E := Lp V 2 P) (X := X) (F := fun s => drift ε p (X s)) (convex_expBall hb.le M)
      (isClosed_expBall b M) (zero_mem_expBall b h1M) ht hF (fun s hs => hX.hasDerivWithinAt continuous_const hs.1)
      fun s _ => mem_expBall.2 (hsrc s)
  have hZ : X t - Real.exp (-t) • X 0 = Z := by
    have h2 : X t = Real.exp (-t) • X 0 + Z := (hX.duhamel ht).2
    rw [h2]; abel
  rw [hZ, mem_expBall] at hmem
  have hmeas : AEStronglyMeasurable (fun w => Real.exp (b * ‖Z w‖ ^ 2)) P :=
    (((Lp.stronglyMeasurable Z).measurable.norm.pow_const 2).const_mul b).exp.aestronglyMeasurable
  have hi : Integrable (fun w => Real.exp (b * ‖Z w‖ ^ 2)) P :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas (ae_of_all _ fun _ => (Real.exp_pos _).le)).1
      (hmem.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)] at hmem
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hmem

/-- a common Gaussian moment for all stationary measures, from `x = B_{s,p}(x) + x - B_{s,s}(x)` for `s`-almost every
`x` (line 2058) -/
theorem exists_forall_isStationary_integral_exp_sq_le (ε : Coeff) (hp : HasGaussianMoment p.meas) :
    ∃ b > 0, ∃ C : ℝ, ∀ s, IsStationary ε s p → Integrable (fun x => Real.exp (b * ‖x‖ ^ 2)) s.meas ∧
      ∫ x, Real.exp (b * ‖x‖ ^ 2) ∂s.meas ≤ C := by
  obtain ⟨a, ha, hi⟩ := hp
  have hε := ε.2
  set b := min (a / 4) (1 / (16 * ε.1)) with hbdef
  have hb : 0 < b := by positivity
  have hb' : 4 * b < 1 / (2 * ε.1) := by
    have h1 : b ≤ 1 / (16 * ε.1) := min_le_right _ _
    have h2 : 4 * (1 / (16 * ε.1)) = 1 / (2 * ε.1) / 2 := by field_simp; norm_num
    have h3 : 0 < 1 / (2 * ε.1) := by positivity
    linarith
  set M : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (Real.exp (4 * b * ‖y‖ ^ 2)) ∂p.meas +
    ENNReal.ofReal ((1 - 2 * (4 * b) * ε.1) ^ (-(Module.finrank ℝ V : ℝ) / 2)) with hMdef
  have hM : M ≠ ⊤ := by
    have h1 : ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂p.meas ≠ ⊤ :=
      (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable (ae_of_all _ fun _ => (Real.exp_pos _).le)).2 hi
    have h2 : 4 * b ≤ a := by linarith [min_le_left (a / 4) (1 / (16 * ε.1))]
    refine ENNReal.add_ne_top.2 ⟨?_, ENNReal.ofReal_ne_top⟩
    refine ne_top_of_le_ne_top h1 (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have hp : HasGaussianMoment p.meas := ⟨a, ha, hi⟩
  refine ⟨b, hb, M.toReal, fun s hs => ?_⟩
  have h0 : drift ε p (idLp s) = 0 := by
    refine Lp.ext ?_
    have h1 : ∀ᵐ x ∂s.meas, velocity ε (lawOf (idLp s)) p (idLp s x) = 0 := by
      rw [lawOf_idLp]
      filter_upwards [(isStationary_iff ε hp).1 hs, coeFn_idLp s] with x hx hx'
      rw [hx']; exact hx
    filter_upwards [coeFn_drift ε p (idLp s), Lp.coeFn_zero V 2 s.meas, h1] with x h2 h3 h4
    rw [h2, h3, h4]; rfl
  have h1 : ∫⁻ x, ENNReal.ofReal (Real.exp (b * ‖x‖ ^ 2)) ∂s.meas ≤ M := by
    have h2 := lintegral_exp_sq_add_drift_le ε p (idLp s) hb hb'
    rw [h0, add_zero] at h2
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) h2
    filter_upwards [coeFn_idLp s] with x hx
    rw [hx]
  have hi : Integrable (fun x : V => Real.exp (b * ‖x‖ ^ 2)) s.meas :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun _ => (Real.exp_pos _).le)).1
      (ne_top_of_le_ne_top hM h1)
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)] at h1
  exact (ENNReal.ofReal_le_iff_le_toReal hM).1 h1

/-- **every stationary measure has a Gaussian moment** (line 3184) -/
theorem IsStationary.hasGaussianMoment (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hs : IsStationary ε s p) :
    HasGaussianMoment s.meas := by
  obtain ⟨b, hb, C, h⟩ := exists_forall_isStationary_integral_exp_sq_le ε (hp.hasGaussianMoment hm)
  exact ⟨b, hb, (h s hs).1⟩

/-- **a stationary measure has the mean of the target** (lines 1091, 3186) -/
theorem IsStationary.integral_id_eq (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hs : IsStationary ε s p) :
    ∫ x, x ∂s.meas = ∫ y, y ∂p.meas := by
  rw [← integral_condMean ε s p, ← integral_condMean ε s s]
  refine integral_congr_ae ?_
  filter_upwards [(isStationary_iff ε (hp.hasGaussianMoment hm)).1 hs] with x hx using (sub_eq_zero.1 hx).symm

end SGF
