module
public import SinkhornGradientFlow.Flow.SiteMass
public import SinkhornGradientFlow.Foundation.WassersteinDistance
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.DefsB.Rest1

/-! # Statements of the introduction and Section 2

N029 (l. 1707–1714) and N411 (l. 416–418, 1465–1466): a measure with `n` sites near a target has at least `c r^{-d}` sites, and the
first condition of (s2:ranges) holds for a Gaussian of variance at least `12 ε`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF

/-- **l. 416–418 and 1465–1466**: the first line of (s2:ranges) holds for the Gaussian of covariance `σ² I` if `σ² ≥ 12 ε` -/
theorem explicit_scale {d : ℕ} (hd : 3 ≤ d) (ε : Coeff) {σ : ℝ} (h : 12 * ε.1 ≤ σ ^ 2) : ExplicitRange d (ε.1 * (1 / σ ^ 2)) := by
  have hε := ε.2
  have hσ : 0 < σ ^ 2 := by linarith
  refine Or.inl ⟨hd, ?_⟩
  have h1 : ε.1 * (1 / σ ^ 2) ≤ 1 / 12 := by rw [mul_one_div, div_le_div_iff₀ hσ (by norm_num)]; linarith
  refine h1.trans_lt (one_div_lt_one_div_of_lt (by positivity) ?_)
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- **l. 1707–1714**: a measure with `n` sites at distance less than `r` from the target has at least `c r^{-d}` sites -/
theorem site_count_lower (d : ℕ) {L : ℝ} (hL : 0 < L) : ∃ c : ℝ, 0 < c ∧ ∀ (m : ℝ) (s p : PTwo (E d)) (n : ℕ) (z : Fin n → E d) (a : Fin n → ℝ) (r : ℝ),
    0 < m → p ∈ targetClass 2 m L → s.meas = ∑ i, ENNReal.ofReal (a i) • Measure.dirac (z i) → dist s p < r →
      3 / 4 ≤ p.meas.real (⋃ i, Metric.ball (z i) (2 * r)) ∧
      p.meas.real (⋃ i, Metric.ball (z i) (2 * r)) ≤
        n * (L / (2 * Real.pi)) ^ ((d : ℝ) / 2) * (volume : Measure (E d)).real (Metric.ball 0 1) * (2 * r) ^ d ∧ c / r ^ d ≤ n := by
  set A := (L / (2 * Real.pi)) ^ ((d : ℝ) / 2) with hA
  set W := (volume : Measure (E d)).real (Metric.ball 0 1) with hW
  have A0 : 0 < A := by positivity
  have W0 : 0 < W := ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  refine ⟨3 / 4 / (A * W * 2 ^ d), by positivity, fun m s p n z a r hm hp hs hr => ?_⟩
  have r0 : 0 < r := dist_nonneg.trans_lt hr
  set S := ⋃ i, Metric.ball (z i) (2 * r) with hS
  have hSm : MeasurableSet S := MeasurableSet.iUnion fun i => measurableSet_ball
  -- the lower bound
  have low : 3 / 4 ≤ p.meas.real S := by
    obtain ⟨⟨π, hπ, hd⟩, -⟩ := dist_sq_isLeast s p
    have hP := hπ.isProbabilityMeasure
    set F : Set (E d × E d) := {w | 2 * r ≤ ‖w.1 - w.2‖} with hF
    have hFm : MeasurableSet F := measurableSet_le measurable_const (by fun_prop)
    have hz : ∀ᵐ x ∂s.meas, x ∈ range z := by
      rw [hs, ← Measure.sum_fintype, Measure.ae_sum_iff]
      exact fun i => Measure.ae_smul_measure (by rw [ae_dirac_eq]; exact mem_range_self i) _
    have h1 : ENNReal.ofReal ((2 * r) ^ 2) * π F ≤ ENNReal.ofReal (r ^ 2) := by
      calc _ = ∫⁻ _ in F, ENNReal.ofReal ((2 * r) ^ 2) ∂π := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ w in F, ‖w.1 - w.2‖ₑ ^ 2 ∂π := setLIntegral_mono' hFm fun w hw => by
            rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hw 2)
        _ ≤ ∫⁻ w, ‖w.1 - w.2‖ₑ ^ 2 ∂π := setLIntegral_le_lintegral _ _
        _ = _ := hd.symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ dist_nonneg hr.le 2)
    have h2 : π.real F ≤ 1 / 4 := by
      have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h3
      change (2 * r) ^ 2 * π.real F ≤ _ at h3
      have : 0 < r ^ 2 := by positivity
      nlinarith
    have h3 : π.real Fᶜ ≤ p.meas.real S := by
      have e : p.meas S = π (Prod.snd ⁻¹' S) := (hπ.measurePreserving_snd.measure_preimage hSm.nullMeasurableSet).symm
      rw [measureReal_def, measureReal_def, e]
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [hπ.measurePreserving_fst.quasiMeasurePreserving.ae hz] with w hw hwF
      obtain ⟨i, hi⟩ := hw
      refine mem_iUnion.2 ⟨i, ?_⟩
      rw [Metric.mem_ball, dist_comm, dist_eq_norm, hi]
      exact not_le.1 hwF
    rw [probReal_compl_eq_one_sub hFm] at h3
    linarith
  have up : p.meas.real S ≤ n * A * W * (2 * r) ^ d := by
    obtain ⟨x₀, hx⟩ := exists_density_majorant hm hL hp
    have ball (i : Fin n) : p.meas.real (Metric.ball (z i) (2 * r)) ≤ A * W * (2 * r) ^ d := by
      have h1 : p.meas (Metric.ball (z i) (2 * r)) ≤ ENNReal.ofReal A * volume (Metric.ball (z i) (2 * r)) := by
        refine (hx _).trans (mul_le_mul_right ?_ _)
        calc _ ≤ ∫⁻ _ in Metric.ball (z i) (2 * r), 1 := lintegral_mono fun y => by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 (by have := mul_nonneg hm.le (sq_nonneg ‖y - x₀‖); linarith))
          _ = _ := by simp
      have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne) h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal A0.le, Measure.addHaar_ball_of_pos volume _ (by positivity), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin] at h2
      refine h2.trans (le_of_eq ?_)
      rw [hW, measureReal_def]; ring
    calc _ ≤ ∑ i, p.meas.real (Metric.ball (z i) (2 * r)) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin n, A * W * (2 * r) ^ d := Finset.sum_le_sum fun i _ => ball i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  refine ⟨low, up, ?_⟩
  rw [div_div, div_le_iff₀ (by positivity)]
  calc _ ≤ _ := low.trans up
    _ = _ := by rw [mul_pow]; ring

end SGF
