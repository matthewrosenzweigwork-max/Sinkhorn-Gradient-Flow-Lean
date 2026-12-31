module
public import SinkhornGradientFlow.Iteration.IterMap
import SinkhornGradientFlow.Iteration.Growth
import SinkhornGradientFlow.Iteration.Tail
import SinkhornGradientFlow.Iteration.Speed
import SinkhornGradientFlow.Flow.Field
import SinkhornGradientFlow.Flow.RowCov
import SinkhornGradientFlow.Flow.Averaged

/-! # The change in volume along the iteration

Manuscript, Section 7.2, lines 9018–9078: (ng:det). The text follows the density of the restricted measure from step to step;
here the change of variables is applied once, to the composition of the maps, which is injective on the retained set. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p γ : PTwo V} {h R a : ℝ} {M : ℝ≥0}

/-- the mean of the logarithm of a Jacobian on a set where the map is injective, for an initial density at most one -/
theorem setIntegral_log_det_le_of_injOn {q₀ : Measure V} [IsProbabilityMeasure q₀] (hq : q₀ ≪ volume)
    (hρ : ∀ᵐ x ∂q₀, q₀.rnDeriv volume x ≤ 1) {Φ : V → V} (hΦ : Differentiable ℝ Φ) {D : Set V} (hD : MeasurableSet D)
    (hinj : InjOn Φ D) (hdet : ∀ x ∈ D, 0 < (fderiv ℝ Φ x).det)
    (hLi : IntegrableOn (fun x => Real.log (fderiv ℝ Φ x).det) D q₀) (hΦi : IntegrableOn (fun x => ‖Φ x‖ ^ 2) D q₀) :
    ∫ x in D, Real.log (fderiv ℝ Φ x).det ∂q₀ ≤ (∫ y : V, Real.exp (-‖y‖ ^ 2)) + ∫ x in D, ‖Φ x‖ ^ 2 ∂q₀ := by
  set ρ := q₀.rnDeriv volume with hρdef
  have hΦm : Measurable Φ := hΦ.continuous.measurable
  have hρm : Measurable ρ := Measure.measurable_rnDeriv _ _
  have hdm : Measurable fun x => (fderiv ℝ Φ x).det := ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ Φ)
  set k : V → ℝ≥0∞ := fun x => ENNReal.ofReal (|(fderiv ℝ Φ x).det| * Real.exp (-‖Φ x‖ ^ 2)) / ρ x with hk
  have hnm : Measurable fun x => ENNReal.ofReal (|(fderiv ℝ Φ x).det| * Real.exp (-‖Φ x‖ ^ 2)) := by fun_prop
  have hhm : Measurable k := hnm.div hρm
  have key : ∫⁻ x in D, k x ∂q₀ ≤ ENNReal.ofReal ((∫ y : V, Real.exp (-‖y‖ ^ 2))) := by
    calc ∫⁻ x in D, k x ∂q₀ = ∫⁻ x in D, ρ x * k x := (setLIntegral_rnDeriv_mul hq hhm.aemeasurable hD).symm
      _ ≤ ∫⁻ x in D, ENNReal.ofReal |(fderiv ℝ Φ x).det| * ENNReal.ofReal (Real.exp (-‖Φ x‖ ^ 2)) := by
          refine setLIntegral_mono' hD fun x hx => ?_
          rw [← ENNReal.ofReal_mul (abs_nonneg _)]
          exact ENNReal.mul_div_le
      _ = ∫⁻ y in Φ '' D, ENNReal.ofReal (Real.exp (-‖y‖ ^ 2)) :=
          (lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hD
            (fun x _ => (hΦ x).hasFDerivAt.hasFDerivWithinAt) hinj
            (fun y => ENNReal.ofReal (Real.exp (-‖y‖ ^ 2)))).symm
      _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (-‖y‖ ^ 2)) := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal ((∫ y : V, Real.exp (-‖y‖ ^ 2))) :=
          (ofReal_integral_eq_lintegral_ofReal integrable_exp_neg_norm_sq (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm
  have hfin : ∫⁻ x in D, k x ∂q₀ ≠ ⊤ := (key.trans_lt ENNReal.ofReal_lt_top).ne
  have hhi : IntegrableOn (fun x => (k x).toReal) D q₀ := integrable_toReal_of_lintegral_ne_top hhm.aemeasurable hfin
  have hhI : ∫ x in D, (k x).toReal ∂q₀ ≤ (∫ y : V, Real.exp (-‖y‖ ^ 2)) := by
    rw [integral_toReal hhm.aemeasurable (ae_lt_top hhm hfin)]
    exact ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun _ => (Real.exp_pos _).le) key
  have hpt : ∀ᵐ x ∂(q₀.restrict D), Real.log (fderiv ℝ Φ x).det ≤ (k x).toReal + ‖Φ x‖ ^ 2 := by
    filter_upwards [ae_restrict_mem hD, ae_restrict_of_ae (Measure.rnDeriv_pos hq), ae_restrict_of_ae hρ] with x hx h0 hr
    have hr1 : ρ x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hr
    set r := (ρ x).toReal with hrdef
    have hr0 : 0 < r := ENNReal.toReal_pos h0.ne' hr1
    have hrC : r ≤ 1 := by simpa using (ENNReal.toReal_le_toReal hr1 ENNReal.one_ne_top).2 hr
    have hdx := hdet x hx
    have e : (k x).toReal = (fderiv ℝ Φ x).det * Real.exp (-‖Φ x‖ ^ 2) / r := by
      simp only [hk]
      rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity), abs_of_pos hdx]
    have h1 := Real.log_le_sub_one_of_pos (x := (fderiv ℝ Φ x).det * Real.exp (-‖Φ x‖ ^ 2) / r) (by positivity)
    rw [Real.log_div (by positivity) hr0.ne', Real.log_mul hdx.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 := Real.log_nonpos hr0.le hrC
    rw [e]
    linarith
  have h1 := integral_mono_ae hLi (hhi.add hΦi) hpt
  have h2 : ∫ x in D, ((k x).toReal + ‖Φ x‖ ^ 2) ∂q₀ = ∫ x in D, (k x).toReal ∂q₀ + ∫ x in D, ‖Φ x‖ ^ 2 ∂q₀ :=
    integral_add hhi hΦi
  simp only [Pi.add_apply] at h1
  linarith

theorem abs_divergence_le (F : V → V) (x : V) : |divergence F x| ≤ Module.finrank ℝ V * ‖fderiv ℝ F x‖ := by
  rw [divergence, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ V)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _i : Fin (Module.finrank ℝ V), ‖fderiv ℝ F x‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := abs_real_inner_le_norm (stdOrthonormalBasis ℝ V i) (fderiv ℝ F x (stdOrthonormalBasis ℝ V i))
        have h2 := (fderiv ℝ F x).le_opNorm (stdOrthonormalBasis ℝ V i)
        rw [(stdOrthonormalBasis ℝ V).norm_eq_one, one_mul] at h1
        rw [(stdOrthonormalBasis ℝ V).norm_eq_one, mul_one] at h2
        exact h1.trans h2
    _ = _ := by simp

theorem measurable_divergence_velocity (ε : Coeff) (q p : PTwo V) : Measurable (divergence (velocity ε q p)) :=
  (LinearMap.continuous_of_finiteDimensional ((LinearMap.trace ℝ V).comp
    (ContinuousLinearMap.coeLM ℝ : (V →L[ℝ] V) →ₗ[ℝ] _))).measurable.comp (measurable_fderiv ℝ _)

theorem measurable_hsSq_fderiv (F : V → V) : Measurable fun x => hsSq (fderiv ℝ F x) := by
  unfold hsSq
  have (v : V) : Measurable fun x => fderiv ℝ F x v := measurable_fderiv_apply_const ℝ F v
  fun_prop

/-- l. 9058–9064: the squares of the divergence and of the derivative are integrable, uniformly in the law -/
theorem exists_divergence_bound (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (ε : Coeff) (ha : 0 < a) (M : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ gaussianSet V a M, ∀ p ∈ gaussianSet V a M,
      MemLp (divergence (velocity ε q p)) 2 q.meas ∧ ∫ x, divergence (velocity ε q p) x ^ 2 ∂q.meas ≤ C ^ 2 ∧
      |∫ x, divergence (velocity ε q p) x ∂q.meas| ≤ C ∧
      Integrable (fun x => hsSq (fderiv ℝ (velocity ε q p) x)) q.meas ∧
      ∫ x, hsSq (fderiv ℝ (velocity ε q p) x) ∂q.meas ≤ C := by
  obtain ⟨C, hC, H⟩ := velocity_growth V ε ha M
  obtain ⟨D, hD, H2⟩ := exists_moment_bound (V := V) ha M 2
  set n : ℝ := (Module.finrank ℝ V : ℝ) with hn
  have hn0 : 0 ≤ n := by positivity
  set K := (n + 1) ^ 2 * C ^ 2 * D + 1 with hK
  have hK1 : 1 ≤ K := by rw [hK]; have : 0 ≤ (n + 1) ^ 2 * C ^ 2 * D := by positivity
                         linarith
  refine ⟨K, by linarith, fun q hq p hp => ?_⟩
  obtain ⟨i2, b2⟩ := H2 q hq
  have hD1 (x : V) : ‖fderiv ℝ (velocity ε q p) x‖ ^ 2 ≤ C ^ 2 * (1 + ‖x‖ ^ 2) ^ 2 := by
    rw [← mul_pow]
    gcongr
    linarith [(H q hq p hp x).2, norm_nonneg (fderiv ℝ (condMean ε q q) x)]
  have hdiv (x : V) : divergence (velocity ε q p) x ^ 2 ≤ (n + 1) ^ 2 * C ^ 2 * (1 + ‖x‖ ^ 2) ^ 2 := by
    rw [← sq_abs]
    calc _ ≤ (n * ‖fderiv ℝ (velocity ε q p) x‖) ^ 2 := by gcongr; exact abs_divergence_le _ x
      _ = n ^ 2 * ‖fderiv ℝ (velocity ε q p) x‖ ^ 2 := by ring
      _ ≤ (n + 1) ^ 2 * (C ^ 2 * (1 + ‖x‖ ^ 2) ^ 2) := by gcongr; exacts [by linarith, hD1 x]
      _ = _ := by ring
  have hhs (x : V) : hsSq (fderiv ℝ (velocity ε q p) x) ≤ (n + 1) ^ 2 * C ^ 2 * (1 + ‖x‖ ^ 2) ^ 2 := by
    calc _ ≤ n * ‖fderiv ℝ (velocity ε q p) x‖ ^ 2 := hsSq_le _
      _ ≤ (n + 1) ^ 2 * (C ^ 2 * (1 + ‖x‖ ^ 2) ^ 2) := by gcongr; exacts [by nlinarith, hD1 x]
      _ = _ := by ring
  have md := measurable_divergence_velocity ε q p
  have i3 : Integrable (fun x => divergence (velocity ε q p) x ^ 2) q.meas :=
    (i2.const_mul _).mono' (by fun_prop) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hdiv x)
  have i4 : Integrable (fun x => hsSq (fderiv ℝ (velocity ε q p) x)) q.meas :=
    (i2.const_mul _).mono' (measurable_hsSq_fderiv _).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (hsSq_nonneg _)]; exact hhs x)
  have m3 : MemLp (divergence (velocity ε q p)) 2 q.meas := (memLp_two_iff_integrable_sq md.aestronglyMeasurable).2 i3
  have b3 : ∫ x, divergence (velocity ε q p) x ^ 2 ∂q.meas ≤ K := by
    refine (integral_mono i3 (i2.const_mul _) hdiv).trans ?_
    rw [integral_const_mul, hK]
    have := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ (n + 1) ^ 2 * C ^ 2)
    linarith
  have b4 : ∫ x, hsSq (fderiv ℝ (velocity ε q p) x) ∂q.meas ≤ K := by
    refine (integral_mono i4 (i2.const_mul _) hhs).trans ?_
    rw [integral_const_mul, hK]
    have := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ (n + 1) ^ 2 * C ^ 2)
    linarith
  refine ⟨m3, b3.trans (by nlinarith), ?_, i4, b4⟩
  have h5 : ∫ x, |divergence (velocity ε q p) x| ∂q.meas ≤ ∫ x, (divergence (velocity ε q p) x ^ 2 + 1) / 2 ∂q.meas :=
    integral_mono (m3.integrable (by norm_num)).abs ((i3.add (integrable_const _)).div_const 2) fun x => by
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (|divergence (velocity ε q p) x| - 1), sq_abs (divergence (velocity ε q p) x)]
  rw [integral_div, integral_add i3 (integrable_const _)] at h5
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h5
  exact abs_integral_le_integral_abs.trans (h5.trans (by linarith))

end SGF
