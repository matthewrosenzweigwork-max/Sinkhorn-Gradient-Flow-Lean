module
public import SinkhornGradientFlow.Nested.PlanGain
import SinkhornGradientFlow.Nested.PlanGainUpper
import SinkhornGradientFlow.Linear.LogMoment

/-! # The trial plans `(1 + δr) π`

Manuscript, l. 5323–5331: they are couplings, and their gain is `δ²/2 (‖𝖯D‖² - ‖r - 𝖯D‖²) + o(δ²)`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF InformationTheory Asymptotics SGF.Lin
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {m L : ℝ} {ε : Coeff} {p : PTwo V} {H J : V → V} {r : V × V → ℝ} {R : ℝ}

theorem trial_pos (hR : ∀ z, |r z| ≤ R) {δ : ℝ} (hδ : |δ| * R < 1) (z : V × V) : 0 < 1 + δ * r z := by
  have : |δ * r z| < 1 := by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hR z) (abs_nonneg _)).trans_lt hδ
  linarith [neg_abs_le (δ * r z)]

theorem integral_trial (mr : Measurable r) (hR : ∀ z, |r z| ≤ R) {δ : ℝ} (hδ : |δ| * R < 1) (F : V × V → ℝ) (π : Measure (V × V)) :
    ∫ z, F z ∂(π.withDensity fun z => ENNReal.ofReal (1 + δ * r z)) = ∫ z, (1 + δ * r z) * F z ∂π := by
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only [ENNReal.toReal_ofReal (trial_pos hR hδ z).le, smul_eq_mul])

/-- the trial plan is a coupling -/
theorem isCoupling_trial (mr : Measurable r) (hR : ∀ z, |r z| ≤ R) (h0 : HasZeroMeans (optimalPlan ε p p) r) {δ : ℝ} (hδ : |δ| * R < 1) :
    IsCoupling ((optimalPlan ε p p).withDensity fun z => ENNReal.ofReal (1 + δ * r z)) p.meas p.meas := by
  have hπ := isCoupling_optimalPlan ε p p
  have ir : Integrable r (optimalPlan ε p p) := Integrable.of_bound mr.aestronglyMeasurable R (ae_of_all _ hR)
  have key (S : Set (V × V)) (hS : MeasurableSet S) (h : ∫ z in S, r z ∂optimalPlan ε p p = 0) :
      ((optimalPlan ε p p).withDensity fun z => ENNReal.ofReal (1 + δ * r z)) S = optimalPlan ε p p S := by
    have i1 : Integrable (fun z => 1 + δ * r z) (optimalPlan ε p p) := (integrable_const 1).add (ir.const_mul δ)
    rw [withDensity_apply _ hS, ← ofReal_integral_eq_lintegral_ofReal i1.integrableOn (ae_of_all _ fun z => (trial_pos hR hδ z).le),
      integral_add (integrable_const 1) (ir.const_mul δ).integrableOn, integral_const_mul, h, mul_zero, add_zero, integral_const]
    simp
  constructor
  · rw [← hπ.fst_eq]
    ext A hA
    rw [Measure.fst_apply hA, Measure.fst_apply hA]
    exact key _ (measurable_fst hA) (HasZeroMeans.setIntegral h0 ir hA).1
  · rw [← hπ.snd_eq]
    ext A hA
    rw [Measure.snd_apply hA, Measure.snd_apply hA]
    exact key _ (measurable_snd hA) (HasZeroMeans.setIntegral h0 ir hA).2

/-- the relative entropy of a trial plan -/
theorem klDiv_trial (mr : Measurable r) (hR : ∀ z, |r z| ≤ R) (h0 : HasZeroMeans (optimalPlan ε p p) r) {δ : ℝ} (hδ : |δ| * R < 1) :
    klDiv ((optimalPlan ε p p).withDensity fun z => ENNReal.ofReal (1 + δ * r z)) (optimalPlan ε p p) ≠ ⊤ ∧
    (klDiv ((optimalPlan ε p p).withDensity fun z => ENNReal.ofReal (1 + δ * r z)) (optimalPlan ε p p)).toReal =
      ∫ z, (1 + δ * r z) * Real.log (1 + δ * r z) ∂optimalPlan ε p p := by
  have := (isCoupling_trial mr hR h0 hδ).isProbabilityMeasure
  have hac : (optimalPlan ε p p).withDensity (fun z => ENNReal.ofReal (1 + δ * r z)) ≪ optimalPlan ε p p := withDensity_absolutelyContinuous _ _
  have hl : llr ((optimalPlan ε p p).withDensity fun z => ENNReal.ofReal (1 + δ * r z)) (optimalPlan ε p p) =ᵐ[optimalPlan ε p p] fun z => Real.log (1 + δ * r z) := by
    filter_upwards [Measure.rnDeriv_withDensity (optimalPlan ε p p) (f := fun z => ENNReal.ofReal (1 + δ * r z)) (by fun_prop)] with z hz
    rw [llr, hz, ENNReal.toReal_ofReal (trial_pos hR hδ z).le]
  have hl' : llr ((optimalPlan ε p p).withDensity fun z => ENNReal.ofReal (1 + δ * r z)) (optimalPlan ε p p) =ᵐ[(optimalPlan ε p p).withDensity fun z => ENNReal.ofReal (1 + δ * r z)]
      fun z => Real.log (1 + δ * r z) := hac.ae_le hl
  have hb : ∀ z, |Real.log (1 + δ * r z)| ≤ |Real.log (1 - |δ| * R)| + |Real.log (1 + |δ| * R)| := fun z => by
    have h1 : |δ * r z| ≤ |δ| * R := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hR z) (abs_nonneg _)
    have h2 := Real.log_le_log (by linarith : 0 < 1 - |δ| * R) (by linarith [neg_abs_le (δ * r z)] : 1 - |δ| * R ≤ 1 + δ * r z)
    have h3 := Real.log_le_log (trial_pos hR hδ z) (by linarith [le_abs_self (δ * r z)] : 1 + δ * r z ≤ 1 + |δ| * R)
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (Real.log (1 - |δ| * R)), le_abs_self (Real.log (1 + |δ| * R)), abs_nonneg (Real.log (1 - |δ| * R)), abs_nonneg (Real.log (1 + |δ| * R))]
  have hi : Integrable (fun z => Real.log (1 + δ * r z)) ((optimalPlan ε p p).withDensity fun z => ENNReal.ofReal (1 + δ * r z)) :=
    Integrable.of_bound (Real.measurable_log.comp ((mr.const_mul δ).const_add 1)).aestronglyMeasurable _ (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hb z)
  refine ⟨klDiv_ne_top hac (hi.congr hl'.symm), ?_⟩
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae hl', integral_trial mr hR hδ]

/-- the second-order expansion of the gain of the trial plans -/
theorem trial_expansion (hG : HasGaussianMoment p.meas) (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J)
    (mr : Measurable r) (hR : ∀ z, |r z| ≤ R) (h0 : HasZeroMeans (optimalPlan ε p p) r) {w : V × V → ℝ} (hw : MemLp w 2 (optimalPlan ε p p))
    (ho : ∫ z, (planSlope ε H J z - w z) * r z ∂optimalPlan ε p p = 0) :
    (fun δ : ℝ => planGain ε p H J δ ((optimalPlan ε p p).withDensity fun z => ENNReal.ofReal (1 + δ * r z)) -
          planGain ε p H J δ (optimalPlan ε p p) -
          2⁻¹ * δ ^ 2 * (∫ z, w z ^ 2 ∂optimalPlan ε p p - ∫ z, (r z - w z) ^ 2 ∂optimalPlan ε p p)) =o[𝓝 0] (fun δ => δ ^ 2) := by
  have hπ := isCoupling_optimalPlan ε p p
  obtain ⟨cD, cE, K, K0, hD, hE⟩ := planSlope_bound ε hH hHc hJ hJc
  have mD := cD.measurable
  have mE := cE.measurable
  have R0 : 0 ≤ R := (abs_nonneg _).trans (hR 0)
  have hr2 : MemLp r 2 (optimalPlan ε p p) := MemLp.of_bound mr.aestronglyMeasurable R (ae_of_all _ hR)
  have hD2 : MemLp (planSlope ε H J) 2 (optimalPlan ε p p) := memLp_of_growth hG hπ mD (K := K) (B := 0) fun z => by linarith [hD z]
  obtain ⟨E, hEd⟩ : ∃ E : V × V → ℝ, E = fun z => ⟪H z.1, J z.2⟫ / ε.1 := ⟨_, rfl⟩
  have mE' : Measurable E := hEd ▸ mE
  have hE2 : MemLp E 2 (optimalPlan ε p p) := MemLp.of_bound mE'.aestronglyMeasurable K (ae_of_all _ (hEd ▸ hE))
  have near : ∀ᶠ δ : ℝ in 𝓝 0, |δ| * R < 1 := by
    have : Tendsto (fun δ : ℝ => |δ| * R) (𝓝 0) (𝓝 (|0| * R)) := (Continuous.tendsto (by fun_prop) _)
    rw [abs_zero, zero_mul] at this
    exact this.eventually_lt_const one_pos
  -- the entropy
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun t => (1 + t) * Real.log (1 + t) - t - t ^ 2 / 2 := ⟨_, rfl⟩
  have mφ : Measurable φ := by rw [hφ]; fun_prop
  have hO : (fun δ : ℝ => ∫ z, φ (δ * r z) ∂optimalPlan ε p p) =O[𝓝 0] fun δ => δ ^ 3 := by
    obtain ⟨C, C0, hC⟩ := entropy_bigO.exists_nonneg
    rw [isBigOWith_iff] at hC
    obtain ⟨s, s0, hs⟩ := Metric.eventually_nhds_iff.1 hC
    have near' : ∀ᶠ δ : ℝ in 𝓝 0, |δ| * R < s := by
      have : Tendsto (fun δ : ℝ => |δ| * R) (𝓝 0) (𝓝 (|0| * R)) := (Continuous.tendsto (by fun_prop) _)
      rw [abs_zero, zero_mul] at this
      exact this.eventually_lt_const s0
    refine IsBigO.of_bound (C * R ^ 3) (near'.mono fun δ hδ => ?_)
    refine (norm_integral_le_of_norm_le_const (C := C * R ^ 3 * ‖δ ^ 3‖) (ae_of_all _ fun z => ?_)).trans (by simp)
    have h1 : |δ * r z| ≤ |δ| * R := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hR z) (abs_nonneg _)
    have h2 := hs (y := δ * r z) (by rw [dist_zero_right, Real.norm_eq_abs]; exact h1.trans_lt hδ)
    rw [hφ]
    refine h2.trans ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg _) h1 3).trans (le_of_eq (by ring))) C0
  have hO2 : (fun δ : ℝ => δ ^ 3 * ∫ z, E z * r z ∂optimalPlan ε p p) =O[𝓝 0] fun δ => δ ^ 3 := by
    simpa only [mul_comm] using isBigO_const_mul_self (∫ z, E z * r z ∂optimalPlan ε p p) (fun δ : ℝ => δ ^ 3) (𝓝 0)
  refine ((hO2.sub hO).trans_isLittleO (isLittleO_pow_pow (by norm_num))).congr' (near.mono fun δ hδ => ?_) EventuallyEq.rfl
  -- the identity for small `δ`
  obtain ⟨-, hk⟩ := klDiv_trial (ε := ε) mr hR h0 hδ
  have r0 : ∫ z, r z ∂optimalPlan ε p p = 0 := by
    have := (HasZeroMeans.setIntegral h0 (hr2.integrable one_le_two) MeasurableSet.univ).1
    rwa [preimage_univ, setIntegral_univ] at this
  have iD := hD2.integrable one_le_two
  have iE := hE2.integrable one_le_two
  have ir := hr2.integrable one_le_two
  have iDr : Integrable (fun z => planSlope ε H J z * r z) (optimalPlan ε p p) := hD2.integrable_mul hr2
  have iEr : Integrable (fun z => E z * r z) (optimalPlan ε p p) := hE2.integrable_mul hr2
  have iwr : Integrable (fun z => w z * r z) (optimalPlan ε p p) := hw.integrable_mul hr2
  have ir2 := hr2.integrable_sq
  have iw2 := hw.integrable_sq
  have iT : Integrable (fun z => δ * planSlope ε H J z + δ ^ 2 * E z) (optimalPlan ε p p) := (iD.const_mul δ).add (iE.const_mul (δ ^ 2))
  have e1 : ∫ z, planSlope ε H J z * r z ∂optimalPlan ε p p = ∫ z, w z * r z ∂optimalPlan ε p p := by
    rw [← sub_eq_zero, ← integral_sub iDr iwr, ← ho]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  have e2 : ∫ z, (r z - w z) ^ 2 ∂optimalPlan ε p p = ∫ z, r z ^ 2 ∂optimalPlan ε p p - 2 * ∫ z, w z * r z ∂optimalPlan ε p p + ∫ z, w z ^ 2 ∂optimalPlan ε p p := by
    have k : Integrable (fun z => r z ^ 2 - 2 * (w z * r z)) (optimalPlan ε p p) := ir2.sub (iwr.const_mul 2)
    rw [← integral_const_mul, ← integral_sub ir2 (iwr.const_mul 2), ← integral_add k iw2]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  have e3 : ∫ z, (1 + δ * r z) * (δ * planSlope ε H J z + δ ^ 2 * E z) ∂optimalPlan ε p p =
      ∫ z, (δ * planSlope ε H J z + δ ^ 2 * E z) ∂optimalPlan ε p p + δ ^ 2 * ∫ z, planSlope ε H J z * r z ∂optimalPlan ε p p + δ ^ 3 * ∫ z, E z * r z ∂optimalPlan ε p p := by
    have k : Integrable (fun z => δ * planSlope ε H J z + δ ^ 2 * E z + δ ^ 2 * (planSlope ε H J z * r z)) (optimalPlan ε p p) := iT.add (iDr.const_mul _)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add iT (iDr.const_mul _), ← integral_add k (iEr.const_mul _)]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  have il : Integrable (fun z => (1 + δ * r z) * Real.log (1 + δ * r z)) (optimalPlan ε p p) := by
    obtain ⟨hf, -⟩ := klDiv_trial (ε := ε) mr hR h0 hδ
    have := (isCoupling_trial (ε := ε) mr hR h0 hδ).isProbabilityMeasure
    have hc : ContinuousOn (fun t : ℝ => (1 + t) * Real.log (1 + t)) (Icc (-(|δ| * R)) (|δ| * R)) := by
      refine ContinuousOn.mul (by fun_prop) (ContinuousOn.log (by fun_prop) fun t ht => ?_)
      linarith [ht.1]
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    refine Integrable.of_bound (((mr.const_mul δ).const_add 1).mul (Real.measurable_log.comp ((mr.const_mul δ).const_add 1))).aestronglyMeasurable C (ae_of_all _ fun z => hC (δ * r z) ?_)
    have h1 : |δ * r z| ≤ |δ| * R := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hR z) (abs_nonneg _)
    exact abs_le.1 h1
  have e4 : ∫ z, φ (δ * r z) ∂optimalPlan ε p p = ∫ z, (1 + δ * r z) * Real.log (1 + δ * r z) ∂optimalPlan ε p p - δ ^ 2 / 2 * ∫ z, r z ^ 2 ∂optimalPlan ε p p := by
    have k : Integrable (fun z => (1 + δ * r z) * Real.log (1 + δ * r z) - δ * r z) (optimalPlan ε p p) := il.sub (ir.const_mul _)
    have k' : ∫ z, ((1 + δ * r z) * Real.log (1 + δ * r z) - δ * r z) ∂optimalPlan ε p p = ∫ z, (1 + δ * r z) * Real.log (1 + δ * r z) ∂optimalPlan ε p p := by
      rw [integral_sub il (ir.const_mul _), integral_const_mul, r0, mul_zero, sub_zero]
    rw [← k', ← integral_const_mul, ← integral_sub k (ir2.const_mul _), hφ]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  have hE' : ∀ z : V × V, ⟪H z.1, J z.2⟫ / ε.1 = E z := fun z => by rw [hEd]
  have k0 : klDiv (optimalPlan ε p p) (optimalPlan ε p p) = 0 := klDiv_self _
  simp only [planGain]
  rw [k0, hk, integral_trial mr hR hδ, ENNReal.toReal_zero]
  simp only [hE']
  rw [e3, e1, e2, e4]
  ring

end SGF.Lin
