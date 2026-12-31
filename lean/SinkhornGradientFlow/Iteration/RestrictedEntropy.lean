module
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.Flow.EntropyFlow
public import SinkhornGradientFlow.Iteration.IterMap
import SinkhornGradientFlow.Iteration.CommonMoment
import SinkhornGradientFlow.Iteration.Discard
import SinkhornGradientFlow.Iteration.Speed
import SinkhornGradientFlow.Iteration.Growth
import SinkhornGradientFlow.Nested.Trim
import SinkhornGradientFlow.Flow.JacobianWeight
import TauCeti.Probability.Distributions.Gaussian.Density

/-! # The entropy of the restricted measures

Manuscript, Section 7.2, lines 9032–9058: the laws `μ_j` of `X_j` restricted to the retained positions, their densities, and
`∑ ∫ log det DT_j dμ_j = H(μ_0) - H(μ_n) ≤ C`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF

section general
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- the change of variables for a measure carried by a set on which the map is injective with positive Jacobian -/
theorem density_map_of_injOn {μ : Measure V} [IsFiniteMeasure μ] (hμ : μ ≪ volume) {B : Set V} (hB : MeasurableSet B)
    (hμB : ∀ᵐ x ∂μ, x ∈ B) {T : V → V} (hT : Differentiable ℝ T) (hinj : InjOn T B) (hdet : ∀ x ∈ B, 0 < (fderiv ℝ T x).det) :
    μ.map T ≪ volume ∧
      ∀ᵐ x ∂μ, (μ.map T).rnDeriv volume (T x) * ENNReal.ofReal (fderiv ℝ T x).det = μ.rnDeriv volume x := by
  have hTm : Measurable T := hT.continuous.measurable
  have hdm : Measurable fun x => (fderiv ℝ T x).det := ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ T)
  have hd (x : V) (hx : x ∈ B) : ENNReal.ofReal |(fderiv ℝ T x).det| = ENNReal.ofReal (fderiv ℝ T x).det := by
    rw [abs_of_pos (hdet x hx)]
  have cv (A : Set V) (hA : MeasurableSet A) (hAB : A ⊆ B) (F : V → ℝ≥0∞) :
      ∫⁻ y in T '' A, F y = ∫⁻ x in A, ENNReal.ofReal (fderiv ℝ T x).det * F (T x) := by
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA (fun x _ => (hT x).hasFDerivAt.hasFDerivWithinAt)
      (hinj.mono hAB) F]
    exact setLIntegral_congr_fun hA fun x hx => by simp only [hd x (hAB hx)]
  have hBc : μ Bᶜ = 0 := hμB
  have hac : μ.map T ≪ volume := by
    refine Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
    rw [Measure.map_apply hTm hN]
    set A := T ⁻¹' N ∩ B with hA
    have hAm : MeasurableSet A := (hTm hN).inter hB
    have h1 : ∫⁻ x in A, ENNReal.ofReal (fderiv ℝ T x).det = 0 := by
      have := cv A hAm inter_subset_right fun _ => 1
      simp only [mul_one, lintegral_one, Measure.restrict_apply_univ] at this
      rw [← this]
      exact measure_mono_null (by rintro _ ⟨x, hx, rfl⟩; exact hx.1) hN0
    rw [setLIntegral_eq_zero_iff hAm hdm.ennreal_ofReal] at h1
    have h2 : volume A = 0 := by
      refine measure_mono_null (fun x hx => ?_) h1
      simp only [mem_compl_iff, mem_setOf_eq, Classical.not_imp]
      exact ⟨hx, (ENNReal.ofReal_pos.2 (hdet x hx.2)).ne'⟩
    have h3 : μ (T ⁻¹' N) ≤ μ A + μ Bᶜ := (measure_mono fun x hx => by
      by_cases hb : x ∈ B
      · exact Or.inl ⟨hx, hb⟩
      · exact Or.inr hb).trans (measure_union_le _ _)
    rw [hμ h2, hBc, add_zero] at h3
    exact nonpos_iff_eq_zero.1 h3
  refine ⟨hac, ?_⟩
  have hfin : IsFiniteMeasure (μ.map T) := Measure.isFiniteMeasure_map μ T
  set ρ' := (μ.map T).rnDeriv volume with hρ'
  have hρ'm : Measurable ρ' := Measure.measurable_rnDeriv _ _
  have key : (fun x => ρ' (T x) * ENNReal.ofReal (fderiv ℝ T x).det) =ᵐ[volume.restrict B] μ.rnDeriv volume := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite ((hρ'm.comp hTm).mul hdm.ennreal_ofReal) (Measure.measurable_rnDeriv _ _)
      fun s hs _ => ?_
    rw [Measure.restrict_restrict hs]
    have hA : MeasurableSet (s ∩ B) := hs.inter hB
    have hTA : MeasurableSet (T '' (s ∩ B)) := hA.image_of_continuousOn_injOn hT.continuous.continuousOn (hinj.mono inter_subset_right)
    calc _ = ∫⁻ x in s ∩ B, ENNReal.ofReal (fderiv ℝ T x).det * ρ' (T x) := by simp only [mul_comm]
      _ = ∫⁻ y in T '' (s ∩ B), ρ' y := (cv _ hA inter_subset_right _).symm
      _ = μ.map T (T '' (s ∩ B)) := Measure.setLIntegral_rnDeriv hac _
      _ = μ (T ⁻¹' (T '' (s ∩ B))) := Measure.map_apply hTm hTA
      _ = μ (s ∩ B) := by
          refine measure_congr ?_
          filter_upwards [hμB] with x hx
          refine ⟨?_, fun hx' => ⟨x, hx', rfl⟩⟩
          rintro ⟨y, hy, hyx⟩
          have := hinj hy.2 hx hyx
          exact this ▸ hy
      _ = _ := (Measure.setLIntegral_rnDeriv hμ _).symm
  rw [Filter.EventuallyEq, ae_restrict_iff' hB] at key
  filter_upwards [hμ.ae_le key, hμB] with x h1 h2 using h1 h2

/-- the entropy after one step, with the integrability of the logarithm of the density -/
theorem negEntropy_map_of_injOn {μ : Measure V} [IsFiniteMeasure μ] (hμ : μ ≪ volume) {B : Set V} (hB : MeasurableSet B)
    (hμB : ∀ᵐ x ∂μ, x ∈ B) {T : V → V} (hT : Differentiable ℝ T) (hinj : InjOn T B) (hdet : ∀ x ∈ B, 0 < (fderiv ℝ T x).det)
    (hl : Integrable (fun x => Real.log (fderiv ℝ T x).det) μ) (hi : Integrable (logDensity μ) μ) :
    Integrable (logDensity (μ.map T)) (μ.map T) ∧
      ∫ x, Real.log (fderiv ℝ T x).det ∂μ = negEntropy μ - negEntropy (μ.map T) := by
  obtain ⟨hac, h1⟩ := density_map_of_injOn hμ hB hμB hT hinj hdet
  have hTm : Measurable T := hT.continuous.measurable
  have hfin : IsFiniteMeasure (μ.map T) := Measure.isFiniteMeasure_map μ T
  have e : ∀ᵐ x ∂μ, logDensity (μ.map T) (T x) = logDensity μ x - Real.log (fderiv ℝ T x).det := by
    filter_upwards [h1, hμB, Measure.rnDeriv_pos hμ, hμ.ae_le (Measure.rnDeriv_lt_top μ volume)] with x h2 h3 h4 h5
    have hd := hdet x h3
    have h6 : ((μ.map T).rnDeriv volume (T x)).toReal * (fderiv ℝ T x).det = (μ.rnDeriv volume x).toReal := by
      rw [← h2, ENNReal.toReal_mul, ENNReal.toReal_ofReal hd.le]
    have h7 : 0 < (μ.rnDeriv volume x).toReal := ENNReal.toReal_pos h4.ne' h5.ne
    have h8 : ((μ.map T).rnDeriv volume (T x)).toReal ≠ 0 := by
      intro h; rw [h, zero_mul] at h6; exact h7.ne h6
    rw [logDensity, logDensity, ← h6, Real.log_mul h8 hd.ne']
    ring
  have h2 : Integrable (fun x => logDensity (μ.map T) (T x)) μ := (hi.sub hl).congr (e.mono fun x hx => hx.symm)
  have hm := measurable_logDensity (μ.map T)
  have ent (q : Measure V) [IsFiniteMeasure q] (hq : q ≪ volume) : negEntropy q = ∫ x, logDensity q x ∂q := integral_rnDeriv_smul hq
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable hTm.aemeasurable).2 h2, ?_⟩
  rw [ent μ hμ, ent _ hac, integral_map hTm.aemeasurable hm.aestronglyMeasurable, integral_congr_ae e, integral_sub hi hl]
  ring

/-- the lower bound of the entropy by the second moment -/
theorem neg_le_negEntropy {μ : Measure V} [IsFiniteMeasure μ] (hμ : μ ≪ volume) (hi : Integrable (logDensity μ) μ)
    (h2 : Integrable (fun x : V => ‖x‖ ^ 2) μ) :
    -((∫ x : V, Real.exp (-‖x‖ ^ 2)) + ∫ x, ‖x‖ ^ 2 ∂μ) ≤ negEntropy μ := by
  have i1 : Integrable fun x : V => (μ.rnDeriv volume x).toReal * logDensity μ x := by
    have := (integrable_rnDeriv_smul_iff (f := logDensity μ) hμ).2 hi
    exact this
  have i2 : Integrable fun x : V => (μ.rnDeriv volume x).toReal * ‖x‖ ^ 2 := (integrable_rnDeriv_smul_iff (f := fun x : V => ‖x‖ ^ 2) hμ).2 h2
  have e2 : ∫ x : V, (μ.rnDeriv volume x).toReal * ‖x‖ ^ 2 = ∫ x, ‖x‖ ^ 2 ∂μ := integral_rnDeriv_smul (f := fun x : V => ‖x‖ ^ 2) hμ
  have i3 := integrable_exp_neg_norm_sq (V := V)
  rw [← e2, ← integral_add i3 i2, ← integral_neg, negEntropy]
  refine integral_mono (i3.add i2).neg i1 fun x => ?_
  simp only
  set t := (μ.rnDeriv volume x).toReal with ht
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  have es : 0 < Real.exp (-‖x‖ ^ 2) := Real.exp_pos _
  change -(Real.exp (-‖x‖ ^ 2) + t * ‖x‖ ^ 2) ≤ t * Real.log t
  rcases ht0.eq_or_lt with h0 | h0
  · rw [← h0]; simp [es.le]
  · have h3 := Real.log_le_sub_one_of_pos (div_pos es h0)
    rw [Real.log_div es.ne' h0.ne', Real.log_exp] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 ht0
    have h5 : t * (Real.exp (-‖x‖ ^ 2) / t - 1) = Real.exp (-‖x‖ ^ 2) - t := by field_simp
    rw [h5] at h4
    linarith

end general

/-- the logarithm of the density of the restricted Gaussian is integrable -/
theorem integrable_logDensity_restrict_stdGaussian (d : ℕ) {S : Set (E d)} (hS : MeasurableSet S) :
    Integrable (logDensity ((stdGaussian (E d)).restrict S)) ((stdGaussian (E d)).restrict S) ∧
      negEntropy ((stdGaussian (E d)).restrict S) ≤ 0 := by
  obtain ⟨hac, hle⟩ := rnDeriv_stdGaussian_le d
  have hacS : (stdGaussian (E d)).restrict S ≪ volume := Measure.restrict_le_self.absolutelyContinuous.trans hac
  have hr := Measure.rnDeriv_restrict (stdGaussian (E d)) (volume : Measure (E d)) hS
  have h1 := Probability.map_smul_stdGaussian_eq_withDensity_norm (E d) (c := 1) one_ne_zero
  have e : (stdGaussian (E d)).map (fun x => (1 : ℝ) • x) = stdGaussian (E d) := by simp
  rw [e] at h1
  set c : ℝ := (2 * Real.pi * 1 ^ 2) ^ (-(Module.finrank ℝ (E d) : ℝ) / 2) with hc
  have hc0 : 0 < c := by positivity
  have hm : Measurable fun x : E d => ENNReal.ofReal (c * Real.exp (-‖x‖ ^ 2 / (2 * 1 ^ 2))) := by fun_prop
  have h2 := Measure.rnDeriv_withDensity (volume : Measure (E d)) hm
  rw [← h1] at h2
  have h3 : ∀ᵐ x ∂(stdGaussian (E d)).restrict S, logDensity ((stdGaussian (E d)).restrict S) x = Real.log c - ‖x‖ ^ 2 / 2 := by
    filter_upwards [hacS.ae_le hr, hacS.ae_le h2, ae_restrict_mem hS] with x a1 a2 a3
    rw [logDensity, a1, indicator_of_mem a3, a2, ENNReal.toReal_ofReal (by positivity), Real.log_mul hc0.ne' (Real.exp_pos _).ne',
      Real.log_exp]
    ring
  constructor
  · have i1 : Integrable (fun x : E d => ‖x‖ ^ 2) (stdGaussian (E d)) :=
      (IsGaussian.memLp_two_id (μ := stdGaussian (E d))).integrable_norm_pow two_ne_zero
    refine Integrable.congr ?_ (h3.mono fun x hx => hx.symm)
    exact (integrable_const _).sub (i1.restrict.div_const 2)
  · have : negEntropy ((stdGaussian (E d)).restrict S) = ∫ x, logDensity ((stdGaussian (E d)).restrict S) x ∂(stdGaussian (E d)).restrict S :=
      integral_rnDeriv_smul hacS
    rw [this]
    refine integral_nonpos_of_ae ?_
    filter_upwards [hacS.ae_le hr, hacS.ae_le (Measure.rnDeriv_lt_top (stdGaussian (E d)) volume),
      ae_restrict_of_ae hle, ae_restrict_mem hS] with x a1 a2 a3 a4
    rw [logDensity, a1, indicator_of_mem a4]
    exact Real.log_nonpos ENNReal.toReal_nonneg (by simpa using (ENNReal.toReal_le_toReal a2.ne ENNReal.one_ne_top).2 a3)

/-- **l. 9039–9058**: the restricted laws `μ_j`, their densities and the entropy identity -/
theorem restricted_entropy (d : ℕ) (ε : Coeff) : ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ (γ p : PTwo (E d)) (U : E d → ℝ),
    γ.meas = stdGaussian (E d) → IsMatchedTarget ε p U →
    ∀ h δ : ℝ, 0 < h → h ≤ η → 0 < δ → δ ^ 2 ≤ η → ∀ (n : ℕ) (S : Set (E d)), MeasurableSet S →
      (∀ x ∈ S, ∀ j < n, ‖iterMap ε p h γ j x‖ ≤ δ / √h) →
      let Q (j : ℕ) : PTwo (E d) := iterate ε p (fun _ => h) γ j
      let μ (j : ℕ) : Measure (E d) := (γ.meas.restrict S).map (iterMap ε p h γ j)
      (∀ j : ℕ, μ j ≤ (Q j).meas ∧ μ (j + 1) = (μ j).map (stepMap ε p h (Q j))) ∧ (∀ j ≤ n, μ j ≪ volume) ∧
      (∀ j < n, ∀ᵐ x ∂(μ j), (μ (j + 1)).rnDeriv volume (stepMap ε p h (Q j) x) *
        ENNReal.ofReal (fderiv ℝ (stepMap ε p h (Q j)) x).det = (μ j).rnDeriv volume x) ∧
      ∑ j ∈ Finset.range n, ∫ x, Real.log (fderiv ℝ (stepMap ε p h (Q j)) x).det ∂(μ j) = negEntropy (μ 0) - negEntropy (μ n) ∧
      negEntropy (μ 0) ≤ 0 ∧ -C ≤ negEntropy (μ n) := by
  obtain ⟨a, M, ha, H⟩ := common_gaussian_moment d ε
  obtain ⟨η, hη, hη1, H1⟩ := exists_small_derivative d ε
  obtain ⟨C₂, hC₂, H2⟩ := exists_second_moment_bound (E d) ha M
  have hG : 0 ≤ ∫ x : E d, Real.exp (-‖x‖ ^ 2) := integral_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨(∫ x : E d, Real.exp (-‖x‖ ^ 2)) + C₂, η, by linarith, hη, fun γ p U hγ hU h δ h0 hh hδ hδ1 n S hS hSR => ?_⟩
  intro Q μ
  obtain ⟨hp, hQ, -⟩ := H p U hU
  have hQ := hQ γ hγ (fun _ => h) fun _ => ⟨h0.le, hh.trans hη1⟩
  have hpG := hasGaussianMoment_of_mem_gaussianSet ha hp
  have mp (j : ℕ) : MeasurePreserving (iterMap ε p h γ j) γ.meas (Q j).meas := measurePreserving_iterMap ε p h γ j
  have hfin (j : ℕ) : IsFiniteMeasure (μ j) := Measure.isFiniteMeasure_map _ _
  have c1 (j : ℕ) : μ j ≤ (Q j).meas := by
    rw [← (mp j).map_eq]
    exact Measure.map_mono Measure.restrict_le_self (mp j).measurable
  have c2 (j : ℕ) : μ (j + 1) = (μ j).map (stepMap ε p h (Q j)) := by
    rw [Measure.map_map (measurable_stepMap ε p h (Q j)) (mp j).measurable]
    rfl
  set B := Metric.closedBall (0 : E d) (δ / √h) with hB
  have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have c3 (j : ℕ) (hj : j < n) : ∀ᵐ x ∂μ j, x ∈ B := by
    refine (ae_map_iff (p := fun x => x ∈ B) (mp j).measurable.aemeasurable hBm).2 ?_
    filter_upwards [ae_restrict_mem hS] with x hx
    simpa [hB] using hSR x hx j hj
  have st (j : ℕ) := stepMap_monotone (ε := ε) (R := δ / √h) hpG h0.le (Q j) fun x hx => H1 γ p U hγ hU h δ h0 hh hδ hδ1 j x hx
  have hT (j : ℕ) : Differentiable ℝ (stepMap ε p h (Q j)) := fun x => (hasFDerivAt_stepMap hpG h (Q j) x).differentiableAt
  have hdet (j : ℕ) (x : E d) (hx : x ∈ B) : 0 < (fderiv ℝ (stepMap ε p h (Q j)) x).det :=
    lt_of_lt_of_le (by positivity) ((st j).2.2 x (by simpa [hB] using hx)).1
  have hlog (j : ℕ) (hj : j < n) : Integrable (fun x => Real.log (fderiv ℝ (stepMap ε p h (Q j)) x).det) (μ j) := by
    have hm : Measurable fun x => Real.log (fderiv ℝ (stepMap ε p h (Q j)) x).det :=
      (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ _)).log
    have hcont : ContinuousOn (fun x => Real.log (fderiv ℝ (stepMap ε p h (Q j)) x).det) B := by
      have cV : ContDiff ℝ 1 (velocity ε (Q j) p) :=
        (contDiff_condMean_of ε (q := Q j) (Or.inl hpG) 1).sub (contDiff_condMean_of ε (q := Q j) (ν := Q j) (Or.inr rfl) 1)
      have cT : ContDiff ℝ 1 (stepMap ε p h (Q j)) := contDiff_id.add (cV.const_smul h)
      have : Continuous fun x => (fderiv ℝ (stepMap ε p h (Q j)) x).det :=
        ContinuousLinearMap.continuous_det.comp (cT.continuous_fderiv (by norm_num))
      exact this.continuousOn.log fun x hx => (hdet j x hx).ne'
    obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : E d) (δ / √h)).exists_bound_of_continuousOn hcont
    exact Integrable.of_bound hm.aestronglyMeasurable K ((c3 j hj).mono fun x hx => hK x hx)
  have e0 : μ 0 = (stdGaussian (E d)).restrict S := by
    change (γ.meas.restrict S).map (fun x => x) = _
    rw [Measure.map_id', hγ]
  obtain ⟨z1, z2⟩ := integrable_logDensity_restrict_stdGaussian d hS
  have ind : ∀ j ≤ n, μ j ≪ volume ∧ Integrable (logDensity (μ j)) (μ j) ∧
      ∑ i ∈ Finset.range j, ∫ x, Real.log (fderiv ℝ (stepMap ε p h (Q i)) x).det ∂(μ i) = negEntropy (μ 0) - negEntropy (μ j) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨?_, by rw [e0]; exact z1, by simp⟩
      rw [e0]; exact Measure.restrict_le_self.absolutelyContinuous.trans (rnDeriv_stdGaussian_le d).1
    | succ j ih =>
      intro hj
      obtain ⟨i1, i2, i3⟩ := ih (by omega)
      have := hfin j
      obtain ⟨k1, -⟩ := density_map_of_injOn i1 hBm (c3 j hj) (hT j) (st j).2.1 (hdet j)
      obtain ⟨k2, k3⟩ := negEntropy_map_of_injOn i1 hBm (c3 j hj) (hT j) (st j).2.1 (hdet j) (hlog j hj) i2
      rw [← c2] at k1 k2 k3
      exact ⟨k1, k2, by rw [Finset.sum_range_succ, i3, k3]; ring⟩
  refine ⟨fun j => ⟨c1 j, c2 j⟩, fun j hj => (ind j hj).1, fun j hj => ?_, (ind n le_rfl).2.2, by rw [e0]; exact z2, ?_⟩
  · have := hfin j
    rw [c2 j]
    exact (density_map_of_injOn (ind j hj.le).1 hBm (c3 j hj) (hT j) (st j).2.1 (hdet j)).2
  · have := hfin n
    have i1 : Integrable (fun x : E d => ‖x‖ ^ 2) (Q n).meas := (Q n).memLp_id.integrable_norm_pow two_ne_zero
    refine le_trans ?_ (neg_le_negEntropy (ind n le_rfl).1 (ind n le_rfl).2.1 (i1.mono_measure (c1 n)))
    have : ∫ x, ‖x‖ ^ 2 ∂μ n ≤ ∫ x, ‖x‖ ^ 2 ∂(Q n).meas := integral_mono_measure (c1 n) (ae_of_all _ fun x => sq_nonneg _) i1
    linarith [H2 _ (hQ n)]

end SGF
