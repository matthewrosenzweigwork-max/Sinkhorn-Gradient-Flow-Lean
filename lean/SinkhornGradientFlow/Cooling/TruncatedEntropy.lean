module
public import SinkhornGradientFlow.Cooling.Truncation

/-! # The truncated entropy and the mean divergence (l. 2357–2365 and 10677–10719) -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.CoolText
open CoolStart
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- **l. 2357–2365 and 10677–10719**: the truncation. `A` is the set of initial positions with `‖x‖ ≤ R` and density between `1/R` and `R`, `u = q₀(A)`, `μ t` is the normalized image of
`q₀` restricted to `A`, `ent t` its differential entropy and `D t` the mean of the divergence -/
theorem truncated_entropy {p : PTwo V} (hp : HasGaussianMoment p.meas) (e : ℝ → Coeff) (he : AntitoneOn (fun t => (e t).1) (Ici 0)) {q : ℝ → PTwo V} (hq : IsFlow e p q)
    {f : V → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hd : (q 0).meas = volume.withDensity fun x => ENNReal.ofReal (f x)) :
    ∃ Φ : ℝ → V → V, (∀ x, Φ 0 x = x) ∧ (∀ t ≥ 0, Measurable (Φ t) ∧ (q t).meas = (q 0).meas.map (Φ t)) ∧
      (∀ x, ∀ t ≥ 0, IntervalIntegrable (fun s => velocity (e s) (q s) p (Φ s x)) volume 0 t ∧ Φ t x = x + ∫ s in (0 : ℝ)..t, velocity (e s) (q s) p (Φ s x)) ∧
      ∀ R : ℝ, let A : Set V := {x | ‖x‖ ≤ R ∧ R⁻¹ ≤ f x ∧ f x ≤ R}
        1 / 2 ≤ (q 0).meas.real A →
        let u : ℝ := (q 0).meas.real A
        let μ : ℝ → Measure V := fun t => ((ENNReal.ofReal u)⁻¹ • (q 0).meas.restrict A).map (Φ t)
        let ent : ℝ → ℝ := fun t => -∫ x, Real.log ((μ t).rnDeriv volume x).toReal ∂μ t
        let D : ℝ → ℝ := fun t => ∫ x, divergence (velocity (e t) (q t) p) x ∂μ t
        (∀ t ≥ 0, μ t ≪ volume ∧ Integrable (fun x => Real.log ((μ t).rnDeriv volume x).toReal) (μ t) ∧ IntervalIntegrable D volume 0 t ∧
          ent t - ent 0 = ∫ s in (0 : ℝ)..t, D s) ∧
        (∀ t ≥ 0, (e t).1 * ∫ x, divergence (velocity (e t) (q t) p) x ∂(q t).meas - u * (e t).1 * D t ≤ √(1 - u) * √(∫ y, ‖y‖ ^ 4 ∂p.meas)) ∧
        ∃ B : ℝ, (∀ t ≥ 0, ent t ≤ B) ∧ ∀ T ≥ 0, IntervalIntegrable (fun t => (e t).1 * D t) volume 0 T ∧
          (∫ t in (0 : ℝ)..T, (e t).1 * D t) ≤ (e 0).1 * (B - ent 0) := by
  obtain ⟨hqc, ⟨M, hM⟩, Φ, h0, hsol, hΦ, hinj, hlaw, hint, hbd⟩ := exists_flow_data hp he hq
  have hΦm (t : ℝ) (ht : 0 ≤ t) : Measurable (Φ t) :=
    (hΦ.comp_continuous (f := fun x : V => (t, x)) (by fun_prop) fun x => ⟨ht, mem_univ x⟩).measurable
  refine ⟨Φ, h0, fun t ht => ⟨hΦm t ht, hlaw t ht⟩, hint, fun R => ?_⟩
  intro A hu u μ ent D
  have hq0 : IsProbabilityMeasure (q 0).meas := inferInstance
  have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have hu2 : u⁻¹ ≤ 2 := by rw [inv_le_comm₀ hu0 two_pos]; linarith [hu]
  have hAm : MeasurableSet A := (measurableSet_le measurable_norm measurable_const).inter
    ((measurableSet_le measurable_const hf).inter (measurableSet_le hf measurable_const))
  obtain ⟨hκ, hr, L, hL⟩ := truncation_bound hf hf0 hd hAm (R := R) (fun x hx => hx) hu
  have hκP : IsProbabilityMeasure (normRestrict (q 0).meas A) := isProbabilityMeasure_normRestrict hu0
  obtain ⟨D', hDm, hDe, hDB, hDi, hent⟩ := entropy_along_flow hp he hqc h0 hsol hΦ hinj hbd hκ hr hL
  have hDD (t : ℝ) (ht : 0 ≤ t) : D' t = D t := hDe t ht
  have hμ (t : ℝ) : μ t = (normRestrict (q 0).meas A).map (Φ t) := rfl
  have hentE (t : ℝ) : ent t = -∫ x, logDensity ((normRestrict (q 0).meas A).map (Φ t)) x ∂((normRestrict (q 0).meas A).map (Φ t)) := rfl
  have hH (t : ℝ) (ht : 0 ≤ t) : ent t = ent 0 + ∫ s in (0 : ℝ)..t, D' s := by
    have h1 := (hent t ht).2.2
    have h2 := (hent 0 le_rfl).2.2
    rw [intervalIntegral.integral_same, add_zero] at h2
    rw [hentE, hentE, h1, h2]
  have hDt (t : ℝ) (ht : 0 ≤ t) : EqOn D' D (uIcc 0 t) := fun s hs => by
    rw [uIcc_of_le ht] at hs
    exact hDD s hs.1
  have hDt' (t : ℝ) (ht : 0 ≤ t) : EqOn D' D (uIoc 0 t) := (hDt t ht).mono uIoc_subset_uIcc
  refine ⟨fun t ht => ⟨(hent t ht).1, (hent t ht).2.1, (hDi 0 t le_rfl ht).congr (hDt' t ht), ?_⟩, fun t ht => ?_, ?_⟩
  · rw [hH t ht, add_sub_cancel_left]
    exact intervalIntegral.integral_congr (hDt t ht)
  · have h1 := (integral_divergence_velocity (e t) (q t) hp).1
    have h2 : Integrable (fun x => divergence (velocity (e t) (q t) p) (Φ t x)) (q 0).meas := by
      rw [hlaw t ht] at h1
      exact h1.comp_measurable (hΦm t ht)
    have h3 : ∫ x, divergence (velocity (e t) (q t) p) x ∂(q t).meas = ∫ x, divergence (velocity (e t) (q t) p) (Φ t x) ∂(q 0).meas := by
      conv_lhs => rw [hlaw t ht]
      rw [hlaw t ht] at h1
      exact integral_map (hΦm t ht).aemeasurable h1.aestronglyMeasurable
    have h4 : u * D t = ∫ x in A, divergence (velocity (e t) (q t) p) (Φ t x) ∂(q 0).meas := by
      have h5 : D t = ∫ x, divergence (velocity (e t) (q t) p) (Φ t x) ∂(normRestrict (q 0).meas A) := by
        have h6 : Continuous fun x : V => divergence (velocity (e t) (q t) p) x :=
          (continuous_divergence_triple hp).comp (by fun_prop : Continuous fun x : V => (((e t, q t) : Coeff × PTwo V), x))
        exact integral_map (hΦm t ht).aemeasurable h6.aestronglyMeasurable
      rw [h5, integral_normRestrict]
      exact mul_inv_cancel_left₀ hu0.ne' _
    have h5 := setIntegral_divergence_le (e t) (q t) hp (hΦm t ht) (hlaw t ht) Aᶜ
    rw [probReal_compl_eq_one_sub hAm] at h5
    have h6 := integral_add_compl hAm h2
    refine le_trans (le_of_eq ?_) h5
    rw [h3, ← h6, mul_right_comm, h4]
    ring
  · -- the upper bound of the entropy
    have hB (t : ℝ) (ht : 0 ≤ t) : ent t ≤ 2 * M + ∫ x : V, Real.exp (-‖x‖ ^ 2) := by
      have hP : IsProbabilityMeasure ((normRestrict (q 0).meas A).map (Φ t)) :=
        (Measure.isProbabilityMeasure_map_iff (hΦm t ht).aemeasurable).2 hκP
      have i1 : Integrable (fun x : V => ‖x‖ ^ 2) (q t).meas := (q t).integrable_sq
      have i2 : Integrable (fun x : V => ‖Φ t x‖ ^ 2) (q 0).meas := by
        rw [hlaw t ht] at i1
        exact i1.comp_measurable (hΦm t ht)
      have i3 : Integrable (fun x : V => ‖x‖ ^ 2) ((normRestrict (q 0).meas A).map (Φ t)) :=
        (integrable_map_measure (by fun_prop) (hΦm t ht).aemeasurable).2 (Integrable.normRestrict hu0 i2)
      refine (neg_integral_logDensity_le (hent t ht).1 (hent t ht).2.1 i3).trans ?_
      gcongr
      rw [integral_map (hΦm t ht).aemeasurable (by fun_prop), integral_normRestrict]
      have h1 : ∫ x in A, ‖Φ t x‖ ^ 2 ∂(q 0).meas ≤ M := by
        refine (setIntegral_le_integral i2 (ae_of_all _ fun _ => sq_nonneg _)).trans ?_
        have h2 := hM t ht
        rwa [hlaw t ht, integral_map (hΦm t ht).aemeasurable (by fun_prop)] at h2
      exact mul_le_mul hu2 h1 (integral_nonneg fun _ => sq_nonneg _) two_pos.le
    refine ⟨_, hB, fun T hT => ?_⟩
    obtain ⟨h1, h2⟩ := integral_coeff_mul_le he (H := ent) hDm hDB hDi hH hB hT
    refine ⟨h1.congr fun t ht => ?_, ?_⟩
    · simp only [hDt' T hT ht]
    · refine le_trans (le_of_eq (intervalIntegral.integral_congr fun t ht => ?_)) h2
      simp only [hDt T hT ht]

end SGF.CoolText
