module
public import SinkhornGradientFlow.Flow.Wellposed
public import SinkhornGradientFlow.Flow.CutoffFlow
public import SinkhornGradientFlow.Flow.JacobianWeight
public import SinkhornGradientFlow.Flow.MeanDivergence

/-! # The time integral of the mean divergence

The estimate behind (avgdiv) in the proof of Lemma 3.4 of the manuscript (lines 3254–3322), along one characteristic
curve. Instead of a set where the initial density is bounded above and below, we use the starting points where it is
bounded above and whose characteristic stays in a large ball; the contribution of the remaining labels is controlled
by the upper bound of the divergence. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {p : PTwo V}

theorem continuous_divergence {T : Type*} [TopologicalSpace T] {v : T → V → V}
    (h : Continuous fun z : T × V => fderiv ℝ (v z.1) z.2) : Continuous fun z : T × V => divergence (v z.1) z.2 := by
  have hl : Continuous fun A : V →L[ℝ] V => LinearMap.trace ℝ V A.toLinearMap :=
    LinearMap.continuous_of_finiteDimensional ((LinearMap.trace ℝ V).comp (ContinuousLinearMap.coeLM ℝ))
  exact hl.comp h

/-- the set of starting points whose characteristic, computed with the cut-off flow, stays in the ball -/
theorem isClosed_setOf_forall_norm_le {Φ : ℝ → V → V} (hΦ : Continuous (Function.uncurry Φ)) (T R : ℝ) :
    IsClosed {x | ∀ t ∈ Icc 0 T, ‖Φ t x‖ ≤ R} := by
  have e : {x | ∀ t ∈ Icc 0 T, ‖Φ t x‖ ≤ R} = ⋂ t ∈ Icc 0 T, {x | ‖Φ t x‖ ≤ R} := by ext x; simp
  rw [e]
  exact isClosed_biInter fun t _ => isClosed_le (hΦ.comp (continuous_const.prodMk continuous_id)).norm continuous_const

/-- **exhaustion**: cut-off flows describing all characteristics up to a set of labels of small probability -/
theorem exists_cutoff_exhaustion {v : ℝ → V → V} (hv : Continuous (Function.uncurry v))
    (hd : ∀ t, Differentiable ℝ (v t)) (hdc : Continuous fun z : ℝ × V => fderiv ℝ (v z.1) z.2) {T : ℝ} (hT : 0 ≤ T)
    {X₀ : Lp V 2 P} {Y : Ω → ℝ → V} (hY0 : ∀ w, Y w 0 = X₀ w) (hY : ∀ᵐ w ∂P, IsPath v T (Y w)) {η : ℝ} (hη : 0 < η) :
    ∃ (Φ : ℝ → V → V) (R : ℝ) (S : Set V), Continuous (Function.uncurry Φ) ∧ Function.Injective (Φ T) ∧
      Differentiable ℝ (Φ T) ∧ MeasurableSet S ∧ (∀ x ∈ S, ‖x‖ ≤ R) ∧ (∀ x ∈ S, ‖Φ T x‖ ≤ R) ∧
      (∀ x ∈ S, (fderiv ℝ (Φ T) x).det = Real.exp (∫ t in (0 : ℝ)..T, divergence (v t) (Φ t x))) ∧
      (∀ᵐ w ∂P, X₀ w ∈ S → ∀ t ∈ Icc 0 T, Y w t = Φ t (X₀ w)) ∧ (lawOf X₀).meas.real Sᶜ ≤ η := by
  choose Φ h1 h2 h3 h4 h5 h6 using fun n : ℕ => exists_cutoff_flow hv hd hdc hT (n : ℝ)
  set S : ℕ → Set V := fun n => {x | ∀ t ∈ Icc 0 T, ‖Φ n t x‖ ≤ n} with hS
  have hSm (n) : MeasurableSet (S n) := (isClosed_setOf_forall_norm_le (h1 n) T n).measurableSet
  have hmono : Monotone S := by
    intro n k hnk x hx t ht
    have hp := (h5 n x hx).1
    have hle : (n : ℝ) ≤ k := by exact_mod_cast hnk
    have h7 := h6 k _ hp (fun s hs => (hx s hs).trans hle) t ht
    simp only [h2 n x] at h7
    rw [h7]
    exact (hx t ht).trans hle
  have hcover : ∀ᵐ x ∂(lawOf X₀).meas, x ∈ ⋃ n, S n := by
    have hm : MeasurableSet (⋃ n, S n) := MeasurableSet.iUnion hSm
    rw [lawOf_meas]
    refine (ae_map_iff (p := fun x => x ∈ ⋃ n, S n) (Lp.stronglyMeasurable X₀).measurable.aemeasurable hm).2 ?_
    filter_upwards [hY] with w hw
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn (isPath_iff.1 hw).1.continuousOn
    obtain ⟨n, hn⟩ := exists_nat_ge C
    refine mem_iUnion.2 ⟨n, fun t ht => ?_⟩
    have h7 := h6 n _ hw (fun s hs => (hC s hs).trans hn) t ht
    rw [hY0] at h7
    rw [h7]
    exact (hC t ht).trans hn
  have hlim : Tendsto (fun n => (lawOf X₀).meas.real (S n)ᶜ) atTop (𝓝 0) := by
    have h7 := tendsto_measure_iUnion_atTop (μ := (lawOf X₀).meas) hmono
    have h8 : (lawOf X₀).meas (⋃ n, S n) = 1 := (prob_compl_eq_zero_iff (MeasurableSet.iUnion hSm)).1 (mem_ae_iff.1 hcover)
    rw [h8] at h7
    have h9 := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h7
    have h10 : Tendsto (fun n => 1 - (lawOf X₀).meas.real (S n)) atTop (𝓝 (1 - 1)) := tendsto_const_nhds.sub h9
    rw [sub_self] at h10
    exact h10.congr fun n => (probReal_compl_eq_one_sub (hSm n)).symm
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hη)).exists
  refine ⟨Φ n, n, S n, h1 n, h3 n, h4 n, hSm n, fun x hx => ?_, fun x hx => hx T ⟨hT, le_rfl⟩, fun x hx => (h5 n x hx).2,
    ?_, hn.le⟩
  · have := hx 0 ⟨le_rfl, hT⟩
    rwa [h2] at this
  · filter_upwards [hY] with w hw hx t ht
    exact hw.eqOn hv hd hdc hT (h5 n _ hx).1 (by rw [hY0, h2]) ht

/-- **the time integral of the mean divergence** along a characteristic curve: a term independent of the time, up to
the logarithm of a bound for the initial density, and the contribution of the labels where that bound fails -/
theorem IsCharacteristicCurve.integral_divergence_le {ε : ℝ → Coeff} (hε : Continuous ε) (hp : HasGaussianMoment p.meas)
    {X : ℝ → Lp V 2 P} (h : IsCharacteristicCurve ε p X) (h0 : (lawOf (X 0)).meas ≪ volume) {T : ℝ} (hT : 0 ≤ T)
    (hφ : IntervalIntegrable (fun t => ∫ x, divergence (velocity (ε t) (lawOf (X t)) p) x ∂(lawOf (X t)).meas) volume 0 T)
    {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ t ∈ Icc 0 T, ∀ x, divergence (velocity (ε t) (lawOf (X t)) p) x ≤ b) {C : ℝ}
    (hC : 1 ≤ C) {δ : ℝ} (hρ : (lawOf (X 0)).meas.real {x | ENNReal.ofReal C < (lawOf (X 0)).meas.rnDeriv volume x} ≤ δ) :
    ∫ t in (0 : ℝ)..T, ∫ x, divergence (velocity (ε t) (lawOf (X t)) p) x ∂(lawOf (X t)).meas ≤
      gaussMass V + ‖X T‖ ^ 2 + Real.log C + b * δ * T := by
  refine le_of_forall_pos_le_add fun η' hη' => ?_
  obtain ⟨η, hη, hηb⟩ : ∃ η > 0, b * η * T ≤ η' := by
    refine ⟨η' / (b * T + 1), by positivity, ?_⟩
    have : b * (η' / (b * T + 1)) * T = η' * (b * T / (b * T + 1)) := by ring
    rw [this]
    refine mul_le_of_le_one_right hη'.le ((div_le_one (by positivity)).2 (by linarith))
  -- the field, extended constantly to negative times
  have hmax : Continuous fun t : ℝ => max t 0 := continuous_id.max continuous_const
  set v : ℝ → V → V := fun t => velocity (ε (max t 0)) (lawOf (X (max t 0))) p with hvdef
  have hvt {t : ℝ} (ht : 0 ≤ t) : v t = velocity (ε t) (lawOf (X t)) p := by simp only [hvdef, max_eq_left ht]
  have hv : Continuous (Function.uncurry v) := continuous_uncurry_velocity (ε := fun t => ε (max t 0))
    (q := fun t => lawOf (X (max t 0))) (hε.comp hmax) h.continuous_lawOf_max hp
  have hd (t : ℝ) : Differentiable ℝ (v t) := differentiable_velocity _ _ hp
  have hdc : Continuous fun z : ℝ × V => fderiv ℝ (v z.1) z.2 := continuous_fderiv_velocity
    (ε := fun t => ε (max t 0)) (q := fun t => lawOf (X (max t 0))) (hε.comp hmax) h.continuous_lawOf_max hp
  have hdiv := continuous_divergence hdc
  obtain ⟨Y, hXY, hY0, hY⟩ := SGF.exists_isPath_version (D := fun s => drift (ε s) p (X s)) (T := T) hv
    ((h.continuousOn_drift hε).mono Icc_subset_Ici_self) (fun t ht => h.eq_add_integral ht.1)
    (fun s hs => by rw [hvt hs.1]; exact coeFn_drift (ε s) p (X s))
  obtain ⟨Φ, R, S, hΦ, hΦi, hΦd, hSm, hSR, hSR', hdet, hSY, hSη⟩ := exists_cutoff_exhaustion hv hd hdc hT hY0 hY hη
  set q₀ := (lawOf (X 0)).meas with hq₀
  set ρ := q₀.rnDeriv volume
  have hX0 : MeasurePreserving (X 0) P q₀ := measurePreserving_lawOf (X 0)
  -- the good starting points
  set D := S ∩ {x | ρ x ≤ ENNReal.ofReal C} with hD
  have hDm : MeasurableSet D := hSm.inter (measurableSet_le (Measure.measurable_rnDeriv _ _) measurable_const)
  have hDc : q₀.real Dᶜ ≤ η + δ := by
    have e : Dᶜ = Sᶜ ∪ {x | ENNReal.ofReal C < ρ x} := by
      rw [hD, compl_inter]; congr 1; ext x; simp
    rw [e]
    exact (measureReal_union_le _ _).trans (add_le_add hSη hρ)
  set A := X 0 ⁻¹' D with hA
  have hAm : MeasurableSet A := hX0.measurable hDm
  have hAc : P.real Aᶜ ≤ η + δ := by
    have : P.real Aᶜ = q₀.real Dᶜ := by
      rw [hA, ← preimage_compl, measureReal_def, hX0.measure_preimage hDm.compl.nullMeasurableSet, measureReal_def]
    rw [this]; exact hDc
  -- the integrand along the flow
  set F : ℝ → V → ℝ := fun t x => divergence (v t) (Φ t x) with hFdef
  have hF : Continuous (Function.uncurry F) := hdiv.comp (continuous_fst.prodMk hΦ)
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
    (isCompact_closedBall (0 : V) R)).exists_bound_of_continuousOn hF.continuousOn
  have hFM : ∀ t ∈ Icc 0 T, ∀ x ∈ D, ‖F t x‖ ≤ M := fun t ht x hx =>
    hM (t, x) ⟨ht, by simpa using hSR x hx.1⟩
  have hprod : Integrable (Function.uncurry F) ((volume.restrict (Ioc 0 T)).prod (q₀.restrict D)) := by
    refine Integrable.of_bound hF.aestronglyMeasurable M ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hDm)] with z hz
    exact hFM z.1 ⟨hz.1.1.le, hz.1.2⟩ z.2 hz.2
  set L : V → ℝ := fun x => ∫ t in (0 : ℝ)..T, F t x with hL
  have hswap : ∫ t in (0 : ℝ)..T, ∫ x in D, F t x ∂q₀ = ∫ x in D, L x ∂q₀ := by
    simp only [hL, intervalIntegral.integral_of_le hT]
    exact integral_integral_swap hprod
  have hψ : IntervalIntegrable (fun t => ∫ x in D, F t x ∂q₀) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 hprod.integral_prod_left
  -- the bound at a fixed time
  have hstep : ∀ t ∈ Icc 0 T, ∫ x, divergence (velocity (ε t) (lawOf (X t)) p) x ∂(lawOf (X t)).meas ≤
      ∫ x in D, F t x ∂q₀ + b * (η + δ) := by
    intro t ht
    have hXt := measurePreserving_lawOf (X t)
    set f := divergence (velocity (ε t) (lawOf (X t)) p) with hf
    have hfv : f = divergence (v t) := by rw [hf, hvt ht.1]
    have hfc : Continuous f := by rw [hfv]; exact hdiv.comp (continuous_const.prodMk continuous_id)
    have hfi : Integrable f (lawOf (X t)).meas := (integral_divergence_velocity (ε t) (lawOf (X t)) hp).1
    have hfi' : Integrable (fun w => f (X t w)) P := hXt.integrable_comp_of_integrable hfi
    have e1 : ∫ x, f x ∂(lawOf (X t)).meas = ∫ w, f (X t w) ∂P := by
      rw [lawOf_meas, integral_map hXt.measurable.aemeasurable hfc.aestronglyMeasurable]
    have e2 : ∫ w in A, f (X t w) ∂P = ∫ x in D, F t x ∂q₀ := by
      have hFt : Continuous (F t) := hF.comp (continuous_const.prodMk continuous_id)
      rw [hq₀, lawOf_meas, setIntegral_map hDm hFt.aestronglyMeasurable hX0.measurable.aemeasurable]
      refine setIntegral_congr_ae hAm ?_
      filter_upwards [hXY t ht, hSY] with w w1 w2 hw
      simp only [hFdef]
      rw [w1, w2 hw.1 t ht, hfv]
    have e3 : ∫ w in Aᶜ, f (X t w) ∂P ≤ b * (η + δ) := by
      calc ∫ w in Aᶜ, f (X t w) ∂P ≤ ∫ _ in Aᶜ, b ∂P :=
            integral_mono hfi'.integrableOn (integrable_const _) fun w => hb t ht _
        _ = P.real Aᶜ * b := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ b * (η + δ) := by rw [mul_comm]; gcongr
    rw [e1, ← integral_add_compl hAm hfi', e2]
    linarith
  have hsum : ∫ t in (0 : ℝ)..T, ∫ x, divergence (velocity (ε t) (lawOf (X t)) p) x ∂(lawOf (X t)).meas ≤
      ∫ x in D, L x ∂q₀ + b * (η + δ) * T := by
    refine (intervalIntegral.integral_mono_on hT hφ (hψ.add intervalIntegrable_const) hstep).trans (le_of_eq ?_)
    rw [intervalIntegral.integral_add hψ intervalIntegrable_const, hswap, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
    ring
  -- the Jacobian
  have hLc : Continuous L := by
    have hF' : Continuous (Function.uncurry fun x t => F t x) := hF.comp continuous_swap
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF' 0 T
  have hbdd {G : V → ℝ} (hG : Continuous G) : IntegrableOn G D q₀ := by
    obtain ⟨M', hM'⟩ := (isCompact_closedBall (0 : V) R).exists_bound_of_continuousOn hG.continuousOn
    refine Integrable.of_bound hG.aestronglyMeasurable M' ?_
    filter_upwards [ae_restrict_mem hDm] with x hx
    exact hM' x (by simpa using hSR x hx.1)
  have hjac := setIntegral_log_det_le h0 hΦd hΦi hDm hLc.measurable (fun x hx => hdet x hx.1) hC (fun x hx => hx.2)
    (hbdd hLc) (hbdd (hΦd.continuous.norm.pow 2))
  -- the second moment at the final time
  have hsecond : ∫ x in D, ‖Φ T x‖ ^ 2 ∂q₀ ≤ ‖X T‖ ^ 2 := by
    have hTT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
    have hi : Integrable (fun w => ‖X T w‖ ^ 2) P := (Lp.memLp (X T)).integrable_norm_pow two_ne_zero
    rw [norm_sq_eq_integral, hq₀, lawOf_meas, setIntegral_map (f := fun x => ‖Φ T x‖ ^ 2) hDm
      (hΦd.continuous.norm.pow 2).aestronglyMeasurable hX0.measurable.aemeasurable]
    refine le_trans (le_of_eq (setIntegral_congr_ae hAm ?_)) (setIntegral_le_integral hi (ae_of_all _ fun _ => sq_nonneg _))
    filter_upwards [hXY T hTT, hSY] with w w1 w2 hw
    rw [w1, w2 hw.1 T hTT]
  have hfinal : b * (η + δ) * T = b * η * T + b * δ * T := by ring
  linarith

end SGF
