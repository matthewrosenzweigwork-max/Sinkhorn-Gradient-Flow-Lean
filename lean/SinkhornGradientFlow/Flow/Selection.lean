module
public import SinkhornGradientFlow.Flow.Averaged
public import Mathlib.Topology.Instances.EReal.Lemmas

/-! # The stationary set reached by the flow

(avgdiv) and Lemma 3.4 of the manuscript (`select`, lines 3236–3336). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {q : ℝ → PTwo V} {m : ℝ}

/-- the density of an absolutely continuous law is bounded up to a small set -/
theorem exists_density_bound {q₀ : Measure V} [IsProbabilityMeasure q₀] (hq : q₀ ≪ volume) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ q₀.real {x | ENNReal.ofReal C < q₀.rnDeriv volume x} ≤ δ := by
  set ρ := q₀.rnDeriv volume with hρ
  have hρm : Measurable ρ := Measure.measurable_rnDeriv _ _
  set S : ℕ → Set V := fun n => {x | ENNReal.ofReal n < ρ x} with hS
  have hSm (n) : MeasurableSet (S n) := measurableSet_lt measurable_const hρm
  have hanti : Antitone S := fun n k hnk x hx =>
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by exact_mod_cast hnk)) hx
  have h0 : q₀ (⋂ n, S n) = 0 := by
    have h1 : ∀ᵐ x ∂q₀, ρ x < ⊤ := hq.ae_le (Measure.rnDeriv_lt_top q₀ volume)
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 h1)
    simp only [mem_iInter] at hx
    change ¬ρ x < ⊤
    intro hlt
    obtain ⟨n, hn⟩ := exists_nat_ge (ρ x).toReal
    have hxn : ENNReal.ofReal n < ρ x := hx n
    refine absurd hxn (not_lt.2 ?_)
    rw [← ENNReal.ofReal_toReal hlt.ne]
    exact ENNReal.ofReal_le_ofReal hn
  have hlim := tendsto_measure_iInter_atTop (μ := q₀) (fun n => (hSm n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [h0] at hlim
  have hlim' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  obtain ⟨n, hn, hn1⟩ := ((hlim'.eventually (gt_mem_nhds hδ)).and (eventually_ge_atTop 1)).exists
  exact ⟨n, by exact_mod_cast hn1, hn.le⟩

/-- the mean divergence is continuous along a flow -/
theorem IsFlow.continuousOn_integral_divergence (hp : HasGaussianMoment p.meas) (hq : IsFlow (fun _ => ε) p q) :
    ContinuousOn (fun t => ∫ x, divergence (velocity ε (q t) p) x ∂(q t).meas) (Ici 0) := by
  obtain ⟨Ω, _, P, _, X, hX, hXq⟩ := hq
  have h1 : ContinuousOn q (Ici 0) :=
    (continuous_lawOf.comp_continuousOn hX.continuousOn).congr fun t ht => hXq t ht
  exact (continuous_integral_divergence ε hp).comp_continuousOn h1

/-- **(avgdiv)**, with the quantifiers unfolded -/
theorem IsFlow.eventually_average_divergence_le (hm : 0 < m) (hp : IsStronglyLogConcave m p)
    (hq : IsFlow (fun _ => ε) p q) (hac : (q 0).meas ≪ volume) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T : ℝ in atTop, T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ x, divergence (velocity ε (q t) p) x ∂(q t).meas ≤ η := by
  have hp' := hp.hasGaussianMoment hm
  have hε := ε.2
  have hcont := hq.continuousOn_integral_divergence hp'
  -- the second moments along the flow
  obtain ⟨B, hB⟩ := (hq.isCompact_closure hp').bddAbove_image continuous_integral_norm_sq.continuousOn
  have hB' : ∀ t ≥ 0, ∫ x, ‖x‖ ^ 2 ∂(q t).meas ≤ B := fun t ht =>
    hB (mem_image_of_mem _ (subset_closure (mem_image_of_mem q ht)))
  set b : ℝ := Module.finrank ℝ V / (m * ε.1) with hbdef
  have hb0 : 0 ≤ b := by positivity
  set δ : ℝ := η / (2 * (b + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hbδ : b * δ ≤ η / 2 := by
    have e : b * δ = η / 2 * (b / (b + 1)) := by rw [hδdef]; field_simp
    rw [e]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  obtain ⟨C, hC, hρ⟩ := exists_density_bound hac hδ
  obtain ⟨Ω, _, P, _, X, hX, hXq⟩ := hq
  set K := gaussMass V + B + Real.log C with hK
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (2 * K / η)] with T hT hTK
  have hφ : IntervalIntegrable (fun t => ∫ x, divergence (velocity ε (q t) p) x ∂(q t).meas) volume 0 T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hT.le]
    exact hcont.mono Icc_subset_Ici_self
  have hcongr : EqOn (fun t => ∫ x, divergence (velocity ε (q t) p) x ∂(q t).meas)
      (fun t => ∫ x, divergence (velocity ε (lawOf (X t)) p) x ∂(lawOf (X t)).meas) (uIcc 0 T) := by
    intro t ht
    rw [uIcc_of_le hT.le] at ht
    simp only [hXq t ht.1]
  have hq0 : q 0 = lawOf (X 0) := hXq 0 le_rfl
  have h1 := hX.integral_divergence_le (T := T) continuous_const hp' (by rw [← hq0]; exact hac) hT.le
    (hφ.congr fun t ht => hcongr (uIoc_subset_uIcc ht)) hb0
    (fun t _ x => divergence_velocity_le ε (lawOf (X t)) hm hp hp' x) hC (δ := δ) (by rw [← hq0]; exact hρ)
  rw [← intervalIntegral.integral_congr hcongr] at h1
  have h2 : ‖X T‖ ^ 2 ≤ B := by
    rw [norm_sq_eq_integral_lawOf, ← hXq T hT.le]; exact hB' T hT.le
  have h3 : K ≤ η / 2 * T := by
    have := (div_le_iff₀ hη).1 hTK; linarith
  have h4 : b * δ * T ≤ η / 2 * T := by gcongr
  rw [inv_mul_le_iff₀ hT]
  linarith

/-- **Lemma 3.4 of the manuscript** (`select`) -/
theorem stationary_selection (ε : Coeff) {m : ℝ} (hm : 0 < m) {p : PTwo V}
    (hp : IsStronglyLogConcave m p) {q : ℝ → PTwo V} (hq : IsFlow (fun _ => ε) p q)
    (hac : (q 0).meas ≪ volume) :
    limsup (fun T : ℝ => ((T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ x, divergence (velocity ε (q t) p) x ∂(q t).meas : ℝ) : EReal))
      atTop ≤ 0 ∧
    ∃ (τ : ℕ → ℝ) (s : PTwo V), Tendsto τ atTop atTop ∧ Tendsto (fun j => q (τ j)) atTop (𝓝 s) ∧
      s ∈ stationaryAbove ε p := by
  have hp' := hp.hasGaussianMoment hm
  have hcont := hq.continuousOn_integral_divergence hp'
  refine ⟨?_, ?_⟩
  · refine EReal.le_of_forall_lt_iff_le.1 fun z hz => ?_
    have hz' : 0 < z := by exact_mod_cast hz
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hq.eventually_average_divergence_le hm hp hac hz'] with T hT
    exact_mod_cast hT
  · -- times where the mean divergence is almost nonpositive
    have key (n : ℕ) : ∃ t : ℝ, (n : ℝ) ≤ t ∧ ∫ x, divergence (velocity ε (q t) p) x ∂(q t).meas ≤ 1 / ((n : ℝ) + 1) := by
      by_contra hcon
      push Not at hcon
      set η : ℝ := 1 / ((n : ℝ) + 1) with hη
      have hη0 : 0 < η := by positivity
      set φ : ℝ → ℝ := fun t => ∫ x, divergence (velocity ε (q t) p) x ∂(q t).meas with hφ
      have hn : (0 : ℝ) ≤ n := n.cast_nonneg
      set I := ∫ t in (0 : ℝ)..n, φ t with hI
      obtain ⟨T, hT1, hT2, hT3, hT4⟩ := ((hq.eventually_average_divergence_le hm hp hac (half_pos hη0)).and
        ((eventually_ge_atTop (n : ℝ)).and ((eventually_gt_atTop 0).and
          (eventually_gt_atTop (2 * (n * η - I) / η))))).exists
      have i1 : IntervalIntegrable φ volume 0 n := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hn]; exact hcont.mono Icc_subset_Ici_self
      have i2 : IntervalIntegrable φ volume n T := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hT2]; exact hcont.mono fun t ht => hn.trans ht.1
      have h1 : ∫ t in (0 : ℝ)..T, φ t = I + ∫ t in (n : ℝ)..T, φ t :=
        (intervalIntegral.integral_add_adjacent_intervals i1 i2).symm
      have h2 : (T - n) * η ≤ ∫ t in (n : ℝ)..T, φ t := by
        have := intervalIntegral.integral_mono_on hT2 (intervalIntegrable_const (c := η)) i2
          fun t ht => (hcon t ht.1).le
        rwa [intervalIntegral.integral_const, smul_eq_mul] at this
      rw [inv_mul_le_iff₀ hT3, h1] at hT1
      have h3 := (div_lt_iff₀ hη0).1 hT4
      linarith
    choose t ht htφ using key
    have htop : Tendsto t atTop atTop := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
    obtain ⟨s, -, σ, hσ, hs⟩ := (hq.isCompact_closure hp').tendsto_subseq (x := fun n => q (t n))
      fun n => subset_closure (mem_image_of_mem q (n.cast_nonneg.trans (ht n)))
    have hτ : Tendsto (t ∘ σ) atTop atTop := htop.comp hσ.tendsto_atTop
    have hst : IsStationary ε s p :=
      hq.isStationary_of_mapClusterPt hm hp hp' (MapClusterPt.of_comp hτ hs.mapClusterPt)
    refine ⟨t ∘ σ, s, hτ, hs, hst, ?_⟩
    have h1 : ∫ x, divergence (velocity ε s p) x ∂s.meas ≤ 0 := by
      refine le_of_tendsto_of_tendsto (((continuous_integral_divergence ε hp').tendsto s).comp hs)
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hσ.tendsto_atTop) (Eventually.of_forall fun n => ?_)
      exact htφ (σ n)
    have h2 := hst.integral_divergence_eq hp'
    nlinarith [ε.2]

end SGF
