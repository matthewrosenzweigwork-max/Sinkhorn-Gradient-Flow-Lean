module
public import SinkhornGradientFlow.Violation.Setting
public import SinkhornGradientFlow.Violation.TailEvent
public import SinkhornGradientFlow.DefsB.Rest3
public import SinkhornGradientFlow.DefsB.Rest4
import SinkhornGradientFlow.Independent.OrbitLimit
import SinkhornGradientFlow.Independent.InitialGaps
import SinkhornGradientFlow.Independent.InitialViolations
import SinkhornGradientFlow.Flow.Empirical

/-! # N301: the initial steps for the samples (manuscript, l. 13553–13623)

The population assertion holds at the same data `(n, τ)` as the particle assertion, with twice the slack. So no limit of the cuts is needed:
along a subsequence the particle and population iterates converge to the same law, which has no atoms and full support. The rank intervals of a
violation have lengths bounded below, hence their ends converge inside `(0, 1)`, and the population inequalities pass to the particles.
`firstTime` is `RankData.firstTime` -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF.SampleText
open SGF.RankData SGF.OrbitLimit

/-- one Gaussian moment bound for the rescaled Gaussian law and all rescaled targets at `τ` -/
theorem rescaled_gaussian {τ : ℝ} (hτ : 0 < τ) : ∃ a C : ℝ, 0 < a ∧ ∀ (U : ℝ → ℝ) (p P Γ : PTwo ℝ), IsRankTarget U p →
    IsRescaled τ p P → Γ.meas = (gaussianReal 0 1).map (fun x => x / τ) → GaussianMomentLE a C Γ.meas ∧ GaussianMomentLE a C P.meas := by
  obtain ⟨c1, C1, c10, hg⟩ := loose_gaussian
  obtain ⟨c2, c20, ig⟩ := IsGaussian.exists_integrable_exp_sq (gaussianReal 0 1)
  have g1 : GaussianMomentLE c2 (∫ x, Real.exp (c2 * ‖x‖ ^ 2) ∂(gaussianReal 0 1)) (gaussianReal 0 1) := by
    rw [GaussianMomentLE, ofReal_integral_eq_lintegral_ofReal ig (.of_forall fun x => (Real.exp_pos _).le)]
  set C2 := ∫ x, Real.exp (c2 * ‖x‖ ^ 2) ∂(gaussianReal 0 1)
  refine ⟨min (c1 * τ ^ 2) (c2 * τ ^ 2), max C1 C2, lt_min (by positivity) (by positivity), fun U p P Γ hT hr hΓ => ⟨?_, ?_⟩⟩
  · exact gm_mono (gm_dilate hτ hΓ g1) (min_le_right _ _) (le_max_right _ _)
  · exact gm_mono (gm_dilate hτ (p := p.meas) hr (hg _ _ (LimitText.loose_of_target hT).1).1) (min_le_left _ _) (le_max_left _ _)

/-- **l. 13566–13569**: at fixed `τ` the quantiles of the particles and of the population with the same target and the same step are close on compact rank intervals, for a
bounded number of steps. The tolerance does not depend on the target or on the step -/
theorem orbits_close (τ a C : ℝ) (hτ : 0 < τ) (ha : 0 < a) (J : ℕ) (θ : ℝ) (hθ : 0 < θ) : ∀ ε > 0, ∃ η : ℝ, 0 < η ∧ ∀ (U : ℝ → ℝ) (p P Γ q₀ ν : PTwo ℝ), IsRankTarget U p →
    IsRescaled τ p P → Γ.meas = (gaussianReal 0 1).map (fun x => x / τ) → GaussianMomentLE a C q₀.meas → GaussianMomentLE a C ν.meas →
    wassersteinEDist 4 q₀.meas Γ.meas + wassersteinEDist 4 ν.meas P.meas ≤ ENNReal.ofReal η → ∀ h ∈ Icc (0 : ℝ) 1, ∀ j ≤ J, ∀ s ∈ Icc θ (1 - θ),
      |(orbit ν q₀ h j).meas.quantile s - (orbit P Γ h j).meas.quantile s| ≤ ε ∧ |(orbit ν q₀ h j).meas.upperQuantile s - (orbit P Γ h j).meas.quantile s| ≤ ε := by
  intro ε ε0
  by_contra! H
  have pick (i : ℕ) := H (1 / (i + 1 : ℝ)) Nat.one_div_pos_of_nat
  choose U p P Γ q₀ ν hT hr hΓ hq hν hW h hh j hj s hs bad using pick
  have eΓ (i : ℕ) : Γ i = Γ 0 := PTwo.ext_meas ((hΓ i).trans (hΓ 0).symm)
  have w0 : Tendsto (fun i => wassersteinEDist 4 (q₀ i).meas (Γ 0).meas + wassersteinEDist 4 (ν i).meas (P i).meas) atTop (𝓝 0) := by
    have t : Tendsto (fun i : ℕ => ENNReal.ofReal (1 / (i + 1 : ℝ))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun _ => zero_le) fun i => ?_
    rw [← eΓ i]; exact hW i
  obtain ⟨φ, φm, r, na, op, c1, c2⟩ := exists_limit_orbit hτ ha U p P ν q₀ (Γ 0) h j J hT hr (hΓ 0)
    (fun i => ⟨hq i, hν i⟩) w0 hh hj
  obtain ⟨s0, hs0, ψ, ψm, hlim⟩ := (isCompact_Icc (a := θ) (b := 1 - θ)).tendsto_subseq fun i => hs (φ i)
  have s01 : s0 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs0.1], by linarith [hs0.2]⟩
  have A := tendsto_quantiles (c1.comp ψm.tendsto_atTop) hlim s01
  have B := (tendsto_quantiles (c2.comp ψm.tendsto_atTop) hlim s01).1
  have d1 := (A.1.sub B).abs
  have d2 := (A.2.sub B).abs
  rw [sub_self, abs_zero] at d1 d2
  obtain ⟨i, i1, i2⟩ := ((d1.eventually_lt_const ε0).and (d2.eventually_lt_const ε0)).exists
  have e := eΓ (φ (ψ i))
  have b := bad (φ (ψ i))
  rw [e] at b
  have k1 : |(orbit (ν (φ (ψ i))) (q₀ (φ (ψ i))) (h (φ (ψ i))) (j (φ (ψ i)))).meas.quantile (s (φ (ψ i))) -
      (orbit (P (φ (ψ i))) (Γ 0) (h (φ (ψ i))) (j (φ (ψ i)))).meas.quantile (s (φ (ψ i)))| < ε := i1
  have k2 : |(orbit (ν (φ (ψ i))) (q₀ (φ (ψ i))) (h (φ (ψ i))) (j (φ (ψ i)))).meas.upperQuantile (s (φ (ψ i))) -
      (orbit (P (φ (ψ i))) (Γ 0) (h (φ (ψ i))) (j (φ (ψ i)))).meas.quantile (s (φ (ψ i)))| < ε := i2
  exact absurd k2.le (not_le.2 (b k1.le))

/-- **l. 13570–13575**: the quantiles of the population iterates are continuous and strictly increasing on compact rank intervals, uniformly in the target and the step -/
theorem population_modulus (τ : ℝ) (hτ : 0 < τ) (J : ℕ) (θ : ℝ) (hθ : 0 < θ) : ∀ ε > 0, ∃ ϑ : ℝ, 0 < ϑ ∧ ∀ (U : ℝ → ℝ) (p P Γ : PTwo ℝ), IsRankTarget U p →
    IsRescaled τ p P → Γ.meas = (gaussianReal 0 1).map (fun x => x / τ) → ∀ h ∈ Icc (0 : ℝ) 1, ∀ j ≤ J, ∀ s ∈ Icc θ (1 - θ), ∀ t ∈ Icc θ (1 - θ), s ≤ t →
      (t - s ≤ ϑ → (orbit P Γ h j).meas.quantile t - (orbit P Γ h j).meas.quantile s ≤ ε) ∧
      (ε ≤ t - s → ϑ ≤ (orbit P Γ h j).meas.quantile t - (orbit P Γ h j).meas.quantile s) := by
  intro ε ε0
  obtain ⟨a, C, a0, hg⟩ := rescaled_gaussian hτ
  by_contra! H
  have pick (i : ℕ) := H (1 / (i + 1 : ℝ)) Nat.one_div_pos_of_nat
  choose U p P Γ hT hr hΓ h hh j hj s hs t ht hst bad using pick
  have eΓ (i : ℕ) : Γ i = Γ 0 := PTwo.ext_meas ((hΓ i).trans (hΓ 0).symm)
  have w0 : Tendsto (fun i => wassersteinEDist 4 (Γ 0).meas (Γ 0).meas + wassersteinEDist 4 (P i).meas (P i).meas) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun i => ?_
    rw [wassersteinEDist_self, wassersteinEDist_self, add_zero]
  obtain ⟨φ, φm, r, na, op, c1, c2⟩ := exists_limit_orbit hτ a0 U p P P (fun _ => Γ 0) (Γ 0) h j J hT hr (hΓ 0)
    (fun i => hg _ _ _ _ (hT i) (hr i) (hΓ 0)) w0 hh hj
  obtain ⟨⟨s0, t0⟩, hmem, ψ, ψm, hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq (x := fun i => (s (φ i), t (φ i)))
    (s := Icc θ (1 - θ) ×ˢ Icc θ (1 - θ)) fun i => ⟨hs _, ht _⟩
  have s01 : s0 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hmem.1.1], by linarith [hmem.1.2]⟩
  have t01 : t0 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hmem.2.1], by linarith [hmem.2.2]⟩
  have ts : Tendsto (fun i => s (φ (ψ i))) atTop (𝓝 s0) := hlim.fst_nhds
  have tt : Tendsto (fun i => t (φ (ψ i))) atTop (𝓝 t0) := hlim.snd_nhds
  have c3 := c2.comp ψm.tendsto_atTop
  have d1 := (tendsto_quantiles c3 tt t01).1.sub (tendsto_quantiles c3 ts s01).1
  have small : Tendsto (fun i : ℕ => 1 / ((φ (ψ i) : ℕ) + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (φm.tendsto_atTop.comp ψm.tendsto_atTop)
  -- the increments of the quantile functions
  set D : ℕ → ℝ := fun i => (orbit (P (φ (ψ i))) (Γ 0) (h (φ (ψ i))) (j (φ (ψ i)))).meas.quantile (t (φ (ψ i))) -
    (orbit (P (φ (ψ i))) (Γ 0) (h (φ (ψ i))) (j (φ (ψ i)))).meas.quantile (s (φ (ψ i))) with hD
  have d2 : Tendsto D atTop (𝓝 (r.meas.quantile t0 - r.meas.quantile s0)) := d1
  set bad1 : ℕ → Prop := fun i => t (φ (ψ i)) - s (φ (ψ i)) ≤ 1 / ((φ (ψ i) : ℕ) + 1 : ℝ) ∧ ε < D i with hb1
  set bad2 : ℕ → Prop := fun i => ε ≤ t (φ (ψ i)) - s (φ (ψ i)) ∧ D i < 1 / ((φ (ψ i) : ℕ) + 1 : ℝ) with hb2
  have one (i : ℕ) : bad1 i ∨ bad2 i := by
    have b := bad (φ (ψ i))
    rw [eΓ (φ (ψ i))] at b
    by_cases k : t (φ (ψ i)) - s (φ (ψ i)) ≤ 1 / ((φ (ψ i) : ℕ) + 1 : ℝ) → D i ≤ ε
    · exact Or.inr (b k)
    · rw [Classical.not_imp, not_le] at k
      exact Or.inl k
  have freq : (∃ᶠ i in atTop, bad1 i) ∨ ∃ᶠ i in atTop, bad2 i :=
    frequently_or_distrib.1 (Frequently.of_forall one)
  rcases freq with f | f
  · obtain ⟨χ, χm, hχ⟩ := extraction_of_frequently_atTop f
    have e : t0 = s0 := by
      have l : Tendsto (fun i => t (φ (ψ (χ i))) - s (φ (ψ (χ i)))) atTop (𝓝 (t0 - s0)) :=
        (tt.sub ts).comp χm.tendsto_atTop
      have up : t0 - s0 ≤ 0 := le_of_tendsto_of_tendsto' l (small.comp χm.tendsto_atTop) fun i => (hχ i).1
      have lo : 0 ≤ t0 - s0 := ge_of_tendsto l (.of_forall fun i => sub_nonneg.2 (hst _))
      linarith
    have l := d2.comp χm.tendsto_atTop
    rw [e, sub_self] at l
    have : ε ≤ 0 := ge_of_tendsto l (.of_forall fun i => (hχ i).2.le)
    linarith
  · obtain ⟨χ, χm, hχ⟩ := extraction_of_frequently_atTop f
    have lt : s0 < t0 := by
      have : ε ≤ t0 - s0 := ge_of_tendsto ((tt.sub ts).comp χm.tendsto_atTop) (.of_forall fun i => (hχ i).1)
      linarith
    have sm := Measure.strictMonoOn_quantile_of_noAtoms (r : ProbabilityMeasure ℝ).toMeasure s01 t01 lt
    have l := d2.comp χm.tendsto_atTop
    have : r.meas.quantile t0 - r.meas.quantile s0 ≤ 0 :=
      le_of_tendsto_of_tendsto' l (small.comp χm.tendsto_atTop) fun i => (hχ i).2.le
    have sm' : r.meas.quantile s0 < r.meas.quantile t0 := sm
    linarith

/-- **l. 13553–13623**: admissibility up to time `J_τ` from the population assertion at the same `τ` and `n`. The tolerance `η` depends on `τ`, `n` and the constants, not on
the target, the laws or the step. The population bound is assumed for all targets with these `τ`, `n`, and no limit targets occur -/
theorem initial_steps : ∃ N₀ : ℝ, ∀ (τ : ℝ) (n : ℕ) (ρ κ₀ : ℝ) (H₁ P₁ : ℕ), 0 < τ → N₀ ≤ n → N₀ ≤ 1 / (n * τ) → 0 < ρ → ρ ≤ 1 → 0 < κ₀ → 1 ≤ H₁ → 1 ≤ P₁ →
    (∀ S : RankData, S.Valid → S.τ = τ → S.n = n → ∀ Γ : PTwo ℝ, Γ.meas = (gaussianReal 0 1).map (fun x => x / τ) → ∀ h ∈ Ioc (0 : ℝ) 1, ∀ j ≤ firstTime τ,
      S.AdmissiblePop ρ κ₀ H₁ P₁ h (orbit S.P Γ h j).meas) →
    ∀ a C : ℝ, 0 < a → ∃ η : ℝ, 0 < η ∧ ∀ S : RankData, S.Valid → S.τ = τ → S.n = n → ∀ Γ q₀ ν : PTwo ℝ, Γ.meas = (gaussianReal 0 1).map (fun x => x / τ) →
      GaussianMomentLE a C q₀.meas → GaussianMomentLE a C ν.meas → wassersteinEDist 4 q₀.meas Γ.meas + wassersteinEDist 4 ν.meas S.P.meas ≤ ENNReal.ofReal η →
        ∀ h ∈ Ioc (0 : ℝ) 1, ∀ j ≤ firstTime τ, S.AdmissibleEmp ρ κ₀ H₁ P₁ h (orbit ν q₀ h j).meas := by
  obtain ⟨N0, gaps⟩ := data_gaps
  refine ⟨N0, fun τ n ρ κ₀ H₁ P₁ τ0 hn hK ρ0 _ κ0 H1 _ hpop a C a0 => ?_⟩
  obtain ⟨c0, Lmax, c00, L8, hg⟩ := gaps τ n τ0 hn hK
  by_contra! H
  have pick (i : ℕ) := H (1 / (i + 1 : ℝ)) Nat.one_div_pos_of_nat
  choose S hS hSτ hSn Γ q₀ ν hΓ hq hν hW h hh j hj bad using pick
  have eΓ (i : ℕ) : Γ i = Γ 0 := PTwo.ext_meas ((hΓ i).trans (hΓ 0).symm)
  have w0 : Tendsto (fun i => wassersteinEDist 4 (q₀ i).meas (Γ 0).meas + wassersteinEDist 4 (ν i).meas (S i).P.meas) atTop (𝓝 0) := by
    have t : Tendsto (fun i : ℕ => ENNReal.ofReal (1 / (i + 1 : ℝ))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun _ => zero_le) fun i => ?_
    rw [← eΓ i]; exact hW i
  have hr (i : ℕ) : IsRescaled τ (S i).p (S i).P := by rw [← hSτ i]; exact (hS i).rescaled
  obtain ⟨φ, φm, r, na, op, c1, c2⟩ := exists_limit_orbit τ0 a0 (fun i => (S i).U) (fun i => (S i).p) (fun i => (S i).P) ν q₀ (Γ 0)
    h j (firstTime τ) (fun i => (hS i).target) hr (hΓ 0) (fun i => ⟨hq i, hν i⟩) w0 (fun i => ⟨(hh i).1.le, (hh i).2⟩) hj
  set qe : ℕ → PTwo ℝ := fun i => orbit (ν (φ i)) (q₀ (φ i)) (h (φ i)) (j (φ i)) with hqe
  set qp : ℕ → PTwo ℝ := fun i => orbit (S (φ i)).P (Γ 0) (h (φ i)) (j (φ i)) with hqp
  have adm (i : ℕ) : (S (φ i)).AdmissiblePop ρ κ₀ H₁ P₁ (h (φ i)) (qp i).meas :=
    hpop (S (φ i)) (hS _) (hSτ _) (hSn _) (Γ 0) (hΓ 0) _ (hh _) _ (hj _)
  -- one of the three kinds of violation occurs infinitely often
  set B1 : ℕ → Prop := fun i => h (φ i) ≤ 1 / 2 ∧ ¬(S (φ i)).ShortIntervals False (1 / 2) (ρ / 2) P₁ (qe i).meas with hB1
  set B2 : ℕ → Prop := fun i => 1 / 2 < h (φ i) ∧ ¬(S (φ i)).ShortIntervals True (1 / 2) (ρ / 2) P₁ (qe i).meas with hB2
  set B3 : ℕ → Prop := fun i => 1 / 2 < h (φ i) ∧ ¬(S (φ i)).TerminalRanks 1 κ₀ H₁ (qe i).meas with hB3
  have one (i : ℕ) : B1 i ∨ B2 i ∨ B3 i := by
    by_contra hc
    simp only [not_or, hB1, hB2, hB3, not_and, not_not] at hc
    exact bad (φ i) ⟨hc.1, fun k => ⟨hc.2.1 k, hc.2.2 k⟩⟩
  have freq : (∃ᶠ i in atTop, B1 i) ∨ (∃ᶠ i in atTop, B2 i) ∨ ∃ᶠ i in atTop, B3 i := by
    have := Frequently.of_forall (f := atTop) one
    rwa [frequently_or_distrib, frequently_or_distrib] at this
  rcases freq with f | f | f
  · obtain ⟨χ, χm, hχ⟩ := extraction_of_frequently_atTop f
    have G (i : ℕ) := hg (S (φ (χ i))) (hS _) (hSτ _) (hSn _)
    exact no_low (q := fun i => qe (χ i)) (qp := fun i => qp (χ i)) (c1.comp χm.tendsto_atTop) (c2.comp χm.tendsto_atTop)
      (fun i => S (φ (χ i))) c00 (fun i => (G i).1) (fun i => (G i).2.1) (fun i => (adm (χ i)).1 (hχ i).1) (fun i => (hχ i).2)
  · obtain ⟨χ, χm, hχ⟩ := extraction_of_frequently_atTop f
    have G (i : ℕ) := hg (S (φ (χ i))) (hS _) (hSτ _) (hSn _)
    exact no_high (q := fun i => qe (χ i)) (qp := fun i => qp (χ i)) (c1.comp χm.tendsto_atTop) (c2.comp χm.tendsto_atTop)
      (fun i => S (φ (χ i))) (fun i => hS _) c00 ρ0 L8 (fun i => (G i).2.2.2) (fun i => (G i).1) (fun i => (G i).2.1)
      (fun i => ((adm (χ i)).2 (hχ i).1.le).1) (fun i => (hχ i).2)
  · obtain ⟨χ, χm, hχ⟩ := extraction_of_frequently_atTop f
    -- one of the two ends
    set T : ℕ → Prop := fun i =>
      Metric.ediam ((qe (χ i)).meas.quantile '' Ioo ((S (φ (χ i))).cut ((S (φ (χ i))).n - 1))
          (1 - 4 * ((1 - (S (φ (χ i))).cut ((S (φ (χ i))).n - 1)) * (S (φ (χ i))).L 1 ^ (-(H₁ : ℤ))))) ≤
          ENNReal.ofReal (1 / (S (φ (χ i))).L 1) ∧
        (qe (χ i)).meas.quantile (1 - (1 - (S (φ (χ i))).cut ((S (φ (χ i))).n - 1)) * (S (φ (χ i))).L 1 ^ (-(H₁ : ℤ))) ≤
          (S (φ (χ i))).A ((S (φ (χ i))).cut ((S (φ (χ i))).n - 1)) + 1 * κ₀ * (S (φ (χ i))).L 1 with hT
    set Bt : ℕ → Prop := fun i =>
      Metric.ediam ((qe (χ i)).meas.quantile '' Ioo (4 * ((S (φ (χ i))).cut 1 * (S (φ (χ i))).L 0 ^ (-(H₁ : ℤ))))
          ((S (φ (χ i))).cut 1)) ≤ ENNReal.ofReal (1 / (S (φ (χ i))).L 0) ∧
        (S (φ (χ i))).Am ((S (φ (χ i))).cut 1) - 1 * κ₀ * (S (φ (χ i))).L 0 ≤
          (qe (χ i)).meas.upperQuantile ((S (φ (χ i))).cut 1 * (S (φ (χ i))).L 0 ^ (-(H₁ : ℤ))) with hBt
    have two (i : ℕ) : T i ∨ Bt i := by
      by_contra hc
      rw [not_or] at hc
      exact (hχ i).2 ⟨hc.1, hc.2⟩
    have popr (i : ℕ) := ((adm (χ i)).2 (hχ i).1.le).2
    have G (i : ℕ) := hg (S (φ (χ i))) (hS _) (hSτ _) (hSn _)
    have freq2 : (∃ᶠ i in atTop, T i) ∨ ∃ᶠ i in atTop, Bt i := frequently_or_distrib.1 (Frequently.of_forall two)
    rcases freq2 with g | g
    · obtain ⟨ξ, ξm, hξ⟩ := extraction_of_frequently_atTop g
      have m := (c1.comp χm.tendsto_atTop).comp ξm.tendsto_atTop
      have mp := (c2.comp χm.tendsto_atTop).comp ξm.tendsto_atTop
      exact no_top (q := fun i => qe (χ (ξ i))) (qp := fun i => qp (χ (ξ i))) m mp
        (fun i => (S (φ (χ (ξ i)))).cut ((S (φ (χ (ξ i)))).n - 1)) (fun i => (S (φ (χ (ξ i)))).L 1)
        (fun i => (S (φ (χ (ξ i)))).A ((S (φ (χ (ξ i)))).cut ((S (φ (χ (ξ i)))).n - 1))) c00 κ0 H1
        (fun i => ⟨(G (ξ i)).2.2.1.1.trans (G (ξ i)).2.2.1.2.1, (G (ξ i)).2.2.1.2.2⟩) (fun i => (G (ξ i)).2.2.2 1)
        (fun i => (popr (ξ i)).1) hξ
    · obtain ⟨ξ, ξm, hξ⟩ := extraction_of_frequently_atTop g
      have m := (c1.comp χm.tendsto_atTop).comp ξm.tendsto_atTop
      have mp := (c2.comp χm.tendsto_atTop).comp ξm.tendsto_atTop
      exact no_bot (q := fun i => qe (χ (ξ i))) (qp := fun i => qp (χ (ξ i))) m mp
        (fun i => (S (φ (χ (ξ i)))).cut 1) (fun i => (S (φ (χ (ξ i)))).L 0)
        (fun i => (S (φ (χ (ξ i)))).Am ((S (φ (χ (ξ i)))).cut 1)) c00 κ0 H1
        (fun i => ⟨(G (ξ i)).2.2.1.1, by linarith [(G (ξ i)).2.2.1.2.1, (G (ξ i)).2.2.1.2.2]⟩) (fun i => (G (ξ i)).2.2.2 0)
        (fun i => (popr (ξ i)).2) hξ

end SGF.SampleText
