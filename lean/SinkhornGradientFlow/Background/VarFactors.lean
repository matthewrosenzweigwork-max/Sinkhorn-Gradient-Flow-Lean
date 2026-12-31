module
public import SinkhornGradientFlow.Background.VarSpec

/-! # The factors and the retained sites for a changing box

Support for Lemma 8.3 (manuscript, Section 8.2, (sh:factor-bound), line 10100, and "Truncation of the array"). The factors
`c` and `κ` tend to `u` and `H u` with the rate `β - d p`, and well inside the box the heat integral of the retained sites
agrees with the band-limited array up to the loss `d p` of the box. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ} [DiscreteTopology 𝓛]
  [IsZLattice ℝ 𝓛] {D : ArraySpec V 𝓛 κ N} {ι : Type*} {L : Filter ι} {a : ι → ℝ} {v : ι → VarSpec V} {m CA p : ℝ}
  (hU : UnifVar D L a v m CA p) (ha : Tendsto a L (𝓝[>] 0)) {X : ι → Fin N × 𝓛 → V}
  (hX : ∀ᶠ i in L, (D.vary (v i)).IsMotion (a i) (X i))

include hU ha in
/-- the correction is analytic, and small after multiplication by `ℓ` -/
theorem UnifVar.rateJet_corr (n : ℕ) (X : ι → Fin N × 𝓛 → V) :
    (∀ᶠ i in L, AnalyticOnNhd ℝ (famCorr D.b (v i).ν (v i).θ D.Cn (v i).B₀ D.om D.δ (v i).Ai (D.F (a i)) (D.c (a i)) (a i)
      (D.w' (a i)) (X i)) univ) ∧
    RateJet n L a (D.β - Module.finrank ℝ V * p) fun i y => D.l (a i) * famCorr D.b (v i).ν (v i).θ D.Cn (v i).B₀ D.om D.δ
      (v i).Ai (D.F (a i)) (D.c (a i)) (a i) (D.w' (a i)) (X i) y := by
  obtain ⟨B, hB', h⟩ := exists_bandCorr_unif 𝓛 m D.K
  set σ : ι → ℝ := fun i => (D.η + 2 * D.δ) / a i with hσ
  set S : ι → ℝ := fun i => D.C₀ * (D.t (a i))⁻¹ ^ D.J with hS
  set bd : ℕ → ι → ℝ := fun n i => n ! * (B * (period D.Cn (v i).B₀ (a i) * (D.δ / a i)) ^ Module.finrank ℝ V *
    Real.exp (σ i + σ i ^ 2 / 2) * S i) with hbd
  have key : ∀ᶠ i in L, AnalyticOnNhd ℝ (famCorr D.b (v i).ν (v i).θ D.Cn (v i).B₀ D.om D.δ (v i).Ai (D.F (a i))
      (D.c (a i)) (a i) (D.w' (a i)) (X i)) univ ∧ 0 ≤ bd 0 i ∧
      ∀ (n : ℕ) (y : V), ‖iteratedFDeriv ℝ n (famCorr D.b (v i).ν (v i).θ D.Cn (v i).B₀ D.om D.δ (v i).Ai (D.F (a i))
        (D.c (a i)) (a i) (D.w' (a i)) (X i)) y‖ ≤ bd n i := by
    have hK : ∀ᶠ i in L, D.δ = 0 ∨ a i * D.K < D.δ := by
      have h1 : Tendsto (fun i => a i * D.K) L (𝓝 (0 * D.K)) := (ha.mono_right nhdsWithin_le_nhds).mul_const D.K
      rw [zero_mul] at h1
      rcases eq_or_ne D.δ 0 with h0 | h0
      · exact .of_forall fun i => .inl h0
      · rcases L.eq_or_neBot with rfl | hne
        · exact Filter.eventually_bot
        obtain ⟨i, -⟩ := (h1.eventually (Metric.ball_mem_nhds _ one_pos)).exists
        exact (h1.eventually (gt_mem_nhds (lt_of_le_of_ne (hU.ok i).δ_pos.le (Ne.symm h0)))).mono fun i h => .inr h
    have hδ' : ∀ᶠ i in L, 1 ≤ period D.Cn (v i).B₀ (a i) * (D.δ / a i) := by
      rcases L.eq_or_neBot with rfl | hne
      · exact Filter.eventually_bot
      obtain ⟨i, -⟩ := (eventually_pos ha).exists
      exact hU.one_le_period_mul ha (hU.ok i).δ_pos
    filter_upwards [eventually_pos ha, hU.one_le_period ha, hδ', hU.node, hK] with i i1 i2 i3 i4 i6
    have hO := hU.ok i
    have : IsFiniteMeasure (v i).ν := hO.finite
    have hcub : IsCubature 𝓛 D.M D.w D.om := hO.cubature
    have hδ : 0 < D.δ := hO.δ_pos
    have i6 : a i * D.K < D.δ := i6.resolve_left hδ.ne'
    have hn : 0 < cellSize D.Cn (v i).B₀ (a i) := cellSize_pos hO.one_le_Cn hO.B₀_pos i1
    have hT0 : 0 < period D.Cn (v i).B₀ (a i) := by linarith
    have hS0 : ∑ k ∈ D.F (a i), ‖D.c (a i) k‖ ≤ S i := i4.coeff
    have hS1 : 0 ≤ S i := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hS0
    have h1 := h (v i).ν (hU.mass i) hO.band _ hO.meas hO.phase _ _
      (nodePos D.b (cellSize D.Cn (v i).B₀ (a i)) (a i) (D.w' (a i)) (X i)) (nodeShare_nonneg (κ := κ) hcub.pos)
      (sum_nodeShare hn hcub.sum_one) (period D.Cn (v i).B₀ (a i)) hT0 (D.δ / a i) (by positivity) i3 (D.F (a i))
      (D.c (a i)) (fun l => (a i)⁻¹ • (v i).Ai l) (σ i) (fun k hk => by
        have h4 : ‖(v i).Ai k‖ ≤ D.η := (i4.freq k hk).2.1
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 i1).le, hσ]
        have h2 : D.K ≤ D.δ / a i := ((le_div_iff₀' i1).2 i6.le)
        have h3 : (a i)⁻¹ * ‖(v i).Ai k‖ ≤ (a i)⁻¹ * D.η := by have := (inv_pos.2 i1).le; gcongr
        calc _ ≤ D.δ / a i + D.δ / a i + (a i)⁻¹ * D.η := by gcongr
          _ = (D.η + 2 * D.δ) / a i := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring)
    refine ⟨h1.1, by positivity, fun n y => (h1.2 n y).trans ?_⟩
    simp only [hbd]
    gcongr
  have hrate : Rate L a (D.β - Module.finrank ℝ V * p) fun i => D.l (a i) * bd n i := by
    have r1 : Rate L a (-p) fun i => period D.Cn (v i).B₀ (a i) * (D.δ / a i) := by
      simpa [div_eq_mul_inv] using (hU.rate_period ha).mul ((rate_inv ha).const_mul ha D.δ)
    have r2 : Rate L a (0 + -((D.η + 2 * D.δ) ^ 2 / 2)) fun i => Real.exp (σ i + σ i ^ 2 / 2) := by
      refine ((rate_exp_inv ha (D.η + 2 * D.δ)).mul (rate_exp (-((D.η + 2 * D.δ) ^ 2 / 2)))).of_le
        (.of_forall fun i => le_of_eq ?_)
      rw [← Real.exp_add, hσ]; congr 2; ring
    have h3 := (ArraySpec.rate_l (D := D) (L := L) (a := a)).mul ((((((r1.pow ha (Module.finrank ℝ V)).const_mul ha B).mul
      r2).mul (ArraySpec.rate_coeff (D := D) ha))).const_mul ha (n !))
    exact h3.mono (le_of_eq (by rw [ArraySpec.sl]; ring))
  refine ⟨key.mono fun i h => h.1, _, hrate, ?_⟩
  filter_upwards [key] with i h1 y
  have h2 : JetLe n (famCorr D.b (v i).ν (v i).θ D.Cn (v i).B₀ D.om D.δ (v i).Ai (D.F (a i))
      (D.c (a i)) (a i) (D.w' (a i)) (X i)) y (bd n i) := fun j hj => by
    refine (h1.2.2 j y).trans ?_
    have h0 := h1.2.1
    simp only [hbd, Nat.factorial_zero, Nat.cast_one, one_mul] at h0 ⊢
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) h0
  have h3 := h2.const_mul (D.l (a i)) h1.1.contDiff
  rwa [abs_of_pos (ArraySpec.l_pos (a i))] at h3

include hU ha hX in
/-- the geometric facts hold along the family -/
theorem UnifVar.scaleOK : ∀ᶠ i in L, ScaleOK D.b D.Cn (v i).B₀ D.Cc (a i) |D.μ (a i)| (D.w' (a i)) (X i) := by
  rcases L.eq_or_neBot with rfl | hne
  · exact Filter.eventually_bot
  obtain ⟨i₀, -⟩ := (eventually_pos ha).exists
  have hCc : 0 < D.Cc := (hU.ok i₀).Cc_pos
  filter_upwards [eventually_pos ha, eventually_lt ha one_pos, eventually_lt ha (one_div_pos.2 hCc),
    (ArraySpec.rate_μ (D := D) ha).eventually_small ha (hU.ok i₀).β_pos one_pos, hU.near, hU.motion_le hX, hX]
    with i h1 h2 h4 h5 h6 h7 h8
  have hB := hU.one_le i
  have hR' : (v i).B₀ ≤ (v i).B₀ / a i := le_div_self (by linarith) h1 h2.le
  refine (hU.ok i).scale (cellSize D.Cn (v i).B₀ (a i)) (a i) ((v i).B₀ / a i) |D.μ (a i)| (D.w' (a i)) (X i) h1
    (fun k => ?_) (abs_nonneg _) (h5.trans (hB.trans hR')) ?_ (Nat.le_ceil _) (fun j => (h7 j).trans (le_abs_self _)) h8.2
  · have h9 := norm_le_norm_add_norm_sub' (D.w' (a i) k) (D.w k)
    have h10 : ‖D.w k‖ + 1 ≤ D.W := (hU.ok i).le_W k
    exact show _ ≤ D.W by linarith [h6 k, le_abs_self (D.μ (a i))]
  · exact ((lt_div_iff₀ hCc).1 h4).le.trans (hB.trans hR')

include hU ha hX in
/-- the retained sites against the band-limited array, uniformly along the family -/
theorem UnifVar.exists_band_sub_ρ_le (n : ℕ) {ϑ : ℝ} (hϑ : 0 < ϑ) {U : ℝ} (hUu : ∀ i w, |(v i).u w| ≤ U) {s : ℝ}
    (hs1 : s ≤ D.γ ^ 2 * ϑ ^ 2 / 2) (hs2 : s ≤ D.Δ ^ 2 / 8) :
    ∃ e : ι → ℝ, Rate L a (s - Module.finrank ℝ V * p) e ∧ ∀ᶠ i in L, ∀ y : V, ‖y‖ + D.Δ / a i ≤ (v i).B₀ / a i →
      JetLe n (fun y => famH D.b (v i).ν (v i).θ D.Cn (v i).B₀ D.om ϑ (a i) (D.w' (a i)) (X i) y -
        famρ D.b D.Cn (v i).B₀ D.om (v i).u (a i) (D.w' (a i)) (X i) y) y (e i) := by
  rcases L.eq_or_neBot with rfl | hne
  · exact ⟨0, fun _ _ => Filter.eventually_bot, Filter.eventually_bot⟩
  obtain ⟨i₀, -⟩ := (eventually_pos ha).exists
  have hK : 0 ≤ D.K := (hU.ok i₀).K_nonneg
  have hγ : D.γ ^ 2 < 1 := (hU.ok i₀).γ_sq
  have hcub : IsCubature 𝓛 D.M D.w D.om := (hU.ok i₀).cubature
  obtain ⟨B₁, hB₁, h1⟩ := exists_array_sub_bandH_unif 𝓛 m hK hγ
  have hex := fun j : ℕ => exists_truncation_le (V := V) 𝓛 j
  choose B₂ hB₂ h2 using hex
  have hU0 : 0 ≤ U := (abs_nonneg _).trans (hUu i₀ 0)
  set T : ι → ℝ := fun i => period D.Cn (v i).B₀ (a i) with hT
  set S₂ := ∑ j ∈ Finset.range (n + 1), B₂ j with hS₂
  have hS₂0 : 0 ≤ S₂ := Finset.sum_nonneg fun j _ => (hB₂ j).le
  refine ⟨fun i => S₂ * latticeMass 𝓛 (T i) * U * Real.exp (-((D.Δ / a i) ^ 2 / 8)) +
    n ! * (B₁ * T i ^ Module.finrank ℝ V * Real.exp (-(D.γ ^ 2 * (ϑ / a i) ^ 2 / 2))), ?_, ?_⟩
  · have r0 := hU.rate_period ha
    have r1 : Rate L a (Module.finrank ℝ V * -p) fun i => latticeMass 𝓛 (T i) := by
      have h3 := ((r0.const_mul ha (√(2 * π))⁻¹).pow ha (Module.finrank ℝ V)).const_mul ha (ZLattice.covolume 𝓛)
      refine h3.of_le (.of_forall fun i => le_of_eq ?_)
      rw [latticeMass, div_eq_inv_mul]
    have r2 : Rate L a s fun i => Real.exp (-((D.Δ / a i) ^ 2 / 8)) :=
      ((rate_exp (D.Δ ^ 2 / 8)).mono hs2).of_le (.of_forall fun i => le_of_eq (by congr 3; ring))
    have r3 : Rate L a s fun i => Real.exp (-(D.γ ^ 2 * (ϑ / a i) ^ 2 / 2)) :=
      ((rate_exp (D.γ ^ 2 * ϑ ^ 2 / 2)).mono hs1).of_le (.of_forall fun i => le_of_eq (by congr 3; ring))
    have h3 := ((r1.const_mul ha S₂).mul (rate_const ha U)).mul r2
    have h4 := (((r0.pow ha (Module.finrank ℝ V)).const_mul ha B₁).mul r3).const_mul ha (n !)
    exact (h3.mono (le_of_eq (by ring))).add (h4.mono (le_of_eq (by ring))) ha
  · filter_upwards [eventually_pos ha, hU.one_le_period ha, hU.one_le_period_mul ha hϑ, hU.scaleOK ha hX]
      with i i1 i2 i3 i4 y hy
    have hO := hU.ok i
    have : IsFiniteMeasure (v i).ν := hO.finite
    have hΔ := hU.Δ_pos
    have hn : 0 < cellSize D.Cn (v i).B₀ (a i) := cellSize_pos hO.one_le_Cn hO.B₀_pos i1
    have hT0 : 0 < T i := by linarith
    have hq := nodeShare_nonneg (κ := κ) (n := cellSize D.Cn (v i).B₀ (a i)) hcub.pos
    have hq1 := sum_nodeShare (κ := κ) hn hcub.sum_one
    set z := nodePos D.b (cellSize D.Cn (v i).B₀ (a i)) (a i) (D.w' (a i)) (X i) with hz
    set q := nodeShare (κ := κ) (cellSize D.Cn (v i).B₀ (a i)) D.om with hqdef
    set Rt := retainedSet D.b (cellSize D.Cn (v i).B₀ (a i)) (a i) ((v i).B₀ / a i) (D.w' (a i)) with hRt
    have k1 : JetLe n (gconv Measure.count (arraySite 𝓛 (T i) z) (Rtᶜ.indicator (arrayWeight 𝓛 (T i) q z (v i).u))) y
        (S₂ * latticeMass 𝓛 (T i) * U * Real.exp (-((D.Δ / a i) ^ 2 / 8))) := fun j hj => by
      refine (h2 j _ q z hq hq1 (T i) i2 (v i).u U (hUu i) Rt (D.Δ / a i) (by positivity) y fun p hp => ?_).trans ?_
      · have h3 : (v i).B₀ / a i ≤ ‖arraySite 𝓛 (T i) z p‖ := i4.2.1 p.1 p.2 hp
        have h4 := norm_sub_norm_le (arraySite 𝓛 (T i) z p) y
        linarith
      · have := latticeMass_pos 𝓛 hT0
        gcongr
        exact Finset.single_le_sum (fun i _ => (hB₂ i).le) (Finset.mem_range.2 (by omega))
    have k2 : JetLe n (fun y => gconv Measure.count (arraySite 𝓛 (T i) z) (arrayWeight 𝓛 (T i) q z (v i).u) y -
        famH D.b (v i).ν (v i).θ D.Cn (v i).B₀ D.om ϑ (a i) (D.w' (a i)) (X i) y) y
        (n ! * (B₁ * T i ^ Module.finrank ℝ V * Real.exp (-(D.γ ^ 2 * (ϑ / a i) ^ 2 / 2)))) := fun j hj => by
      refine (h1 (v i).ν (hU.mass i) hO.band _ hO.meas hO.phase _ hO.fourier _ q z hq hq1 (T i) i2 (ϑ / a i) (by positivity)
        i3 j y).trans ?_
      gcongr
    have c1 : ContDiff ℝ ∞ (gconv Measure.count (arraySite 𝓛 (T i) z)
        (Rtᶜ.indicator (arrayWeight 𝓛 (T i) q z (v i).u))) := contDiff_gconv (hasTail_indicator 𝓛 i2 hq hq1 (hUu i) _)
    have c2 : ContDiff ℝ ∞ (gconv Measure.count (arraySite 𝓛 (T i) z) (arrayWeight 𝓛 (T i) q z (v i).u)) :=
      contDiff_gconv (by simpa using hasTail_indicator (z := z) 𝓛 i2 hq hq1 (hUu i) univ)
    have c3 : ContDiff ℝ ∞ (famH D.b (v i).ν (v i).θ D.Cn (v i).B₀ D.om ϑ (a i) (D.w' (a i)) (X i)) :=
      (analyticOnNhd_band (ν := (v i).ν) (θ := (v i).θ) hO.band hO.meas hO.phase hq hq1 hT0 (by positivity) i3).2.contDiff
    have e : (fun y => famH D.b (v i).ν (v i).θ D.Cn (v i).B₀ D.om ϑ (a i) (D.w' (a i)) (X i) y -
        famρ D.b D.Cn (v i).B₀ D.om (v i).u (a i) (D.w' (a i)) (X i) y) =
        fun y => gconv Measure.count (arraySite 𝓛 (T i) z) (Rtᶜ.indicator (arrayWeight 𝓛 (T i) q z (v i).u)) y -
          (gconv Measure.count (arraySite 𝓛 (T i) z) (arrayWeight 𝓛 (T i) q z (v i).u) y -
            famH D.b (v i).ν (v i).θ D.Cn (v i).B₀ D.om ϑ (a i) (D.w' (a i)) (X i) y) := by
      funext y
      have h3 := gconv_split (z := z) 𝓛 i2 hq hq1 (hUu i) Rt y
      have h4 := gconv_retained (a := a i) (R := (v i).B₀ / a i) D.b hn (D.w' (a i)) (X i) D.om (v i).u y
      have h5 : gconv Measure.count (arraySite 𝓛 (T i) z) (Rt.indicator (arrayWeight 𝓛 (T i) q z (v i).u)) y =
        famρ D.b D.Cn (v i).B₀ D.om (v i).u (a i) (D.w' (a i)) (X i) y := h4
      rw [h3, h5]; ring
    rw [e]
    exact k1.sub k2 c1 (c2.sub c3)
end SGF
