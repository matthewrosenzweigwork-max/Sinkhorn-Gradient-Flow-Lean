module
public import SinkhornGradientFlow.Background.FactorJets

/-! # The residual estimate for the arrays

Support for Proposition 5.5 (manuscript, Section 5.4, (eq:residual), line 6560). For scales `a → 0`, uniformly in the
motions, the quotient of the two Laplace factors is `1 + ℓ P(z/a)` up to an error of exponential rate `s` in `C²`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {𝓛 : Submodule ℤ V} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛]
  {κ : Type} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℤ 𝓛) {N : ℕ}

/-- the factor `c` of the target: the band-limited array times `u`, plus the correction -/
def famC (ν : Measure V) (θ : V → ℂ) (Cn B₀ : ℝ) (om : Fin N → ℝ) (ϑ δ : ℝ) (Ai : V →L[ℝ] V) (F : Finset V)
    (c : V → ℂ) (l a : ℝ) (w' : Fin N → V) (X : Fin N × 𝓛 → V) (y : V) : ℝ :=
  famU b ν θ Cn B₀ om ϑ a w' X y + l * famCorr b ν θ Cn B₀ om δ Ai F c a w' X y

variable {ι : Type*} {L : Filter ι} {a : ι → ℝ} (ha : Tendsto a L (𝓝[>] 0)) {Cn B₀ : ℝ} (hCn : 1 ≤ Cn) (hB : 0 < B₀)
  {ν : Measure V} [IsFiniteMeasure ν] {K : ℝ} (hν : ν (Metric.closedBall 0 K)ᶜ = 0) (hK : 0 ≤ K) {θ : V → ℂ}
  (hθ : Measurable θ) (hθ1 : ∀ x, ‖θ x‖ ≤ 1) {u : V → ℝ}
  (hu : ∀ w, (u w : ℂ) = ∫ x, Complex.exp (Complex.I * (⟪x, w⟫ : ℝ)) * θ x ∂ν) {cu : ℝ} (hcu : 0 < cu)
  (hucu : ∀ w, cu ≤ u w) {M : ℝ} {w : Fin N → V} {om : Fin N → ℝ}
  (hcub : IsCubature 𝓛 M w om) {w' : ι → Fin N → V} {X : ι → Fin N × 𝓛 → V} {μ₀ : ι → ℝ} {β : ℝ} (hβ : 0 < β)
  (hω : Rate L a β μ₀) (hw' : ∀ᶠ i in L, ∀ k, ‖w' i k - w k‖ ≤ μ₀ i) (hX : ∀ᶠ i in L, ∀ j, ‖X i j‖ ≤ μ₀ i)
  {ϑ δ : ℝ} (hϑ : 0 < ϑ) (hϑM : ϑ ^ 2 < M) (hδ : 0 < δ) {Ai : V →L[ℝ] V}
  {F : ι → Finset V} {c : ι → V → ℂ} {S l : ι → ℝ} {η sS sl : ℝ}
  (hF : ∀ᶠ i in L, ∀ k ∈ F i, ‖Ai k‖ ≤ η) (hc : ∀ᶠ i in L, ∑ k ∈ F i, ‖c i k‖ ≤ S i) (hS : Rate L a sS S)
  (hl : Rate L a sl l) (hs : 0 < sl + sS - (η + 2 * δ) ^ 2 / 2)

include ha hCn hB hν hθ hθ1 hu hcub hβ hω hw' hX hϑ hϑM hδ hF hc hS hl hs in
/-- the factor `c` of the target is analytic and tends to `u` with all derivatives -/
theorem smallJets_famC : (∀ᶠ i in L, AnalyticOnNhd ℝ (famC b ν θ Cn B₀ om ϑ δ Ai (F i) (c i) (l i) (a i) (w' i) (X i)) univ) ∧
    SmallJets L fun i y => famC b ν θ Cn B₀ om ϑ δ Ai (F i) (c i) (l i) (a i) (w' i) (X i) y - u y := by
  obtain ⟨h1, h2⟩ := smallJets_corr b ha hCn hB hν hθ hθ1 hcub.pos hcub.sum_one hδ hF hc hS hl hs w' X
  have h3 := analytic_fam b ha hCn hB hν hθ hθ1 hcub (w' := w') (X := X) hϑ
  have h4 := (smallJets_fam b ha hCn hB hν hθ hθ1 hu hcub hβ hω hw' hX hϑ hϑM).1
  have hu' := (analyticOnNhd_factor hν hθ hθ1 hu).1.contDiff (n := ∞)
  constructor
  · filter_upwards [h1, h3] with i i1 i2 using i2.1.add (analyticOnNhd_const.mul i1)
  · refine (h4.add h2 (h3.mono fun i h => h.1.contDiff.sub hu') (h1.mono fun i h => contDiff_const.mul h.contDiff)).congr
      (.of_forall fun i => ?_)
    funext y; rw [famC]; ring

variable {A : V →L[ℝ] V} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hA : ∀ w, ‖A w‖ ≤ α * ‖w‖) (hAi : ∀ y, Ai (A y) = y)
  (hsym : ∀ x y, ⟪Ai x, y⟫ = ⟪x, Ai y⟫) {P : ι → V → ℝ} (hP : ∀ᶠ i in L, IsTrig (F i) (c i) (P i)) {D₀ : ℝ}
  (hFD : ∀ᶠ i in L, ∀ k ∈ F i, ‖k‖ ≤ D₀) {Cc : ℝ} (hCc : 0 < Cc)
  (hsc : ∀ᶠ i in L, ScaleOK b Cn B₀ Cc (a i) |μ₀ i| (w' i) (X i)) {γ Δ s : ℝ} (hγ : γ ^ 2 < 1) (hΔ : 0 ≤ Δ)
  (hB₀ : α * B₀ + α + Δ ≤ B₀) (hs1 : s ≤ γ ^ 2 * ϑ ^ 2 / 2) (hs2 : s ≤ sl + (sS + γ ^ 2 * δ ^ 2 / 2))
  (hs3 : s ≤ (1 - α ^ 2) / 8 * Δ ^ 2) (hs0 : 0 < s)

/-- what the residual estimate gives for one array -/
def ResidualOK (A : V →L[ℝ] V) (α U : ℝ) (c κ Ψ ρ P : V → ℝ) (Q : V → ℝ) (l R a E : ℝ) : Prop :=
  (∃ m₀ e₁ e₂ S D δ, ResidualData 2 α c κ Ψ ρ Q l U m₀ e₁ e₂ S D R δ) ∧
    ∀ z, ‖z‖ ≤ R + 1 → JetLe 2 (fun z => factorRatio A c κ ρ z - 1 - l * P (a⁻¹ • z)) z E

include ha hCn hB hν hK hθ hθ1 hu hcu hucu hcub hβ hω hw' hX hϑ hϑM hδ hF hc hS hl hs hα0 hα1 hA hAi hsym hP hFD hCc
  hsc hγ hΔ hB₀ hs1 hs2 hs3 hs0 in
/-- (eq:residual) along a family of arrays -/
theorem residual_family {U : ℝ} (hU : ∀ w, |u w| ≤ U) : ∃ E : ι → ℝ, Rate L a s E ∧ ∀ᶠ i in L,
    ResidualOK A α (U + 1) (famC b ν θ Cn B₀ om ϑ δ Ai (F i) (c i) (l i) (a i) (w' i) (X i))
      (famH b ν θ Cn B₀ om ϑ (a i) (w' i) (X i)) (famH b ν θ Cn B₀ om δ (a i) (w' i) (X i))
      (famρ b Cn B₀ om u (a i) (w' i) (X i)) (P i) (fun y => P i ((a i)⁻¹ • Ai y)) (l i) (B₀ / a i) (a i) (E i) := by
  have hN : Nonempty (Fin N) := by
    by_contra h
    have := not_nonempty_iff.1 h
    have h1 := hcub.sum_one
    simp at h1
  obtain ⟨i₀⟩ := hN
  obtain ⟨hCa, hCs⟩ := smallJets_famC b ha hCn hB hν hθ hθ1 hu hcub hβ hω hw' hX hϑ hϑM hδ hF hc hS hl hs
  have hH := (smallJets_fam b ha hCn hB hν hθ hθ1 hu hcub hβ hω hw' hX hϑ hϑM).2
  have analytic_corr := (smallJets_corr b ha hCn hB hν hθ hθ1 hcub.pos hcub.sum_one hδ hF hc hS hl hs w' X).1
  have hana := analytic_fam b ha hCn hB hν hθ hθ1 hcub (w' := w') (X := X) hϑ
  have hanaδ := analytic_fam b ha hCn hB hν hθ hθ1 hcub (w' := w') (X := X) hδ
  obtain ⟨hua, hHa⟩ := analyticOnNhd_factor hν hθ hθ1 hu
  have h18 : (1 - α ^ 2) / 8 ≤ 1 / 8 := by nlinarith [sq_nonneg α]
  have hs3' : s ≤ Δ ^ 2 / 8 := by nlinarith [sq_nonneg Δ]
  obtain ⟨e₁, r1, he₁⟩ := exists_band_sub_ρ_le b 2 ha hCn hB hν hK hθ hθ1 hu hU hcub.pos hcub.sum_one hsc hϑ hγ hΔ hs1 hs3'
  obtain ⟨e₂, r2, he₂⟩ := exists_band_sub_ρ_le b 2 ha hCn hB hν hK hθ hθ1 hu hU hcub.pos hcub.sum_one hsc hδ hγ hΔ
    (min_le_left (γ ^ 2 * δ ^ 2 / 2) (Δ ^ 2 / 8)) (min_le_right _ _)
  obtain ⟨C₂, hC₂, hHb⟩ := (bddJets_factor hν hθ hθ1 hu L).2 2
  obtain ⟨B, hB', hres⟩ := exists_residual_jetLe 2 hα0 hα1 hA
  set m₀ : ι → ℝ := fun i => min 1 (siteMass 𝓛 (a i) (om i₀) * cu) with hm₀
  set D₁ := max 1 D₀ with hD₁
  set D₂ := max 1 ‖Ai‖ with hD₂
  set S' : ι → ℝ := fun i => |S i| * D₁ ^ 2 * (D₂ * (a i)⁻¹) ^ 2 with hS'
  have rm : Rate L a 0 fun i => (m₀ i)⁻¹ := by
    have h1 := ((((rate_inv ha).const_mul ha (√(2 * π))).pow_zero_rate ha (Module.finrank ℝ V)).const_mul ha
      ((ZLattice.covolume 𝓛)⁻¹ * (om i₀ * cu)⁻¹)).add (rate_const ha 1) ha
    refine h1.of_le ?_
    filter_upwards [eventually_pos ha] with i i1
    have h2 := siteMass_pos (𝓛 := 𝓛) i1 (hcub.pos i₀)
    have h3 : (siteMass 𝓛 (a i) (om i₀) * cu)⁻¹ = (ZLattice.covolume 𝓛)⁻¹ * (om i₀ * cu)⁻¹ *
        (√(2 * π) * (a i)⁻¹) ^ Module.finrank ℝ V := by
      rw [siteMass, latticeMass, mul_inv, mul_inv, mul_inv, mul_inv, ← inv_pow, inv_div, div_eq_mul_inv]; ring
    rw [← h3]
    have h4 : 0 < (siteMass 𝓛 (a i) (om i₀) * cu)⁻¹ := by positivity
    have h5 : 0 < m₀ i := lt_min one_pos (by positivity)
    rw [abs_of_pos (inv_pos.2 h5), abs_of_pos (by positivity)]
    rcases min_choice 1 (siteMass 𝓛 (a i) (om i₀) * cu) with h6 | h6
    · rw [hm₀]; simp only []; rw [h6, inv_one]; linarith
    · rw [hm₀]; simp only []; rw [h6]; linarith
  have rS : Rate L a sS S' := by
    have h1 : Rate L a sS fun i => |S i| := hS.of_le (.of_forall fun i => by rw [abs_abs])
    have h2 := (h1.mul (rate_const ha (D₁ ^ 2))).mul (((rate_inv ha).const_mul ha D₂).pow_zero_rate ha 2)
    simpa using h2
  have rate := rate_residualBound (B := B) (g := gaussConst V) (C₁ := U + 1) ha 2 (by nlinarith) hl rm r1 r2 rS
    (rate_const ha (C₂ + 2)) hΔ (.of_forall fun i => le_refl (Δ / a i)) le_rfl (s := s) ?_ hs3
  · refine ⟨_, rate, ?_⟩
    have hsmall : ∀ᶠ i in L, 2 * (a i * Cc) + |μ₀ i| ≤ 1 := by
      filter_upwards [hω.eventually_small ha hβ (half_pos one_pos), eventually_lt ha (show 0 < 1 / (4 * Cc) by positivity)]
        with i i1 i2
      rw [lt_div_iff₀ (by positivity)] at i2
      linarith
    have hU' := (smallJets_fam b ha hCn hB hν hθ hθ1 hu hcub hβ hω hw' hX hϑ hϑM).1
    filter_upwards [eventually_pos ha, eventually_lt ha one_pos, hCa, hCs 0 1 one_pos, hH 2 1 one_pos, hana, hanaδ, he₁,
      he₂, hHb, hsc, hsmall, hP, hc, hFD, r1.eventually_small ha hs0 one_pos, hU' 0 1 one_pos,
      eventually_one_le_period ha hCn hB, eventually_one_le_period_mul ha hCn hB hϑ,
      eventually_one_le_period_mul ha hCn hB hδ, analytic_corr]
      with i i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21
    have hai : 0 < (a i)⁻¹ := inv_pos.2 i1
    have hai1 : 1 ≤ (a i)⁻¹ := (one_le_inv₀ i1).2 i2.le
    have hn := cellSize_pos hCn hB i1
    have hq := nodeShare_nonneg (κ := κ) (n := cellSize Cn B₀ (a i)) hcub.pos
    have hq1 := sum_nodeShare (κ := κ) hn hcub.sum_one
    have hT0 : 0 < period Cn B₀ (a i) := by linarith
    -- the polynomial in the variable `y`
    set Q : V → ℝ := fun y => P i ((a i)⁻¹ • Ai y) with hQ
    have hPd : ContDiff ℝ ∞ (P i) := i13.analytic.contDiff
    have hQe : Q = fun y => P i (((a i)⁻¹ • Ai) y) := rfl
    have hQd : ContDiff ℝ ∞ Q := by rw [hQe]; exact hPd.comp ((a i)⁻¹ • Ai).contDiff
    have hQj : ∀ y, JetLe 2 Q y (S' i) := fun y => by
      have h1 := i13.jetLe (i14.trans (le_abs_self _)) (le_max_left 1 D₀)
        (fun k hk => (i15 k hk).trans (le_max_right 1 D₀)) 2 (((a i)⁻¹ • Ai) y)
      refine h1.comp_clm ((a i)⁻¹ • Ai) (one_le_mul_of_one_le_of_one_le (le_max_left 1 ‖Ai‖) hai1) ?_ hPd
      rw [norm_smul, Real.norm_of_nonneg hai.le, mul_comm]
      gcongr; exact le_max_right _ _
    -- the bounds of the factors
    have hc1 : ∀ y, |famC b ν θ Cn B₀ om ϑ δ Ai (F i) (c i) (l i) (a i) (w' i) (X i) y| ≤ U + 1 := fun y => by
      have h1 := (i4 y).abs_le
      have h2 := abs_add_le (famC b ν θ Cn B₀ om ϑ δ Ai (F i) (c i) (l i) (a i) (w' i) (X i) y - u y) (u y)
      rw [sub_add_cancel] at h2
      linarith [hU y]
    have hf1 : ∀ y, |famU b ν θ Cn B₀ om ϑ (a i) (w' i) (X i) y| ≤ U + 1 := fun y => by
      have h1 := (i17 y).abs_le
      have h2 := abs_add_le (famU b ν θ Cn B₀ om ϑ (a i) (w' i) (X i) y - u y) (u y)
      rw [sub_add_cancel] at h2
      linarith [hU y]
    have hκ1 : ∀ y, |famH b ν θ Cn B₀ om ϑ (a i) (w' i) (X i) y| ≤ U + 1 := fun y => by
      have h1 := (i5 y).abs_le
      have h2 := abs_add_le (famH b ν θ Cn B₀ om ϑ (a i) (w' i) (X i) y - heat 1 u y) (heat 1 u y)
      rw [sub_add_cancel] at h2
      linarith [(heat_mem_Icc hua.continuous hucu hU y).2]
    have hUc : Continuous (famU b ν θ Cn B₀ om ϑ (a i) (w' i) (X i)) := i6.1.continuous
    have hcorr : Continuous (famCorr b ν θ Cn B₀ om δ Ai (F i) (c i) (a i) (w' i) (X i)) := i21.continuous
    have hheat : ∀ y, heat 1 (famC b ν θ Cn B₀ om ϑ δ Ai (F i) (c i) (l i) (a i) (w' i) (X i)) y =
        famH b ν θ Cn B₀ om ϑ (a i) (w' i) (X i) y + l i * (Q y * famH b ν θ Cn B₀ om δ (a i) (w' i) (X i) y) := by
      intro y
      have h1 : heat 1 (famU b ν θ Cn B₀ om ϑ (a i) (w' i) (X i)) y = famH b ν θ Cn B₀ om ϑ (a i) (w' i) (X i) y :=
        heat_bandU 𝓛 hν hθ hθ1 hq hq1 hT0 (by positivity) i19 (subset_refl _) y
      have h2 : heat 1 (famCorr b ν θ Cn B₀ om δ Ai (F i) (c i) (a i) (w' i) (X i)) y =
          Q y * famH b ν θ Cn B₀ om δ (a i) (w' i) (X i) y :=
        heat_bandCorr 𝓛 hν hθ hθ1 hq hq1 hT0 (by positivity) i20 (fun y => i13.comp hsym (a i)⁻¹ y) y
      have h3 : heat 1 (famC b ν θ Cn B₀ om ϑ δ Ai (F i) (c i) (l i) (a i) (w' i) (X i)) y = _ :=
        heat_add hUc (continuous_const.mul hcorr) (b := U + 1) (b' := (U + 1) + (U + 1)) hf1 (fun y => by
          have h4 := abs_sub (famC b ν θ Cn B₀ om ϑ δ Ai (F i) (c i) (l i) (a i) (w' i) (X i) y)
            (famU b ν θ Cn B₀ om ϑ (a i) (w' i) (X i) y)
          rw [famC, add_sub_cancel_left] at h4
          exact h4.trans (add_le_add (hc1 y) (hf1 y))) y
      have h5 : heat 1 (fun x => l i * famCorr b ν θ Cn B₀ om δ Ai (F i) (c i) (a i) (w' i) (X i) x) y = _ :=
        heat_const_mul (l i) _ y
      rw [h2] at h5
      rw [h3, h1]
      exact congrArg _ h5
    have hρd : ContDiff ℝ ∞ (famρ b Cn B₀ om u (a i) (w' i) (X i)) := contDiff_siteSum
    have hκd := i6.2.contDiff (n := ∞)
    have hHd := hHa.contDiff (n := ∞)
    have hdata : ResidualData 2 α (famC b ν θ Cn B₀ om ϑ δ Ai (F i) (c i) (l i) (a i) (w' i) (X i))
        (famH b ν θ Cn B₀ om ϑ (a i) (w' i) (X i)) (famH b ν θ Cn B₀ om δ (a i) (w' i) (X i))
        (famρ b Cn B₀ om u (a i) (w' i) (X i)) Q (l i) (U + 1) (m₀ i) (e₁ i) (e₂ i) (S' i) (C₂ + 2) (B₀ / a i)
        (Δ / a i) := by
      have hsm := siteMass_pos (𝓛 := 𝓛) i1 (hcub.pos i₀)
      refine ⟨⟨i3.continuous, hκd, i7.2.contDiff, hρd, hQd⟩, ⟨hc1, hκ1, hheat⟩, ⟨⟨lt_min one_pos (by positivity),
        min_le_left _ _, by linarith, by positivity, ?_⟩, fun y => ?_⟩, fun y hy => ⟨i8 y hy, i9 y hy, ?_, hQj y⟩⟩
      · rw [← mul_div_assoc, ← add_div]; gcongr; linarith
      · refine le_trans ?_ (famρ_ge b hcu hucu hcub.pos i1 i11 (by linarith) (by positivity) i₀ y)
        gcongr
        exact min_le_right _ _
      · have h1 := (((i10 y).add (i5 y) hHd (hκd.sub hHd)).sub (i8 y hy) (hHd.add (hκd.sub hHd)) (hκd.sub hρd)).mono
          (show C₂ + 1 + e₁ i ≤ C₂ + 2 by linarith [(le_abs_self _).trans i16])
        have e : (fun y => heat 1 u y + (famH b ν θ Cn B₀ om ϑ (a i) (w' i) (X i) y - heat 1 u y) -
            (famH b ν θ Cn B₀ om ϑ (a i) (w' i) (X i) y - famρ b Cn B₀ om u (a i) (w' i) (X i) y)) =
            famρ b Cn B₀ om u (a i) (w' i) (X i) := by funext y; ring
        rwa [e] at h1
    refine ⟨⟨_, _, _, _, _, _, hdata⟩, fun z hz => ?_⟩
    have hAz : ‖A z‖ + Δ / a i ≤ B₀ / a i := by
      have h1 : α * ‖z‖ ≤ α * (B₀ / a i + 1) := by gcongr
      have h2 : α * (B₀ / a i + 1) + Δ / a i ≤ (α * B₀ + α + Δ) / a i := by
        rw [add_div, add_div, mul_add, mul_one, mul_div_assoc]
        have := le_div_self hα0 i1 i2.le
        linarith
      have h3 : (α * B₀ + α + Δ) / a i ≤ B₀ / a i := by gcongr
      linarith [hA z]
    have h1 := hres hdata z hAz
    simp only [hQ, hAi] at h1
    exact h1
  · rcases min_choice (γ ^ 2 * δ ^ 2 / 2) (Δ ^ 2 / 8) with h | h
    · rw [h]; exact hs2
    · rw [h]; nlinarith [sq_nonneg (η + 2 * δ)]
end SGF
