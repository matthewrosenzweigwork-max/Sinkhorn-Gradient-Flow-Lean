module
public import SinkhornGradientFlow.Background.VarFactors
public import SinkhornGradientFlow.Background.UniformExterior

/-! # The residual for a changing box

Support for Lemma 8.3 (manuscript, Section 8.2, lines 10216 to 10240). The residual of (eq:residual) stays below `ℓ r²` when
the box grows, as long as the loss `d p` of the box is smaller than the margin `β` of the exponents. -/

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

include hU in
omit [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] in
/-- the derivatives of the factors are bounded uniformly along the family -/
theorem UnifVar.bddJets : BddJets L (fun i => (v i).u) ∧ BddJets L (fun i => heat 1 (v i).u) := by
  set R := max 1 D.K with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have key : ∀ (i : ι) (C : V → ℂ), Measurable C → (∀ x, ‖C x‖ ≤ 1) → ∀ (n : ℕ) (x : V),
      JetLe n (rwave (v i).ν (fun x => x) C) x (max 1 (R ^ n * |m|)) := fun i C hC hC1 n x j hj => by
    have hO := hU.ok i
    have : IsFiniteMeasure (v i).ν := hO.finite
    have hb : ∀ᵐ x ∂(v i).ν, ‖x‖ ≤ D.K := by
      have h0 : (v i).ν (Metric.closedBall 0 D.K)ᶜ = 0 := hO.band
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
      simpa using hx
    have hi : Integrable (fun x : V => Real.exp ‖x‖ * ‖C x‖) (v i).ν := by
      refine (integrable_const (Real.exp D.K)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [hb] with x hx
      rw [Real.norm_of_nonneg (by positivity)]
      calc _ ≤ Real.exp D.K * 1 := by gcongr; exact hC1 x
        _ = _ := mul_one _
    refine (norm_iteratedFDeriv_rwave_le aestronglyMeasurable_id hC.aestronglyMeasurable hi j x).trans
      (le_trans ?_ (le_max_right _ _))
    have h1 : ∫ x, ‖x‖ ^ j * ‖C x‖ ∂(v i).ν ≤ ∫ _, R ^ n ∂(v i).ν := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) (integrable_const _) ?_
      filter_upwards [hb] with x hx
      calc _ ≤ R ^ j * 1 := by gcongr; exacts [hx.trans (le_max_right _ _), hC1 x]
        _ ≤ R ^ n := by rw [mul_one]; exact pow_le_pow_right₀ hR1 hj
    refine h1.trans ?_
    rw [integral_const, smul_eq_mul, mul_comm]
    gcongr; exact (hU.mass i).trans (le_abs_self m)
  have hg : Measurable (gauss : V → ℝ) := continuous_gauss.measurable
  constructor <;> refine fun n => ⟨max 1 (R ^ n * |m|), le_max_left _ _, .of_forall fun i x => ?_⟩
  · have hO := hU.ok i
    have h := key i (v i).θ hO.meas hO.phase n x
    have e : (v i).u = rwave (v i).ν (fun x => x) (v i).θ := factor_eq_rwave hO.fourier
    rwa [← e] at h
  · have hO := hU.ok i
    have : IsFiniteMeasure (v i).ν := hO.finite
    have hθ : Measurable (v i).θ := hO.meas
    have h := key i (fun x => (v i).θ x * gauss x) (by fun_prop) (fun x => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gauss_pos _).le]
      exact (mul_le_mul (hO.phase x) (gauss_le_one _) (gauss_pos _).le zero_le_one).trans_eq (one_mul 1)) n x
    have e : heat 1 (v i).u = _ := heat_factor_eq (ν := (v i).ν) (θ := (v i).θ) (u := (v i).u) hO.band hO.meas hO.phase
      hO.fourier
    rwa [← e] at h

include hU in
omit [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] in
theorem UnifVar.analytic_u (i : ι) : AnalyticOnNhd ℝ (v i).u univ ∧ AnalyticOnNhd ℝ (heat 1 (v i).u) univ := by
  have hO := hU.ok i
  have : IsFiniteMeasure (v i).ν := hO.finite
  exact analyticOnNhd_factor (ν := (v i).ν) (θ := (v i).θ) hO.band hO.meas hO.phase hO.fourier

include hU ha in
/-- the band-limited factors are analytic -/
theorem UnifVar.analytic_fam {ϑ : ℝ} (hϑ : 0 < ϑ) (X : ι → Fin N × 𝓛 → V) : ∀ᶠ i in L,
    AnalyticOnNhd ℝ (famU D.b (v i).ν (v i).θ D.Cn (v i).B₀ D.om ϑ (a i) (D.w' (a i)) (X i)) univ ∧
      AnalyticOnNhd ℝ (famH D.b (v i).ν (v i).θ D.Cn (v i).B₀ D.om ϑ (a i) (D.w' (a i)) (X i)) univ := by
  filter_upwards [eventually_pos ha, hU.one_le_period ha, hU.one_le_period_mul ha hϑ] with i h1 h2 h3
  have hO := hU.ok i
  have : IsFiniteMeasure (v i).ν := hO.finite
  have hcub : IsCubature 𝓛 D.M D.w D.om := hO.cubature
  exact analyticOnNhd_band (ν := (v i).ν) (θ := (v i).θ) hO.band hO.meas hO.phase (nodeShare_nonneg hcub.pos)
    (sum_nodeShare (cellSize_pos hO.one_le_Cn hO.B₀_pos h1) hcub.sum_one) (by linarith) (by positivity) h3

include hU ha hX in
/-- (sh:factor-bound): the factor `c` is analytic and tends to `u` with a rate -/
theorem UnifVar.rateJet_c [L.NeBot] (n : ℕ) : (∀ᶠ i in L, AnalyticOnNhd ℝ ((D.vary (v i)).cX (a i) (X i)) univ) ∧
    RateJet n L a (D.β - Module.finrank ℝ V * p) fun i y => (D.vary (v i)).cX (a i) (X i) y - (v i).u y := by
  obtain ⟨i₀, -⟩ := (eventually_pos ha).exists
  obtain ⟨h1, h2⟩ := hU.rateJet_corr ha n X
  have hϑ : 0 < D.ϑ := (hU.ok i₀).ϑ_pos
  have h3 := hU.analytic_fam ha hϑ X
  have h4 := (hU.rateJet_fam ha hX hϑ (hU.ok i₀).ϑ_sq n).1
  constructor
  · filter_upwards [h1, h3] with i i1 i2 using i2.1.add (analyticOnNhd_const.mul i1)
  · refine (h4.add ha h2 (h3.mono fun i h => h.1.contDiff.sub (hU.analytic_u i).1.contDiff)
      (h1.mono fun i h => contDiff_const.mul h.contDiff)).congr (.of_forall fun i => ?_)
    funext y
    change _ = famU D.b (v i).ν (v i).θ D.Cn (v i).B₀ D.om D.ϑ (a i) (D.w' (a i)) (X i) y + D.l (a i) * famCorr D.b
      (v i).ν (v i).θ D.Cn (v i).B₀ D.om D.δ (v i).Ai (D.F (a i)) (D.c (a i)) (a i) (D.w' (a i)) (X i) y - (v i).u y
    ring

include hU ha hX in
/-- (sh:factor-bound): the factor `κ` is analytic and tends to `H u` with a rate -/
theorem UnifVar.rateJet_κ [L.NeBot] (n : ℕ) : (∀ᶠ i in L, AnalyticOnNhd ℝ ((D.vary (v i)).κX (a i) (X i)) univ) ∧
    RateJet n L a (D.β - Module.finrank ℝ V * p) fun i y => (D.vary (v i)).κX (a i) (X i) y - heat 1 (v i).u y := by
  obtain ⟨i₀, -⟩ := (eventually_pos ha).exists
  have hϑ : 0 < D.ϑ := (hU.ok i₀).ϑ_pos
  exact ⟨(hU.analytic_fam ha hϑ X).mono fun i h => h.2, (hU.rateJet_fam ha hX hϑ (hU.ok i₀).ϑ_sq n).2⟩

omit [Fintype κ] [DecidableEq κ] in
include ha in
/-- the inverse of the mass of a site has rate zero -/
theorem rate_inv_siteMass (hN : ∀ k, 0 < D.om k) (hcu : 0 < D.cu) (k : Fin N) :
    Rate L a 0 fun i => (min 1 (siteMass 𝓛 (a i) (D.om k) * D.cu))⁻¹ := by
  have h1 := ((((rate_inv ha).const_mul ha (√(2 * π))).pow_zero_rate ha (Module.finrank ℝ V)).const_mul ha
    ((ZLattice.covolume 𝓛)⁻¹ * (D.om k * D.cu)⁻¹)).add (rate_const ha 1) ha
  refine h1.of_le ?_
  filter_upwards [eventually_pos ha] with i i1
  have h2 := siteMass_pos (𝓛 := 𝓛) i1 (hN k)
  have h3 : (siteMass 𝓛 (a i) (D.om k) * D.cu)⁻¹ = (ZLattice.covolume 𝓛)⁻¹ * (D.om k * D.cu)⁻¹ *
      (√(2 * π) * (a i)⁻¹) ^ Module.finrank ℝ V := by
    rw [siteMass, latticeMass, mul_inv, mul_inv, mul_inv, mul_inv, ← inv_pow, inv_div, div_eq_mul_inv]; ring
  rw [← h3]
  have h4 : 0 < (siteMass 𝓛 (a i) (D.om k) * D.cu)⁻¹ := by positivity
  have h5 : 0 < min 1 (siteMass 𝓛 (a i) (D.om k) * D.cu) := lt_min one_pos (by positivity)
  rw [abs_of_pos (inv_pos.2 h5), abs_of_pos (by positivity)]
  rcases min_choice 1 (siteMass 𝓛 (a i) (D.om k) * D.cu) with h6 | h6
  · rw [h6, inv_one]; linarith
  · rw [h6]; linarith

include hU ha hX in
/-- the lower bound of `ρ`, uniformly along the family -/
theorem UnifVar.ρ_ge [L.NeBot] (k : Fin N) : ∀ᶠ i in L, ∀ y, D.mass (a i) k * D.cu *
    Real.exp (-((max (‖y‖ - (v i).B₀ / a i) 0 + 1) ^ 2 / 2)) ≤ (D.vary (v i)).ρX (a i) (X i) y := by
  obtain ⟨i₀, -⟩ := (eventually_pos ha).exists
  have hCc : 0 < D.Cc := (hU.ok i₀).Cc_pos
  have hs : ∀ᶠ i in L, 2 * (a i * D.Cc) + |D.μ (a i)| ≤ 1 := by
    filter_upwards [(ArraySpec.rate_μ (D := D) ha).eventually_small ha (hU.ok i₀).β_pos (half_pos one_pos),
      eventually_lt ha (show 0 < 1 / (4 * D.Cc) by positivity)] with i i1 i2
    rw [lt_div_iff₀ (by positivity)] at i2
    linarith
  filter_upwards [eventually_pos ha, hU.scaleOK ha hX, hs] with i h1 h2 h3 y
  exact famρ_ge D.b (hU.ok i).cu_pos (hU.ok i).cu_le (hU.ok i).cubature.pos h1 h2 h3 (by positivity) k y

include hU ha hX in
/-- (eq:residual) uniformly along the family -/
theorem UnifVar.residual_family [L.NeBot] (hp : Module.finrank ℝ V * p < D.β) : ∃ E : ι → ℝ,
    Rate L a ((D.η + 2 * D.δ) ^ 2 / 2 + (3 * D.J + 4) * D.β - Module.finrank ℝ V * p) E ∧ ∀ᶠ i in L,
    ResidualOK (v i).A (v i).α (D.U + 1) ((D.vary (v i)).cX (a i) (X i)) ((D.vary (v i)).κX (a i) (X i))
      ((D.vary (v i)).ΨX (a i) (X i)) ((D.vary (v i)).ρX (a i) (X i)) (D.P (a i))
      (fun y => D.P (a i) ((a i)⁻¹ • (v i).Ai y)) (D.l (a i)) ((v i).B₀ / a i) (a i) (E i) := by
  obtain ⟨i₀, -⟩ := (eventually_pos ha).exists
  have hO₀ := hU.ok i₀
  have hcub : IsCubature 𝓛 D.M D.w D.om := hO₀.cubature
  obtain ⟨k₀⟩ : Nonempty (Fin N) := by
    by_contra h
    have := not_nonempty_iff.1 h
    have h1 := hcub.sum_one
    simp at h1
  have hβ : 0 < D.β := hO₀.β_pos
  have hϑ : 0 < D.ϑ := hO₀.ϑ_pos
  have hδ : 0 < D.δ := hO₀.δ_pos
  have hcu : 0 < D.cu := hO₀.cu_pos
  have hΔ := hU.Δ_pos
  have hUu : ∀ i w, |(v i).u w| ≤ D.U := fun i => (hU.ok i).le_U
  have hU0 : 0 ≤ D.U := (abs_nonneg _).trans (hUu i₀ 0)
  have hdp : 0 ≤ Module.finrank ℝ V * p := mul_nonneg (Nat.cast_nonneg _) hU.p_nonneg
  set s₀ := (D.η + 2 * D.δ) ^ 2 / 2 + (3 * D.J + 4) * D.β with hs₀
  have hs₀β : D.β ≤ s₀ := by
    have : 0 ≤ (D.J : ℝ) * D.β := by positivity
    rw [hs₀]; nlinarith [sq_nonneg (D.η + 2 * D.δ)]
  have hs3 : s₀ ≤ D.Δ ^ 2 / 8 := hU.rate₃
  have hs1 : s₀ ≤ D.γ ^ 2 * D.ϑ ^ 2 / 2 := hO₀.rate₁
  obtain ⟨hCa, hCs⟩ := hU.rateJet_c ha hX 0
  obtain ⟨hHa, hHs⟩ := hU.rateJet_κ ha hX 2
  have hpos : 0 < D.β - Module.finrank ℝ V * p := by linarith
  have hfU := (hU.rateJet_fam ha hX hϑ hO₀.ϑ_sq 0).1
  have hana := hU.analytic_fam ha hϑ X
  have hanaδ := hU.analytic_fam ha hδ X
  have hcorr := (hU.rateJet_corr ha 0 X).1
  obtain ⟨e₁, r1, he₁⟩ := hU.exists_band_sub_ρ_le ha hX 2 hϑ hUu hs1 hs3
  obtain ⟨e₂, r2, he₂⟩ := hU.exists_band_sub_ρ_le ha hX 2 hδ hUu
    (min_le_left (D.γ ^ 2 * D.δ ^ 2 / 2) (D.Δ ^ 2 / 8)) (min_le_right _ _)
  obtain ⟨C₂, hC₂, hHb⟩ := hU.bddJets.2 2
  obtain ⟨B, hB', hres⟩ := exists_residual_jetLe_unif V 2
  set S : ι → ℝ := fun i => D.C₀ * (D.t (a i))⁻¹ ^ D.J with hS
  set m₀ : ι → ℝ := fun i => min 1 (siteMass 𝓛 (a i) (D.om k₀) * D.cu) with hm₀
  set D₁ := max 1 D.D₀ with hD₁
  set D₂ := max 1 CA with hD₂
  set S' : ι → ℝ := fun i => |S i| * D₁ ^ 2 * (D₂ * (a i)⁻¹) ^ 2 with hS'
  have rm : Rate L a 0 fun i => (m₀ i)⁻¹ := rate_inv_siteMass ha hcub.pos hcu k₀
  have rS : Rate L a (-(D.J * D.β)) S' := by
    have h1 : Rate L a (-(D.J * D.β)) fun i => |S i| :=
      (ArraySpec.rate_coeff (D := D) ha).of_le (.of_forall fun i => by rw [abs_abs])
    have h2 := (h1.mul (rate_const ha (D₁ ^ 2))).mul (((rate_inv ha).const_mul ha D₂).pow_zero_rate ha 2)
    simpa using h2
  have rate := rate_residualBound (B := B) (g := gaussConst V) (α := 0) (C₁ := D.U + 1) ha 2 (by norm_num)
    (ArraySpec.rate_l (D := D) (L := L) (a := a)) rm r1 r2 rS (rate_const ha (C₂ + 2)) hΔ.le (.of_forall fun i => le_refl (D.Δ / a i)) le_rfl
    (s := s₀ - Module.finrank ℝ V * p) ?_ (by linarith)
  · refine ⟨_, rate, ?_⟩
    filter_upwards [eventually_pos ha, eventually_lt ha one_pos, hCa, hCs.eventually_small ha hpos one_pos,
      hHs.eventually_small ha hpos one_pos, hana, hanaδ, he₁, he₂, hHb, hU.ρ_ge ha hX k₀, hU.node,
      r1.eventually_small ha (by linarith) one_pos, hfU.eventually_small ha hpos one_pos, hU.one_le_period ha,
      hU.one_le_period_mul ha hϑ, hU.one_le_period_mul ha hδ, hcorr, eventually_lt ha (show 0 < D.Δ / 4 by positivity)]
      with i i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i16 i17 i18 i19 i20 i21 i22
    have hO := hU.ok i
    have : IsFiniteMeasure (v i).ν := hO.finite
    have hai : 0 < (a i)⁻¹ := inv_pos.2 i1
    have hai1 : 1 ≤ (a i)⁻¹ := (one_le_inv₀ i1).2 i2.le
    have hn : 0 < cellSize D.Cn (v i).B₀ (a i) := cellSize_pos hO.one_le_Cn hO.B₀_pos i1
    have hq := nodeShare_nonneg (κ := κ) (n := cellSize D.Cn (v i).B₀ (a i)) hcub.pos
    have hq1 := sum_nodeShare (κ := κ) hn hcub.sum_one
    have hT0 : 0 < period D.Cn (v i).B₀ (a i) := by linarith
    have htrig : IsTrig (D.F (a i)) (D.c (a i)) (D.P (a i)) := i12.trig
    have hsym : ∀ x y, ⟪(v i).Ai x, y⟫ = ⟪x, (v i).Ai y⟫ := hO.symm_Ai
    have hA : ∀ w, ‖(v i).A w‖ ≤ (v i).α * ‖w‖ := hO.norm_A
    have hα0 : 0 ≤ (v i).α := hO.α_nonneg
    have hα1 : (v i).α < 1 := hO.α_lt_one
    have hrange : (v i).α * (v i).B₀ + (v i).α + D.Δ ≤ (v i).B₀ := by
      have h1 : (v i).α * (v i).B₀ + (v i).α + (v i).Δ ≤ (v i).B₀ := hO.range
      linarith [hU.Δ_le i]
    -- the polynomial in the variable `y`
    set Q : V → ℝ := fun y => D.P (a i) ((a i)⁻¹ • (v i).Ai y) with hQ
    have hPd : ContDiff ℝ ∞ (D.P (a i)) := htrig.analytic.contDiff
    have hQe : Q = fun y => D.P (a i) (((a i)⁻¹ • (v i).Ai) y) := rfl
    have hQd : ContDiff ℝ ∞ Q := by rw [hQe]; exact hPd.comp ((a i)⁻¹ • (v i).Ai).contDiff
    have hQj : ∀ y, JetLe 2 Q y (S' i) := fun y => by
      have h0 : ∑ k ∈ D.F (a i), ‖D.c (a i) k‖ ≤ S i := i12.coeff
      have h1 := htrig.jetLe (h0.trans (le_abs_self _)) (le_max_left 1 D.D₀)
        (fun k hk => ((i12.freq k hk).2.2 : ‖k‖ ≤ D.D₀).trans (le_max_right 1 D.D₀)) 2 (((a i)⁻¹ • (v i).Ai) y)
      refine h1.comp_clm ((a i)⁻¹ • (v i).Ai) (one_le_mul_of_one_le_of_one_le (le_max_left 1 CA) hai1) ?_ hPd
      rw [norm_smul, Real.norm_of_nonneg hai.le, mul_comm]
      gcongr; exact (hU.norm_Ai i).trans (le_max_right _ _)
    -- the bounds of the factors
    have hclose : ∀ {f g : ℝ}, |f - g| ≤ 1 → |g| ≤ D.U → |f| ≤ D.U + 1 := fun {f g} h1 h2 => by
      have h3 := abs_add_le (f - g) g
      rw [sub_add_cancel] at h3
      linarith
    set cc := famC D.b (v i).ν (v i).θ D.Cn (v i).B₀ D.om D.ϑ D.δ (v i).Ai (D.F (a i)) (D.c (a i)) (D.l (a i)) (a i)
      (D.w' (a i)) (X i) with hcc
    set fU := famU D.b (v i).ν (v i).θ D.Cn (v i).B₀ D.om D.ϑ (a i) (D.w' (a i)) (X i) with hfUd
    set fκ := famH D.b (v i).ν (v i).θ D.Cn (v i).B₀ D.om D.ϑ (a i) (D.w' (a i)) (X i) with hfκ
    set fΨ := famH D.b (v i).ν (v i).θ D.Cn (v i).B₀ D.om D.δ (a i) (D.w' (a i)) (X i) with hfΨ
    set fr := famCorr D.b (v i).ν (v i).θ D.Cn (v i).B₀ D.om D.δ (v i).Ai (D.F (a i)) (D.c (a i)) (a i) (D.w' (a i)) (X i)
      with hfr
    set fρ := famρ D.b D.Cn (v i).B₀ D.om (v i).u (a i) (D.w' (a i)) (X i) with hfρ
    have hc1 : ∀ y, |cc y| ≤ D.U + 1 := fun y => hclose (i4 y).abs_le (hUu i y)
    have hf1 : ∀ y, |fU y| ≤ D.U + 1 := fun y => hclose (i17 y).abs_le (hUu i y)
    have hκ1 : ∀ y, |fκ y| ≤ D.U + 1 := fun y => hclose (i5 y).abs_le
      (heat_mem_Icc (hU.analytic_u i).1.continuous hO.cu_le (hUu i) y).2
    have hcce : ∀ y, cc y = fU y + D.l (a i) * fr y := fun y => rfl
    have hheat : ∀ y, heat 1 cc y = fκ y + D.l (a i) * (Q y * fΨ y) := by
      intro y
      have h1 : heat 1 fU y = fκ y := heat_bandU (ν := (v i).ν) (θ := (v i).θ) 𝓛 hO.band hO.meas hO.phase hq hq1 hT0
        (by positivity) i19 (subset_refl _) y
      have h2 : heat 1 fr y = Q y * fΨ y := heat_bandCorr (ν := (v i).ν) (θ := (v i).θ) 𝓛 hO.band hO.meas hO.phase hq hq1
        hT0 (by positivity) i20 (fun y => htrig.comp hsym (a i)⁻¹ y) y
      have h3 : heat 1 cc y = _ :=
        heat_add i6.1.continuous (continuous_const.mul i21.continuous) (b := D.U + 1) (b' := (D.U + 1) + (D.U + 1)) hf1
          (fun y => by
            have h4 := abs_sub (cc y) (fU y)
            rw [hcce, add_sub_cancel_left] at h4
            exact h4.trans (add_le_add (hc1 y) (hf1 y))) y
      have h5 : heat 1 (fun x => D.l (a i) * fr x) y = _ := heat_const_mul (D.l (a i)) _ y
      rw [h2] at h5
      rw [h3, h1]
      exact congrArg _ h5
    have hρd : ContDiff ℝ ∞ fρ := contDiff_siteSum
    have hκd : ContDiff ℝ ∞ fκ := i6.2.contDiff
    have hHd : ContDiff ℝ ∞ (heat 1 (v i).u) := (hU.analytic_u i).2.contDiff
    have hsm := siteMass_pos (𝓛 := 𝓛) i1 (hcub.pos k₀)
    have hdata : ResidualData 2 (v i).α cc fκ fΨ fρ Q (D.l (a i)) (D.U + 1) (m₀ i) (e₁ i) (e₂ i) (S' i) (C₂ + 2)
        ((v i).B₀ / a i) (D.Δ / a i) := by
      refine ⟨⟨(show AnalyticOnNhd ℝ cc univ from i3).continuous, hκd, i7.2.contDiff, hρd, hQd⟩, ⟨hc1, hκ1, hheat⟩,
        ⟨⟨lt_min one_pos (by positivity), min_le_left _ _, by linarith, by positivity, ?_⟩, fun y => ?_⟩,
        fun y hy => ⟨i8 y hy, i9 y hy, ?_, hQj y⟩⟩
      · rw [← mul_div_assoc, ← add_div]; gcongr; linarith
      · refine le_trans ?_ (i11 y)
        gcongr
        exact min_le_right _ _
      · have h1 := (((i10 y).add (i5 y) hHd (hκd.sub hHd)).sub (i8 y hy) (hHd.add (hκd.sub hHd)) (hκd.sub hρd)).mono
          (show C₂ + 1 + e₁ i ≤ C₂ + 2 by linarith [(le_abs_self _).trans i16])
        have e : (fun y => heat 1 (v i).u y + (fκ y - heat 1 (v i).u y) - (fκ y - fρ y)) = fρ := by funext y; ring
        exact (congrArg (fun f => JetLe 2 f y (C₂ + 2)) e).mp h1
    refine ⟨⟨_, _, _, _, _, _, hdata⟩, fun z hz => ?_⟩
    have hAz : ‖(v i).A z‖ + D.Δ / a i ≤ (v i).B₀ / a i := by
      have h1 : (v i).α * ‖z‖ ≤ (v i).α * ((v i).B₀ / a i + 1) := by gcongr
      have h2 : (v i).α * ((v i).B₀ / a i + 1) + D.Δ / a i ≤ ((v i).α * (v i).B₀ + (v i).α + D.Δ) / a i := by
        rw [add_div, add_div, mul_add, mul_one, mul_div_assoc]
        have := le_div_self hα0 i1 i2.le
        linarith
      have h3 : ((v i).α * (v i).B₀ + (v i).α + D.Δ) / a i ≤ (v i).B₀ / a i := by gcongr
      linarith [hA z]
    have h1 := hres hα0 hα1 hA (by rw [le_div_iff₀ i1]; linarith) hdata z hAz
    have hinv : ∀ y, (v i).Ai ((v i).A y) = y := hO.inv_A
    simp only [hQ, hinv] at h1
    exact h1
  · have h2 : (3 * D.J + 3) * D.β ≤ D.γ ^ 2 * D.δ ^ 2 / 2 := hO₀.rate₂
    rw [ArraySpec.sl]
    rcases min_choice (D.γ ^ 2 * D.δ ^ 2 / 2) (D.Δ ^ 2 / 8) with h | h
    · rw [h, hs₀]; linarith
    · rw [h]; nlinarith [sq_nonneg (D.η + 2 * D.δ)]
end SGF
