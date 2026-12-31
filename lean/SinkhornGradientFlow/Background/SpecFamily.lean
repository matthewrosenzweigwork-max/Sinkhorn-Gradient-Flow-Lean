module
public import SinkhornGradientFlow.Background.Spec

/-! # The estimates for the arrays, uniformly in the motions

Support for Proposition 5.5 (manuscript, Section 5.4, (eq:residual), line 6560). The factors tend to `u` and `H u` with
all derivatives, and the residual is at most `ℓ r²` in `C²` on the ball `|z| ≤ B₀/a + 1`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
namespace ArraySpec
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ} [DiscreteTopology 𝓛]
  [IsZLattice ℝ 𝓛] {D : ArraySpec V 𝓛 κ N} (hD : D.OK) {ι : Type*} {L : Filter ι} {a : ι → ℝ}
  (ha : Tendsto a L (𝓝[>] 0)) {X : ι → Fin N × 𝓛 → V} (hX : ∀ᶠ i in L, D.IsMotion (a i) (X i))

include hD in
theorem r_le_t {a : ℝ} : D.r a ≤ D.t a := by
  rw [r, t, Real.exp_le_exp, neg_le_neg_iff]
  have := hD.β_pos
  gcongr
  have : (0 : ℝ) ≤ D.J := Nat.cast_nonneg _
  nlinarith

include hD ha in
theorem near : ∀ᶠ i in L, ∀ k, ‖D.w' (a i) k - D.w k‖ ≤ D.μ (a i) := by
  filter_upwards [ha.eventually hD.node] with i h k
  refine (h.near k).trans ?_
  rw [μ]
  have : 0 ≤ D.t (a i) := (Real.exp_pos _).le
  gcongr; linarith

include hD hX in
theorem motion_le : ∀ᶠ i in L, ∀ j, ‖X i j‖ ≤ D.μ (a i) := by
  filter_upwards [hX] with i h j
  refine (h.1 j).trans ((r_le_t hD).trans ?_)
  rw [μ]
  have : 0 ≤ D.t (a i) := (Real.exp_pos _).le
  have := hD.C₀_pos
  nlinarith

include hD ha hX in
theorem scaleOK : ∀ᶠ i in L, ScaleOK D.b D.Cn D.B₀ D.Cc (a i) |D.μ (a i)| (D.w' (a i)) (X i) :=
  eventually_scaleOK D.b ha hD.β_pos (rate_μ ha) (near hD ha) (motion_le hD hX) D.Cn D.Cc hD.Cc_pos hD.le_W hD.scale
    hD.B₀_pos (hX.mono fun _ h => h.2)

include hD ha in
theorem rate_condition : 0 < D.sl + -(D.J * D.β) - (D.η + 2 * D.δ) ^ 2 / 2 := by
  have := hD.β_pos
  rw [sl]; nlinarith

include hD ha hX in
/-- the factor `c` is analytic and tends to `u` -/
theorem smallJets_c : (∀ᶠ i in L, AnalyticOnNhd ℝ (D.cX (a i) (X i)) univ) ∧
    SmallJets L fun i y => D.cX (a i) (X i) y - D.u y := by
  have := hD.finite
  have hn := ha.eventually hD.node
  exact smallJets_famC D.b ha hD.one_le_Cn hD.B₀_pos hD.band hD.meas hD.phase hD.fourier hD.cubature hD.β_pos
    (rate_μ ha) (near hD ha) (motion_le hD hX) hD.ϑ_pos hD.ϑ_sq hD.δ_pos (hn.mono fun i h k hk => (h.freq k hk).2.1)
    (hn.mono fun i h => h.coeff) (rate_coeff ha) rate_l (rate_condition hD ha)

include hD ha hX in
/-- the factor `κ` is analytic and tends to `H u` -/
theorem smallJets_κ : (∀ᶠ i in L, AnalyticOnNhd ℝ (D.κX (a i) (X i)) univ) ∧
    SmallJets L fun i y => D.κX (a i) (X i) y - heat 1 D.u y := by
  have := hD.finite
  exact ⟨(analytic_fam D.b ha hD.one_le_Cn hD.B₀_pos hD.band hD.meas hD.phase hD.cubature hD.ϑ_pos).mono fun _ h => h.2,
    (smallJets_fam D.b ha hD.one_le_Cn hD.B₀_pos hD.band hD.meas hD.phase hD.fourier hD.cubature hD.β_pos
    (rate_μ ha) (near hD ha) (motion_le hD hX) hD.ϑ_pos hD.ϑ_sq).2⟩

include hD ha hX in
/-- (eq:residual): the residual is at most `ℓ r²` with two derivatives -/
theorem residual : ∀ᶠ i in L, ResidualOK D.A D.α (D.U + 1) (D.cX (a i) (X i)) (D.κX (a i) (X i)) (D.ΨX (a i) (X i))
    (D.ρX (a i) (X i)) (D.P (a i)) (fun y => D.P (a i) ((a i)⁻¹ • D.Ai y)) (D.l (a i)) (D.B₀ / a i) (a i)
    (D.l (a i) * D.r (a i) ^ 2) := by
  have := hD.finite
  have hn := ha.eventually hD.node
  have hβ := hD.β_pos
  have hsl : D.sl + 2 * (D.J + 1) * D.β < (D.η + 2 * D.δ) ^ 2 / 2 + (3 * D.J + 4) * D.β := by rw [sl]; nlinarith
  have hsl0 : 0 ≤ D.sl := by rw [sl]; positivity
  obtain ⟨E, hE, h⟩ := residual_family D.b ha hD.one_le_Cn hD.B₀_pos hD.band hD.K_nonneg hD.meas hD.phase hD.fourier
    hD.cu_pos hD.cu_le hD.cubature hD.β_pos (rate_μ ha) (near hD ha) (motion_le hD hX) hD.ϑ_pos hD.ϑ_sq hD.δ_pos
    (hn.mono fun i h k hk => (h.freq k hk).2.1) (hn.mono fun i h => h.coeff) (rate_coeff ha) rate_l
    (rate_condition hD ha) hD.α_nonneg hD.α_lt_one hD.norm_A hD.inv_A hD.symm_Ai (hn.mono fun i h => h.trig)
    (hn.mono fun i h k hk => (h.freq k hk).2.2) hD.Cc_pos (scaleOK hD ha hX) hD.γ_sq hD.Δ_nonneg hD.range hD.rate₁
    (s := (D.η + 2 * D.δ) ^ 2 / 2 + (3 * D.J + 4) * D.β) (by have := hD.rate₂; rw [sl]; linarith) hD.rate₃
    (by positivity) hD.le_U
  filter_upwards [h, hE _ hsl] with i h1 h2
  refine ⟨h1.1, fun z hz => (h1.2 z hz).mono ((le_abs_self _).trans (h2.trans (le_of_eq ?_)))⟩
  rw [l, r, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring

include hD ha hX in
/-- the bounds of the factors for small scales -/
theorem factor_bounds : ∀ᶠ i in L, ∀ y, (D.cu / 2 ≤ D.cX (a i) (X i) y ∧ |D.cX (a i) (X i) y| ≤ D.U + 1) ∧
    (D.cu / 2 ≤ D.κX (a i) (X i) y ∧ |D.κX (a i) (X i) y| ≤ D.U + 1) := by
  have := hD.finite
  have hc := hD.cu_pos
  have hu := (analyticOnNhd_factor hD.band hD.meas hD.phase hD.fourier).1.continuous
  filter_upwards [(smallJets_c hD ha hX).2 0 (min 1 (D.cu / 2)) (by positivity),
    (smallJets_κ hD ha hX).2 0 (min 1 (D.cu / 2)) (by positivity)] with i h1 h2 y
  have key : ∀ {f g : ℝ}, |f - g| ≤ min 1 (D.cu / 2) → D.cu ≤ g → |g| ≤ D.U → D.cu / 2 ≤ f ∧ |f| ≤ D.U + 1 := by
    intro f g h3 h4 h5
    have h6 := h3.trans (min_le_left _ _)
    have h7 := abs_le.1 (h3.trans (min_le_right _ _))
    have h8 := abs_add_le (f - g) g
    rw [sub_add_cancel] at h8
    exact ⟨by linarith [h7.1], by linarith⟩
  have h3 := heat_mem_Icc hu hD.cu_le hD.le_U y
  exact ⟨key (h1 y).abs_le (hD.cu_le y) (hD.le_U y), key (h2 y).abs_le h3.1 h3.2⟩

include hD ha hX in
/-- the lower bound of `ρ`, uniformly in the motions -/
theorem ρ_ge (k : Fin N) : ∀ᶠ i in L, ∀ y, D.mass (a i) k * D.cu *
    Real.exp (-((max (‖y‖ - D.B₀ / a i) 0 + 1) ^ 2 / 2)) ≤ D.ρX (a i) (X i) y := by
  have hs : ∀ᶠ i in L, 2 * (a i * D.Cc) + |D.μ (a i)| ≤ 1 := by
    have h := hD.Cc_pos
    filter_upwards [(rate_μ (D := D) ha).eventually_small ha hD.β_pos (half_pos one_pos),
      eventually_lt ha (show 0 < 1 / (4 * D.Cc) by positivity)] with i i1 i2
    rw [lt_div_iff₀ (by positivity)] at i2
    linarith
  filter_upwards [eventually_pos ha, scaleOK hD ha hX, hs] with i h1 h2 h3 y
  have := hD.Cc_pos
  exact famρ_ge D.b hD.cu_pos hD.cu_le hD.cubature.pos h1 h2 h3 (by positivity) k y

include hD ha hX in
/-- the retained sites are the sites in the ball of radius `B₀/a` -/
theorem mem_sites : ∀ᶠ i in L, ∀ j, j ∈ D.sites (a i) ↔ ‖a i • (D.w' (a i) j.1 + (j.2 : V))‖ ≤ D.B₀ / a i := by
  filter_upwards [scaleOK hD ha hX] with i h using h.1
end ArraySpec
end SGF
