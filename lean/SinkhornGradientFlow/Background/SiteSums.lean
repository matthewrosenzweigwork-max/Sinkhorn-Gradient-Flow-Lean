module
public import SinkhornGradientFlow.Background.RiemannSum
public import SinkhornGradientFlow.Background.LogRatio

/-! # Sums over the sites against the background density

Support for Proposition 5.5 (manuscript, Section 5.4, "Convergence", line 6660): on the retained sites `ρ` is close to the
heat integral of `u`, so the sums over the sites with the weights of the first law tend to integrals of the background
density. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ} [DiscreteTopology 𝓛]
  [IsZLattice ℝ 𝓛]
namespace ArraySpec
variable {D : ArraySpec V 𝓛 κ N} (hD : D.OK) {ι : Type*} {L : Filter ι} {a : ι → ℝ} (ha : Tendsto a L (𝓝[>] 0))
  {X : ι → Fin N × 𝓛 → V} (hX : ∀ᶠ i in L, D.IsMotion (a i) (X i))

include hD ha hX in
/-- on the retained sites `ρ(A z)` is close to `(H u)(A z)` -/
theorem exists_ρX_sub_heat_le : ∃ e : ι → ℝ, Tendsto e L (𝓝 0) ∧ ∀ᶠ i in L, ∀ j ∈ D.sites (a i),
    |D.ρX (a i) (X i) (D.A (D.pos (a i) (X i) j)) - heat 1 D.u (D.A (D.pos (a i) (X i) j))| ≤ e i := by
  have := hD.finite
  have hβ := hD.β_pos
  have hJ : (0 : ℝ) ≤ D.J := Nat.cast_nonneg _
  set s := (D.η + 2 * D.δ) ^ 2 / 2 + (3 * D.J + 4) * D.β with hs
  have hs0 : 0 < s := by positivity
  have hs2 : s ≤ D.Δ ^ 2 / 8 := by
    have h1 := hD.rate₃
    have h2 : (1 - D.α ^ 2) / 8 * D.Δ ^ 2 ≤ D.Δ ^ 2 / 8 := by nlinarith [mul_nonneg (sq_nonneg D.α) (sq_nonneg D.Δ)]
    exact h1.trans h2
  obtain ⟨e₁, he₁, h1⟩ := exists_band_sub_ρ_le D.b 0 ha hD.one_le_Cn hD.B₀_pos hD.band hD.K_nonneg hD.meas hD.phase
    hD.fourier hD.le_U hD.cubature.pos hD.cubature.sum_one (scaleOK hD ha hX) hD.ϑ_pos hD.γ_sq hD.Δ_nonneg hD.rate₁ hs2
  have h2 := (smallJets_κ hD ha hX).2 0
  -- the supremum of the distance of `κ` to the heat integral
  have h3 : ∃ e₂ : ι → ℝ, Tendsto e₂ L (𝓝 0) ∧ ∀ᶠ i in L, ∀ y, |D.κX (a i) (X i) y - heat 1 D.u y| ≤ e₂ i := by
    refine ⟨fun i => ⨆ y, |D.κX (a i) (X i) y - heat 1 D.u y|, ?_, ?_⟩
    · rw [Metric.tendsto_nhds]
      intro δ hδ
      filter_upwards [h2 (δ / 2) (half_pos hδ)] with i hi
      rw [Real.dist_0_eq_abs, abs_of_nonneg (Real.iSup_nonneg fun y => abs_nonneg _)]
      exact (ciSup_le fun y => (hi y).abs_le).trans_lt (half_lt_self hδ)
    · filter_upwards [h2 1 one_pos] with i hi y
      exact le_ciSup (f := fun y => |D.κX (a i) (X i) y - heat 1 D.u y|)
        ⟨1, by rintro _ ⟨y, rfl⟩; exact (hi y).abs_le⟩ y
  obtain ⟨e₂, he₂, h4⟩ := h3
  refine ⟨fun i => e₁ i + e₂ i, by simpa using (he₁.tendsto ha hs0).add he₂, ?_⟩
  filter_upwards [h1, h4, ha.eventually (eventually_good hD), hX] with i g1 g2 g3 g4 j hj
  have hai := g3.pos
  have h5 : ‖D.A (D.pos (a i) (X i) j)‖ + D.Δ / a i ≤ D.B₀ / a i := by
    have h6 := (hD.norm_A _).trans (mul_le_mul_of_nonneg_left (norm_pos_lt g3 g4 hj).le hD.α_nonneg)
    have h7 := hD.range
    have h8 : D.α * (D.B₀ / a i + 1) + D.Δ / a i ≤ D.B₀ / a i := by
      rw [show D.α * (D.B₀ / a i + 1) + D.Δ / a i = (D.α * D.B₀ + D.α * a i + D.Δ) / a i by field_simp]
      refine div_le_div_of_nonneg_right ?_ hai.le
      nlinarith [mul_le_mul_of_nonneg_left g3.lt_one.le hD.α_nonneg]
    linarith
  have h9 := (g1 _ h5).abs_le
  have h10 := g2 (D.A (D.pos (a i) (X i) j))
  have h11 := abs_sub_le (D.ρX (a i) (X i) (D.A (D.pos (a i) (X i) j))) (D.κX (a i) (X i) (D.A (D.pos (a i) (X i) j)))
    (heat 1 D.u (D.A (D.pos (a i) (X i) j)))
  rw [abs_sub_comm (D.ρX (a i) (X i) (D.A (D.pos (a i) (X i) j))) (D.κX (a i) (X i) (D.A (D.pos (a i) (X i) j)))] at h11
  exact h11.trans (add_le_add h9 h10)

include hD in
theorem gauss_mul_exp_le (z : V) : gauss z * Real.exp (‖D.A z‖ ^ 2 / 2) ≤ Real.exp (-((1 - D.α ^ 2) / 2 * ‖z‖ ^ 2)) := by
  rw [gauss, ← Real.exp_add, Real.exp_le_exp]
  have h1 : ‖D.A z‖ ^ 2 ≤ (D.α * ‖z‖) ^ 2 := by gcongr; exact hD.norm_A z
  nlinarith

include hD in
theorem continuous_backDens : Continuous (backDens D.A D.u) := by
  have := hD.finite
  have hu := analyticOnNhd_factor hD.band hD.meas hD.phase hD.fourier
  have h1 := hu.1.continuous
  have h2 := hu.2.continuous
  have := continuous_gauss (V := V)
  unfold backDens; fun_prop

include hD in
theorem backDens_pos (z : V) : 0 < backDens D.A D.u z := by
  have := hD.finite
  have hu := analyticOnNhd_factor hD.band hD.meas hD.phase hD.fourier
  have h1 := u_pos hD z
  have h2 : 0 < heat 1 D.u (D.A z) := hD.cu_pos.trans_le (heat_mem_Icc hu.1.continuous hD.cu_le hD.le_U _).1
  have h3 := gauss_pos z
  unfold backDens; positivity

include hD ha hX in
/-- the sums over the sites with the weights of the first law -/
theorem tendsto_sum_wt [L.IsCountablyGenerated] {f : V → ℝ} (hf : Continuous f) {C q : ℝ} (hq : q < (1 - D.α ^ 2) / 2)
    (hfC : ∀ z, |f z| ≤ C * Real.exp (q * ‖z‖ ^ 2)) :
    Tendsto (fun i => ∑ j ∈ D.sites (a i), D.mass (a i) j.1 * (D.wt (a i) (X i) (D.pos (a i) (X i) j) *
      f (D.pos (a i) (X i) j))) L (𝓝 (gaussConst V * ∫ z, backDens D.A D.u z * f z)) := by
  have := hD.finite
  have hu := analyticOnNhd_factor hD.band hD.meas hD.phase hD.fourier
  have hU : 0 ≤ D.U := (abs_nonneg _).trans (hD.le_U 0)
  have hC : 0 ≤ C := by have := (abs_nonneg _).trans (hfC 0); simpa using this
  set c := (1 - D.α ^ 2) / 2 - q with hc
  have hc0 : 0 < c := sub_pos.2 hq
  have hgood := (ha.eventually (eventually_good hD)).and hX
  have hexp : ∀ z : V, Real.exp (-((1 - D.α ^ 2) / 2 * ‖z‖ ^ 2)) * Real.exp (q * ‖z‖ ^ 2) = Real.exp (-(c * ‖z‖ ^ 2)) :=
    fun z => by rw [← Real.exp_add]; congr 1; rw [hc]; ring
  have key : ∀ z, gauss z * Real.exp (‖D.A z‖ ^ 2 / 2) * |f z| ≤ C * Real.exp (-(c * ‖z‖ ^ 2)) := fun z => by
    calc _ ≤ Real.exp (-((1 - D.α ^ 2) / 2 * ‖z‖ ^ 2)) * (C * Real.exp (q * ‖z‖ ^ 2)) := by
          gcongr
          · exact gauss_mul_exp_le hD z
          · exact hfC z
      _ = _ := by rw [← hexp]; ring
  have hW : ∀ᶠ i in L, ∀ k, ‖D.w' (a i) k‖ ≤ D.W := by
    filter_upwards [near hD ha, (rate_μ (D := D) ha).eventually_small ha hD.β_pos one_pos] with i h1 h2 k
    have h3 := norm_sub_norm_le (D.w' (a i) k) (D.w k)
    linarith [h1 k, hD.le_W k, (le_abs_self _).trans h2]
  have hXa : ∀ᶠ i in L, ∀ j, ‖X i j‖ ≤ a i := by
    have h1 : Rate L a ((D.J + 1) * D.β) fun i => (a i)⁻¹ * D.r (a i) := by
      simpa using (rate_inv ha).mul (rate_r (D := D) (L := L) (a := a))
    filter_upwards [h1.eventually_small ha (by have := hD.β_pos; positivity) one_pos, hX, eventually_pos ha] with i h2 h3 h4 j
    refine (h3.1 j).trans ?_
    have h5 := (le_abs_self _).trans h2
    rwa [inv_mul_le_iff₀ h4, mul_one] at h5
  have hS : ∀ᶠ i in L, ∀ j : Fin N × 𝓛, ‖a i • (D.w' (a i) j.1 + (j.2 : V))‖ ≤ D.B₀ / a i → j ∈ D.sites (a i) :=
    hgood.mono fun i h j => (h.1.mem j).2
  -- the main part
  have m1 := tendsto_riemann_sites D.b ha hW hXa hD.B₀_pos hS (G := fun z => backDens D.A D.u z * f z)
    ((continuous_backDens hD).mul hf) (C := D.U ^ 2 * C) hc0
    (fun z => by
      have h1 := hD.le_U z
      have h2 := (heat_mem_Icc hu.1.continuous hD.cu_le hD.le_U (D.A z)).2
      have h3 := (gauss_pos z).le
      rw [abs_mul, backDens, abs_mul, abs_mul (D.u z), abs_of_nonneg (by positivity)]
      calc _ = (|D.u z| * |heat 1 D.u (D.A z)|) * (gauss z * Real.exp (‖D.A z‖ ^ 2 / 2) * |f z|) := by ring
        _ ≤ (D.U * D.U) * (C * Real.exp (-(c * ‖z‖ ^ 2))) :=
            mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hU) (key z) (by positivity) (by positivity)
        _ = _ := by ring) hD.cubature.sum_one
  -- the error
  have m2 := tendsto_riemann_sites D.b ha hW hXa hD.B₀_pos hS
    (G := fun z => D.U * C * Real.exp (-(c * ‖z‖ ^ 2))) (by fun_prop) (C := D.U * C) hc0
    (fun z => by rw [abs_of_nonneg (by positivity)]) hD.cubature.sum_one
  obtain ⟨e, he, h1⟩ := exists_ρX_sub_heat_le hD ha hX
  have m3 := he.mul m2
  rw [zero_mul] at m3
  have m4 : Tendsto (fun i => ∑ j ∈ D.sites (a i), D.mass (a i) j.1 * (D.wt (a i) (X i) (D.pos (a i) (X i) j) *
      f (D.pos (a i) (X i) j)) - ∑ j ∈ D.sites (a i), siteMass 𝓛 (a i) (D.om j.1) *
        (backDens D.A D.u (nodeSite (a i) (D.w' (a i)) (X i) j) * f (nodeSite (a i) (D.w' (a i)) (X i) j))) L (𝓝 0) := by
    refine squeeze_zero_norm' ?_ m3
    filter_upwards [h1, hgood] with i g1 g2
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have h2 := g1 j hj
    have h3 := mass_pos hD g2.1.pos j.1
    change ‖D.mass (a i) j.1 * (D.wt (a i) (X i) (D.pos (a i) (X i) j) * f (D.pos (a i) (X i) j)) - D.mass (a i) j.1 *
      (backDens D.A D.u (D.pos (a i) (X i) j) * f (D.pos (a i) (X i) j))‖ ≤ e i * (D.mass (a i) j.1 *
        (D.U * C * Real.exp (-(c * ‖D.pos (a i) (X i) j‖ ^ 2))))
    set z := D.pos (a i) (X i) j
    have h4 := (gauss_pos z).le
    have h5 := hD.le_U z
    have h6 : 0 ≤ e i := (abs_nonneg _).trans h2
    have h7 : D.mass (a i) j.1 * (D.wt (a i) (X i) z * f z) - D.mass (a i) j.1 * (backDens D.A D.u z * f z) =
        D.mass (a i) j.1 * (D.u z * (D.ρX (a i) (X i) (D.A z) - heat 1 D.u (D.A z)) *
          (gauss z * Real.exp (‖D.A z‖ ^ 2 / 2) * f z)) := by rw [wt, backDens]; ring
    rw [h7, Real.norm_eq_abs, abs_mul, abs_of_pos h3, abs_mul, abs_mul,
      abs_mul _ (f z), abs_of_nonneg (mul_nonneg h4 (Real.exp_pos _).le)]
    have h8 : |D.u z| * |D.ρX (a i) (X i) (D.A z) - heat 1 D.u (D.A z)| ≤ D.U * e i := by gcongr
    calc _ ≤ D.mass (a i) j.1 * (D.U * e i * (C * Real.exp (-(c * ‖z‖ ^ 2)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h8 (key z) (by positivity) (by positivity)) h3.le
      _ = _ := by ring
  have m5 := m4.add m1
  rw [zero_add] at m5
  exact m5.congr fun i => by ring
end ArraySpec
end SGF
