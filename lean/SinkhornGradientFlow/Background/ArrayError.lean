module
public import SinkhornGradientFlow.Background.ArrayFamily

/-! # Retained sites against the band-limited array

Support for Proposition 5.5 (manuscript, Section 5.4, "Truncation of the self factor", from line 6480). Well inside the
ball the heat integral of the retained sites agrees with the band-limited part of the periodic array up to an
exponentially small error in every `C^n`; everywhere it is bounded below by one site near the projection. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {𝓛 : Submodule ℤ V} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛]
  {κ : Type} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℤ 𝓛) {N : ℕ}

/-- the geometric facts of `exists_scale` for one array of scale `a` -/
def ScaleOK (Cn B₀ Cc a r : ℝ) (w : Fin N → V) (X : Fin N × 𝓛 → V) : Prop :=
  (∀ j, j ∈ retained b (cellSize Cn B₀ a) a (B₀ / a) w ↔ ‖a • (w j.1 + (j.2 : V))‖ ≤ B₀ / a) ∧
  (∀ (p : Fin N × (κ → Fin (2 * cellSize Cn B₀ a))) (l : 𝓛),
    ¬ (l = 0 ∧ (p.1, cellPt b (cellSize Cn B₀ a) p.2) ∈ retained b (cellSize Cn B₀ a) a (B₀ / a) w) →
      B₀ / a ≤ ‖nodePos b (cellSize Cn B₀ a) a w X p + period Cn B₀ a • (l : V)‖) ∧
  ∀ (i : Fin N) (y : V), ∃ x : 𝓛, (i, x) ∈ retained b (cellSize Cn B₀ a) a (B₀ / a) w ∧
    ‖nodeSite a w X (i, x) - y‖ ≤ max (‖y‖ - B₀ / a) 0 + 2 * (a * Cc) + r

variable {ι : Type*} {L : Filter ι} {a : ι → ℝ} (ha : Tendsto a L (𝓝[>] 0))
  {u : V → ℝ} {w : Fin N → V} {w' : ι → Fin N → V} {X : ι → Fin N × 𝓛 → V} {μ₀ : ι → ℝ} {β : ℝ} (hβ : 0 < β)
  (hω : Rate L a β μ₀) (hw' : ∀ᶠ i in L, ∀ k, ‖w' i k - w k‖ ≤ μ₀ i) (hX : ∀ᶠ i in L, ∀ j, ‖X i j‖ ≤ μ₀ i)

include ha hβ hω hw' hX in
/-- the geometric facts hold for small scales -/
theorem eventually_scaleOK (Cn Cc : ℝ) (hCc : 0 < Cc) {W : ℝ} (hW : ∀ k, ‖w k‖ + 1 ≤ W)
    (hs : ∀ (n : ℕ) (a R r : ℝ) (w : Fin N → V)
      (X : Fin N × 𝓛 → V), 0 < a → (∀ i, ‖w i‖ ≤ W) → 0 ≤ r → r ≤ R → a * Cc ≤ R → Cn * (R / a + 1) ≤ n →
      (∀ j, ‖X j‖ ≤ r) → (∀ j ∉ retained b n a R w, X j = 0) →
      (∀ j, j ∈ retained b n a R w ↔ ‖a • (w j.1 + (j.2 : V))‖ ≤ R) ∧
      (∀ (p : Fin N × (κ → Fin (2 * n))) (l : 𝓛), ¬ (l = 0 ∧ (p.1, cellPt b n p.2) ∈ retained b n a R w) →
        R ≤ ‖nodePos b n a w X p + (2 * n * a) • (l : V)‖) ∧
      ∀ (i : Fin N) (y : V), ∃ x : 𝓛, (i, x) ∈ retained b n a R w ∧
        ‖nodeSite a w X (i, x) - y‖ ≤ max (‖y‖ - R) 0 + 2 * (a * Cc) + r) {B₀ : ℝ} (hB : 0 < B₀)
    (hX0 : ∀ᶠ i in L, ∀ j ∉ retained b (cellSize Cn B₀ (a i)) (a i) (B₀ / a i) (w' i), X i j = 0) :
    ∀ᶠ i in L, ScaleOK b Cn B₀ Cc (a i) |μ₀ i| (w' i) (X i) := by
  filter_upwards [eventually_pos ha, eventually_lt ha hB, eventually_lt ha one_pos, eventually_lt ha (div_pos hB hCc),
    hω.eventually_small ha hβ one_pos, hw', hX, hX0] with i h1 h2 h3 h4 h5 h6 h7 h8
  have hR : 1 ≤ B₀ / a i := (one_le_div h1).2 h2.le
  have hR' : B₀ ≤ B₀ / a i := le_div_self hB.le h1 h3.le
  refine hs (cellSize Cn B₀ (a i)) (a i) (B₀ / a i) |μ₀ i| (w' i) (X i) h1 (fun k => ?_) (abs_nonneg _) (h5.trans hR) ?_
    (Nat.le_ceil _) (fun j => (h7 j).trans (le_abs_self _)) h8
  · have h9 := norm_le_norm_add_norm_sub' (w' i k) (w k)
    linarith [hW k, h6 k, le_abs_self (μ₀ i)]
  · exact ((lt_div_iff₀ hCc).1 h4).le.trans hR'

theorem siteMass_pos {a t : ℝ} (ha : 0 < a) (ht : 0 < t) : 0 < siteMass 𝓛 a t := mul_pos (latticeMass_pos 𝓛 ha) ht

/-- the lower bound of the retained heat integral -/
theorem famρ_ge {cu : ℝ} (hcu : 0 < cu) (hu : ∀ w, cu ≤ u w) {Cn B₀ Cc : ℝ} {om : Fin N → ℝ} (hom : ∀ i, 0 < om i) {a r : ℝ}
    (ha : 0 < a) {w : Fin N → V} {X : Fin N × 𝓛 → V} (h : ScaleOK b Cn B₀ Cc a r w X) (hr : 2 * (a * Cc) + r ≤ 1)
    (hr0 : 0 ≤ 2 * (a * Cc) + r) (i : Fin N) (y : V) :
    siteMass 𝓛 a (om i) * cu * Real.exp (-((max (‖y‖ - B₀ / a) 0 + 1) ^ 2 / 2)) ≤ famρ b Cn B₀ om u a w X y := by
  obtain ⟨x, hx, hd⟩ := h.2.2 i y
  refine siteSum_ge (fun i => (siteMass_pos ha (hom i)).le) hcu hu hx (hd.trans ?_)
  linarith

/-- the retained sites against the band-limited array -/
theorem exists_band_sub_ρ_le (n : ℕ) (ha : Tendsto a L (𝓝[>] 0)) {Cn B₀ Cc : ℝ} (hCn : 1 ≤ Cn) (hB : 0 < B₀)
    {ν : Measure V} [IsFiniteMeasure ν] {K : ℝ} (hν : ν (Metric.closedBall 0 K)ᶜ = 0) (hK : 0 ≤ K) {θ : V → ℂ}
    (hθ : Measurable θ) (hθ1 : ∀ x, ‖θ x‖ ≤ 1)
    (hu : ∀ w, (u w : ℂ) = ∫ x, Complex.exp (Complex.I * (⟪x, w⟫ : ℝ)) * θ x ∂ν) {U : ℝ} (hU : ∀ w, |u w| ≤ U)
    {om : Fin N → ℝ} (hom : ∀ i, 0 < om i) (hom1 : ∑ i, om i = 1) {r : ι → ℝ}
    (hsc : ∀ᶠ i in L, ScaleOK b Cn B₀ Cc (a i) (r i) (w' i) (X i)) {ϑ : ℝ} (hϑ : 0 < ϑ) {γ : ℝ} (hγ : γ ^ 2 < 1)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) {s : ℝ} (hs1 : s ≤ γ ^ 2 * ϑ ^ 2 / 2) (hs2 : s ≤ Δ ^ 2 / 8) :
    ∃ e : ι → ℝ, Rate L a s e ∧ ∀ᶠ i in L, ∀ y : V, ‖y‖ + Δ / a i ≤ B₀ / a i →
      JetLe n (fun y => famH b ν θ Cn B₀ om ϑ (a i) (w' i) (X i) y - famρ b Cn B₀ om u (a i) (w' i) (X i) y) y (e i) := by
  obtain ⟨B₁, hB₁, h1⟩ := exists_array_sub_bandH_le 𝓛 hν hK hθ hθ1 hu hγ
  have hex := fun j : ℕ => exists_truncation_le (V := V) 𝓛 j
  choose B₂ hB₂ h2 using hex
  have hU0 : 0 ≤ U := (abs_nonneg _).trans (hU 0)
  set T : ι → ℝ := fun i => period Cn B₀ (a i) with hT
  set S₂ := ∑ j ∈ Finset.range (n + 1), B₂ j with hS₂
  have hS₂0 : 0 ≤ S₂ := Finset.sum_nonneg fun j _ => (hB₂ j).le
  refine ⟨fun i => S₂ * latticeMass 𝓛 (T i) * U * Real.exp (-((Δ / a i) ^ 2 / 8)) +
    n ! * (B₁ * T i ^ Module.finrank ℝ V * Real.exp (-(γ ^ 2 * (ϑ / a i) ^ 2 / 2))), ?_, ?_⟩
  · have r0 := rate_period ha hCn hB
    have r1 : Rate L a 0 fun i => latticeMass 𝓛 (T i) := by
      have h3 := ((r0.const_mul ha (√(2 * π))⁻¹).pow_zero_rate ha (Module.finrank ℝ V)).const_mul ha
        (ZLattice.covolume 𝓛)
      refine h3.of_le (.of_forall fun i => le_of_eq ?_)
      rw [latticeMass, div_eq_inv_mul]
    have r2 : Rate L a s fun i => Real.exp (-((Δ / a i) ^ 2 / 8)) :=
      ((rate_exp (Δ ^ 2 / 8)).mono hs2).of_le (.of_forall fun i => le_of_eq (by congr 3; ring))
    have r3 : Rate L a s fun i => Real.exp (-(γ ^ 2 * (ϑ / a i) ^ 2 / 2)) :=
      ((rate_exp (γ ^ 2 * ϑ ^ 2 / 2)).mono hs1).of_le (.of_forall fun i => le_of_eq (by congr 3; ring))
    have h3 := ((r1.const_mul ha S₂).mul (rate_const ha U)).mul r2
    have h4 := (((r0.pow_zero_rate ha (Module.finrank ℝ V)).const_mul ha B₁).mul r3).const_mul ha (n !)
    simp only [zero_add] at h3 h4
    exact h3.add h4 ha
  · filter_upwards [eventually_pos ha, eventually_one_le_period ha hCn hB, eventually_one_le_period_mul ha hCn hB hϑ,
      hsc] with i i1 i2 i3 i4 y hy
    have hn := cellSize_pos hCn hB i1
    have hT0 : 0 < T i := by linarith
    have hq := nodeShare_nonneg (κ := κ) (n := cellSize Cn B₀ (a i)) hom
    have hq1 := sum_nodeShare (κ := κ) hn hom1
    set z := nodePos b (cellSize Cn B₀ (a i)) (a i) (w' i) (X i) with hz
    set q := nodeShare (κ := κ) (cellSize Cn B₀ (a i)) om with hqdef
    set Rt := retainedSet b (cellSize Cn B₀ (a i)) (a i) (B₀ / a i) (w' i) with hRt
    have k1 : JetLe n (gconv Measure.count (arraySite 𝓛 (T i) z) (Rtᶜ.indicator (arrayWeight 𝓛 (T i) q z u))) y
        (S₂ * latticeMass 𝓛 (T i) * U * Real.exp (-((Δ / a i) ^ 2 / 8))) := fun j hj => by
      refine (h2 j _ q z hq hq1 (T i) i2 u U hU Rt (Δ / a i) (by positivity) y fun p hp => ?_).trans ?_
      · have h3 : B₀ / a i ≤ ‖arraySite 𝓛 (T i) z p‖ := i4.2.1 p.1 p.2 hp
        have h4 := norm_sub_norm_le (arraySite 𝓛 (T i) z p) y
        linarith
      · have := latticeMass_pos 𝓛 hT0
        gcongr
        exact Finset.single_le_sum (fun i _ => (hB₂ i).le) (Finset.mem_range.2 (by omega))
    have k2 : JetLe n (fun y => gconv Measure.count (arraySite 𝓛 (T i) z) (arrayWeight 𝓛 (T i) q z u) y -
        famH b ν θ Cn B₀ om ϑ (a i) (w' i) (X i) y) y
        (n ! * (B₁ * T i ^ Module.finrank ℝ V * Real.exp (-(γ ^ 2 * (ϑ / a i) ^ 2 / 2)))) := fun j hj => by
      refine (h1 _ q z hq hq1 (T i) i2 (ϑ / a i) (by positivity) i3 j y).trans ?_
      gcongr
    have c1 : ContDiff ℝ ∞ (gconv Measure.count (arraySite 𝓛 (T i) z)
        (Rtᶜ.indicator (arrayWeight 𝓛 (T i) q z u))) := contDiff_gconv (hasTail_indicator 𝓛 i2 hq hq1 hU _)
    have c2 : ContDiff ℝ ∞ (gconv Measure.count (arraySite 𝓛 (T i) z) (arrayWeight 𝓛 (T i) q z u)) :=
      contDiff_gconv (by simpa using hasTail_indicator (z := z) 𝓛 i2 hq hq1 hU univ)
    have c3 : ContDiff ℝ ∞ (famH b ν θ Cn B₀ om ϑ (a i) (w' i) (X i)) :=
      (analyticOnNhd_band hν hθ hθ1 hq hq1 hT0 (by positivity) i3).2.contDiff
    have e : (fun y => famH b ν θ Cn B₀ om ϑ (a i) (w' i) (X i) y - famρ b Cn B₀ om u (a i) (w' i) (X i) y) =
        fun y => gconv Measure.count (arraySite 𝓛 (T i) z) (Rtᶜ.indicator (arrayWeight 𝓛 (T i) q z u)) y -
          (gconv Measure.count (arraySite 𝓛 (T i) z) (arrayWeight 𝓛 (T i) q z u) y -
            famH b ν θ Cn B₀ om ϑ (a i) (w' i) (X i) y) := by
      funext y
      have h3 := gconv_split (z := z) 𝓛 i2 hq hq1 hU Rt y
      have h4 := gconv_retained (a := a i) (R := B₀ / a i) b hn (w' i) (X i) om u y
      have h5 : gconv Measure.count (arraySite 𝓛 (T i) z) (Rt.indicator (arrayWeight 𝓛 (T i) q z u)) y =
        famρ b Cn B₀ om u (a i) (w' i) (X i) y := h4
      rw [h3, h5]; ring
    rw [e]
    exact k1.sub k2 c1 (c2.sub c3)
end SGF
