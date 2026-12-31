module
public import SinkhornGradientFlow.Background.ArrayError

/-! # The correction as the scale tends to zero

Support for Proposition 5.5 (manuscript, Section 5.4, "Inverting the Gaussian convolution", from line 6420). Derivatives
of trigonometric polynomials, and the size of the correction `ℓ · bandCorr` for frequencies `A⁻¹ l / a`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {𝓛 : Submodule ℤ V} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛]
  {κ : Type} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℤ 𝓛) {N : ℕ}

/-- `P` is the real trigonometric polynomial with frequencies `F` and coefficients `c` -/
def IsTrig (F : Finset V) (c : V → ℂ) (P : V → ℝ) : Prop :=
  ∀ w, (P w : ℂ) = ∑ l ∈ F, c l * Complex.exp (Complex.I * (⟪l, w⟫ : ℝ))

section trig
variable {F : Finset V} {c : V → ℂ} {P : V → ℝ}

theorem IsTrig.eq_rwave (h : IsTrig F c P) : P = rwave (Measure.count : Measure F) (fun l => (l : V)) (fun l => c l) := by
  funext w
  have h1 : wave (Measure.count : Measure F) (fun l => (l : V)) (fun l => c l) w = P w := by
    rw [h w, wave, integral_count, ← Finset.sum_coe_sort F]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  rw [rwave, h1, Complex.ofReal_re]

theorem IsTrig.analytic (h : IsTrig F c P) : AnalyticOnNhd ℝ P univ := by
  rw [h.eq_rwave]
  exact analyticOnNhd_rwave .of_discrete .of_discrete .of_finite

theorem IsTrig.jetLe (h : IsTrig F c P) {S D : ℝ} (hS : ∑ l ∈ F, ‖c l‖ ≤ S) (hD : 1 ≤ D) (hF : ∀ l ∈ F, ‖l‖ ≤ D) (n : ℕ)
    (w : V) : JetLe n P w (S * D ^ n) := fun j hj => by
  have h1 := norm_iteratedFDeriv_rwave_le (M := (Measure.count : Measure F)) (S := fun l => (l : V))
    (C := fun l => c l) .of_discrete .of_discrete .of_finite j w
  rw [← h.eq_rwave, integral_count] at h1
  refine h1.trans ?_
  have hS0 : 0 ≤ S := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hS
  calc _ ≤ ∑ l : F, D ^ n * ‖c l‖ := by
        refine Finset.sum_le_sum fun l _ => ?_
        gcongr
        exact (pow_le_pow_left₀ (norm_nonneg _) (hF l l.2) j).trans (pow_le_pow_right₀ hD hj)
    _ = D ^ n * ∑ l ∈ F, ‖c l‖ := by rw [← Finset.mul_sum, Finset.sum_coe_sort F fun l => ‖c l‖]
    _ ≤ _ := by rw [mul_comm]; gcongr

/-- the polynomial in the variable `y = a A z` -/
theorem IsTrig.comp (h : IsTrig F c P) {Ai : V →L[ℝ] V} (hs : ∀ x y, ⟪Ai x, y⟫ = ⟪x, Ai y⟫) (s : ℝ) (y : V) :
    (P (s • Ai y) : ℂ) = ∑ l ∈ F, c l * Complex.exp (Complex.I * (⟪s • Ai l, y⟫ : ℝ)) := by
  rw [h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [real_inner_smul_left, hs, inner_smul_right]
end trig

/-- the correction of the array with the frequencies `|k| ≤ δ/a` and the polynomial `P (A⁻¹ y / a)` -/
def famCorr (ν : Measure V) (θ : V → ℂ) (Cn B₀ : ℝ) (om : Fin N → ℝ) (δ : ℝ) (Ai : V →L[ℝ] V) (F : Finset V) (c : V → ℂ)
    (a : ℝ) (w' : Fin N → V) (X : Fin N × 𝓛 → V) : V → ℝ :=
  bandCorr 𝓛 ν (period Cn B₀ a) (nodeShare (κ := κ) (cellSize Cn B₀ a) om) (nodePos b (cellSize Cn B₀ a) a w' X) θ
    (level 𝓛 (period Cn B₀ a) (δ / a)) F c fun l => a⁻¹ • Ai l

variable {ι : Type*} {L : Filter ι} {a : ι → ℝ} (ha : Tendsto a L (𝓝[>] 0)) {Cn B₀ : ℝ} (hCn : 1 ≤ Cn) (hB : 0 < B₀)
  {ν : Measure V} [IsFiniteMeasure ν] {K : ℝ} (hν : ν (Metric.closedBall 0 K)ᶜ = 0) {θ : V → ℂ}
  (hθ : Measurable θ) (hθ1 : ∀ x, ‖θ x‖ ≤ 1) {om : Fin N → ℝ} (hom : ∀ i, 0 < om i) (hom1 : ∑ i, om i = 1)
  {δ : ℝ} (hδ : 0 < δ) {Ai : V →L[ℝ] V}

include ha hCn hB hν hθ hθ1 hom hom1 hδ in
/-- the correction is analytic, and small after multiplication by `ℓ` -/
theorem smallJets_corr {F : ι → Finset V} {c : ι → V → ℂ} {S l : ι → ℝ} {η sS sl : ℝ}
    (hF : ∀ᶠ i in L, ∀ k ∈ F i, ‖Ai k‖ ≤ η) (hc : ∀ᶠ i in L, ∑ k ∈ F i, ‖c i k‖ ≤ S i) (hS : Rate L a sS S)
    (hl : Rate L a sl l) (hs : 0 < sl + sS - (η + 2 * δ) ^ 2 / 2) (w' : ι → Fin N → V) (X : ι → Fin N × 𝓛 → V) :
    (∀ᶠ i in L, AnalyticOnNhd ℝ (famCorr b ν θ Cn B₀ om δ Ai (F i) (c i) (a i) (w' i) (X i)) univ) ∧
      SmallJets L fun i y => l i * famCorr b ν θ Cn B₀ om δ Ai (F i) (c i) (a i) (w' i) (X i) y := by
  obtain ⟨B, hB', h⟩ := exists_bandCorr_le (K := K) 𝓛 hν hθ hθ1
  set σ : ι → ℝ := fun i => (η + 2 * δ) / a i with hσ
  have key : ∀ᶠ i in L, AnalyticOnNhd ℝ (famCorr b ν θ Cn B₀ om δ Ai (F i) (c i) (a i) (w' i) (X i)) univ ∧
      ∀ (n : ℕ) (y : V), ‖iteratedFDeriv ℝ n (famCorr b ν θ Cn B₀ om δ Ai (F i) (c i) (a i) (w' i) (X i)) y‖ ≤
        n ! * (B * (period Cn B₀ (a i) * (δ / a i)) ^ Module.finrank ℝ V * Real.exp (σ i + σ i ^ 2 / 2) * S i) := by
    have hK : ∀ᶠ i in L, a i * K < δ := by
      have h1 : Tendsto (fun i => a i * K) L (𝓝 (0 * K)) := (ha.mono_right nhdsWithin_le_nhds).mul_const K
      rw [zero_mul] at h1
      exact h1.eventually (gt_mem_nhds hδ)
    filter_upwards [eventually_pos ha, eventually_one_le_period ha hCn hB, eventually_one_le_period_mul ha hCn hB hδ,
      hF, hc, hK] with i i1 i2 i3 i4 i5 i6
    have hn := cellSize_pos hCn hB i1
    have h1 := h _ _ (nodePos b (cellSize Cn B₀ (a i)) (a i) (w' i) (X i)) (nodeShare_nonneg (κ := κ) hom)
      (sum_nodeShare hn hom1) (period Cn B₀ (a i)) (by linarith) (δ / a i) (by positivity) i3 (F i) (c i)
      (fun l => (a i)⁻¹ • Ai l) (σ i) (fun k hk => by
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 i1).le, hσ]
        have h2 : K ≤ δ / a i := ((le_div_iff₀' i1).2 i6.le)
        have h3 : (a i)⁻¹ * ‖Ai k‖ ≤ (a i)⁻¹ * η := by have := (inv_pos.2 i1).le; gcongr; exact i4 k hk
        calc _ ≤ δ / a i + δ / a i + (a i)⁻¹ * η := by gcongr
          _ = (η + 2 * δ) / a i := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring)
    refine ⟨h1.1, fun n y => (h1.2 n y).trans ?_⟩
    have : 0 ≤ period Cn B₀ (a i) := by linarith
    gcongr
  have hrate : ∀ n : ℕ, Rate L a (sl + sS - (η + 2 * δ) ^ 2 / 2) fun i => l i * (n ! * (B *
      (period Cn B₀ (a i) * (δ / a i)) ^ Module.finrank ℝ V * Real.exp (σ i + σ i ^ 2 / 2) * S i)) := by
    intro n
    have r1 : Rate L a 0 fun i => period Cn B₀ (a i) * (δ / a i) := by
      simpa [div_eq_mul_inv] using (rate_period ha hCn hB).mul ((rate_inv ha).const_mul ha δ)
    have r2 : Rate L a (0 + -((η + 2 * δ) ^ 2 / 2)) fun i => Real.exp (σ i + σ i ^ 2 / 2) := by
      refine ((rate_exp_inv ha (η + 2 * δ)).mul (rate_exp (-((η + 2 * δ) ^ 2 / 2)))).of_le
        (.of_forall fun i => le_of_eq ?_)
      rw [← Real.exp_add, hσ]; congr 2; ring
    have h3 := hl.mul ((((((r1.pow_zero_rate ha (Module.finrank ℝ V)).const_mul ha B).mul r2).mul hS)).const_mul ha (n !))
    exact h3.mono (le_of_eq (by ring))
  refine ⟨key.mono fun i h => h.1, .of_forall fun n ε hε => ?_⟩
  filter_upwards [key, (hrate n).eventually_small ha hs hε] with i h1 h2 y
  have h4 : iteratedFDeriv ℝ n (fun y => l i * famCorr b ν θ Cn B₀ om δ Ai (F i) (c i) (a i) (w' i) (X i) y) y =
      l i • iteratedFDeriv ℝ n (famCorr b ν θ Cn B₀ om δ Ai (F i) (c i) (a i) (w' i) (X i)) y :=
    iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := n) (x := y) (a := l i) (h1.1.contDiff (n := n)).contDiffAt
  rw [h4, norm_smul, Real.norm_eq_abs]
  refine le_trans ?_ h2
  rw [abs_mul]
  gcongr
  exact (h1.2 n y).trans (le_abs_self _)
end SGF
