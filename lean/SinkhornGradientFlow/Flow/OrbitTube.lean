module
public import SinkhornGradientFlow.Independent.EndSetup
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import SinkhornGradientFlow.Independent.FastOrbit
import SinkhornGradientFlow.Flow.OrbitCurve
import SinkhornGradientFlow.Flow.OrbitLength

/-! # The two one-block orbits and the curves of `Γ_t`, l. 18370 and 18516–18530 -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.EndText
variable {J e e' : ℕ} [NeZero J]

/-- Lemma C.9 for the two blocks with one constant -/
theorem Setup.exists_orbitPair (D : Setup J e e') : ∃ K : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ε : Coeff, ε.1 = t⁻¹ → ∃ Z Z', D.OrbitPair K t ε Z Z' := by
  have hδ : D.δ < 1 := D.delta_le.trans_lt (by norm_num)
  obtain ⟨K₁, t₁, ht₁, H₁⟩ := fast_orbit D.pair.frame D.pair.code D.delta_pos hδ D.theta_pos D.time_pos D.c₀_pos D.block₁
  obtain ⟨K₂, t₂, ht₂, H₂⟩ := fast_orbit D.pair.frame D.pair.code' D.delta_pos hδ D.theta_pos D.time_pos D.c₀_pos D.block₂
  refine ⟨max K₁ K₂, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds ht₁), eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds ht₂),
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds D.time_pos)] with t h0 h1 h2 h3 ε hε
  obtain ⟨Z, a1, -, a2, -, a3, -⟩ := H₁ t h0 h1 h3 ε hε
  obtain ⟨Z', b1, -, b2, -, b3, -⟩ := H₂ t h0 h2 h3 ε hε
  have up₁ : ∀ x : ℝ, K₁ * Real.exp x ≤ max K₁ K₂ * Real.exp x := fun x => mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  have up₂ : ∀ x : ℝ, K₂ * Real.exp x ≤ max K₁ K₂ * Real.exp x := fun x => mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  exact ⟨Z, Z', a1, b1, a2, b2, fun T hT i => ⟨(a3 T hT i).1.trans (up₁ _), (a3 T hT i).2.trans (up₁ _)⟩,
    fun T hT i => ⟨(b3 T hT i).1.trans (up₂ _), (b3 T hT i).2.trans (up₂ _)⟩⟩

/-- the closure of the orbit of each site is a curve; the total length is bounded uniformly in `t` -/
theorem Setup.exists_curves (D : Setup J e e') (K : ℝ) : ∃ Kl : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ε : Coeff, ε.1 = t⁻¹ → ∀ Z Z', D.OrbitPair K t ε Z Z' →
    ∃ Γ : Fin D.S.n → ℝ → Blk J e, (∀ i, ContinuousOn (Γ i) (Icc 0 1)) ∧ D.tube Z = ⋃ i, Γ i '' Icc 0 1 ∧
      ∑ i, eVariationOn (Γ i) (Icc 0 1) ≤ ENNReal.ofReal Kl := by
  obtain ⟨Kl, H⟩ := orbit_length D K
  refine ⟨Kl, ?_⟩
  filter_upwards [H] with t H ε hε Z Z' hO
  have hl := H ε hε Z Z' hO
  obtain ⟨q, -, hd⟩ := hO.orbit₁
  have dZ : ∀ i, Differentiable ℝ fun s => Z s i := fun i τ => (hd τ i).differentiableAt
  have lim : ∀ c < (0 : ℝ), Tendsto (fun T : ℝ => K * Real.exp (c * T)) atTop (𝓝 0) := fun c hc => by
    have := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hc)).const_mul K
    rwa [mul_zero] at this
  have h0 : ∀ i, Tendsto (fun s => Z s i) atBot (𝓝 0) := fun i => by
    have h1 : Tendsto (fun T => Z (-T) i) atTop (𝓝 0) := squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun T hT => (hO.ends₁ T hT i).1) (lim _ (by norm_num))
    have h2 := h1.comp tendsto_neg_atBot_atTop
    simpa [Function.comp_def] using h2
  have h1 : ∀ i, Tendsto (fun s => Z s i) atTop (𝓝 (D.S.x i)) := fun i =>
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ((eventually_ge_atTop 0).mono fun T hT => (hO.ends₁ T hT i).2) (lim _ (by norm_num)))
  have fin : ∀ i, ∫⁻ τ, ENNReal.ofReal ‖deriv (fun s => Z s i) τ‖ ≠ ⊤ := fun i =>
    ((Finset.single_le_sum (f := fun i => ∫⁻ τ, ENNReal.ofReal ‖deriv (fun s => Z s i) τ‖) (fun _ _ => zero_le) (Finset.mem_univ i)).trans hl).trans_lt ENNReal.ofReal_lt_top |>.ne
  choose Γ c1 c2 c3 using fun i => curve_of_orbit (dZ i) (h0 i) (h1 i) (ENNReal.ofReal_toReal (fin i)).ge
  refine ⟨Γ, c1, ?_, (Finset.sum_le_sum fun i _ => (c3 i).trans_eq (ENNReal.ofReal_toReal (fin i))).trans hl⟩
  simp only [Setup.tube, c2]

/-- a sum over fewer indices, extended by zero -/
theorem sum_extend_zero {M : Type*} [AddCommMonoid M] {n S : ℕ} (h : n ≤ S) (f : Fin n → M) :
    ∑ i : Fin S, (if hi : i.1 < n then f ⟨i.1, hi⟩ else 0) = ∑ i, f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if hi : i < n then f ⟨i, hi⟩ else 0) S, ← Finset.sum_subset (Finset.range_mono h)]
  · rw [← Fin.sum_univ_eq_sum_range (fun i => if hi : i < n then f ⟨i, hi⟩ else 0) n]
    exact Finset.sum_congr rfl fun i _ => dif_pos i.2
  · intro i _ hi
    exact dif_neg (by simpa using hi)

/-- a point of the closed `r`-neighbourhood of finitely many curves is within `r` of one of their points -/
theorem exists_near_curve {V : Type} [PseudoMetricSpace V] {n : ℕ} {Γ : Fin n → ℝ → V} (hc : ∀ i, ContinuousOn (Γ i) (Icc 0 1)) (hn : 0 < n) {x : V} {r : ℝ}
    (h : Metric.infDist x (⋃ i, Γ i '' Icc 0 1) ≤ r) : ∃ i, ∃ s ∈ Icc (0 : ℝ) 1, dist x (Γ i s) ≤ r := by
  have h1 : IsCompact (⋃ i, Γ i '' Icc (0 : ℝ) 1) := isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn (hc i)
  have h2 : (⋃ i, Γ i '' Icc (0 : ℝ) 1).Nonempty := ⟨Γ ⟨0, hn⟩ 0, mem_iUnion.2 ⟨⟨0, hn⟩, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  obtain ⟨y, hy, hd⟩ := h1.exists_infDist_eq_dist h2 x
  obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hy
  exact ⟨i, s, hs, hd ▸ h⟩

end SGF.EndText
