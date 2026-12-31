module
public import SinkhornGradientFlow.Background.VarResidual

/-! # The facts at one small scale, for a changing box

Support for Lemma 8.3 (manuscript, Section 8.2, lines 10106 to 10260). Along the family all estimates of
`ArraySpec.Good` hold, uniformly in the motions, as soon as the loss `d p` of the box is smaller than `β`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ} [DiscreteTopology 𝓛]
  [IsZLattice ℝ 𝓛] {D : ArraySpec V 𝓛 κ N}

omit [BorelSpace V] [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] in
theorem UnifVar.comp {ι ι' : Type*} {L : Filter ι} {L' : Filter ι'} {a : ι → ℝ} {v : ι → VarSpec V} {m CA p : ℝ}
    (hU : UnifVar D L a v m CA p) {f : ι' → ι} (hf : Tendsto f L' L) :
    UnifVar D L' (fun i => a (f i)) (fun i => v (f i)) m CA p where
  ok i := hU.ok (f i)
  mass i := hU.mass (f i)
  one_le i := hU.one_le (f i)
  p_nonneg := hU.p_nonneg
  rate s hs := hf.eventually (hU.rate s hs)
  Δ_pos := hU.Δ_pos
  Δ_le i := hU.Δ_le (f i)
  rate₃ := hU.rate₃
  norm_Ai i := hU.norm_Ai (f i)
  node := hf.eventually hU.node

omit [BorelSpace V] [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] in
/-- a fact that holds along every family of motions holds eventually for all motions -/
theorem UnifVar.eventually_forall_motion {ι : Type} {L : Filter ι} {a : ι → ℝ} {v : ι → VarSpec V} {m CA p : ℝ}
    (hU : UnifVar D L a v m CA p) (ha : Tendsto a L (𝓝[>] 0)) {q : ι → (Fin N × 𝓛 → V) → Prop}
    (h : ∀ {ι' : Type} {L' : Filter ι'} [L'.NeBot] {f : ι' → ι} {X : ι' → Fin N × 𝓛 → V} (_ : Tendsto f L' L)
      (_ : UnifVar D L' (fun i => a (f i)) (fun i => v (f i)) m CA p) (_ : Tendsto (fun i => a (f i)) L' (𝓝[>] 0))
      (_ : ∀ᶠ i in L', (D.vary (v (f i))).IsMotion (a (f i)) (X i)), ∀ᶠ i in L', q (f i) (X i)) :
    ∀ᶠ i in L, ∀ X, (D.vary (v i)).IsMotion (a i) X → q i X := by
  let ι' := {j : ι × (Fin N × 𝓛 → V) // (D.vary (v j.1)).IsMotion (a j.1) j.2}
  have hf : Tendsto (fun j : ι' => j.1.1) (comap (fun j : ι' => j.1.1) L) L := tendsto_comap
  have h1 : ∀ᶠ j in comap (fun j : ι' => j.1.1) L, q j.1.1 j.1.2 := by
    rcases (comap (fun j : ι' => j.1.1) L).eq_or_neBot with h0 | h0
    · rw [h0]; exact Filter.eventually_bot
    · exact h (X := fun j => j.1.2) hf (hU.comp hf) (ha.comp hf) (.of_forall fun j => j.2)
  filter_upwards [eventually_comap.1 h1] with i hi X hX
  exact hi ⟨(i, X), hX⟩ rfl

section family
variable {ι : Type} {L : Filter ι} {a : ι → ℝ} {v : ι → VarSpec V} {m CA p : ℝ}
  (hU : UnifVar D L a v m CA p) (ha : Tendsto a L (𝓝[>] 0)) {X : ι → Fin N × 𝓛 → V}
  (hX : ∀ᶠ i in L, (D.vary (v i)).IsMotion (a i) (X i)) (hp : Module.finrank ℝ V * p < D.β)

include hU ha hX hp in
theorem UnifVar.residual [L.NeBot] : ∀ᶠ i in L,
    ResidualOK (v i).A (v i).α (D.U + 1) ((D.vary (v i)).cX (a i) (X i)) ((D.vary (v i)).κX (a i) (X i))
      ((D.vary (v i)).ΨX (a i) (X i)) ((D.vary (v i)).ρX (a i) (X i)) (D.P (a i))
      (fun y => D.P (a i) ((a i)⁻¹ • (v i).Ai y)) (D.l (a i)) ((v i).B₀ / a i) (a i) (D.l (a i) * D.r (a i) ^ 2) := by
  have hsl : D.sl + 2 * (D.J + 1) * D.β < (D.η + 2 * D.δ) ^ 2 / 2 + (3 * D.J + 4) * D.β - Module.finrank ℝ V * p := by
    rw [ArraySpec.sl]; nlinarith
  obtain ⟨E, hE, h⟩ := hU.residual_family ha hX hp
  filter_upwards [h, hE _ hsl] with i h1 h2
  refine ⟨h1.1, fun z hz => (h1.2 z hz).mono ((le_abs_self _).trans (h2.trans (le_of_eq ?_)))⟩
  rw [ArraySpec.l, ArraySpec.r, ← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring

include hU ha hX hp in
theorem UnifVar.factor_bounds [L.NeBot] : ∀ᶠ i in L, ∀ y,
    (D.cu / 2 ≤ (D.vary (v i)).cX (a i) (X i) y ∧ |(D.vary (v i)).cX (a i) (X i) y| ≤ D.U + 1) ∧
      (D.cu / 2 ≤ (D.vary (v i)).κX (a i) (X i) y ∧ |(D.vary (v i)).κX (a i) (X i) y| ≤ D.U + 1) := by
  obtain ⟨i₀, -⟩ := (eventually_pos ha).exists
  have hc : 0 < D.cu := (hU.ok i₀).cu_pos
  have hpos : 0 < D.β - Module.finrank ℝ V * p := by linarith
  filter_upwards [(hU.rateJet_c ha hX 0).2.eventually_small ha hpos (show 0 < min 1 (D.cu / 2) by positivity),
    (hU.rateJet_κ ha hX 0).2.eventually_small ha hpos (show 0 < min 1 (D.cu / 2) by positivity)] with i h1 h2 y
  have key : ∀ {f g : ℝ}, |f - g| ≤ min 1 (D.cu / 2) → D.cu ≤ g → |g| ≤ D.U → D.cu / 2 ≤ f ∧ |f| ≤ D.U + 1 := by
    intro f g h3 h4 h5
    have h6 := h3.trans (min_le_left _ _)
    have h7 := abs_le.1 (h3.trans (min_le_right _ _))
    have h8 := abs_add_le (f - g) g
    rw [sub_add_cancel] at h8
    exact ⟨by linarith [h7.1], by linarith⟩
  have h3 := heat_mem_Icc (hU.analytic_u i).1.continuous (hU.ok i).cu_le (hU.ok i).le_U y
  exact ⟨key (h1 y).abs_le ((hU.ok i).cu_le y) ((hU.ok i).le_U y), key (h2 y).abs_le h3.1 h3.2⟩

include hU ha hp in
/-- all estimates at small scales, for all motions -/
theorem UnifVar.eventually_good : ∀ᶠ i in L, (D.vary (v i)).Good (a i) := by
  rcases L.eq_or_neBot with rfl | hne
  · exact Filter.eventually_bot
  obtain ⟨i₀, -⟩ := (eventually_pos ha).exists
  have hO₀ := hU.ok i₀
  have hβ : 0 < D.β := hO₀.β_pos
  have hc₀ : 0 < D.c₀ := hO₀.c₀_pos
  have hϑ : 0 < D.ϑ := hO₀.ϑ_pos
  have hδ : 0 < D.δ := hO₀.δ_pos
  have hJ : (0 : ℝ) < D.J + 1 := by positivity
  have e1 := hU.eventually_forall_motion ha (q := fun i X => ResidualOK (v i).A (v i).α (D.U + 1)
    ((D.vary (v i)).cX (a i) X) ((D.vary (v i)).κX (a i) X) ((D.vary (v i)).ΨX (a i) X) ((D.vary (v i)).ρX (a i) X)
    (D.P (a i)) (fun y => D.P (a i) ((a i)⁻¹ • (v i).Ai y)) (D.l (a i)) ((v i).B₀ / a i) (a i)
    (D.l (a i) * D.r (a i) ^ 2)) fun _ hU' ha' hX' => hU'.residual ha' hX' hp
  have e2 := hU.eventually_forall_motion ha (q := fun i X => ∀ y,
    (D.cu / 2 ≤ (D.vary (v i)).cX (a i) X y ∧ |(D.vary (v i)).cX (a i) X y| ≤ D.U + 1) ∧
      (D.cu / 2 ≤ (D.vary (v i)).κX (a i) X y ∧ |(D.vary (v i)).κX (a i) X y| ≤ D.U + 1))
    fun _ hU' ha' hX' => hU'.factor_bounds ha' hX' hp
  have e3 := hU.eventually_forall_motion ha (q := fun i X => ∀ k y, D.mass (a i) k * D.cu *
    Real.exp (-((max (‖y‖ - (v i).B₀ / a i) 0 + 1) ^ 2 / 2)) ≤ (D.vary (v i)).ρX (a i) X y)
    fun _ hU' ha' hX' => eventually_all.2 fun k => hU'.ρ_ge ha' hX' k
  have e4 := hU.eventually_forall_motion ha (q := fun i X => AnalyticOnNhd ℝ ((D.vary (v i)).cX (a i) X) univ ∧
    AnalyticOnNhd ℝ ((D.vary (v i)).κX (a i) X) univ)
    fun _ hU' ha' hX' => (hU'.rateJet_c ha' hX' 0).1.and (hU'.rateJet_κ ha' hX' 0).1
  have e5 := hU.scaleOK ha (X := fun _ => 0) (.of_forall fun i => ArraySpec.isMotion_zero _)
  have rr := ArraySpec.rate_r (D := D) (L := L) (a := a)
  have rt : Rate L a D.β fun i => D.C₀ * (D.t (a i))⁻¹ ^ D.J * max 1 D.D₀ ^ 3 * ((a i)⁻¹ * D.r (a i)) := by
    have h1 := ((ArraySpec.rate_coeff (D := D) ha).mul (rate_const ha (max 1 D.D₀ ^ 3))).mul ((rate_inv ha).mul rr)
    exact h1.mono (le_of_eq (by ring))
  filter_upwards [eventually_pos ha, eventually_lt ha one_pos, hU.node, e1, e2, e3, e4, e5, hU.one_le_period ha,
    hU.one_le_period_mul ha hϑ, hU.one_le_period_mul ha hδ, rr.eventually_small ha (by positivity) (half_pos one_pos),
    rr.eventually_small ha (by positivity) (show 0 < D.c₀ / 4 by positivity), rt.eventually_small ha hβ (half_pos hc₀)]
    with i h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8.1, h9, h10, h11, (le_abs_self _).trans h12,
    ((le_abs_self _).trans h13).trans_lt (by change D.c₀ / 4 < D.c₀ / 2; linarith), (le_abs_self _).trans h14⟩
end family
end SGF
