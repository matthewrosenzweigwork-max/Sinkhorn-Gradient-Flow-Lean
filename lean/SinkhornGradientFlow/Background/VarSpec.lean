module
public import SinkhornGradientFlow.Background.GoodScale
public import SinkhornGradientFlow.Background.UniformWaves
public import SinkhornGradientFlow.Background.RateJets

/-! # Arrays that change with `ε`

Support for Lemma 8.3 (manuscript, Section 8.2, from line 10057). There the factor `u`, the matrix `A` and the size of the
array change with `ε` while the cubature, its interpolants and the cutoffs are fixed. `VarSpec` is the part that changes;
it is data only. `UnifVar` lists the uniform properties; it is derived, never assumed in a result: `MeshSpec` proves it
from the hypotheses of the lemma. The box `B₀` may grow like `exp (p/a²)`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ} [DiscreteTopology 𝓛]
  [IsZLattice ℝ 𝓛]

/-- the data that change with `ε`: the factor, the matrix and the size of the box -/
structure VarSpec (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] where
  ν : Measure V
  θ : V → ℂ
  u : V → ℝ
  A : V →L[ℝ] V
  Ai : V →L[ℝ] V
  α : ℝ
  Δ : ℝ
  B₀ : ℝ

/-- the array with the changed data -/
def ArraySpec.vary (D : ArraySpec V 𝓛 κ N) (v : VarSpec V) : ArraySpec V 𝓛 κ N :=
  { D with ν := v.ν, θ := v.θ, u := v.u, A := v.A, Ai := v.Ai, α := v.α, Δ := v.Δ, B₀ := v.B₀ }

/-- the properties that hold uniformly along the family -/
structure UnifVar (D : ArraySpec V 𝓛 κ N) {ι : Type*} (L : Filter ι) (a : ι → ℝ) (v : ι → VarSpec V) (m CA p : ℝ) :
    Prop where
  ok : ∀ i, (D.vary (v i)).OK
  mass : ∀ i, (v i).ν.real univ ≤ m
  one_le : ∀ i, 1 ≤ (v i).B₀
  p_nonneg : 0 ≤ p
  rate : Rate L a (-p) fun i => (v i).B₀
  Δ_pos : 0 < D.Δ
  Δ_le : ∀ i, D.Δ ≤ (v i).Δ
  rate₃ : (D.η + 2 * D.δ) ^ 2 / 2 + (3 * D.J + 4) * D.β ≤ D.Δ ^ 2 / 8
  norm_Ai : ∀ i, ‖(v i).Ai‖ ≤ CA
  node : ∀ᶠ i in L, (D.vary (v i)).NodeOK (a i)

variable {D : ArraySpec V 𝓛 κ N} {ι : Type*} {L : Filter ι} {a : ι → ℝ} {v : ι → VarSpec V} {m CA p : ℝ}
  (hU : UnifVar D L a v m CA p) (ha : Tendsto a L (𝓝[>] 0))

include hU ha in
omit [BorelSpace V] [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] in
/-- the period costs as much as the box -/
theorem UnifVar.rate_period : Rate L a (-p) fun i => period D.Cn (v i).B₀ (a i) := by
  have h1 := ((rate_inv ha).pow_zero_rate ha 2).mul hU.rate
  have h0 : ∀ C, Rate L a (-p) fun _ => C := fun C => (rate_const ha C).mono (by linarith [hU.p_nonneg])
  rw [zero_add] at h1
  have h2 := (((h1.add (h0 1) ha).const_mul ha D.Cn).add (h0 1) ha).const_mul ha 2
  refine h2.of_le ?_
  filter_upwards [eventually_pos ha, eventually_lt ha one_pos] with i h2 h3
  have hC := (hU.ok i).one_le_Cn
  have hB := (hU.ok i).B₀_pos
  change 1 ≤ D.Cn at hC
  change 0 < (v i).B₀ at hB
  have h4 : 0 ≤ D.Cn * ((v i).B₀ / a i / a i + 1) := by positivity
  have h5 := (Nat.ceil_lt_add_one h4).le
  have h6 : (a i)⁻¹ ^ 2 * (v i).B₀ = (v i).B₀ / a i / a i := by field_simp
  rw [h6, period, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have h7 : (cellSize D.Cn (v i).B₀ (a i) : ℝ) ≤ D.Cn * ((v i).B₀ / a i / a i + 1) + 1 := h5
  calc _ ≤ 2 * (D.Cn * ((v i).B₀ / a i / a i + 1) + 1) * 1 := by gcongr
    _ = _ := by ring

include hU ha in
omit [BorelSpace V] [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] in
theorem UnifVar.one_le_period : ∀ᶠ i in L, 1 ≤ period D.Cn (v i).B₀ (a i) := by
  filter_upwards [eventually_pos ha, eventually_lt ha one_pos] with i h1 h2
  have h3 : a i ≤ (v i).B₀ := h2.le.trans (hU.one_le i)
  exact ((one_le_div h1).2 h3).trans (le_period (hU.ok i).one_le_Cn (hU.ok i).B₀_pos h1)

include hU ha in
omit [BorelSpace V] [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] in
theorem UnifVar.one_le_period_mul {ϑ : ℝ} (hϑ : 0 < ϑ) : ∀ᶠ i in L, 1 ≤ period D.Cn (v i).B₀ (a i) * (ϑ / a i) := by
  filter_upwards [eventually_pos ha, eventually_lt ha hϑ, hU.one_le_period ha] with i h1 h2 h3
  exact one_le_mul_of_one_le_of_one_le h3 ((one_le_div h1).2 h2.le)

variable {X : ι → Fin N × 𝓛 → V} (hX : ∀ᶠ i in L, (D.vary (v i)).IsMotion (a i) (X i))

include hU in
omit [BorelSpace V] [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] in
theorem UnifVar.near : ∀ᶠ i in L, ∀ k, ‖D.w' (a i) k - D.w k‖ ≤ D.μ (a i) := by
  filter_upwards [hU.node] with i h k
  refine (h.near k).trans ?_
  change D.C₀ * D.t (a i) ≤ _
  rw [ArraySpec.μ]
  have : 0 ≤ D.t (a i) := (Real.exp_pos _).le
  gcongr; linarith

include hU hX in
theorem UnifVar.motion_le : ∀ᶠ i in L, ∀ j, ‖X i j‖ ≤ D.μ (a i) := by
  filter_upwards [hX] with i h j
  refine (h.1 j).trans ((ArraySpec.r_le_t (hU.ok i)).trans ?_)
  change D.t (a i) ≤ _
  rw [ArraySpec.μ]
  have : 0 ≤ D.t (a i) := (Real.exp_pos _).le
  have : 0 < D.C₀ := (hU.ok i).C₀_pos
  nlinarith

include hU ha hX in
/-- the band-limited factors tend to `u` and `H u` with a rate, uniformly along the family -/
theorem UnifVar.rateJet_fam {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑM : ϑ ^ 2 < D.M) (n : ℕ) :
    RateJet n L a (D.β - Module.finrank ℝ V * p) (fun i y =>
      famU D.b (v i).ν (v i).θ D.Cn (v i).B₀ D.om ϑ (a i) (D.w' (a i)) (X i) y - (v i).u y) ∧
    RateJet n L a (D.β - Module.finrank ℝ V * p) (fun i y =>
      famH D.b (v i).ν (v i).θ D.Cn (v i).B₀ D.om ϑ (a i) (D.w' (a i)) (X i) y - heat 1 (v i).u y) := by
  obtain ⟨B, hB', h⟩ := exists_band_sub_unif 𝓛 m D.K
  set τ : ι → ℝ := fun i => ϑ / a i * ((a i + 1) * |D.μ (a i)|) with hτ
  set bd : ℕ → ι → ℝ := fun n i => n ! * (B * (period D.Cn (v i).B₀ (a i) * (ϑ / a i)) ^ Module.finrank ℝ V *
    (Real.exp (ϑ / a i + D.K) * τ i)) with hbd
  have hbound : ∀ᶠ i in L, 0 ≤ bd 0 i ∧ ∀ (n : ℕ) (y : V),
      ‖iteratedFDeriv ℝ n (fun y => famU D.b (v i).ν (v i).θ D.Cn (v i).B₀ D.om ϑ (a i) (D.w' (a i)) (X i) y - (v i).u y) y‖
        ≤ bd n i ∧
      ‖iteratedFDeriv ℝ n (fun y => famH D.b (v i).ν (v i).θ D.Cn (v i).B₀ D.om ϑ (a i) (D.w' (a i)) (X i) y -
        heat 1 (v i).u y) y‖ ≤ bd n i := by
    filter_upwards [eventually_pos ha, hU.one_le_period ha, hU.one_le_period_mul ha hϑ, hU.near, hU.motion_le hX]
      with i h1 h2 h3 h4 h5
    have hO := hU.ok i
    have : IsFiniteMeasure (v i).ν := hO.finite
    have hcub : IsCubature 𝓛 D.M D.w D.om := hO.cubature
    have hn : 0 < cellSize D.Cn (v i).B₀ (a i) := cellSize_pos hO.one_le_Cn hO.B₀_pos h1
    have hT0 : 0 < period D.Cn (v i).B₀ (a i) := by linarith
    refine ⟨by positivity, h (v i).ν (hU.mass i) hO.band _ hO.meas hO.phase _ hO.fourier _ _ _ (nodeShare_nonneg hcub.pos)
      (sum_nodeShare hn hcub.sum_one) _ (by linarith) _ (by positivity) h3 (τ i) (by positivity) fun m hm hm0 => ?_⟩
    have hm' : ‖freqOf (period D.Cn (v i).B₀ (a i)) (m : V)‖ ≤ ϑ / a i := hm
    have hz := coef_nodePos_eq_zero D.b hcub hn h1 m.2 (fun h => hm0 (Subtype.ext h)) (by
      refine lt_of_le_of_lt ?_ hϑM
      rw [norm_smul, Real.norm_of_nonneg h1.le]
      have h6 : a i * ‖freqOf (period D.Cn (v i).B₀ (a i)) (m : V)‖ ≤ ϑ := by
        rw [← le_div_iff₀' h1]; exact hm'
      exact pow_le_pow_left₀ (by positivity) h6 2)
    have h7 := norm_coef_sub_le (nodeShare_nonneg (κ := κ) (n := cellSize D.Cn (v i).B₀ (a i)) hcub.pos)
      (sum_nodeShare hn hcub.sum_one) (z := nodePos D.b (cellSize D.Cn (v i).B₀ (a i)) (a i) (D.w' (a i)) (X i))
      (z' := nodePos D.b (cellSize D.Cn (v i).B₀ (a i)) (a i) D.w 0) (r := (a i + 1) * |D.μ (a i)|) (fun p => by
        have h8 : nodePos D.b (cellSize D.Cn (v i).B₀ (a i)) (a i) (D.w' (a i)) (X i) p -
            nodePos D.b (cellSize D.Cn (v i).B₀ (a i)) (a i) D.w 0 p = a i • (D.w' (a i) p.1 - D.w p.1) +
              X i (p.1, cellPt D.b _ p.2) := by
          rw [nodePos, nodePos, Pi.zero_apply]; module
        rw [h8]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg h1.le, add_mul, one_mul]
        have h9 := (h4 p.1).trans (le_abs_self _)
        have h10 := (h5 (p.1, cellPt D.b _ p.2)).trans (le_abs_self _)
        gcongr) (freqOf (period D.Cn (v i).B₀ (a i)) (m : V))
    rw [show period D.Cn (v i).B₀ (a i) = 2 * (cellSize D.Cn (v i).B₀ (a i) : ℝ) * a i from rfl, hz, sub_zero] at h7
    refine h7.trans ?_
    exact mul_le_mul_of_nonneg_right hm' (by positivity)
  have hrate : Rate L a (D.β - Module.finrank ℝ V * p) (bd n) := by
    have r1 : Rate L a (-p) fun i => period D.Cn (v i).B₀ (a i) * (ϑ / a i) := by
      simpa [div_eq_mul_inv] using (hU.rate_period ha).mul ((rate_inv ha).const_mul ha ϑ)
    have r2 : Rate L a 0 fun i => Real.exp (ϑ / a i + D.K) := by
      refine ((rate_exp_inv ha ϑ).const_mul ha (Real.exp D.K)).of_le (.of_forall fun i => le_of_eq ?_)
      rw [Real.exp_add, mul_comm, div_eq_mul_inv]
    have r3 : Rate L a D.β τ := by
      have h1 : Rate L a D.β fun i => |D.μ (a i)| :=
        (ArraySpec.rate_μ (D := D) ha).of_le (.of_forall fun i => by rw [abs_abs])
      have h2 : Rate L a 0 fun i => a i + 1 := by
        refine (rate_const ha 2).of_le ?_
        filter_upwards [eventually_pos ha, eventually_lt ha one_pos] with i h3 h4
        rw [abs_of_pos (by linarith), abs_two]; linarith
      have h3 := ((rate_inv ha).const_mul ha ϑ).mul (h2.mul h1)
      simpa [div_eq_mul_inv, hτ] using h3
    have h4 := (((r1.pow ha (Module.finrank ℝ V)).const_mul ha B).mul (r2.mul r3)).const_mul ha (n !)
    exact h4.mono (le_of_eq (by ring))
  have hmono : ∀ i, 0 ≤ bd 0 i → ∀ j ≤ n, bd j i ≤ bd n i := fun i h0 j hj => by
    simp only [hbd, Nat.factorial_zero, Nat.cast_one, one_mul] at h0 ⊢
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) h0
  constructor <;> refine ⟨bd n, hrate, ?_⟩ <;> filter_upwards [hbound] with i h1 y j hj
  · exact (h1.2 j y).1.trans (hmono i h1.1 j hj)
  · exact (h1.2 j y).2.trans (hmono i h1.1 j hj)
end SGF
