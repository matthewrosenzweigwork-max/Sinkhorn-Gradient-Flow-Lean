module
public import SinkhornGradientFlow.Background.MotionContinuity
public import SinkhornGradientFlow.Background.TrigTaylor

/-! # The facts at one small scale

Support for Proposition 5.5 (manuscript, Section 5.4, from line 6560). All estimates that hold for small `a`, uniformly
in the motions, collected at one scale; then the derivatives of the quotient of the Laplace factors near the sites.
`ArraySpec.Good` lists these estimates and is derived, never assumed in a result: `ArraySpec.eventually_good` proves it for
all small `a` from `ArraySpec.OK`, which `exists_spec` proves from the hypotheses of the proposition. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ} [DiscreteTopology 𝓛]
  [IsZLattice ℝ 𝓛]

theorem ResidualData.contDiff_heat {n : ℕ} {A : V →L[ℝ] V} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hA : ∀ w, ‖A w‖ ≤ α * ‖w‖) {c κ Ψ ρ Q : V → ℝ} {l C₁ m₀ e₁ e₂ S D R δ : ℝ}
    (h : ResidualData n α c κ Ψ ρ Q l C₁ m₀ e₁ e₂ S D R δ) : ContDiff ℝ ∞ (heat 1 (truncFactor A c κ ρ)) := by
  have h1 := h.contDiff_num hα0 hα1 hA
  obtain ⟨⟨-, -, -, hρ, hQ⟩, -⟩ := h
  have e : heat 1 (truncFactor A c κ ρ) = fun y => residualNum A c κ ρ Q l y + ρ y + l * (Q y * ρ y) := by
    funext y; rw [residualNum]; ring
  rw [e]
  exact (h1.add hρ).add (contDiff_const.mul (hQ.mul hρ))

theorem ResidualData.contDiff_ratio {n : ℕ} {A : V →L[ℝ] V} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hA : ∀ w, ‖A w‖ ≤ α * ‖w‖) {c κ Ψ ρ Q : V → ℝ} {l C₁ m₀ e₁ e₂ S D R δ : ℝ}
    (h : ResidualData n α c κ Ψ ρ Q l C₁ m₀ e₁ e₂ S D R δ) : ContDiff ℝ ∞ (factorRatio A c κ ρ) := by
  have h1 := h.contDiff_heat hα0 hα1 hA
  exact ((h1.div h.1.2.2.2.1 fun y => (h.pos y).ne').comp A.contDiff)

namespace ArraySpec
variable (D : ArraySpec V 𝓛 κ N)

/-- the estimates at one scale `a`, for all motions -/
structure Good (a : ℝ) : Prop where
  pos : 0 < a
  lt_one : a < 1
  node : D.NodeOK a
  res : ∀ X, D.IsMotion a X → ResidualOK D.A D.α (D.U + 1) (D.cX a X) (D.κX a X) (D.ΨX a X)
    (D.ρX a X) (D.P a) (fun y => D.P a (a⁻¹ • D.Ai y)) (D.l a) (D.B₀ / a) a (D.l a * D.r a ^ 2)
  bounds : ∀ X, D.IsMotion a X → ∀ y, (D.cu / 2 ≤ D.cX a X y ∧ |D.cX a X y| ≤ D.U + 1) ∧
    (D.cu / 2 ≤ D.κX a X y ∧ |D.κX a X y| ≤ D.U + 1)
  low : ∀ X, D.IsMotion a X → ∀ k y, D.mass a k * D.cu *
    Real.exp (-((max (‖y‖ - D.B₀ / a) 0 + 1) ^ 2 / 2)) ≤ D.ρX a X y
  smooth : ∀ X, D.IsMotion a X → AnalyticOnNhd ℝ (D.cX a X) univ ∧ AnalyticOnNhd ℝ (D.κX a X) univ
  mem : ∀ j, j ∈ D.sites a ↔ ‖a • (D.w' a j.1 + (j.2 : V))‖ ≤ D.B₀ / a
  per : 1 ≤ period D.Cn D.B₀ a
  perϑ : 1 ≤ period D.Cn D.B₀ a * (D.ϑ / a)
  perδ : 1 ≤ period D.Cn D.B₀ a * (D.δ / a)
  r_le : D.r a ≤ 1 / 2
  r_lt : D.r a < D.c₀ / 2
  taylor : D.C₀ * (D.t a)⁻¹ ^ D.J * max 1 D.D₀ ^ 3 * (a⁻¹ * D.r a) ≤ D.c₀ / 2

variable {D}

/-- a fact that holds along every family of motions holds for small scales and all motions -/
theorem eventually_forall_motion {p : ℝ → (Fin N × 𝓛 → V) → Prop}
    (h : ∀ {ι : Type} {L : Filter ι} {a : ι → ℝ} {X : ι → Fin N × 𝓛 → V} (_ : Tendsto a L (𝓝[>] 0))
      (_ : ∀ᶠ i in L, D.IsMotion (a i) (X i)), ∀ᶠ i in L, p (a i) (X i)) :
    ∀ᶠ a in 𝓝[>] 0, ∀ X, D.IsMotion a X → p a X := by
  let ι := {i : ℝ × (Fin N × 𝓛 → V) // D.IsMotion i.1 i.2}
  have h1 := h (ι := ι) (L := comap (fun i : ι => i.1.1) (𝓝[>] 0)) (a := fun i => i.1.1) tendsto_comap
    (X := fun i => i.1.2) (.of_forall fun i => i.2)
  filter_upwards [eventually_comap.1 h1] with a ha X hX
  exact ha ⟨(a, X), hX⟩ rfl

theorem r_pos (a : ℝ) : 0 < D.r a := Real.exp_pos _
theorem l_pos (a : ℝ) : 0 < D.l a := Real.exp_pos _

theorem isMotion_zero (a : ℝ) : D.IsMotion a 0 := ⟨fun j => by simpa using (r_pos a).le, fun _ _ => rfl⟩

theorem eventually_good (hD : D.OK) : ∀ᶠ a in 𝓝[>] 0, D.Good a := by
  have ha : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  have hβ := hD.β_pos
  have hJ : (0 : ℝ) < D.J + 1 := by positivity
  have e1 := eventually_forall_motion (D := D) (p := fun a X => ResidualOK D.A D.α (D.U + 1) (D.cX a X) (D.κX a X)
    (D.ΨX a X) (D.ρX a X) (D.P a) (fun y => D.P a (a⁻¹ • D.Ai y)) (D.l a) (D.B₀ / a) a (D.l a * D.r a ^ 2))
    fun ha hX => residual hD ha hX
  have e2 := eventually_forall_motion (D := D) (p := fun a X => ∀ y, (D.cu / 2 ≤ D.cX a X y ∧ |D.cX a X y| ≤ D.U + 1) ∧
    (D.cu / 2 ≤ D.κX a X y ∧ |D.κX a X y| ≤ D.U + 1)) fun ha hX => factor_bounds hD ha hX
  have e3 := eventually_forall_motion (D := D) (p := fun a X => ∀ k y, D.mass a k * D.cu *
    Real.exp (-((max (‖y‖ - D.B₀ / a) 0 + 1) ^ 2 / 2)) ≤ D.ρX a X y)
    fun ha hX => eventually_all.2 fun k => ρ_ge hD ha hX k
  have e4 := eventually_forall_motion (D := D) (p := fun a X => AnalyticOnNhd ℝ (D.cX a X) univ ∧
    AnalyticOnNhd ℝ (D.κX a X) univ) fun ha hX => (smallJets_c hD ha hX).1.and (smallJets_κ hD ha hX).1
  have e5 := mem_sites hD ha (X := fun _ => 0) (.of_forall fun a => isMotion_zero a)
  have rr := rate_r (D := D) (L := 𝓝[>] (0 : ℝ)) (a := fun a => a)
  have rt : Rate (𝓝[>] (0 : ℝ)) (fun a => a) D.β fun a => D.C₀ * (D.t a)⁻¹ ^ D.J * max 1 D.D₀ ^ 3 * (a⁻¹ * D.r a) := by
    have h1 := ((rate_coeff (D := D) ha).mul (rate_const ha (max 1 D.D₀ ^ 3))).mul ((rate_inv ha).mul rr)
    exact h1.mono (le_of_eq (by ring))
  filter_upwards [eventually_pos ha, eventually_lt ha one_pos, hD.node, e1, e2, e3, e4, e5,
    eventually_one_le_period ha hD.one_le_Cn hD.B₀_pos, eventually_one_le_period_mul ha hD.one_le_Cn hD.B₀_pos hD.ϑ_pos,
    eventually_one_le_period_mul ha hD.one_le_Cn hD.B₀_pos hD.δ_pos,
    rr.eventually_small ha (by positivity) (half_pos one_pos),
    rr.eventually_small ha (by positivity) (show 0 < D.c₀ / 4 by have := hD.c₀_pos; positivity),
    rt.eventually_small ha hβ (half_pos hD.c₀_pos)]
    with a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, (le_abs_self _).trans h12,
    ((le_abs_self _).trans h13).trans_lt (by linarith [hD.c₀_pos]), (le_abs_self _).trans h14⟩

variable {a : ℝ} (hD : D.OK) (hg : D.Good a) {X : Fin N × 𝓛 → V} (hX : D.IsMotion a X)

omit [Fintype κ] [DecidableEq κ] [FiniteDimensional ℝ V] [BorelSpace V] [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] in
theorem inv_smul_pos (ha : a ≠ 0) (j : Fin N × 𝓛) : a⁻¹ • D.pos a X j = D.w' a j.1 + (j.2 : V) + a⁻¹ • X j := by
  rw [pos, nodeSite, smul_add, smul_smul, inv_mul_cancel₀ ha, one_smul]

include hg hX in
theorem norm_pos_lt {j : Fin N × 𝓛} (hj : j ∈ D.sites a) : ‖D.pos a X j‖ < D.B₀ / a + 1 := by
  have h1 := (hg.mem j).1 hj
  have h2 := hX.1 j
  have h3 := hg.r_le
  refine (norm_add_le _ _).trans_lt ?_
  linarith

include hD hg hX in
theorem contDiff_ratio : ContDiff ℝ ∞ (D.ratio a X) := by
  obtain ⟨m₀, e₁, e₂, S, Dd, δ, h⟩ := (hg.res X hX).1
  exact h.contDiff_ratio hD.α_nonneg hD.α_lt_one hD.norm_A

/-- the main part of the quotient -/
def main (D : ArraySpec V 𝓛 κ N) (a : ℝ) (z : V) : ℝ := D.l a * D.P a (a⁻¹ • z)

omit [Fintype κ] [DecidableEq κ] [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] in
theorem contDiff_P (hn : D.NodeOK a) : ContDiff ℝ ∞ (D.P a) := hn.trig.analytic.contDiff

omit [Fintype κ] [DecidableEq κ] [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] in
theorem contDiff_main (hn : D.NodeOK a) : ContDiff ℝ ∞ (D.main a) :=
  contDiff_const.mul ((contDiff_P hn).comp (contDiff_const_smul _))

omit [Fintype κ] [DecidableEq κ] [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] in
theorem fderiv_main (hn : D.NodeOK a) (z v : V) :
    fderiv ℝ (D.main a) z v = D.l a * fderiv ℝ (D.P a) (a⁻¹ • z) (a⁻¹ • v) := by
  have h1 := ((contDiff_P hn).differentiable (by simp)).differentiableAt (x := a⁻¹ • z)
  have h2 : HasFDerivAt (fun z : V => a⁻¹ • z) (a⁻¹ • ContinuousLinearMap.id ℝ V) z :=
    (hasFDerivAt_id z).const_smul a⁻¹
  have h3 := (h1.hasFDerivAt.comp z h2).const_mul (D.l a)
  have h4 : fderiv ℝ (D.main a) z = _ := h3.fderiv
  rw [h4]; simp

omit [Fintype κ] [DecidableEq κ] [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] in
theorem hess_main (hn : D.NodeOK a) (z v : V) : iteratedFDeriv ℝ 2 (D.main a) z ![v, v] =
    D.l a * iteratedFDeriv ℝ 2 (D.P a) (a⁻¹ • z) ![a⁻¹ • v, a⁻¹ • v] := by
  have h0 : D.main a = fun z => D.l a • ((D.P a) ∘ (a⁻¹ • ContinuousLinearMap.id ℝ V)) z := rfl
  have h1 : ContDiff ℝ ∞ ((D.P a) ∘ (a⁻¹ • ContinuousLinearMap.id ℝ V)) :=
    (contDiff_P hn).comp (a⁻¹ • ContinuousLinearMap.id ℝ V).contDiff
  have h2 : iteratedFDeriv ℝ 2 (D.main a) z = D.l a • iteratedFDeriv ℝ 2 ((D.P a) ∘ (a⁻¹ • ContinuousLinearMap.id ℝ V)) z :=
    iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := 2) (x := z) (a := D.l a) (h1.of_le (le_infty 2)).contDiffAt
  rw [h2, ContinuousLinearMap.iteratedFDeriv_comp_right _ (contDiff_P hn) _ (le_infty 2)]
  simp only [smul_apply, smul_eq_mul, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 2
  funext i; fin_cases i <;> simp

include hD hg hX in
/-- the quotient against its main part near the sites -/
theorem ratio_sub_main {z : V} (hz : ‖z‖ ≤ D.B₀ / a + 1) (v : V) :
    |fderiv ℝ (D.ratio a X) z v - fderiv ℝ (D.main a) z v| ≤ D.l a * D.r a ^ 2 * ‖v‖ ∧
    |iteratedFDeriv ℝ 2 (D.ratio a X) z ![v, v] - iteratedFDeriv ℝ 2 (D.main a) z ![v, v]| ≤
      D.l a * D.r a ^ 2 * ‖v‖ ^ 2 := by
  have h1 := (hg.res X hX).2 z hz
  have hR := contDiff_ratio hD hg hX
  have hm := contDiff_main hg.node
  set Rem : V → ℝ := fun z => factorRatio D.A (D.cX a X) (D.κX a X) (D.ρX a X) z - 1 - D.l a * D.P a (a⁻¹ • z)
  have e : Rem = fun z => (D.ratio a X z - 1) - D.main a z := rfl
  constructor
  · have h2 := h1 1 (by norm_num)
    rw [norm_iteratedFDeriv_one] at h2
    have h3 : fderiv ℝ Rem z = fderiv ℝ (D.ratio a X) z - fderiv ℝ (D.main a) z := by
      rw [e, fderiv_fun_sub ((hR.differentiable (by simp)).differentiableAt.sub_const 1)
        (hm.differentiable (by simp)).differentiableAt, fderiv_sub_const]
    have h4 := (fderiv ℝ Rem z).le_opNorm v
    rw [h3, sub_apply, Real.norm_eq_abs] at h4
    exact h4.trans (by rw [← h3]; gcongr)
  · have h2 := h1 2 le_rfl
    have h3 : iteratedFDeriv ℝ 2 Rem z = iteratedFDeriv ℝ 2 (D.ratio a X) z - iteratedFDeriv ℝ 2 (D.main a) z := by
      have h5 := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := 2) (x := z) ((hR.sub contDiff_const).of_le (le_infty 2)).contDiffAt
        (hm.of_le (le_infty 2)).contDiffAt (f := fun z => D.ratio a X z - 1) (g := D.main a)
      have h6 := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := 2) (x := z) (hR.of_le (le_infty 2)).contDiffAt
        (contDiff_const (c := (1 : ℝ))).contDiffAt (f := D.ratio a X) (g := fun _ => (1 : ℝ))
      rw [iteratedFDeriv_const_of_ne (by norm_num)] at h6
      simp only [Pi.zero_apply, sub_zero] at h6
      exact h5.trans (congrArg (· - _) h6)
    have h4 := (iteratedFDeriv ℝ 2 Rem z).le_opNorm ![v, v]
    rw [Fin.prod_univ_two, Real.norm_eq_abs] at h4
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h4
    rw [← sub_apply, ← h3, sq ‖v‖]
    exact h4.trans (by gcongr)
end ArraySpec
end SGF
