module
public import SinkhornGradientFlow.Background.ResidualFamily
public import SinkhornGradientFlow.Background.Params

/-! # The arrays of Proposition 5.5

Support for Proposition 5.5 (manuscript, Section 5.4, from line 6290). `ArraySpec` collects the data of the construction:
the cubature with its perturbed nodes and interpolants, the factor `u`, the matrix `A`, the cutoffs and the scales.
`ArraySpec` is data only. `ArraySpec.OK` and `ArraySpec.NodeOK` list properties of the data and are derived, never assumed
in a result: `exists_spec` in `SpecExists` proves `OK` from the hypotheses of the proposition, and `NodeOK` for small `a`
is a field of `OK` that it proves as well. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ}

/-- the data of the arrays -/
structure ArraySpec (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] (𝓛 : Submodule ℤ V)
    (κ : Type) (N : ℕ) where
  /-- a basis of the lattice -/
  b : Module.Basis κ ℤ 𝓛
  /-- the Fourier measure of `u` and its phase -/
  ν : Measure V
  θ : V → ℂ
  u : V → ℝ
  /-- the band of `u`, its lower and upper bound -/
  K : ℝ
  cu : ℝ
  U : ℝ
  /-- the cubature -/
  w : Fin N → V
  om : Fin N → ℝ
  M : ℝ
  /-- the matrix `A`, its inverse and its norm bound -/
  A : V →L[ℝ] V
  Ai : V →L[ℝ] V
  α : ℝ
  /-- bounds of the frequencies of the interpolants, for `A⁻¹ l` and for `l` -/
  η : ℝ
  D₀ : ℝ
  /-- the cutoffs and rates -/
  ϑ : ℝ
  δ : ℝ
  γ : ℝ
  β : ℝ
  Δ : ℝ
  B₀ : ℝ
  J : ℕ
  /-- constants of the interpolation and of the geometry -/
  c₀ : ℝ
  C₀ : ℝ
  Cn : ℝ
  Cc : ℝ
  W : ℝ
  /-- the perturbed nodes and the interpolants at scale `a` -/
  w' : ℝ → Fin N → V
  F : ℝ → Finset V
  c : ℝ → V → ℂ
  P : ℝ → V → ℝ

namespace ArraySpec
variable (D : ArraySpec V 𝓛 κ N)

/-- the perturbation `t` of the cubature at scale `a` -/
def t (a : ℝ) : ℝ := Real.exp (-(D.β / a ^ 2))
/-- the radius `t^{J+1}` of the motions -/
def r (a : ℝ) : ℝ := Real.exp (-((D.J + 1) * D.β / a ^ 2))
/-- the rate of the amplitude -/
def sl : ℝ := (D.η + 2 * D.δ) ^ 2 / 2 + (D.J + 1) * D.β
/-- the amplitude `ℓ` of the correction -/
def l (a : ℝ) : ℝ := Real.exp (-(D.sl / a ^ 2))
/-- the retained sites at scale `a` -/
def sites (a : ℝ) : Finset (Fin N × 𝓛) := retained D.b (cellSize D.Cn D.B₀ a) a (D.B₀ / a) (D.w' a)
/-- the positions of the sites -/
def pos (a : ℝ) (X : Fin N × 𝓛 → V) : Fin N × 𝓛 → V := nodeSite a (D.w' a) X
/-- the mass of the sites with first index `k` -/
def mass (a : ℝ) (k : Fin N) : ℝ := siteMass 𝓛 a (D.om k)
/-- the factor `c` -/
def cX (a : ℝ) (X : Fin N × 𝓛 → V) : V → ℝ :=
  famC D.b D.ν D.θ D.Cn D.B₀ D.om D.ϑ D.δ D.Ai (D.F a) (D.c a) (D.l a) a (D.w' a) X
/-- the band-limited factor `κ` -/
def κX (a : ℝ) (X : Fin N × 𝓛 → V) : V → ℝ := famH D.b D.ν D.θ D.Cn D.B₀ D.om D.ϑ a (D.w' a) X
/-- the band-limited factor `Ψ` -/
def ΨX (a : ℝ) (X : Fin N × 𝓛 → V) : V → ℝ := famH D.b D.ν D.θ D.Cn D.B₀ D.om D.δ a (D.w' a) X
/-- the heat integral `ρ` of the retained sites -/
def ρX (a : ℝ) (X : Fin N × 𝓛 → V) : V → ℝ := famρ D.b D.Cn D.B₀ D.om D.u a (D.w' a) X
/-- the quotient of the two Laplace factors -/
def ratio (a : ℝ) (X : Fin N × 𝓛 → V) : V → ℝ := factorRatio D.A (D.cX a X) (D.κX a X) (D.ρX a X)

/-- the motions: at most `r`, and zero at the sites that are not retained -/
def IsMotion (a : ℝ) (X : Fin N × 𝓛 → V) : Prop := (∀ j, ‖X j‖ ≤ D.r a) ∧ ∀ j ∉ D.sites a, X j = 0

/-- the properties of the perturbed nodes and interpolants at scale `a` -/
structure NodeOK (a : ℝ) : Prop where
  trig : IsTrig (D.F a) (D.c a) (D.P a)
  freq : ∀ k ∈ D.F a, k ∈ frequencies 𝓛 ∧ ‖D.Ai k‖ ≤ D.η ∧ ‖k‖ ≤ D.D₀
  coeff : ∑ k ∈ D.F a, ‖D.c a k‖ ≤ D.C₀ * (D.t a)⁻¹ ^ D.J
  near : ∀ k, ‖D.w' a k - D.w k‖ ≤ D.C₀ * D.t a
  crit : ∀ k, gradient (D.P a) (D.w' a k) = 0
  hess : ∀ k v, iteratedFDeriv ℝ 2 (D.P a) (D.w' a k) ![v, v] ≤ -D.c₀ * ‖v‖ ^ 2

variable [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛]

/-- the properties of the data -/
structure OK : Prop where
  finite : IsFiniteMeasure D.ν
  band : D.ν (Metric.closedBall 0 D.K)ᶜ = 0
  K_nonneg : 0 ≤ D.K
  meas : Measurable D.θ
  phase : ∀ x, ‖D.θ x‖ ≤ 1
  fourier : ∀ w, (D.u w : ℂ) = ∫ x, Complex.exp (Complex.I * (⟪x, w⟫ : ℝ)) * D.θ x ∂D.ν
  cu_pos : 0 < D.cu
  cu_le : ∀ w, D.cu ≤ D.u w
  le_U : ∀ w, |D.u w| ≤ D.U
  cubature : IsCubature 𝓛 D.M D.w D.om
  α_nonneg : 0 ≤ D.α
  α_lt_one : D.α < 1
  norm_A : ∀ w, ‖D.A w‖ ≤ D.α * ‖w‖
  inv_A : ∀ y, D.Ai (D.A y) = y
  symm_Ai : ∀ x y, ⟪D.Ai x, y⟫ = ⟪x, D.Ai y⟫
  ϑ_pos : 0 < D.ϑ
  ϑ_sq : D.ϑ ^ 2 < D.M
  δ_pos : 0 < D.δ
  γ_sq : D.γ ^ 2 < 1
  β_pos : 0 < D.β
  Δ_nonneg : 0 ≤ D.Δ
  B₀_pos : 0 < D.B₀
  range : D.α * D.B₀ + D.α + D.Δ ≤ D.B₀
  rate₁ : (D.η + 2 * D.δ) ^ 2 / 2 + (3 * D.J + 4) * D.β ≤ D.γ ^ 2 * D.ϑ ^ 2 / 2
  rate₂ : (3 * D.J + 3) * D.β ≤ D.γ ^ 2 * D.δ ^ 2 / 2
  rate₃ : (D.η + 2 * D.δ) ^ 2 / 2 + (3 * D.J + 4) * D.β ≤ (1 - D.α ^ 2) / 8 * D.Δ ^ 2
  c₀_pos : 0 < D.c₀
  C₀_pos : 0 < D.C₀
  node : ∀ᶠ a in 𝓝[>] 0, D.NodeOK a
  one_le_Cn : 1 ≤ D.Cn
  Cc_pos : 0 < D.Cc
  le_W : ∀ k, ‖D.w k‖ + 1 ≤ D.W
  scale : ∀ (n : ℕ) (a R r : ℝ) (w : Fin N → V)
    (X : Fin N × 𝓛 → V), 0 < a → (∀ i, ‖w i‖ ≤ D.W) → 0 ≤ r → r ≤ R → a * D.Cc ≤ R → D.Cn * (R / a + 1) ≤ n →
      (∀ j, ‖X j‖ ≤ r) → (∀ j ∉ retained D.b n a R w, X j = 0) →
      (∀ j, j ∈ retained D.b n a R w ↔ ‖a • (w j.1 + (j.2 : V))‖ ≤ R) ∧
      (∀ (p : Fin N × (κ → Fin (2 * n))) (l : 𝓛), ¬ (l = 0 ∧ (p.1, cellPt D.b n p.2) ∈ retained D.b n a R w) →
        R ≤ ‖nodePos D.b n a w X p + (2 * n * a) • (l : V)‖) ∧
      ∀ (i : Fin N) (y : V), ∃ x : 𝓛, (i, x) ∈ retained D.b n a R w ∧
        ‖nodeSite a w X (i, x) - y‖ ≤ max (‖y‖ - R) 0 + 2 * (a * D.Cc) + r

variable {D} (hD : D.OK) {ι : Type*} {L : Filter ι} {a : ι → ℝ} (ha : Tendsto a L (𝓝[>] 0)) {X : ι → Fin N × 𝓛 → V}

/-- the bound of the node displacement and of the motions -/
def μ (D : ArraySpec V 𝓛 κ N) (a : ℝ) : ℝ := (D.C₀ + 1) * D.t a

include hD ha

omit [Fintype κ] [DecidableEq κ] [FiniteDimensional ℝ V] [BorelSpace V] [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] hD in
theorem rate_t : Rate L a D.β fun i => D.t (a i) := rate_exp D.β
omit [Fintype κ] [DecidableEq κ] [FiniteDimensional ℝ V] [BorelSpace V] [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] hD ha in
theorem rate_r : Rate L a ((D.J + 1) * D.β) fun i => D.r (a i) := rate_exp _
omit [Fintype κ] [DecidableEq κ] [FiniteDimensional ℝ V] [BorelSpace V] [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] hD ha in
theorem rate_l : Rate L a D.sl fun i => D.l (a i) := rate_exp _
omit [Fintype κ] [DecidableEq κ] [FiniteDimensional ℝ V] [BorelSpace V] [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] hD in
theorem rate_μ : Rate L a D.β fun i => D.μ (a i) := (rate_t ha).const_mul ha _
omit [Fintype κ] [DecidableEq κ] [FiniteDimensional ℝ V] [BorelSpace V] [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] hD in
theorem rate_coeff : Rate L a (-(D.J * D.β)) fun i => D.C₀ * (D.t (a i))⁻¹ ^ D.J := by
  refine ((rate_exp (L := L) (a := a) (-(D.J * D.β))).const_mul ha D.C₀).of_le (.of_forall fun i => le_of_eq ?_)
  congr 2
  rw [t, ← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring

end ArraySpec
end SGF
