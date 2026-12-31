module

public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Stability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry
public import Mathlib

/-!
# Lyapunov stability and failure of convergence for the Sinkhorn gradient flow, part 6 of 7

Statements from M. Rosenzweig, *Convergence and nonconvergence of the Wasserstein gradient flow of the Sinkhorn
divergence*, manuscript dated December 26, 2026. Lemma 5.7: The same in dimension five.

It also states 14 further claims of the text, the proofs and the appendices (l. 5399 to 7825 of the manuscript), for
example: residual of the truncated self factor; the target p_a; W_2 convergence s_a, p_a -> b_u; p_a -> b_u uniformly
on the complex box D_l(2 rho), and p_a is holomorphic past that box.

The definitions stand in the order of the library, word for word; the theorems between them occur inside definitions
or are statements of the paper. The comment above a theorem says which result or row of `docs/CORRESPONDENCE.md` it
belongs to, with the lines (l.) of `paper/tex/Sinkhorn_Final_20261227_1219_MST.tex`. Every theorem ends with `sorry`
on purpose: this file only fixes the statements. They are proved in the library `SinkhornGradientFlow`, which
`Solution.lean` imports.

Conventions. `Coeff` is a positive regularization parameter, `PTwo V` the Wasserstein space of `V`. A flow is a
function on `ℝ`, constrained for `t ≥ 0`. A bound for the probability of failure is a bound for the outer measure of
the failure event. Differences from the printed text are listed in `docs/ERRATA-AND-DEVIATIONS.md`.

The lines `run_cmd ...`, `set_option bootstrap.genMatcherCode ...` and `attribute [... instance ...] ... in` change
no statement; they make Lean choose the same helper names and instances as in the library. The first stand where the
definitions of the next file of the library begin, and empty the list of small helper proofs that Lean can use again,
so that these get the same names; see `docs/VERIFICATION.md`.
-/

@[expose] public section

-- As in `lakefile.toml`; repeated because the Palomar registry compiles this file without that file.
set_option backward.proofsInPublic true

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section

section
open scoped ContDiff
namespace SGF
/-- positive regularization coefficients -/
abbrev Coeff := {e : ℝ // 0 < e}
/-- as a nonnegative real -/
def Coeff.nn (ε : Coeff) : ℝ≥0 := ⟨ε.1, ε.2.le⟩
/-- `1 ≤ 2` in `ℝ≥0∞`, as an instance -/
instance fact12 : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable (V) in
/-- Borel probability measures of finite second moment with the metric `W₂` -/
abbrev PTwo := WassersteinSpace 2 V
/-- underlying measure -/
abbrev PTwo.meas (q : PTwo V) : Measure V := ((q : ProbabilityMeasure V) : Measure V)
/-- the cost `|x - y|²/2` -/
def halfSqCost (z : V × V) : ℝ≥0∞ := ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)
/-- `π = π_{q,ν}` is an entropic optimal plan -/
def IsOptimalPlan (ε : Coeff) (q ν : PTwo V) (π : Measure (V × V)) : Prop :=
  IsCoupling π q.meas ν.meas ∧
    ∫⁻ z, halfSqCost z ∂π + (Coeff.nn ε : ℝ≥0∞) * InformationTheory.klDiv π (q.meas.prod ν.meas)
      = entropicTransportCost halfSqCost (Coeff.nn ε) q.meas ν.meas
/-- the density `e^{(x·y - f(x) - g(y))/ε}` of (s2:row) couples `q` and `ν` -/
structure IsDualPair (ε : Coeff) (q ν : PTwo V) (f g : V → ℝ) : Prop where
  measurable_left : Measurable f
  measurable_right : Measurable g
  isCoupling : IsCoupling ((q.meas.prod ν.meas).withDensity fun z =>
    ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - f z.1 - g z.2) / ε.1))) q.meas ν.meas
/-- the everywhere-defined conditional law (s2:row) built from `β = e^{-g/ε} ν` -/
def rowLaw (ε : Coeff) (ν : PTwo V) (g : V → ℝ) (x : V) : Measure V :=
  ν.meas.tilted fun y => (⟪x, y⟫ - g y) / ε.1
/-- `B` is the everywhere version of the conditional mean -/
def IsConditionalMean (ε : Coeff) (q ν : PTwo V) (B : V → V) : Prop :=
  ∃ f g, IsDualPair ε q ν f g ∧ ∀ x, B x = ∫ y, y ∂(rowLaw ε ν g x)
/-- `p ∝ e^{-U}` -/
def HasPotential (p : PTwo V) (U : V → ℝ) : Prop := p.meas = volume.tilted fun x => -U x
/-- `m I ⪯ D²U` -/
def HessianGE (m : ℝ) (U : V → ℝ) : Prop := ∀ x v, m * ‖v‖ ^ 2 ≤ iteratedFDeriv ℝ 2 U x ![v, v]
/-- `D²U ≤ L · Id` as quadratic forms at every point -/
def HessianLE (L : ℝ) (U : V → ℝ) : Prop := ∀ x v, iteratedFDeriv ℝ 2 U x ![v, v] ≤ L * ‖v‖ ^ 2
-- N005, l. 719
/-- `C_{m,L}` with `C^k` potentials; `k = ∞` is the class of (class) -/
def targetClass (k : ℕ∞) (m L : ℝ) : Set (PTwo V) :=
  {p | ∃ U, ContDiff ℝ k U ∧ HessianGE m U ∧ HessianLE L U ∧ HasPotential p U}
/-- target hypothesis of Theorem 2.1 -/
def IsStronglyLogConcave (m : ℝ) (p : PTwo V) : Prop :=
  ∃ U, ContDiff ℝ 2 U ∧ HessianGE m U ∧ HasPotential p U
-- existence statement behind a definition
/-- law of a square-integrable variable -/
theorem hasFiniteMoment_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Lp V 2 P) : HasFiniteMoment 2 (P.map X) := by sorry
/-- the law of a square integrable random variable as a point of the Wasserstein space -/
def lawOf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Lp V 2 P) : PTwo V :=
  .mk ⟨P.map X, (Measure.isProbabilityMeasure_map_iff (Lp.aestronglyMeasurable X).aemeasurable).2 inferInstance⟩
    (hasFiniteMoment_map X)
end
/-- the Euclidean space `ℝ^d` -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `σ_q = e^{(|x|²/2 - f)/ε} q`, with `f` the symmetric self potential -/
def selfFactor (ε : Coeff) (q : PTwo V) (f : V → ℝ) : Measure V :=
  q.meas.withDensity fun x => ENNReal.ofReal (Real.exp ((‖x‖ ^ 2 / 2 - f x) / ε.1))
/-- divergence of a vector field -/
def divergence (F : V → V) (x : V) : ℝ := LinearMap.trace ℝ V (fderiv ℝ F x).toLinearMap
/-- frequencies of a lattice of periods: `ℓ · 𝓛 ⊆ 2π ℤ` -/
def frequencies (𝓛 : Submodule ℤ V) : Set V := {l | ∀ x ∈ 𝓛, ∃ k : ℤ, ⟪l, x⟫ = 2 * Real.pi * k}
/-- positive cubature on `V / 𝓛` with distinct nodes, cancelling the nonzero frequencies `|ℓ|² < M` -/
structure IsCubature (𝓛 : Submodule ℤ V) (M : ℝ) {N : ℕ} (w : Fin N → V) (om : Fin N → ℝ) : Prop where
  pos : ∀ i, 0 < om i
  sum_one : ∑ i, om i = 1
  distinct : ∀ i j, i ≠ j → w i - w j ∉ 𝓛
  cancel : ∀ l ∈ frequencies 𝓛, l ≠ 0 → ‖l‖ ^ 2 < M →
    ∑ i, (om i : ℂ) * Complex.exp (Complex.I * (⟪l, w i⟫ : ℝ)) = 0
/-- real trigonometric polynomial with squared frequencies at most `n₀` and coefficient sum at most `S` -/
def IsTrigPoly (𝓛 : Submodule ℤ V) (n₀ S : ℝ) (P : V → ℝ) : Prop :=
  ∃ (F : Finset V) (c : V → ℂ), (∀ l ∈ F, l ∈ frequencies 𝓛 ∧ ‖l‖ ^ 2 ≤ n₀) ∧ ∑ l ∈ F, ‖c l‖ ≤ S ∧
    ∀ w, (P w : ℂ) = ∑ l ∈ F, c l * Complex.exp (Complex.I * (⟪l, w⟫ : ℝ))
/-- the two hypotheses of Proposition 5.5 on the periods `𝓛`: cubature with cutoff `M` and interpolants
with squared frequencies at most `n₀`, coefficient sum `O(t^{-J})`; `Z` adds `P_t = 0` at the nodes -/
def HasInterpolatedCubature (𝓛 : Submodule ℤ V) (M n₀ : ℝ) (J : ℕ) (Z : Prop) : Prop :=
  ∃ (N : ℕ) (w : Fin N → V) (om : Fin N → ℝ), IsCubature 𝓛 M w om ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ (w' : Fin N → V) (P : V → ℝ), IsTrigPoly 𝓛 n₀ (C * t⁻¹ ^ J) P ∧
      ∀ i, ‖w' i - w i‖ ≤ C * t ∧ (Z → P (w' i) = 0) ∧ gradient P (w' i) = 0 ∧
        ∀ v, iteratedFDeriv ℝ 2 P (w' i) ![v, v] ≤ -c * ‖v‖ ^ 2
/-- centred isotropic Gaussian -/
def scaledGaussian (d : ℕ) (σ : ℝ) : Measure (E d) := (stdGaussian (E d)).map fun x => σ • x
/-- existence of a full-rank lattice with an interpolated cubature -/
def LatticeCubature (d : ℕ) (M n₀ : ℝ) (Z : Prop) : Prop :=
  ∃ 𝓛 : Submodule ℤ (E d), DiscreteTopology 𝓛 ∧ Submodule.span ℝ (𝓛 : Set (E d)) = ⊤ ∧
    HasInterpolatedCubature 𝓛 M n₀ 1 Z
end
end SGF
end
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N007, l. 737
theorem existsUnique_optimalPlan (ε : Coeff) (q ν : PTwo V) : ∃! π, IsOptimalPlan ε q ν π := by sorry
/-- the optimal plan `π_{q,ν}` of the entropic problem: the unique minimizer given by `existsUnique_optimalPlan` -/
def optimalPlan (ε : Coeff) (q ν : PTwo V) : Measure (V × V) :=
  (existsUnique_optimalPlan ε q ν).choose
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {f g f' g' : V → ℝ}
/-- in the self problem the two potentials can be taken equal -/
theorem exists_isDualPair_self (ε : Coeff) (q : PTwo V) : ∃ f, IsDualPair ε q q f f := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- existence statement behind a definition
theorem existsUnique_conditionalMean (ε : Coeff) (q ν : PTwo V) :
    ∃! B, IsConditionalMean ε q ν B := by sorry
/-- the conditional mean `B_{q,ν}(x) = E[Y | X = x]` for the optimal plan of `q` and `ν`: the unique function given by `existsUnique_conditionalMean` -/
def condMean (ε : Coeff) (q ν : PTwo V) : V → V := (existsUnique_conditionalMean ε q ν).choose
/-- `V_{q,p} = B_{q,p} - B_{q,q}` -/
def velocity (ε : Coeff) (q p : PTwo V) (x : V) : V := condMean ε q p x - condMean ε q q x
end
end SGF
section
open Real
namespace SGF.Trig
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- one frequency: coordinates `m`, the sine coefficient `b` of `P₀`, the cosine coefficient `a`
of `P₁` and the sine coefficients `r` of the corrections -/
structure Row where
  m : List ℤ
  b : ℤ
  a : ℤ
  r : List ℤ
/-- the data of a certificate -/
structure Cert where
  rows : List Row
  /-- number of corrections -/
  nR : ℕ
  /-- common denominator of the displacements -/
  D : ℕ
  /-- common denominator of the multipliers -/
  Δ : ℤ
  /-- bound for `|⟨m, D τ⟩|` -/
  L : ℕ
  /-- `D τ` at a node -/
  T : List ℕ → List ℤ
  α : ℕ → ℕ → ℤ
  β : ℕ → ℕ → ℤ
  γ : ℕ → ℕ → ℕ → ℤ
  /-- the diagonal part of the leading Hessian -/
  diag : ℤ
  /-- the remaining squares `w (e · y)²` of the leading Hessian at a node -/
  squares : List ℕ → List (ℤ × List ℤ)
/-- the `j`-th coordinate of the frequency -/
def Row.at (R : Row) (j : ℕ) : ℤ := R.m.getD j 0
end SGF.Trig
end
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {l₁ : Measure Ω₁} {l₂ : Measure Ω₂} [IsProbabilityMeasure l₁] [IsProbabilityMeasure l₂] {ε ε' : Coeff} {q ν q' ν' : PTwo V} {X X' : Ω₁ → V}
section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
theorem memLp_condMean_comp (ε : Coeff) (ν : PTwo V) (X : Lp V 2 P) :
    MemLp (fun w => condMean ε (lawOf X) ν (X w)) 2 P := by sorry
/-- `N_ν(X) = B_{q_X,ν}(X)` as an element of `L²` -/
def condMeanLp (ε : Coeff) (ν : PTwo V) (X : Lp V 2 P) : Lp V 2 P := (memLp_condMean_comp ε ν X).toLp _
/-- `F_p(X) = N_p(X) - M(X)`, the velocity on the space of labels -/
def drift (ε : Coeff) (p : PTwo V) (X : Lp V 2 P) : Lp V 2 P := condMeanLp ε p X - condMeanLp ε (lawOf X) X
end
end SGF
namespace SGF.Trig
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the frequencies and coefficients in dimension five -/
def cert5Rows : List Row :=
  [⟨[0, 0, 1, 0, 0], -6, 0, [1, 0, 0]⟩,
   ⟨[0, 1, -1, 0, 0], 0, 14, [0, 0, 0]⟩,
   ⟨[0, 1, 0, 0, 0], -6, 0, [1, 0, 0]⟩,
   ⟨[0, 1, 1, 0, 0], 0, -38, [0, 0, 0]⟩,
   ⟨[0, 1, 2, 0, 0], 6, 0, [0, 1, 0]⟩,
   ⟨[0, 2, 1, 0, 0], 6, 0, [0, 1, 0]⟩,
   ⟨[1, -1, -1, 0, 0], 6, 0, [0, 0, 0]⟩,
   ⟨[1, -1, 0, 0, 0], 0, 8, [0, 0, 0]⟩,
   ⟨[1, -1, 1, 0, 0], -6, 0, [0, -1, 0]⟩,
   ⟨[1, 0, -1, 0, 0], 0, 8, [0, 0, 0]⟩,
   ⟨[1, 0, 0, 0, 0], -12, 0, [0, 0, 1]⟩,
   ⟨[1, 0, 1, 0, 0], 0, -38, [0, 0, 0]⟩,
   ⟨[1, 0, 2, 0, 0], 12, 0, [0, 0, 0]⟩,
   ⟨[1, 1, -1, 0, 0], -6, 0, [0, -1, 0]⟩,
   ⟨[1, 1, 0, 0, 0], 0, -38, [0, 0, 0]⟩,
   ⟨[1, 1, 1, 0, 0], 6, 0, [-1, 0, 0]⟩,
   ⟨[1, 1, 2, 0, 0], 0, 14, [0, 0, 0]⟩,
   ⟨[1, 2, 0, 0, 0], 12, 0, [0, 0, 0]⟩,
   ⟨[1, 2, 1, 0, 0], 0, 14, [0, 0, 0]⟩,
   ⟨[1, 2, 2, 0, 0], -12, 0, [0, 0, 0]⟩,
   ⟨[2, 0, 1, 0, 0], 6, 0, [0, 0, 0]⟩,
   ⟨[2, 1, 0, 0, 0], 6, 0, [0, 0, 0]⟩,
   ⟨[2, 1, 1, 0, 0], 0, 8, [0, 0, 0]⟩,
   ⟨[2, 1, 2, 0, 0], -6, 0, [0, -1, 0]⟩,
   ⟨[2, 2, 1, 0, 0], -6, 0, [0, -1, 0]⟩,
   ⟨[0, 0, 0, 0, 1], -6, 0, [1, 0, 0]⟩,
   ⟨[0, 0, 0, 1, -1], 0, 14, [0, 0, 0]⟩,
   ⟨[0, 0, 0, 1, 0], -6, 0, [1, 0, 0]⟩,
   ⟨[0, 0, 0, 1, 1], 0, -38, [0, 0, 0]⟩,
   ⟨[0, 0, 0, 1, 2], 6, 0, [0, 1, 0]⟩,
   ⟨[0, 0, 0, 2, 1], 6, 0, [0, 1, 0]⟩,
   ⟨[1, 0, 0, -1, -1], 6, 0, [0, 0, 0]⟩,
   ⟨[1, 0, 0, -1, 0], 0, 8, [0, 0, 0]⟩,
   ⟨[1, 0, 0, -1, 1], -6, 0, [0, -1, 0]⟩,
   ⟨[1, 0, 0, 0, -1], 0, 8, [0, 0, 0]⟩,
   ⟨[1, 0, 0, 0, 0], -12, 0, [0, 0, 1]⟩,
   ⟨[1, 0, 0, 0, 1], 0, -38, [0, 0, 0]⟩,
   ⟨[1, 0, 0, 0, 2], 12, 0, [0, 0, 0]⟩,
   ⟨[1, 0, 0, 1, -1], -6, 0, [0, -1, 0]⟩,
   ⟨[1, 0, 0, 1, 0], 0, -38, [0, 0, 0]⟩,
   ⟨[1, 0, 0, 1, 1], 6, 0, [-1, 0, 0]⟩,
   ⟨[1, 0, 0, 1, 2], 0, 14, [0, 0, 0]⟩,
   ⟨[1, 0, 0, 2, 0], 12, 0, [0, 0, 0]⟩,
   ⟨[1, 0, 0, 2, 1], 0, 14, [0, 0, 0]⟩,
   ⟨[1, 0, 0, 2, 2], -12, 0, [0, 0, 0]⟩,
   ⟨[2, 0, 0, 0, 1], 6, 0, [0, 0, 0]⟩,
   ⟨[2, 0, 0, 1, 0], 6, 0, [0, 0, 0]⟩,
   ⟨[2, 0, 0, 1, 1], 0, 8, [0, 0, 0]⟩,
   ⟨[2, 0, 0, 1, 2], -6, 0, [0, -1, 0]⟩,
   ⟨[2, 0, 0, 2, 1], -6, 0, [0, -1, 0]⟩]
/-- the displacements `D τ` at the nodes in dimension five -/
def cert5T : List ℕ → List ℤ
  | [0, 0, 0, 0, 0] => [3, -1, -1, -1, -1]
  | [0, 0, 0, 0, 1] => [3, -1, -1, 3, -3]
  | [0, 0, 0, 1, 0] => [3, -1, -1, -3, 3]
  | [0, 0, 0, 1, 1] => [3, -1, -1, -3, -3]
  | [0, 0, 1, 0, 0] => [3, 3, -3, -1, -1]
  | [0, 0, 1, 0, 1] => [3, 3, -3, 3, -3]
  | [0, 0, 1, 1, 0] => [3, 3, -3, -3, 3]
  | [0, 0, 1, 1, 1] => [3, 3, -3, -3, -3]
  | [0, 1, 0, 0, 0] => [3, -3, 3, -1, -1]
  | [0, 1, 0, 0, 1] => [3, -3, 3, 3, -3]
  | [0, 1, 0, 1, 0] => [3, -3, 3, -3, 3]
  | [0, 1, 0, 1, 1] => [3, -3, 3, -3, -3]
  | [0, 1, 1, 0, 0] => [3, -3, -3, -1, -1]
  | [0, 1, 1, 0, 1] => [3, -3, -3, 3, -3]
  | [0, 1, 1, 1, 0] => [3, -3, -3, -3, 3]
  | [0, 1, 1, 1, 1] => [3, -3, -3, -3, -3]
  | [1, 0, 0, 0, 0] => [-3, 3, 3, 3, 3]
  | [1, 0, 0, 0, 1] => [-3, 3, 3, 3, -3]
  | [1, 0, 0, 1, 0] => [-3, 3, 3, -3, 3]
  | [1, 0, 0, 1, 1] => [-3, 3, 3, 1, 1]
  | [1, 0, 1, 0, 0] => [-3, 3, -3, 3, 3]
  | [1, 0, 1, 0, 1] => [-3, 3, -3, 3, -3]
  | [1, 0, 1, 1, 0] => [-3, 3, -3, -3, 3]
  | [1, 0, 1, 1, 1] => [-3, 3, -3, 1, 1]
  | [1, 1, 0, 0, 0] => [-3, -3, 3, 3, 3]
  | [1, 1, 0, 0, 1] => [-3, -3, 3, 3, -3]
  | [1, 1, 0, 1, 0] => [-3, -3, 3, -3, 3]
  | [1, 1, 0, 1, 1] => [-3, -3, 3, 1, 1]
  | [1, 1, 1, 0, 0] => [-3, 1, 1, 3, 3]
  | [1, 1, 1, 0, 1] => [-3, 1, 1, 3, -3]
  | [1, 1, 1, 1, 0] => [-3, 1, 1, -3, 3]
  | [1, 1, 1, 1, 1] => [-3, 1, 1, 1, 1]
  | _ => []
/-- the certificate in dimension five -/
def cert5 : Cert where
  rows := cert5Rows
  nR := 3
  D := 6
  Δ := 8
  L := 10
  T := cert5T
  α b n := ([[0, 0, 0, -192, 0, 0, 0, 0, 0, 192],
    [0, -18, 0, 54, 0, -30, 0, 0, 0, -6],
    [0, 36, 0, -252, 0, 60, 0, 0, 0, 156]].getD b []).getD n 0
  β b n := ([[0, 0, 0, 0, 0, 0, -352, 0, 0, 0],
    [0, 0, 76, 0, -32, 0, 12, 0, 0, 0],
    [0, 0, -152, 0, 64, 0, -280, 0, 0, 0]].getD b []).getD n 0
  γ b b' n := (([[[0, 0, 0, 8, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, -12, 0, 0, 0, 0, 0, 12],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    [[0, 1, 0, -1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 8, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    [[0, -2, 0, 2, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, -12, 0, 0, 0, 0, 0, 12],
    [0, 0, 0, 8, 0, 0, 0, 0, 0, 0]]].getD b []).getD b' []).getD n 0
  diag := 48
  squares _ := [(48, [1, 0, 0, 0, 0]), (48, [1, 1, 1, 0, 0]), (48, [1, 0, 0, 1, 1])]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- integer form of `48 · G` -/
def formFive (a : Fin 5 → ℤ) : ℤ :=
  9 * (a 0 - 0) ^ 2 + 9 * (a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 + a 4 ^ 2)
    - 6 * (a 0 * (a 1 + a 2 + a 3 + a 4) + a 1 * a 2 + a 3 * a 4)
    + 2 * (a 1 + a 2) * (a 3 + a 4)
end SGF.Trig
-- Lemma 5.7, l. 6898–6901
open SGF SGF.Trig in
theorem SGF.cubature_five : LatticeCubature 5 (3 / 4) (11 / 16) False := by sorry
section
open scoped ContDiff
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- closure in `L²(p)` of gradients of test functions -/
def gradientSpace (p : PTwo V) : Submodule ℝ (Lp V 2 p.meas) :=
  (Submodule.span ℝ {H : Lp V 2 p.meas | ∃ φ : V → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
    H =ᵐ[p.meas] gradient φ}).topologicalClosure
/-- `𝒢_p` as a Hilbert space -/
def GradientFields (p : PTwo V) : Type := gradientSpace p
instance (p : PTwo V) : NormedAddCommGroup (GradientFields p) :=
  inferInstanceAs (NormedAddCommGroup (gradientSpace p))
instance (p : PTwo V) : InnerProductSpace ℝ (GradientFields p) :=
  inferInstanceAs (InnerProductSpace ℝ (gradientSpace p))
/-- the underlying `L²` field -/
def GradientFields.toLp {p : PTwo V} (H : GradientFields p) : Lp V 2 p.meas := H.1
/-- the conditional expectation operator of the self plan, on functions -/
def rowAverage (ε : Coeff) (p : PTwo V) (g : V → ℝ) (u : V → ℝ) (x : V) : ℝ :=
  ∫ y, u y ∂(rowLaw ε p g x)
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N079, l. 3900
/-- the smoothed midpoint `Z = (X + X' + √ε G)/2` on self plan times standard Gaussian -/
def smoothMidpoint (ε : Coeff) (z : (V × V) × V) : V := (2⁻¹ : ℝ) • (z.1.1 + z.1.2 + √ε.1 • z.2)
/-- `u` is real, bounded below by a positive constant, with finite Fourier measure of compact support;
the complex measure is written as a bounded density against a finite measure -/
def IsFactor (u : V → ℝ) : Prop :=
  (∃ c > 0, ∀ w, c ≤ u w) ∧ ∃ (ν : Measure V) (θ : V → ℂ) (K : ℝ), IsFiniteMeasure ν ∧ Measurable θ ∧
    (∀ x, ‖θ x‖ ≤ 1) ∧ ν (Metric.closedBall 0 K)ᶜ = 0 ∧
    ∀ w, (u w : ℂ) = ∫ x, Complex.exp (Complex.I * (⟪x, w⟫ : ℝ)) * θ x ∂ν
/-- convolution with the centred Gaussian of variance `a` -/
def heat (a : ℝ) (u : V → ℝ) (x : V) : ℝ := ∫ g, u (x + √a • g) ∂stdGaussian V
-- N137, l. 6219
/-- the background density (eq:background) for precision `diag lam`, `A = diag α`, `D = (εA)^{1/2}` -/
def IsBackground {d : ℕ} (ε : Coeff) (lam α : Fin d → ℝ) (u : E d → ℝ) (b : PTwo (E d)) : Prop :=
  b.meas = (multivariateGaussian 0 (Matrix.diagonal lam)⁻¹).tilted fun y =>
    let w : E d := WithLp.toLp 2 fun i => y i / √(ε.1 * α i)
    Real.log (u w * heat 1 u (WithLp.toLp 2 fun i => α i * w i))
/-- `p = e^v b` with `v` smooth -/
def HasLogRatio (p b : PTwo V) (v : V → ℝ) : Prop :=
  ContDiff ℝ ∞ v ∧ p.meas = b.meas.withDensity fun x => ENNReal.ofReal (Real.exp (v x))
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q ν : PTwo V} {f g : V → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `F(x) = ε log ∫ e^{(x·y - g(y))/ε} dν(y)` -/
def rowPotential (ε : Coeff) (ν : PTwo V) (g : V → ℝ) (x : V) : ℝ :=
  ε.1 * Real.log (∫ y, Real.exp ((⟪x, y⟫ - g y) / ε.1) ∂ν.meas)
end
end SGF
namespace SGF.Lin
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the regular potential of the self plan -/
def selfPot (ε : Coeff) (p : PTwo V) : V → ℝ := rowPotential ε p (exists_isDualPair_self ε p).choose
/-- the density of the self plan -/
def kern (ε : Coeff) (p : PTwo V) (x y : V) : ℝ := Real.exp ((⟪x, y⟫ - selfPot ε p x - selfPot ε p y) / ε.1)
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {u : V → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `(P u)(x) = ∫ ℓ(x,y) u(y) dp(y)` -/
def avg (ε : Coeff) (p : PTwo V) (u : V → ℝ) (x : V) : ℝ := ∫ y, kern ε p x y * u y ∂p.meas
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {p : PTwo V} {m L : ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `U` is a potential of `p` normalised by `p = e^{-U}` -/
def IsPotential (m L : ℝ) (p : PTwo V) (U : V → ℝ) : Prop :=
  ContDiff ℝ ∞ U ∧ HessianGE m U ∧ HessianLE L U ∧ p.meas = volume.withDensity fun x => ENNReal.ofReal (Real.exp (-U x))
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {F F' : V → V} {X G : Lp V 2 P}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
open Classical in
/-- the field `F` at the variable `X` -/
def compL (F : V → V) (X : Lp V 2 P) : Lp V 2 P := if h : MemLp (fun w => F (X w)) 2 P then h.toLp _ else 0
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {U : V → ℝ} {H : V → V}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `-e^{U} div(e^{-U} H)` -/
def score (U : V → ℝ) (H : V → V) (x : V) : ℝ := fderiv ℝ U x (H x) - divergence H x
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {p : PTwo V}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- a test function -/
def IsTest (φ : V → ℝ) : Prop := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ
theorem IsTest.memLp {φ : V → ℝ} (h : IsTest φ) (p : PTwo V) : MemLp (gradient φ) 2 p.meas := by sorry
/-- the gradient of a test function as an element of `𝒢_p` -/
def IsTest.field {φ : V → ℝ} (h : IsTest φ) (p : PTwo V) : GradientFields p :=
  ⟨(h.memLp p).toLp, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ, h.1, h.2, (h.memLp p).coeFn_toLp⟩)⟩
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {m L : ℝ} {U : V → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the property of the linearized operator on test gradients -/
def IsLinearization (ε : Coeff) (p : PTwo V) (U : V → ℝ) (A : GradientFields p →L[ℝ] GradientFields p) : Prop :=
  ∀ (φ : V → ℝ) (hφ : IsTest φ), ∃ u : V → ℝ, MemLp u 2 p.meas ∧ ∫ x, u x ∂p.meas = 0 ∧
    (∀ᵐ x ∂p.meas, u x - avg ε p (avg ε p u) x = score U (gradient φ) x) ∧
    (A (hφ.field p)).toLp =ᵐ[p.meas] fun x => -ε.1 • gradient (avg ε p u) x
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {U : V → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the function `b(Y)` of the text -/
def sideTerm (ε : Coeff) (p : PTwo V) (U : V → ℝ) (J : V → V) (w : V → ℝ) (y : V) : ℝ :=
  score U J y + (ε.1)⁻¹ * ⟪condMean ε p p y, J y⟫ - w y
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m L : ℝ} {ε : Coeff} {p : PTwo V} {U : V → ℝ} {f g : V → ℝ} {H J : V → V}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- both conditional means of `r` under the self plan vanish -/
def IsCentred (ε : Coeff) (p : PTwo V) (f g : V → ℝ) (r : V × V → ℝ) : Prop :=
  (∀ᵐ x ∂p.meas, ∫ y, r (x, y) ∂(rowLaw ε p g x) = 0) ∧ ∀ᵐ y ∂p.meas, ∫ x, r (x, y) ∂(rowLaw ε p f y) = 0
/-- `Z = 𝖯 D`: the orthogonal projection of `D` in `L²(π)` onto the functions with vanishing conditional means -/
def IsProjection (ε : Coeff) (p : PTwo V) (f g : V → ℝ) (D Z : V × V → ℝ) : Prop :=
  MemLp Z 2 (optimalPlan ε p p) ∧ IsCentred ε p f g Z ∧
    ∀ r : V × V → ℝ, MemLp r 2 (optimalPlan ε p p) → IsCentred ε p f g r → ∫ z, (D z - Z z) * r z ∂(optimalPlan ε p p) = 0
-- l. 5399–5455
/-- **the identification of the limit**, l. 5415–5455, for every smooth compactly supported field `H`, with `q_δ = (Id + δH)_# p`,
`D_X = H(X)·Y/ε`, `D_Y = X·H(Y)/ε` and `a = P (I - P²)⁻¹ f_H` -/
theorem limit_identification (hm : 0 < m) (hmL : m < L) (hp : p ∈ targetClass ⊤ m L) (hU : IsPotential m L p U) (hfg : IsDualPair ε p p f g)
    (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) :
    ∃ (a b : V → ℝ) (ZX : V × V → ℝ), MemLp a 2 p.meas ∧ MemLp b 2 p.meas ∧ ∫ x, a x ∂p.meas = 0 ∧
      -- `ZX = 𝖯 D_X` and `𝖯 D_Y = D_Y - a(X) - b(Y)`
      IsProjection ε p f g (fun z => (ε.1)⁻¹ * ⟪H z.1, z.2⟫) ZX ∧
      IsProjection ε p f g (fun z => (ε.1)⁻¹ * ⟪z.1, H z.2⟫) (fun z => (ε.1)⁻¹ * ⟪z.1, H z.2⟫ - a z.1 - b z.2) ∧
      -- the two limits, and their difference
      (∀ q : ℝ → PTwo V, (∀ δ : ℝ, (q δ).meas = p.meas.map fun x => x + δ • H x) →
        Tendsto (fun δ : ℝ => eLpNorm (fun x => δ⁻¹ • (condMean ε (q δ) p (x + δ • H x) - condMean ε p p x) -
          ∫ y, ZX (x, y) • (y - condMean ε p p x) ∂(rowLaw ε p g x)) 2 p.meas) (𝓝[≠] 0) (𝓝 0) ∧
        Tendsto (fun δ : ℝ => eLpNorm (fun x => δ⁻¹ • (condMean ε (q δ) (q δ) (x + δ • H x) - condMean ε p p x) -
          (∫ y, H y ∂(rowLaw ε p g x) +
            ∫ y, (ZX (x, y) + ((ε.1)⁻¹ * ⟪x, H y⟫ - a x - b y)) • (y - condMean ε p p x) ∂(rowLaw ε p g x))) 2 p.meas) (𝓝[≠] 0) (𝓝 0) ∧
        Tendsto (fun δ : ℝ => eLpNorm (fun x => δ⁻¹ • velocity ε (q δ) p (x + δ • H x) -
          (-(∫ y, H y ∂(rowLaw ε p g x)) - ∫ y, ((ε.1)⁻¹ * ⟪x, H y⟫ - a x - b y) • (y - condMean ε p p x) ∂(rowLaw ε p g x))) 2 p.meas)
          (𝓝[≠] 0) (𝓝 0)) ∧
      -- the marginal equations
      (∀ x, a x + rowAverage ε p g b x = (ε.1)⁻¹ * ⟪x, ∫ y, H y ∂(rowLaw ε p g x)⟫) ∧
      (∀ᵐ y ∂p.meas, b y + rowAverage ε p g a y = (ε.1)⁻¹ * ⟪condMean ε p p y, H y⟫) ∧
      -- `(I - P²) a = P f_H`
      (∀ x, a x - rowAverage ε p g (rowAverage ε p g a) x = rowAverage ε p g (score U H) x) ∧
      -- `ε ∇a = PH + E[(Y - B(X)) 𝖯 D_Y | X]`
      (∀ x, ε.1 • gradient a x = ∫ y, H y ∂(rowLaw ε p g x) +
        ∫ y, ((ε.1)⁻¹ * ⟪x, H y⟫ - a x - b y) • (y - condMean ε p p x) ∂(rowLaw ε p g x)) ∧
      -- `-ε ∇a = 𝒜 H`
      ∀ (A : GradientFields p →L[ℝ] GradientFields p) (φ : V → ℝ) (hφ : IsTest φ), IsLinearization ε p U A → H = gradient φ →
        (A (hφ.field p)).toLp =ᵐ[p.meas] fun x => -ε.1 • gradient a x := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {m L : ℝ} {U : V → ℝ} {A : GradientFields p →L[ℝ] GradientFields p}
-- l. 5479–5498
/-- **l. 5482–5486**: the residual of `Z_t = G + δ K(t)(G)` for a path `K` in `𝒢_p`; in the text `K = H_n` -/
theorem residual_le (hm : 0 < m) (hU : IsPotential m L p U) (hA : IsLinearization ε p U A) {T : ℝ} {K K' : ℝ → GradientFields p}
    (hK : ∀ t ∈ Icc 0 T, HasDerivWithinAt K (K' t) (Icc 0 T) t) {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ > 0, ∀ δ : ℝ, |δ| ≤ δ₀ → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (G : Lp V 2 P), lawOf G = p →
      ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => G + δ • compL (K t).toLp G) (δ • compL (K' t).toLp G) (Icc 0 T) t ∧
        ‖δ • compL (K' t).toLp G - drift ε p (G + δ • compL (K t).toLp G)‖ ≤ |δ| * ‖K' t - A (K t)‖ + η * |δ| := by sorry
end
end SGF.Lin
end
section
open Complex
namespace SGF
variable {d : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `ℂ^d` with the Euclidean norm -/
abbrev CE (d : ℕ) := EuclideanSpace ℂ (Fin d)
/-- a real point as a complex point -/
def toC (x : E d) : CE d := WithLp.toLp 2 fun i => (x i : ℂ)
end SGF
end
section
open scoped ContDiff Nat Real
namespace SGF
variable {d : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- a diagonal matrix at complex points -/
def scaleC (s : Fin d → ℝ) (z : CE d) : CE d := WithLp.toLp 2 fun i => (s i : ℂ) * z i
end SGF
end
section
open scoped ContDiff
namespace SGF.OneTarget
variable {d : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the box `D_j(ϱ)` of l. 7708–7711 -/
def box (d : ℕ) (j ϱ : ℝ) : Set (CE d) := {z | (∀ i, |(z i).re| ≤ j) ∧ √(∑ i, (z i).im ^ 2) ≤ ϱ}
/-- `g` extends holomorphically past `K`, with extension `F` -/
def ExtendsPast (g : E d → ℝ) (K : Set (CE d)) (F : CE d → ℂ) : Prop := ∃ W, IsOpen W ∧ K ⊆ W ∧ DifferentiableOn ℂ F W ∧ ∀ x, toC x ∈ W → F (toC x) = (g x : ℝ)
/-- `g` is the positive density of `p` -/
def IsDens (p : PTwo (E d)) (g : E d → ℝ) : Prop := (∀ x, 0 < g x) ∧ p.meas = volume.withDensity fun x => ENNReal.ofReal (g x)
end SGF.OneTarget
namespace SGF.Arr
section
variable {d : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the standard Gaussian density `g` -/
def g (x : E d) : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)
/-- a smooth real radial symbol, one for `|ξ| ≤ s` and zero for `|ξ| ≥ s'` -/
structure IsSymbol (φ : E d → ℝ) (s s' : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  radial : ∀ ξ ξ' : E d, ‖ξ‖ = ‖ξ'‖ → φ ξ = φ ξ'
  one : ∀ ξ, ‖ξ‖ ≤ s → φ ξ = 1
  zero : ∀ ξ, s' ≤ ‖ξ‖ → φ ξ = 0
/-- the convolution kernel of the multiplier with symbol `φ(aξ)` -/
def ker (φ : E d → ℝ) (a : ℝ) (x : E d) : ℝ := (2 * Real.pi) ^ (-(d : ℝ)) * ∫ ξ : E d, φ (a • ξ) * Real.cos ⟪ξ, x⟫
/-- `f` is the Fourier transform of a finite measure on `|ξ| ≤ K` of total variation at most `m` -/
def HasBand (K m : ℝ) (f : E d → ℝ) : Prop :=
  ∃ (ν : Measure (E d)) (θ : E d → ℂ), IsFiniteMeasure ν ∧ Measurable θ ∧ (∀ ξ, ‖θ ξ‖ ≤ 1) ∧ ν (Metric.closedBall 0 K)ᶜ = 0 ∧
    ν univ ≤ ENNReal.ofReal m ∧ ∀ y, (f y : ℂ) = ∫ ξ, Complex.exp (Complex.I * (⟪ξ, y⟫ : ℝ)) * θ ξ ∂ν
end
section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `diag (a_i)` on `ℝ^d` -/
def dg {d : ℕ} (a : Fin d → ℝ) (x : E d) : E d := WithLp.toLp 2 fun i => a i * x i
/-- the data of Proposition 5.5 and the parameters of l. 6301–6319: the lattice, the cubature `(w_i, ω_i)`, the displaced nodes `w_i(t)`, the
polynomials `P_t`, the matrix `A = diag α`, the factor `u`, and the numbers chosen in the proof -/
structure Data (d N : ℕ) where
  𝓛 : Submodule ℤ (E d)
  w : Fin N → E d
  om : Fin N → ℝ
  wt : ℝ → Fin N → E d
  P : ℝ → E d → ℝ
  α : Fin d → ℝ
  u : E d → ℝ
  Mg : ℝ
  n₀ : ℝ
  c : ℝ
  C : ℝ
  J : ℕ
  δ : ℝ
  θ₀ : ℝ
  θ₁ : ℝ
  θ₂ : ℝ
  B : ℝ
  L₁ : ℝ
  b : ℝ
  B₀ : ℝ
variable {d N : ℕ}
namespace Data
section
variable (D : Data d N)
/-- `u_* = √n₀ / α_- + δ` -/
def us : ℝ := √D.n₀ / (⨅ i, D.α i) + D.δ
/-- the displacement `t` on the torus -/
def t (a : ℝ) : ℝ := Real.exp (-(D.b / a ^ 2))
/-- the radius `r_a = t^{L₁}` -/
def r (a : ℝ) : ℝ := D.t a ^ D.L₁
/-- the amplitude `ℓ_a` -/
def l (a : ℝ) : ℝ := Real.exp (-(D.us ^ 2 / (2 * a ^ 2))) * D.t a ^ D.B
/-- the truncation radius -/
def R (a : ℝ) : ℝ := D.B₀ / a
/-- the points `a (w_i(t) + m)`, l. 6339 -/
def pos0 (a : ℝ) (j : Fin N × D.𝓛) : E d := a • (D.wt (D.t a) j.1 + (j.2 : E d))
/-- the retained points: those in `[-R,R]^d` -/
def ret (a : ℝ) : Set (Fin N × D.𝓛) := {j | ∀ i, |D.pos0 a j i| ≤ D.R a}
/-- the masses `a^d |Ω| ω_i` -/
def mass (a : ℝ) (j : Fin N × D.𝓛) : ℝ := a ^ d * ZLattice.covolume D.𝓛 * D.om j.1
/-- the independent motions `X`, l. 6343–6348; the other points stay fixed -/
def IsMotion (a : ℝ) (X : Fin N × D.𝓛 → E d) : Prop := (∀ j, ‖X j‖ ≤ D.r a) ∧ ∀ j ∉ D.ret a, X j = 0
/-- the points `z_i` after the motions -/
def pos (a : ℝ) (X : Fin N × D.𝓛 → E d) (j : Fin N × D.𝓛) : E d := D.pos0 a j + X j
/-- `∫ f dμ_X` -/
def S (a : ℝ) (X : Fin N × D.𝓛 → E d) (f : E d → ℝ) : ℝ := ∑' j, D.mass a j * f (D.pos a X j)
/-- `∫ f dμ_X^R` -/
def SR (a : ℝ) (X : Fin N × D.𝓛 → E d) (f : E d → ℝ) : ℝ := ∑' j : D.ret a, D.mass a j.1 * f (D.pos a X j.1)
/-- the box `|z|_∞ ≤ R + 2 r_a` -/
def box (a : ℝ) : Set (E d) := {z | ∀ i, |z i| ≤ D.R a + 2 * D.r a}
/-- the hypotheses of Proposition 5.5 and the inequalities of l. 6303–6331 -/
structure OK : Prop where
  discrete : DiscreteTopology D.𝓛
  span : Submodule.span ℝ (D.𝓛 : Set (E d)) = ⊤
  cubature : IsCubature D.𝓛 D.Mg D.w D.om
  factor : IsFactor D.u
  α_mem : ∀ i, 0 < D.α i ∧ D.α i < 1
  n₀_nonneg : 0 ≤ D.n₀
  c_pos : 0 < D.c
  C_pos : 0 < D.C
  interp : ∀ᶠ t in 𝓝[>] (0 : ℝ), IsTrigPoly D.𝓛 D.n₀ (D.C * t⁻¹ ^ D.J) (D.P t) ∧ ∀ i, ‖D.wt t i - D.w i‖ ≤ D.C * t ∧
    gradient (D.P t) (D.wt t i) = 0 ∧ ∀ v, iteratedFDeriv ℝ 2 (D.P t) (D.wt t i) ![v, v] ≤ -D.c * ‖v‖ ^ 2
  δ_pos : 0 < D.δ
  us_lt : D.us < D.θ₀
  θ₀_lt : D.θ₀ < D.θ₁
  θ₁_lt : D.θ₁ < D.θ₂
  θ₂_lt : D.θ₂ < √D.Mg
  B_gt : D.J + 2 < D.B
  L₁_gt : D.J + 2 < D.L₁
  b_pos : 0 < D.b
  b_low : (D.B + 2 * D.L₁) * D.b < (D.θ₀ ^ 2 - D.us ^ 2) / 2
  b_high : (D.J + 2 * D.L₁ + 1) * D.b < D.δ ^ 2 / 16
  B₀_pos : 0 < D.B₀
end
section
variable (D : Data d N) (ϑ χ : E d → ℝ)
/-- `ρ_X = H(u μ_X)` -/
def ρ (a : ℝ) (X : Fin N × D.𝓛 → E d) (y : E d) : ℝ := D.S a X fun z => D.u z * g (y - z)
/-- `ρ_R = H(u μ_X^R)` -/
def ρR (a : ℝ) (X : Fin N × D.𝓛 → E d) (y : E d) : ℝ := D.SR a X fun z => D.u z * g (y - z)
/-- `T_a μ_X` -/
def Tμ (a : ℝ) (X : Fin N × D.𝓛 → E d) (y : E d) : ℝ := D.S a X fun z => ker ϑ a (y - z)
/-- `Ψ_X`, l. 6425–6427 -/
def Ψ (a : ℝ) (X : Fin N × D.𝓛 → E d) (y : E d) : ℝ := ∫ x, ker χ a (y - x) * D.ρ a X x
/-- the bracket in l. 6467, `Ψ_X P_t(A⁻¹ · / a)` -/
def bracket (a : ℝ) (X : Fin N × D.𝓛 → E d) (y : E d) : ℝ := D.Ψ χ a X y * D.P (D.t a) (a⁻¹ • dg (fun i => (D.α i)⁻¹) y)
/-- `e = H⁻¹[Ψ_X P_t(A⁻¹ · / a)]`: `e` has a finite Fourier measure of compact support and `H e` is the bracket -/
def IsInverse (a : ℝ) (X : Fin N × D.𝓛 → E d) (e : E d → ℝ) : Prop := (∃ K m, HasBand K m e) ∧ ∀ y, heat 1 e y = D.bracket χ a X y
/-- the factor `c_X`, l. 6466–6468 -/
def cX (a : ℝ) (X : Fin N × D.𝓛 → E d) (e : E d → ℝ) (w : E d) : ℝ := D.u w * D.Tμ ϑ a X w + D.l a * e w
end
end Data
/-- the array, the cubature and the two symbols as in the preceding statements -/
structure Full (D : Data d N) (ϑ χ : E d → ℝ) : Prop where
  ok : D.OK
  dim : 0 < d
  symϑ : IsSymbol ϑ D.θ₁ D.θ₂
  symχ : IsSymbol χ (D.δ / 2) D.δ
namespace Data
variable (D : Data d N) (ϑ χ : E d → ℝ)
/-- `A z` -/
def Az (z : E d) : E d := dg D.α z
/-- `D z = (ε A)^{1/2} z` -/
def Dz (ε : Coeff) (z : E d) : E d := dg (fun i => √(ε.1 * D.α i)) z
/-- the second density of l. 6494 -/
def βd (a : ℝ) (X : Fin N × D.𝓛 → E d) (e : E d → ℝ) (w : E d) : ℝ := g w * D.cX ϑ a X e w * (D.ρ a X (D.Az w) / D.ρR a X (D.Az w))
/-- `σ`, l. 6491–6498 -/
def sig (ε : Coeff) (a : ℝ) (X : Fin N × D.𝓛 → E d) : Measure (E d) :=
  (Measure.sum fun j : D.ret a => ENNReal.ofReal (D.mass a j.1 * (g (D.pos a X j.1) * D.u (D.pos a X j.1))) • Measure.dirac (D.pos a X j.1)).map (D.Dz ε)
/-- `β`, l. 6491–6495 -/
def bet (ε : Coeff) (a : ℝ) (X : Fin N × D.𝓛 → E d) (e : E d → ℝ) : Measure (E d) :=
  ((volume : Measure (E d)).withDensity fun w => ENNReal.ofReal (D.βd ϑ a X e w)).map (D.Dz ε)
/-- `G(Dz)` -/
def GD (a : ℝ) (X : Fin N × D.𝓛 → E d) (z : E d) : ℝ := D.SR a X fun w => g w * D.u w * Real.exp ⟪D.Az z, w⟫
/-- `F(Dz)` -/
def FD (a : ℝ) (X : Fin N × D.𝓛 → E d) (e : E d → ℝ) (z : E d) : ℝ := ∫ w, D.βd ϑ a X e w * Real.exp ⟪D.Az z, w⟫
/-- `h(z) = ((F - G)/G)(Dz)`, l. 6586 -/
def hX (a : ℝ) (X : Fin N × D.𝓛 → E d) (e : E d → ℝ) (z : E d) : ℝ := (D.FD ϑ a X e z - D.GD a X z) / D.GD a X z
/-- `P_t(z/a)` -/
def Pa (a : ℝ) (z : E d) : ℝ := D.P (D.t a) (a⁻¹ • z)
end Data
/-- the conclusion of the preceding theorem for the constant `B₀` of `D` -/
def SmallResidual (D : Data d N) (ϑ χ : E d → ℝ) : Prop := ∀ η : ℝ, 0 < η → ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e →
  ∀ z ∈ D.box a, ∀ i ≤ 2, ‖iteratedFDeriv ℝ i (fun z => D.hX ϑ a X e z - D.l a * D.Pa a z) z‖ ≤ η * (D.l a * D.r a ^ 2)
/-- (eq:density-inverse) for two measures `σ`, `β`, l. 6151, in the form of integrals -/
def IsPair (ε : Coeff) (σ β : Measure (E d)) (s p : PTwo (E d)) : Prop :=
  s.meas = σ.withDensity (fun x => ENNReal.ofReal ((∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂σ) / ∫ x, ∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂σ ∂σ)) ∧
    p.meas = β.withDensity fun y => ENNReal.ofReal (∫ x, (∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂σ) / (∫ x, ∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂σ ∂σ) /
      (∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂β) * Real.exp (⟪x, y⟫ / ε.1) ∂σ)
namespace Data
variable (D : Data d N) (ϑ : E d → ℝ)
/-- `L₀(w)`, the denominator in (eq:physical-target) -/
def L₀ (a : ℝ) (X : Fin N × D.𝓛 → E d) (w : E d) : ℝ := D.SR a X fun z => g z * D.u z * Real.exp ⟪z, D.Az w⟫
/-- `L(w)`, the numerator in (eq:physical-target) -/
def L (a : ℝ) (X : Fin N × D.𝓛 → E d) (e : E d → ℝ) (w : E d) : ℝ :=
  D.SR a X fun z => g z * D.u z * (D.GD a X z / D.FD ϑ a X e z) * Real.exp ⟪z, D.Az w⟫
end Data
end
end SGF.Arr
end
namespace SGF.Arr
variable {d : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `Φ` is the entire extension of `f`; it is unique -/
def IsEntireExt (f : E d → ℝ) (Φ : CE d → ℂ) : Prop := Differentiable ℂ Φ ∧ ∀ x : E d, Φ (toC x) = ((f x : ℝ) : ℂ)
end SGF.Arr
section
open scoped ContDiff
namespace SGF.Arr
section
variable {d N : ℕ} {D : Data d N}
namespace Data
namespace OK
variable (hD : D.OK)
include hD
/-- all smallness conditions used below, with the bound `W` of the nodes -/
theorem exists_scale : ∃ W : ℝ, 0 < W ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ a ≤ 1 ∧ D.r a ≤ a ∧ D.t a ≤ 1 ∧ (∀ k, ‖D.wt (D.t a) k‖ ≤ W) ∧
    ∀ X, D.IsMotion a X → ∀ j, ‖X j‖ ≤ a := by sorry
end OK
end Data
end
section
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}
-- N153, l. 7825
/-- **l. 7846–7848**: `ρ_X` and `ρ_R` converge to `H u` on every bounded complex set -/
theorem complex_sums (hF : Full D ϑ χ) {ℋ : CE d → ℂ} (hℋ : IsEntireExt (heat 1 D.u) ℋ) (M : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∃ Φ ΦR : CE d → ℂ, IsEntireExt (D.ρ a X) Φ ∧ IsEntireExt (D.ρR a X) ΦR ∧
      ∀ z, ‖z‖ ≤ M → ‖Φ z - ℋ z‖ ≤ η ∧ ‖ΦR z - ℋ z‖ ≤ η := by sorry
-- N153, l. 7825
/-- **l. 7826 and 7839–7845**: the rate of `c_X → u` on every bounded complex set, and its limit. Every box `D_l(2ϱ)` lies in a ball `‖z‖ ≤ M` -/
theorem complex_rate (hF : Full D ϑ χ) {𝒰 : CE d → ℂ} (h𝒰 : IsEntireExt D.u 𝒰) (M : ℝ) : ∃ C C' : ℝ,
    (∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e → ∃ 𝒞 : CE d → ℂ, IsEntireExt (D.cX ϑ a X e) 𝒞 ∧ ∀ z, ‖z‖ ≤ M →
      ‖𝒞 z - 𝒰 z‖ ≤ C * a⁻¹ ^ C * Real.exp (C' / a) * (D.t a + D.r a + Real.exp (-((D.B - D.J) * D.b / a ^ 2)))) ∧
    Tendsto (fun a => C * a⁻¹ ^ C * Real.exp (C' / a) * (D.t a + D.r a + Real.exp (-((D.B - D.J) * D.b / a ^ 2)))) (𝓝[>] 0) (𝓝 0) := by sorry
-- N143, l. 6632
theorem ratio_at_sites (hF : Full D ϑ χ) (hR : SmallResidual D ϑ χ) : ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e →
    ∀ j ∈ D.ret a, |D.GD a X (D.pos a X j) / D.FD ϑ a X e (D.pos a X j) - 1| ≤ C * D.l a * (D.t a)⁻¹ ^ D.J := by sorry
-- N143, l. 6632
theorem ratio_near_one (hF : Full D ϑ χ) (hR : SmallResidual D ϑ χ) (k : ℕ) : ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X →
    ∀ e, D.IsInverse χ a X e → (∀ j ∈ D.ret a, |D.GD a X (D.pos a X j) / D.FD ϑ a X e (D.pos a X j) - 1| ≤ C * D.l a * (D.t a)⁻¹ ^ D.J) ∧
      ∀ w, |D.L ϑ a X e w / D.L₀ a X w - 1| ≤ C * D.l a * (D.t a)⁻¹ ^ D.J ∧
        ‖iteratedFDeriv ℝ k (fun w => D.L ϑ a X e w - D.L₀ a X w) w‖ ≤ C * D.R a ^ k * D.l a * (D.t a)⁻¹ ^ D.J * D.L₀ a X w ∧
        ‖iteratedFDeriv ℝ k (D.L₀ a X) w‖ ≤ C * D.R a ^ k * D.L₀ a X w ∧
        ‖iteratedFDeriv ℝ k (fun w => D.L ϑ a X e w / D.L₀ a X w - 1) w‖ + ‖iteratedFDeriv ℝ k (fun w => Real.log (D.L ϑ a X e w / D.L₀ a X w)) w‖ ≤
          C * D.R a ^ k * D.l a * (D.t a)⁻¹ ^ D.J := by sorry
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N153, l. 7825
/-- **l. 7855–7862**: the numerator and the denominator of (eq:physical-target) at complex points. The factor `e^{(Aw)·(Aw)/2}` is removed from both, the
denominator becomes `ρ_R(Aw)`, and the difference is bounded by (eq:residual) -/
theorem complex_quotient (hF : Full D ϑ χ) (hR : SmallResidual D ϑ χ) : ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e →
    ∃ Λ Λ₀ ΦR : CE d → ℂ, IsEntireExt (D.L ϑ a X e) Λ ∧ IsEntireExt (D.L₀ a X) Λ₀ ∧ IsEntireExt (D.ρR a X) ΦR ∧ ∀ w : CE d,
      Λ₀ w = Complex.exp ((∑ i, scaleC D.α w i ^ 2) / 2) * ΦR (scaleC D.α w) ∧
      ‖Complex.exp (-(∑ i, scaleC D.α w i ^ 2) / 2) * (Λ w - Λ₀ w)‖ ≤ C * D.l a * (D.t a)⁻¹ ^ D.J *
        Real.exp ((∑ i, (scaleC D.α w i).im ^ 2) / 2) * D.ρR a X (WithLp.toLp 2 fun i => (scaleC D.α w i).re) := by sorry
-- N153, l. 7825
/-- **l. 7862–7864**: where the limit has no zeros the denominator has none and the quotient tends to one, uniformly -/
theorem complex_quotient_limit (hF : Full D ϑ χ) (hR : SmallResidual D ϑ χ) {ℋ : CE d → ℂ} (hℋ : IsEntireExt (heat 1 D.u) ℋ) {K : Set (CE d)} (hK : IsCompact K)
    (h0 : ∀ w ∈ K, ℋ (scaleC D.α w) ≠ 0) {η : ℝ} (hη : 0 < η) : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e →
      ∃ Λ Λ₀ : CE d → ℂ, IsEntireExt (D.L ϑ a X e) Λ ∧ IsEntireExt (D.L₀ a X) Λ₀ ∧ ∀ w ∈ K, Λ₀ w ≠ 0 ∧ ‖Λ w / Λ₀ w - 1‖ ≤ η := by sorry
-- N143, l. 6632
/-- **l. 6669–6680**: the form of `s_a`, the limit of `ρ_R(A·)` on the box, the limit of the array against compactly supported tests, the Gaussian
envelope with the second moment tails, and the limit of the normalising integral -/
theorem first_law_limit (hF : Full D ϑ χ) (ε : Coeff) :
    (∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e → ∀ s p : PTwo (E d), IsPair ε (D.sig ε a X) (D.bet ϑ ε a X e) s p →
      ∀ f : E d → ℝ, Continuous f → ∫ x, f x ∂s.meas = (D.SR a X fun z => g z * Real.exp (‖D.Az z‖ ^ 2 / 2) * D.u z * D.ρR a X (D.Az z) * f (D.Dz ε z)) /
        D.SR a X fun z => g z * Real.exp (‖D.Az z‖ ^ 2 / 2) * D.u z * D.ρR a X (D.Az z)) ∧
    (∀ η : ℝ, 0 < η → ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ z ∈ D.box a, |D.ρR a X (D.Az z) - heat 1 D.u (D.Az z)| ≤ η) ∧
    (∀ f : E d → ℝ, Continuous f → HasCompactSupport f → ∀ η : ℝ, 0 < η → ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X →
      |D.S a X f - ∫ z, f z| ≤ η ∧ |D.SR a X f - ∫ z, f z| ≤ η) ∧
    (∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ z ∈ D.box a,
      g z * Real.exp (‖D.Az z‖ ^ 2 / 2) * D.u z * D.ρR a X (D.Az z) ≤ C * Real.exp (-((1 - (⨆ i, D.α i) ^ 2) * ‖z‖ ^ 2 / 2))) ∧
    (∀ η : ℝ, 0 < η → ∃ M : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X →
      (D.SR a X fun z => if M ≤ ‖z‖ then ‖z‖ ^ 2 * (g z * Real.exp (‖D.Az z‖ ^ 2 / 2) * D.u z * D.ρR a X (D.Az z)) else 0) ≤ η) ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X →
      |(D.SR a X fun z => g z * Real.exp (‖D.Az z‖ ^ 2 / 2) * D.u z * D.ρR a X (D.Az z)) -
        ∫ z, g z * Real.exp (‖D.Az z‖ ^ 2 / 2) * D.u z * heat 1 D.u (D.Az z)| ≤ η := by sorry
-- N143, l. 6632
theorem target_density (hF : Full D ϑ χ) (ε : Coeff) {lam : Fin d → ℝ} (hlam : ∀ i, ε.1 * lam i = (1 - D.α i ^ 2) / D.α i) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e → ∀ s p : PTwo (E d), IsPair ε (D.sig ε a X) (D.bet ϑ ε a X e) s p →
      p.meas = ((volume : Measure (E d)).withDensity fun w => ENNReal.ofReal (g w * D.cX ϑ a X e w * D.ρ a X (D.Az w) /
        ((D.SR a X fun z => g z * D.u z * D.GD a X z) * D.ρR a X (D.Az w)) * D.L ϑ a X e w)).map (D.Dz ε) ∧
      (∀ w, D.L₀ a X w = D.GD a X w ∧ D.GD a X w = Real.exp (‖D.Az w‖ ^ 2 / 2) * D.ρR a X (D.Az w)) ∧
      ∃ K : ℝ, 0 < K ∧ p.meas = (volume : Measure (E d)).withDensity fun y => ENNReal.ofReal (K * Real.exp (-(∑ i, lam i * y i ^ 2) / 2) *
        (D.cX ϑ a X e (dg (fun i => (√(ε.1 * D.α i))⁻¹) y) * D.ρ a X (D.Az (dg (fun i => (√(ε.1 * D.α i))⁻¹) y))) *
        (D.L ϑ a X e (dg (fun i => (√(ε.1 * D.α i))⁻¹) y) / D.L₀ a X (dg (fun i => (√(ε.1 * D.α i))⁻¹) y))) := by sorry
-- N143, l. 6632
theorem target_log_ratio (hF : Full D ϑ χ) (hR : SmallResidual D ϑ χ) {ε : Coeff} {lam : Fin d → ℝ} (hlam : ∀ i, ε.1 * lam i = (1 - D.α i ^ 2) / D.α i)
    {b : PTwo (E d)} (hb : IsBackground ε lam D.α D.u b) (k : ℕ) {η : ℝ} (hη : 0 < η) : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e →
      ∀ s p : PTwo (E d), IsPair ε (D.sig ε a X) (D.bet ϑ ε a X e) s p → ∃ v : E d → ℝ, HasLogRatio p b v ∧ ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i v x‖ ≤ η := by sorry
-- N141, l. 6560
/-- **l. 6490–6504**: the masses of `σ`, and the two transforms after completing the square -/
theorem truncated_transforms (hF : Full D ϑ χ) (ε : Coeff) : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e →
    (∀ j ∈ D.ret a, D.sig ε a X {D.Dz ε (D.pos a X j)} = ENNReal.ofReal (D.mass a j * g (D.pos a X j) * D.u (D.pos a X j))) ∧ ∀ z,
      ∫ y, Real.exp (⟪D.Dz ε z, y⟫ / ε.1) ∂(D.sig ε a X) = D.GD a X z ∧ ∫ y, Real.exp (⟪D.Dz ε z, y⟫ / ε.1) ∂(D.bet ϑ ε a X e) = D.FD ϑ a X e z ∧
      Real.exp (-‖D.Az z‖ ^ 2 / 2) * D.GD a X z = D.ρR a X (D.Az z) ∧
      Real.exp (-‖D.Az z‖ ^ 2 / 2) * D.FD ϑ a X e z = ∫ w, g (w - D.Az z) * D.cX ϑ a X e w * (D.ρ a X (D.Az w) / D.ρR a X (D.Az w)) := by sorry
end
end SGF.Arr
end
section
open scoped ContDiff
open SGF.OneTarget (IsDens ExtendsPast)
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}
-- N153, l. 7825
/-- **l. 7825–7826 and 7864–7867, (N153)**: `p_a → b_u` uniformly on every box `D_j(ϱ)` with `ϱ < ε√m`, and `p_a` is holomorphic past the box. The
matrix `A` is `αI`, as in Subsection 5.7 -/
theorem target_on_boxes (hF : Full D ϑ χ) (hR : SmallResidual D ϑ χ) {ε : Coeff} {α lam m : ℝ} (hα : D.α = fun _ => α) (h : ε.1 * lam = (1 - α ^ 2) / α)
    (hm : 0 < m) {b : PTwo (E d)} (hb : IsBackground ε (fun _ => lam) (fun _ => α) D.u b) (hbm : IsStronglyLogConcave m b) :
    ∃ (gb : E d → ℝ) (Fb : CE d → ℂ), IsDens b gb ∧ IsEntireExt gb Fb ∧ ∀ j ϱ : ℝ, ϱ < ε.1 * √m → ∀ η : ℝ, 0 < η → ∀ᶠ a in 𝓝[>] (0 : ℝ),
      ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e → ∀ s p : PTwo (E d), IsPair ε (D.sig ε a X) (D.bet ϑ ε a X e) s p →
        ∃ (g' : E d → ℝ) (F : CE d → ℂ), IsDens p g' ∧ ExtendsPast g' (OneTarget.box d j ϱ) F ∧ ∀ z ∈ OneTarget.box d j ϱ, ‖F z - Fb z‖ ≤ η := by sorry
end SGF.Arr
end
section
open scoped ContDiff
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}
-- N143, l. 6632
/-- **l. 6679–6680**: `s_a → b_u` in `W₂`; and `p_a → b_u` in `W₂`, which follows from the preceding statement (l. 7374, 7630) -/
theorem marginals_tendsto (hF : Full D ϑ χ) (hR : SmallResidual D ϑ χ) {ε : Coeff} {lam : Fin d → ℝ} (hlam : ∀ i, ε.1 * lam i = (1 - D.α i ^ 2) / D.α i)
    {b : PTwo (E d)} (hb : IsBackground ε lam D.α D.u b) {η : ℝ} (hη : 0 < η) : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e →
      ∀ s p : PTwo (E d), IsPair ε (D.sig ε a X) (D.bet ϑ ε a X e) s p → dist s b ≤ η ∧ dist p b ≤ η := by sorry
end SGF.Arr
end

end

end
