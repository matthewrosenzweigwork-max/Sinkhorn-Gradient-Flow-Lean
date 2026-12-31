module

public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Stability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry
public import Mathlib
public import TauCeti.Algebra.Module.ZLattice.Dual

/-!
# Lyapunov stability and failure of convergence for the Sinkhorn gradient flow, part 4 of 7

Statements from M. Rosenzweig, *Convergence and nonconvergence of the Wasserstein gradient flow of the Sinkhorn
divergence*, manuscript dated December 26, 2026. Theorem 5.2: Near a strict finite equilibrium the flow and the
particle iteration stay concentrated near its sites, so a test function separates them from the target for all time,
uniformly in nearby targets, regularization parameters and steps.

It also states 20 further claims of the text, the proofs and the appendices (l. 6368 to 7825 of the manuscript), for
example: low-frequency Fourier estimate; high-frequency Fourier estimate; truncation error of the array; placement of
the sites at critical points by Brouwer; cutoff factors c_X in the truncation.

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
/-- `1 ≤ 2` in `ℝ≥0∞`, as an instance -/
instance fact12 : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable (V) in
/-- Borel probability measures of finite second moment with the metric `W₂` -/
abbrev PTwo := WassersteinSpace 2 V
/-- underlying measure -/
abbrev PTwo.meas (q : PTwo V) : Measure V := ((q : ProbabilityMeasure V) : Measure V)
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
/-- positive real analytic density -/
def HasAnalyticDensity (q : Measure V) : Prop :=
  ∃ ρ : V → ℝ, AnalyticOnNhd ℝ ρ univ ∧ (∀ x, 0 < ρ x) ∧ q = volume.withDensity fun x => ENNReal.ofReal (ρ x)
-- existence statement behind a definition
/-- law of a square-integrable variable -/
theorem hasFiniteMoment_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Lp V 2 P) : HasFiniteMoment 2 (P.map X) := by sorry
/-- the law of a square integrable random variable as a point of the Wasserstein space -/
def lawOf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Lp V 2 P) : PTwo V :=
  .mk ⟨P.map X, (Measure.isProbabilityMeasure_map_iff (Lp.aestronglyMeasurable X).aemeasurable).2 inferInstance⟩
    (hasFiniteMoment_map X)
/-- equally weighted particles -/
def empiricalMeasure {N : ℕ} (x : Fin N → V) : Measure V := (N : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (x i)
-- existence statement behind a definition
theorem isProbabilityMeasure_empiricalMeasure {N : ℕ} [NeZero N] (x : Fin N → V) :
    IsProbabilityMeasure (empiricalMeasure x) := by sorry
-- existence statement behind a definition
theorem hasFiniteMoment_empiricalMeasure {N : ℕ} [NeZero N] (x : Fin N → V) :
    HasFiniteMoment 2 (empiricalMeasure x) := by sorry
/-- the empirical measure `N⁻¹ ∑ δ_{x_i}` as a point of the Wasserstein space -/
def empirical {N : ℕ} [NeZero N] (x : Fin N → V) : PTwo V :=
  .mk ⟨empiricalMeasure x, isProbabilityMeasure_empiricalMeasure x⟩ (hasFiniteMoment_empiricalMeasure x)
/-- two independent i.i.d. sequences -/
structure IsSampling {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (q₀ p : PTwo V) (ξ ζ : ℕ → Ω → V) : Prop where
  hasLaw_init : ∀ i, HasLaw (ξ i) q₀.meas P
  hasLaw_target : ∀ i, HasLaw (ζ i) p.meas P
  iIndep_init : iIndepFun ξ P
  iIndep_target : iIndepFun ζ P
  indep : IndepFun (fun w i => ξ i w) (fun w i => ζ i w) P
/-- `∫ φ d(q-p)` -/
def gap (φ : V → ℝ) (q p : PTwo V) : ℝ := ∫ x, φ x ∂q.meas - ∫ x, φ x ∂p.meas
/-- the time `t_k = h_0 + ... + h_{k-1}` -/
def time (h : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, h j
/-- a compactly supported Lipschitz function with values in `[0,1]` -/
def IsCutoff (φ : V → ℝ) : Prop :=
  HasCompactSupport φ ∧ (∃ K : ℝ≥0, LipschitzWith K φ) ∧ ∀ x, 0 ≤ φ x ∧ φ x ≤ 1
end
/-- the Euclidean space `ℝ^d` -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `σ_q = e^{(|x|²/2 - f)/ε} q`, with `f` the symmetric self potential -/
def selfFactor (ε : Coeff) (q : PTwo V) (f : V → ℝ) : Measure V :=
  q.meas.withDensity fun x => ENNReal.ofReal (Real.exp ((‖x‖ ^ 2 / 2 - f x) / ε.1))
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
end
end SGF
end
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- existence statement behind a definition
theorem existsUnique_conditionalMean (ε : Coeff) (q ν : PTwo V) :
    ∃! B, IsConditionalMean ε q ν B := by sorry
/-- the conditional mean `B_{q,ν}(x) = E[Y | X = x]` for the optimal plan of `q` and `ν`: the unique function given by `existsUnique_conditionalMean` -/
def condMean (ε : Coeff) (q ν : PTwo V) : V → V := (existsUnique_conditionalMean ε q ν).choose
/-- `V_{q,p} = B_{q,p} - B_{q,q}` -/
def velocity (ε : Coeff) (q p : PTwo V) (x : V) : V := condMean ε q p x - condMean ε q q x
end SGF
section
open scoped ContDiff
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N010, l. 786; N223, l. 10409
/-- (s2:char): `X_t = X_0 + ∫₀ᵗ V_{q_s,p}(X_s) ds` in `L²`, with coefficient `ε(t)`;
the integrand is represented by an interval integrable curve in `L²`. -/
def IsCharacteristicCurve {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ε : ℝ → Coeff) (p : PTwo V) (X : ℝ → Lp V 2 P) : Prop :=
  ∃ W : ℝ → Lp V 2 P, (∀ t ≥ 0, W t =ᵐ[P] fun w => velocity (ε t) (lawOf (X t)) p (X t w)) ∧
    ∀ t ≥ 0, IntervalIntegrable W volume 0 t ∧ X t = X 0 + ∫ s in (0 : ℝ)..t, W s
-- N223, l. 10409
/-- a characteristic solution of (flow): laws of a characteristic curve -/
def IsFlow (ε : ℝ → Coeff) (p : PTwo V) (q : ℝ → PTwo V) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (X : ℝ → Lp V 2 P), IsCharacteristicCurve ε p X ∧ ∀ t ≥ 0, q t = lawOf (X t)
end SGF
end
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- existence statement behind a definition
/-- the image of a law of finite second moment under one step has finite second moment -/
theorem hasFiniteMoment_step (ε : Coeff) (p : PTwo V) (h : ℝ) (q : PTwo V) :
    AEMeasurable (fun x => x + h • velocity ε q p x) q.meas ∧
      HasFiniteMoment 2 (q.meas.map fun x => x + h • velocity ε q p x) := by sorry
/-- one step `(Id + h V_{q,p})_# q` -/
def step (ε : Coeff) (p : PTwo V) (h : ℝ) (q : PTwo V) : PTwo V :=
  .mk ⟨q.meas.map fun x => x + h • velocity ε q p x,
    (Measure.isProbabilityMeasure_map_iff (hasFiniteMoment_step ε p h q).1).2 inferInstance⟩
    (hasFiniteMoment_step ε p h q).2
/-- (s2:pop) and, for empirical data, (eq:iteration) -/
def iterate (ε : Coeff) (p : PTwo V) (h : ℕ → ℝ) (q₀ : PTwo V) : ℕ → PTwo V
  | 0 => q₀
  | k + 1 => step ε p (h k) (iterate ε p h q₀ k)
end SGF
section
open scoped ContDiff
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- one step of (eq:iteration) on labelled positions -/
def particleStep (ε : Coeff) (p : PTwo V) (h : ℝ) {N : ℕ} [NeZero N] (x : Fin N → V) : Fin N → V :=
  fun i => x i + h • velocity ε (empirical x) p (x i)
set_option bootstrap.genMatcherCode false in
/-- labelled positions of (eq:iteration) after `k` steps -/
def particles (ε : Coeff) (p : PTwo V) (h : ℕ → ℝ) {N : ℕ} [NeZero N] (x : Fin N → V) : ℕ → Fin N → V
  | 0 => x
  | k + 1 => particleStep ε p (h k) (particles ε p h x k)
/-- `q_k^{N,M}` from the first `N` initial and the first `M` target samples -/
def particleLaw {Ω : Type*} (ε : Coeff) (h : ℕ → ℝ) (ξ ζ : ℕ → Ω → V) (N M : ℕ) [NeZero N] [NeZero M] (k : ℕ) (w : Ω) : PTwo V :=
  iterate ε (empirical fun j : Fin M => ζ j w) h (empirical fun i : Fin N => ξ i w) k
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N129, l. 5515
/-- (eq:strict-sites): a strict finite equilibrium -/
structure IsStrictEquilibrium (ε : Coeff) (p : PTwo V) {n : ℕ} (z : Fin n → V) (a : Fin n → ℝ)
    (s : PTwo V) (κ : ℝ) : Prop where
  injective : Function.Injective z
  weight_pos : ∀ i, 0 < a i
  law : s.meas = ∑ i, ENNReal.ofReal (a i) • Measure.dirac (z i)
  zero : ∀ i, velocity ε s p (z i) = 0
  rate_pos : 0 < κ
  strict : ∀ i v, ⟪fderiv ℝ (velocity ε s p) (z i) v, v⟫ ≤ -κ * ‖v‖ ^ 2
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N079, l. 3900
/-- the smoothed midpoint `Z = (X + X' + √ε G)/2` on self plan times standard Gaussian -/
def smoothMidpoint (ε : Coeff) (z : (V × V) × V) : V := (2⁻¹ : ℝ) • (z.1.1 + z.1.2 + √ε.1 • z.2)
/-- probability weights -/
abbrev Weights (n : ℕ) := {a : Fin n → ℝ // (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1}
/-- `Σ a_i δ_{u_i}` -/
def discreteMeasure {n : ℕ} (a : Weights n) (u : Fin n → V) : Measure V :=
  ∑ i, ENNReal.ofReal (a.1 i) • Measure.dirac (u i)
-- existence statement behind a definition
theorem isProbabilityMeasure_discreteMeasure {n : ℕ} (a : Weights n) (u : Fin n → V) :
    IsProbabilityMeasure (discreteMeasure a u) := by sorry
-- existence statement behind a definition
theorem hasFiniteMoment_discreteMeasure {n : ℕ} (a : Weights n) (u : Fin n → V) :
    HasFiniteMoment 2 (discreteMeasure a u) := by sorry
/-- the law `∑ a_i δ_{u_i}` as a point of the Wasserstein space -/
def discrete {n : ℕ} (a : Weights n) (u : Fin n → V) : PTwo V :=
  .mk ⟨discreteMeasure a u, isProbabilityMeasure_discreteMeasure a u⟩ (hasFiniteMoment_discreteMeasure a u)
/-- `𝒱_i(u) = V_{s_u,p}(u_i)` -/
def centerVelocity (ε : Coeff) (p : PTwo V) {n : ℕ} (a : Weights n) (u : Fin n → V) (i : Fin n) : V :=
  velocity ε (discrete a u) p (u i)
/-- `|b|_a` -/
def weightedNorm {n : ℕ} (a : Weights n) (b : Fin n → V) : ℝ := √(∑ i, a.1 i * ‖b i‖ ^ 2)
/-- `Λ_* = max {‖-J‖_{a→a}, max_i ‖-D_x V_{s,p}(z_i)‖}` -/
def forceBound (ε : Coeff) (p : PTwo V) {n : ℕ} (a : Weights n) (z : Fin n → V) : ℝ :=
  max (sSup {c | ∃ b : Fin n → V, weightedNorm a b ≤ 1 ∧
      c = weightedNorm a (fderiv ℝ (centerVelocity ε p a) z b)})
    (⨆ i, ‖fderiv ℝ (velocity ε (discrete a z) p) (z i)‖)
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
/-- `s` is a strict finite equilibrium for `p` at `ε` -/
def HasStrictEquilibrium (ε : Coeff) (p s : PTwo V) : Prop :=
  ∃ (n : ℕ) (z : Fin n → V) (a : Fin n → ℝ) (κ : ℝ), IsStrictEquilibrium ε p z a s κ
-- Theorem 5.2, l. 5732–5767; N132, l. 5750
theorem strict_transfer (εs : Coeff) {ps : PTwo V} {n : ℕ} {z : Fin n → V} {a : Weights n}
    {κ : ℝ} (hs : IsStrictEquilibrium εs ps z a.1 (discrete a z) κ) (hz : ps.meas (range z) = 0)
    {hs' : ℝ} (hh : 0 < hs') (hh2 : hs' < 2 / forceBound εs ps a z) {𝒞 : Set (PTwo V)} (hps : ps ∈ 𝒞)
    (hmom : ∃ W, IsOpen W ∧ ps ∈ W ∧ ∃ b > 0, ∃ K : ℝ≥0, ∀ p ∈ W ∩ 𝒞,
      ∫⁻ y, ENNReal.ofReal (Real.exp (b * ‖y‖ ^ 2)) ∂p.meas ≤ K)
    {η : ℝ} (hη : 0 < η) (hη2 : η < 1 / 2) :
    ∃ (𝒰 : Set (PTwo V)) (G : Set (ProbabilityMeasure V)) (δ : ℝ) (φ : V → ℝ) (c C : ℝ),
      IsOpen 𝒰 ∧ ps ∈ 𝒰 ∧ IsOpen G ∧ (discrete a z : ProbabilityMeasure V) ∈ G ∧ 0 < δ ∧ δ < εs.1 ∧
      IsCutoff φ ∧ 0 < c ∧ 0 < C ∧
      (∀ q₀ : PTwo V, (q₀ : ProbabilityMeasure V) ∈ G → ∀ p ∈ 𝒰 ∩ 𝒞, ∀ ε : Coeff, |ε.1 - εs.1| < δ →
        ∀ h : ℕ → ℝ, (∀ j, 0 < h j ∧ h j ≤ hs') → ∀ k, 1 - η ≤ gap φ (iterate ε p h q₀ k) p) ∧
      (∀ q₀ : PTwo V, (q₀ : ProbabilityMeasure V) ∈ G → ∀ p ∈ 𝒰 ∩ 𝒞,
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ξ ζ : ℕ → Ω → V),
        IsSampling P q₀ p ξ ζ → ∀ N₀ : ℕ, 1 ≤ N₀ →
        P {w | ¬ ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∃ (S : Finset (Fin N)) (grp : Fin N → Fin n),
          (1 - η) * N ≤ S.card ∧ ∀ (M : ℕ) [NeZero M], N₀ ≤ M → ∀ ε : Coeff, |ε.1 - εs.1| < δ →
          ∀ h : ℕ → ℝ, (∀ j, 0 < h j ∧ h j ≤ hs') → ∀ k,
            1 - η ≤ gap φ (particleLaw ε h ξ ζ N M k w) p ∧
            ∀ i ∈ S, ∀ j ∈ S, grp i = grp j →
              dist (particles ε (empirical fun l : Fin M => ζ l w) h (fun l : Fin N => ξ l w) k i)
                (particles ε (empirical fun l : Fin M => ζ l w) h (fun l : Fin N => ξ l w) k j) ≤
                C * Real.exp (-c * time h k)} ≤ ENNReal.ofReal (C / N₀)) ∧
      (∀ q₀ : PTwo V, (q₀ : ProbabilityMeasure V) ∈ G → ∀ p ∈ 𝒰 ∩ 𝒞,
        ∀ m L : ℝ, 0 < m → m < L → p ∈ targetClass ⊤ m L → ∀ ε : Coeff, |ε.1 - εs.1| < δ →
        ∀ q, IsFlow (fun _ => ε) p q → q 0 = q₀ → ∀ t ≥ 0, 1 - η ≤ gap φ (q t) p ∧
          ∃ x : Fin n → V, 1 - η ≤ (q t).meas.real (⋃ i, Metric.closedBall (x i) (C * Real.exp (-c * t)))) ∧
      (∃ ρ > 0, ∀ q₀ ∈ Metric.ball (discrete a z) ρ, (q₀ : ProbabilityMeasure V) ∈ G) ∧
      ∃ q₀ : PTwo V, (q₀ : ProbabilityMeasure V) ∈ G ∧ HasAnalyticDensity q₀.meas := by sorry
end SGF
end
section
open Complex ContinuousMultilinearMap
open scoped Nat
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {Ω : Type} [MeasurableSpace Ω] {M : Measure Ω} {S : Ω → V} {C : Ω → ℂ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- a superposition of plane waves with frequencies `S ω` and amplitudes `C ω` -/
def wave (M : Measure Ω) (S : Ω → V) (C : Ω → ℂ) (y : V) : ℂ := ∫ ω, cexp (I * ⟪S ω, y⟫) * C ω ∂M
end SGF
end
section
open Complex SchwartzMap Submodule
open scoped FourierTransform Real
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the mass per period cell of `T 𝓛` divided by the normalisation of the standard Gaussian density -/
def latticeMass (𝓛 : Submodule ℤ V) (T : ℝ) : ℝ :=
  ZLattice.covolume 𝓛 * (T / √(2 * π)) ^ Module.finrank ℝ V
/-- the Gaussian without its normalising constant -/
def gauss (x : V) : ℝ := Real.exp (-(‖x‖ ^ 2 / 2))
end SGF
end
section
open scoped ContDiff Nat
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {X : Type*} [MeasurableSpace X] {ν : Measure X} {Z : X → V} {w : X → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the superposition `y ↦ ∫ e^{-|y - Z|²/2} w dν` -/
def gconv (ν : Measure X) (Z : X → V) (w : X → ℝ) (y : V) : ℝ := ∫ x, gauss (y - Z x) * w x ∂ν
end SGF
end
section
open Complex
open scoped Nat
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {Ω : Type} [MeasurableSpace Ω] {M : Measure Ω} {S : Ω → V} {C C' : Ω → ℂ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the real part of a superposition of plane waves -/
def rwave (M : Measure Ω) (S : Ω → V) (C : Ω → ℂ) (y : V) : ℝ := (wave M S C y).re
end SGF
end
section
open Complex
open scoped Nat Real
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {I : Type} [Fintype I]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the frequency `(2π/T) m` -/
def freqOf (T : ℝ) (m : V) : V := (2 * π / T) • m
/-- the Fourier coefficient of the array with shares `q` at the nodes `z` -/
def coef (q : I → ℝ) (z : I → V) (k : V) : ℂ := ∑ i, (q i : ℂ) * cexp (-(Complex.I * ⟪k, z i⟫))
variable (𝓛 : Submodule ℤ V)
/-- the frequencies of the array times `u`, indexed by a dual lattice vector and a frequency of `u` -/
def arrayFreq (T : ℝ) (p : ZLattice.dual 𝓛 × V) : V := freqOf T (p.1 : V) + p.2
/-- the amplitudes of the array times `u` -/
def arrayAmp (T : ℝ) (q : I → ℝ) (z : I → V) (θ : V → ℂ) (p : ZLattice.dual 𝓛 × V) : ℂ :=
  coef q z (freqOf T (p.1 : V)) * θ p.2
/-- the positions of the periodic array -/
def arraySite (T : ℝ) (z : I → V) (j : I × 𝓛) : V := z j.1 + T • (j.2 : V)
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
/-- the masses of the periodic array, times `u` at the site -/
def arrayWeight (T : ℝ) (q : I → ℝ) (z : I → V) (u : V → ℝ) (j : I × 𝓛) : ℝ :=
  latticeMass 𝓛 T * q j.1 * u (arraySite 𝓛 T z j)
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the frequencies of the array up to `ρ` -/
def level (𝓛 : Submodule ℤ V) (T ρ : ℝ) : Set (ZLattice.dual 𝓛) := {m | ‖freqOf T (m : V)‖ ≤ ρ}
/-- keep only the amplitudes with first index in `A` -/
def bandCut {Γ : Type} (A : Set Γ) (C : Γ × V → ℂ) : Γ × V → ℂ := (Prod.fst ⁻¹' A).indicator C
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℤ 𝓛) {N : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the lattice points of the cell `{∑ s_j b_j : -n ≤ s_j < n}` -/
def cellPt (n : ℕ) (k : κ → Fin (2 * n)) : 𝓛 := ∑ j, ((k j : ℤ) - n) • b j
/-- the shares of the nodes in the cell -/
def nodeShare (n : ℕ) (om : Fin N → ℝ) (p : Fin N × (κ → Fin (2 * n))) : ℝ := om p.1 / (2 * n : ℕ) ^ Fintype.card κ
/-- the nodes in the cell, moved by `X` -/
def nodePos (n : ℕ) (a : ℝ) (w : Fin N → V) (X : Fin N × 𝓛 → V) (p : Fin N × (κ → Fin (2 * n))) : V :=
  a • (w p.1 + (cellPt b n p.2 : V)) + X (p.1, cellPt b n p.2)
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {I : Type} [Fintype I] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (𝓛 : Submodule ℤ V)
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `u` times the frequencies in `A` of the array -/
def bandU (ν : Measure V) (T : ℝ) (q : I → ℝ) (z : I → V) (θ : V → ℂ) (A : Set (ZLattice.dual 𝓛)) : V → ℝ :=
  rwave (Measure.count.prod ν) (arrayFreq 𝓛 T) (bandCut A (arrayAmp 𝓛 T q z θ))
/-- the Gaussian convolution of `bandU` -/
def bandH (ν : Measure V) (T : ℝ) (q : I → ℝ) (z : I → V) (θ : V → ℂ) (A : Set (ZLattice.dual 𝓛)) : V → ℝ :=
  rwave (Measure.count.prod ν) (arrayFreq 𝓛 T)
    (fun p => bandCut A (arrayAmp 𝓛 T q z θ) p * gauss (arrayFreq 𝓛 T p))
variable [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] {ν : Measure V} [IsFiniteMeasure ν] {K : ℝ} {T : ℝ} {q : I → ℝ} {z : I → V} {θ : V → ℂ}
-- N139, l. 6370
/-- the low frequencies of the array other than zero change `u` and `H u` by little, with all derivatives -/
theorem exists_band_sub_le (hν : ν (Metric.closedBall 0 K)ᶜ = 0) (hθ : Measurable θ) (hθ1 : ∀ x, ‖θ x‖ ≤ 1)
    {u : V → ℝ} (hu : ∀ w, (u w : ℂ) = ∫ x, cexp (Complex.I * (⟪x, w⟫ : ℝ)) * θ x ∂ν) :
    ∃ B > 0, ∀ (I : Type) [Fintype I] (q : I → ℝ) (z : I → V), (∀ i, 0 ≤ q i) → ∑ i, q i = 1 →
      ∀ T > 0, ∀ ρ > 0, 1 ≤ T * ρ → ∀ τ ≥ 0, (∀ m ∈ level 𝓛 T ρ, m ≠ 0 → ‖coef q z (freqOf T (m : V))‖ ≤ τ) →
      ∀ (n : ℕ) (y : V),
        ‖iteratedFDeriv ℝ n (fun y => bandU 𝓛 ν T q z θ (level 𝓛 T ρ) y - u y) y‖ ≤
          n ! * (B * (T * ρ) ^ Module.finrank ℝ V * (Real.exp (ρ + K) * τ)) ∧
        ‖iteratedFDeriv ℝ n (fun y => bandH 𝓛 ν T q z θ (level 𝓛 T ρ) y - heat 1 u y) y‖ ≤
          n ! * (B * (T * ρ) ^ Module.finrank ℝ V * (Real.exp (ρ + K) * τ)) := by sorry
-- N138, l. 6368
/-- the heat integral of `u` times the whole array differs from its band-limited part by `e^{-κ²ρ²/2}` -/
theorem exists_array_sub_bandH_le (hν : ν (Metric.closedBall 0 K)ᶜ = 0) (hK : 0 ≤ K) (hθ : Measurable θ)
    (hθ1 : ∀ x, ‖θ x‖ ≤ 1) {u : V → ℝ} (hu : ∀ w, (u w : ℂ) = ∫ x, cexp (Complex.I * (⟪x, w⟫ : ℝ)) * θ x ∂ν)
    {κ : ℝ} (hκ : κ ^ 2 < 1) :
    ∃ B > 0, ∀ (I : Type) [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] (q : I → ℝ) (z : I → V),
      (∀ i, 0 ≤ q i) → ∑ i, q i = 1 → ∀ T ≥ 1, ∀ ρ > 0, 1 ≤ T * ρ → ∀ (n : ℕ) (y : V),
        ‖iteratedFDeriv ℝ n (fun y => gconv Measure.count (arraySite 𝓛 T z) (arrayWeight 𝓛 T q z u) y -
          bandH 𝓛 ν T q z θ (level 𝓛 T ρ) y) y‖ ≤
          n ! * (B * T ^ Module.finrank ℝ V * Real.exp (-(κ ^ 2 * ρ ^ 2 / 2))) := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {I : Type} [Fintype I] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (𝓛 : Submodule ℤ V)
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- one frequency of the correction -/
def corrAmp (T : ℝ) (q : I → ℝ) (z : I → V) (θ : V → ℂ) (A : Set (ZLattice.dual 𝓛)) (c : ℂ) (b : V)
    (p : ZLattice.dual 𝓛 × V) : ℂ :=
  c * (bandCut A (arrayAmp 𝓛 T q z θ) p * ((gauss (arrayFreq 𝓛 T p) / gauss (arrayFreq 𝓛 T p + b) : ℝ) : ℂ))
/-- the inverse Gaussian convolution of `Q · bandH A` for `Q(y) = ∑ c_l e^{i B_l·y}` -/
def bandCorr (ν : Measure V) (T : ℝ) (q : I → ℝ) (z : I → V) (θ : V → ℂ) (A : Set (ZLattice.dual 𝓛)) (F : Finset V)
    (c : V → ℂ) (B : V → V) (w : V) : ℝ :=
  ∑ l ∈ F, rwave (Measure.count.prod ν) (fun p => arrayFreq 𝓛 T p + B l) (corrAmp 𝓛 T q z θ A (c l) (B l)) w
end
end SGF
end
section
open scoped Nat Real
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℤ 𝓛) {N : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
open Classical in
/-- the retained sites: the indices `(i, λ)` in the cell with `|a (w_i + λ)| ≤ R` -/
def retained (n : ℕ) (a R : ℝ) (w : Fin N → V) : Finset (Fin N × 𝓛) :=
  (Finset.univ.image fun p : Fin N × (κ → Fin (2 * n)) => (p.1, cellPt b n p.2)).filter
    fun j => ‖a • (w j.1 + (j.2 : V))‖ ≤ R
/-- the position of a site with motion `X` -/
def nodeSite (a : ℝ) (w : Fin N → V) (X : Fin N × 𝓛 → V) (j : Fin N × 𝓛) : V := a • (w j.1 + (j.2 : V)) + X j
end SGF
end
section
open scoped ContDiff Nat
namespace SGF
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {f g : V → ℝ} {y : V} {n : ℕ} {C C' : ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N149, l. 7536; N221, l. 10307
/-- the derivatives of `f` of order at most `n` are bounded by `C` at `y` -/
def JetLe (n : ℕ) (f : V → W) (y : V) (C : ℝ) : Prop := ∀ j ≤ n, ‖iteratedFDeriv ℝ j f y‖ ≤ C
variable {ι : Type*} {L : Filter ι} {F G : ι → V → ℝ}
-- N149, l. 7536; N221, l. 10307
/-- every derivative tends to zero, uniformly in space -/
def SmallJets (L : Filter ι) (F : ι → V → W) : Prop := ∀ n : ℕ, ∀ δ > 0, ∀ᶠ i in L, ∀ x, JetLe n (F i) x δ
end SGF
end
namespace SGF
variable {ι : Type*} {L : Filter ι} {a : ι → ℝ} {s s' : ℝ} {f g : ι → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `f` is of order at most `exp (-s/a²)`, up to factors of smaller exponential order -/
def Rate (L : Filter ι) (a : ι → ℝ) (s : ℝ) (f : ι → ℝ) : Prop :=
  ∀ s' < s, ∀ᶠ i in L, |f i| ≤ Real.exp (-(s' / a i ^ 2))
end SGF
section
open scoped ContDiff Nat Real
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {𝓛 : Submodule ℤ V} {N : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the heat integral of `h` times a finite array of sites `z` with masses `m` -/
def siteSum (S : Finset (Fin N × 𝓛)) (m : Fin N → ℝ) (z : Fin N × 𝓛 → V) (h : V → ℝ) (y : V) : ℝ :=
  ∑ j ∈ S, m j.1 * h (z j) * gauss (y - z j)
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
/-- the mass of a site with cubature weight `t` at scale `a` -/
def siteMass (𝓛 : Submodule ℤ V) (a t : ℝ) : ℝ := latticeMass 𝓛 a * t
end
section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- half the number of lattice cells per direction at scale `a` -/
def cellSize (Cn B₀ a : ℝ) : ℕ := ⌈Cn * (B₀ / a / a + 1)⌉₊
/-- the period of the array -/
def period (Cn B₀ a : ℝ) : ℝ := 2 * (cellSize Cn B₀ a : ℝ) * a
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {𝓛 : Submodule ℤ V} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛]
variable {κ : Type} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℤ 𝓛) {N : ℕ} {ι : Type*} {L : Filter ι} {a : ι → ℝ} (ha : Tendsto a L (𝓝[>] 0)) {Cn B₀ : ℝ} (hCn : 1 ≤ Cn) (hB : 0 < B₀) {ν : Measure V} [IsFiniteMeasure ν] {K : ℝ} (hν : ν (Metric.closedBall 0 K)ᶜ = 0) {θ : V → ℂ} (hθ : Measurable θ) (hθ1 : ∀ x, ‖θ x‖ ≤ 1) {u : V → ℝ} (hu : ∀ w, (u w : ℂ) = ∫ x, Complex.exp (Complex.I * (⟪x, w⟫ : ℝ)) * θ x ∂ν) {M : ℝ} {w : Fin N → V} {om : Fin N → ℝ} (hcub : IsCubature 𝓛 M w om) {w' : ι → Fin N → V} {X : ι → Fin N × 𝓛 → V} {μ₀ : ι → ℝ} {β : ℝ} (hβ : 0 < β) (hμ₀ : Rate L a β μ₀) (hw' : ∀ᶠ i in L, ∀ k, ‖w' i k - w k‖ ≤ μ₀ i) (hX : ∀ᶠ i in L, ∀ j, ‖X i j‖ ≤ μ₀ i)
/-- the band-limited factor of the array, before the Gaussian convolution -/
def famU (ν : Measure V) (θ : V → ℂ) (Cn B₀ : ℝ) (om : Fin N → ℝ) (ϑ a : ℝ) (w' : Fin N → V) (X : Fin N × 𝓛 → V) :
    V → ℝ :=
  bandU 𝓛 ν (period Cn B₀ a) (nodeShare (κ := κ) (cellSize Cn B₀ a) om) (nodePos b (cellSize Cn B₀ a) a w' X) θ
    (level 𝓛 (period Cn B₀ a) (ϑ / a))
/-- the band-limited factor of the array, after the Gaussian convolution -/
def famH (ν : Measure V) (θ : V → ℂ) (Cn B₀ : ℝ) (om : Fin N → ℝ) (ϑ a : ℝ) (w' : Fin N → V) (X : Fin N × 𝓛 → V) :
    V → ℝ :=
  bandH 𝓛 ν (period Cn B₀ a) (nodeShare (κ := κ) (cellSize Cn B₀ a) om) (nodePos b (cellSize Cn B₀ a) a w' X) θ
    (level 𝓛 (period Cn B₀ a) (ϑ / a))
/-- the heat integral of the retained sites with radius `B₀ / a` -/
def famρ (Cn B₀ : ℝ) (om : Fin N → ℝ) (u : V → ℝ) (a : ℝ) (w' : Fin N → V) (X : Fin N × 𝓛 → V) : V → ℝ :=
  siteSum (retained b (cellSize Cn B₀ a) a (B₀ / a) w') (fun i => siteMass 𝓛 a (om i)) (nodeSite a w' X) u
-- N138, l. 6368; N139, l. 6370; N218, l. 10116
include ha hCn hB hν hθ hθ1 hcub in
theorem analytic_fam {ϑ : ℝ} (hϑ : 0 < ϑ) : ∀ᶠ i in L,
    AnalyticOnNhd ℝ (famU b ν θ Cn B₀ om ϑ (a i) (w' i) (X i)) univ ∧
      AnalyticOnNhd ℝ (famH b ν θ Cn B₀ om ϑ (a i) (w' i) (X i)) univ := by sorry
-- N138, l. 6368
include ha hCn hB hν hθ hθ1 hu hcub hβ hμ₀ hw' hX in
/-- the band-limited factors tend to `u` and `H u` with all derivatives -/
theorem smallJets_fam {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑM : ϑ ^ 2 < M) :
    SmallJets L (fun i y => famU b ν θ Cn B₀ om ϑ (a i) (w' i) (X i) y - u y) ∧
      SmallJets L (fun i y => famH b ν θ Cn B₀ om ϑ (a i) (w' i) (X i) y - heat 1 u y) := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {𝓛 : Submodule ℤ V} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] {κ : Type} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℤ 𝓛) {N : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the geometric facts of `exists_scale` for one array of scale `a` -/
def ScaleOK (Cn B₀ Cc a r : ℝ) (w : Fin N → V) (X : Fin N × 𝓛 → V) : Prop :=
  (∀ j, j ∈ retained b (cellSize Cn B₀ a) a (B₀ / a) w ↔ ‖a • (w j.1 + (j.2 : V))‖ ≤ B₀ / a) ∧
  (∀ (p : Fin N × (κ → Fin (2 * cellSize Cn B₀ a))) (l : 𝓛),
    ¬ (l = 0 ∧ (p.1, cellPt b (cellSize Cn B₀ a) p.2) ∈ retained b (cellSize Cn B₀ a) a (B₀ / a) w) →
      B₀ / a ≤ ‖nodePos b (cellSize Cn B₀ a) a w X p + period Cn B₀ a • (l : V)‖) ∧
  ∀ (i : Fin N) (y : V), ∃ x : 𝓛, (i, x) ∈ retained b (cellSize Cn B₀ a) a (B₀ / a) w ∧
    ‖nodeSite a w X (i, x) - y‖ ≤ max (‖y‖ - B₀ / a) 0 + 2 * (a * Cc) + r
variable {ι : Type*} {L : Filter ι} {a : ι → ℝ} {u : V → ℝ} {w : Fin N → V} {w' : ι → Fin N → V} {X : ι → Fin N × 𝓛 → V}
-- N139, l. 6370
/-- the retained sites against the band-limited array -/
theorem exists_band_sub_ρ_le (n : ℕ) (ha : Tendsto a L (𝓝[>] 0)) {Cn B₀ Cc : ℝ} (hCn : 1 ≤ Cn) (hB : 0 < B₀)
    {ν : Measure V} [IsFiniteMeasure ν] {K : ℝ} (hν : ν (Metric.closedBall 0 K)ᶜ = 0) (hK : 0 ≤ K) {θ : V → ℂ}
    (hθ : Measurable θ) (hθ1 : ∀ x, ‖θ x‖ ≤ 1)
    (hu : ∀ w, (u w : ℂ) = ∫ x, Complex.exp (Complex.I * (⟪x, w⟫ : ℝ)) * θ x ∂ν) {U : ℝ} (hU : ∀ w, |u w| ≤ U)
    {om : Fin N → ℝ} (hom : ∀ i, 0 < om i) (hom1 : ∑ i, om i = 1) {r : ι → ℝ}
    (hsc : ∀ᶠ i in L, ScaleOK b Cn B₀ Cc (a i) (r i) (w' i) (X i)) {ϑ : ℝ} (hϑ : 0 < ϑ) {γ : ℝ} (hγ : γ ^ 2 < 1)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) {s : ℝ} (hs1 : s ≤ γ ^ 2 * ϑ ^ 2 / 2) (hs2 : s ≤ Δ ^ 2 / 8) :
    ∃ e : ι → ℝ, Rate L a s e ∧ ∀ᶠ i in L, ∀ y : V, ‖y‖ + Δ / a i ≤ B₀ / a i →
      JetLe n (fun y => famH b ν θ Cn B₀ om ϑ (a i) (w' i) (X i) y - famρ b Cn B₀ om u (a i) (w' i) (X i) y) y (e i) := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {𝓛 : Submodule ℤ V} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] {κ : Type} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℤ 𝓛) {N : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the correction of the array with the frequencies `|k| ≤ δ/a` and the polynomial `P (A⁻¹ y / a)` -/
def famCorr (ν : Measure V) (θ : V → ℂ) (Cn B₀ : ℝ) (om : Fin N → ℝ) (δ : ℝ) (Ai : V →L[ℝ] V) (F : Finset V) (c : V → ℂ)
    (a : ℝ) (w' : Fin N → V) (X : Fin N × 𝓛 → V) : V → ℝ :=
  bandCorr 𝓛 ν (period Cn B₀ a) (nodeShare (κ := κ) (cellSize Cn B₀ a) om) (nodePos b (cellSize Cn B₀ a) a w' X) θ
    (level 𝓛 (period Cn B₀ a) (δ / a)) F c fun l => a⁻¹ • Ai l
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N140, l. 6464
/-- the factor `c` of the target: the band-limited array times `u`, plus the correction -/
def famC (ν : Measure V) (θ : V → ℂ) (Cn B₀ : ℝ) (om : Fin N → ℝ) (ϑ δ : ℝ) (Ai : V →L[ℝ] V) (F : Finset V)
    (c : V → ℂ) (l a : ℝ) (w' : Fin N → V) (X : Fin N × 𝓛 → V) (y : V) : ℝ :=
  famU b ν θ Cn B₀ om ϑ a w' X y + l * famCorr b ν θ Cn B₀ om δ Ai F c a w' X y
end
end SGF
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
namespace SGF
variable {d : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `w = D⁻¹ z` at complex points, for `D = diag √(ε α_i)` -/
def coordC (ε : Coeff) (α : Fin d → ℝ) (z : CE d) : CE d := WithLp.toLp 2 fun i => z i / ((√(ε.1 * α i) : ℝ) : ℂ)
/-- the extension of the background density without its constant: `e^{-∑ λ_i z_i²/2} 𝒰(D⁻¹z) ℋ(A D⁻¹z)` -/
def backgroundC (ε : Coeff) (lam α : Fin d → ℝ) (𝒰 ℋ : CE d → ℂ) (z : CE d) : ℂ :=
  Complex.exp (-(∑ i, (lam i : ℂ) * z i ^ 2) / 2) * (𝒰 (coordC ε α z) * ℋ (scaleC α (coordC ε α z)))
-- N153, l. 7825
/-- **Proposition 5.5 with convergence on complex boxes**. One family with the conclusions of Proposition 5.5; `g a` is the
density of `p a`, `c` the constant of the density of `b`, and `𝒰`, `ℋ` are the entire extensions of `u` and `H u`. -/
theorem background_complex [NeZero d] (ε : Coeff) {lam α : Fin d → ℝ} (hα : ∀ i, 0 < α i ∧ α i < 1)
    (hlam : ∀ i, ε.1 * lam i = (1 - α i ^ 2) / α i) {u : E d → ℝ} (hu : IsFactor u) {b : PTwo (E d)}
    (hb : IsBackground ε lam α u b) (𝓛 : Submodule ℤ (E d)) [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛]
    {M n₀ : ℝ} {J : ℕ} (hcub : HasInterpolatedCubature 𝓛 M n₀ J False)
    (hrange : ∀ i, n₀ / α i ^ 2 < M) :
    ∃ (p s : ℝ → PTwo (E d)) (v g : ℝ → E d → ℝ) (c : ℝ),
      ((∀ᶠ a in 𝓝[>] 0, ¬ IsGaussian (p a).meas ∧
        HasAnalyticDensity (p a).meas ∧ HasStrictEquilibrium ε (p a) (s a) ∧ HasLogRatio (p a) b (v a)) ∧
      (∀ j : ℕ, ∀ δ > 0, ∀ᶠ a in 𝓝[>] 0, ∀ x, ‖iteratedFDeriv ℝ j (v a) x‖ ≤ δ) ∧
      Tendsto s (𝓝[>] 0) (𝓝 b)) ∧
      (∀ᶠ a in 𝓝[>] 0, AnalyticOnNhd ℝ (g a) univ ∧ (∀ x, 0 < g a x) ∧
        (p a).meas = volume.withDensity fun x => ENNReal.ofReal (g a x)) ∧
      ∀ 𝒰 ℋ : CE d → ℂ, Differentiable ℂ 𝒰 → Differentiable ℂ ℋ → (∀ w : E d, 𝒰 (toC w) = (u w : ℝ)) →
        (∀ w : E d, ℋ (toC w) = (heat 1 u w : ℝ)) →
        (∃ gb : E d → ℝ, (∀ x, 0 < gb x) ∧ (b.meas = volume.withDensity fun x => ENNReal.ofReal (gb x)) ∧
          ∀ x, (gb x : ℂ) = c * backgroundC ε lam α 𝒰 ℋ (toC x)) ∧
        ∀ K : Set (CE d), IsCompact K → (∀ z ∈ K, ℋ (scaleC α (coordC ε α z)) ≠ 0) → ∀ δ > 0, ∀ᶠ a in 𝓝[>] 0,
          ∃ (W : Set (CE d)) (F : CE d → ℂ), IsOpen W ∧ K ⊆ W ∧ DifferentiableOn ℂ F W ∧
            (∀ x : E d, F (toC x) = (g a x : ℝ)) ∧ ∀ z ∈ K, ‖F z - c * backgroundC ε lam α 𝒰 ℋ z‖ ≤ δ := by sorry
end SGF
namespace SGF.Strip
variable {d : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the real part -/
def reC : CE d →L[ℝ] E d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i => Complex.reCLM ∘L (EuclideanSpace.proj i : CE d →L[ℂ] ℂ).restrictScalars ℝ
/-- the imaginary part -/
def imC : CE d →L[ℝ] E d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i => Complex.imCLM ∘L (EuclideanSpace.proj i : CE d →L[ℂ] ℂ).restrictScalars ℝ
/-- the set `{x + iθ : x ∈ Q, |θ| ≤ ϱ}`; for `Q = {|x|_∞ ≤ j}` it is the box `D_j(ϱ)` of the text -/
def strip (Q : Set (E d)) (ϱ : ℝ) : Set (CE d) := {z | reC z ∈ Q ∧ ‖imC z‖ ≤ ϱ}
end SGF.Strip
end
section
open SGF.Strip
open scoped ContDiff
namespace SGF.OneTarget
variable {d : ℕ} {ε : Coeff} {m L lam α s : ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the box `D_j(ϱ)` of l. 7708–7711 -/
def box (d : ℕ) (j ϱ : ℝ) : Set (CE d) := {z | (∀ i, |(z i).re| ≤ j) ∧ √(∑ i, (z i).im ^ 2) ≤ ϱ}
/-- `g` extends holomorphically past `K`, with extension `F` -/
def ExtendsPast (g : E d → ℝ) (K : Set (CE d)) (F : CE d → ℂ) : Prop := ∃ W, IsOpen W ∧ K ⊆ W ∧ DifferentiableOn ℂ F W ∧ ∀ x, toC x ∈ W → F (toC x) = (g x : ℝ)
/-- `g` is the positive density of `p` -/
def IsDens (p : PTwo (E d)) (g : E d → ℝ) : Prop := (∀ x, 0 < g x) ∧ p.meas = volume.withDensity fun x => ENNReal.ofReal (g x)
/-- the real points of a box -/
def cube (d : ℕ) (j : ℝ) : Set (E d) := {x | ∀ i, |x i| ≤ j}
-- N153, l. 7825
/-- **l. 7825–7826, 7866–7867**: `p_a → b_u` uniformly on the box `D_j(ϱ)`, `ϱ < ε√m`, and `p_a` extends past it -/
theorem background_box [NeZero d] (hm : 0 < m) (hα : 0 < α) (hα1 : α < 1) (h : ε.1 * lam = (1 - α ^ 2) / α) {u : E d → ℝ} (hu : IsFactor u) {b : PTwo (E d)}
    (hb : IsBackground ε (fun _ => lam) (fun _ => α) u b) (hbm : IsStronglyLogConcave m b) (𝓛 : Submodule ℤ (E d)) [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛]
    {M n₀ : ℝ} {J : ℕ} (hcub : HasInterpolatedCubature 𝓛 M n₀ J False) (hrange : n₀ / α ^ 2 < M) :
    ∃ (p s : ℝ → PTwo (E d)) (v g : ℝ → E d → ℝ) (gb : E d → ℝ) (Fb : CE d → ℂ), IsDens b gb ∧ Differentiable ℂ Fb ∧ (∀ x, Fb (toC x) = (gb x : ℝ)) ∧
      (∀ᶠ a in 𝓝[>] 0, ¬ IsGaussian (p a).meas ∧ HasAnalyticDensity (p a).meas ∧ HasStrictEquilibrium ε (p a) (s a) ∧ HasLogRatio (p a) b (v a) ∧ IsDens (p a) (g a)) ∧
      (∀ k : ℕ, ∀ δ > 0, ∀ᶠ a in 𝓝[>] 0, ∀ x, ‖iteratedFDeriv ℝ k (v a) x‖ ≤ δ) ∧ Tendsto p (𝓝[>] 0) (𝓝 b) ∧ Tendsto s (𝓝[>] 0) (𝓝 b) ∧
      ∀ j ϱ : ℝ, ϱ < ε.1 * √m → ∀ δ > 0, ∀ᶠ a in 𝓝[>] 0, ∃ F : CE d → ℂ, ExtendsPast (g a) (box d j ϱ) F ∧ ∀ z ∈ box d j ϱ, ‖F z - Fb z‖ ≤ δ := by sorry
end SGF.OneTarget
end
section
open scoped ContDiff
namespace SGF.Arr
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
end SGF.Arr
namespace SGF.Cut
open SGF.Arr
variable {d N : ℕ}
/-- the sites `a (w_k + m)` for the displaced nodes `w` -/
def pos (𝓛 : Submodule ℤ (E d)) (w : Fin N → E d) (a : ℝ) (j : Fin N × 𝓛) : E d := a • (w j.1 + (j.2 : E d))
end SGF.Cut
namespace SGF.Arr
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
/-- `T_a μ_X` -/
def Tμ (a : ℝ) (X : Fin N × D.𝓛 → E d) (y : E d) : ℝ := D.S a X fun z => ker ϑ a (y - z)
end
end Data
/-- the array, the cubature and the two symbols as in the preceding statements -/
structure Full (D : Data d N) (ϑ χ : E d → ℝ) : Prop where
  ok : D.OK
  dim : 0 < d
  symϑ : IsSymbol ϑ D.θ₁ D.θ₂
  symχ : IsSymbol χ (D.δ / 2) D.δ
end SGF.Arr
end
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N153, l. 7825
/-- **l. 7827–7829**: before the motions the nonconstant frequencies retained by `T_a` have coefficients `O(t)` -/
theorem retained_coefficients (hD : D.OK) : ∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ l ∈ frequencies D.𝓛, l ≠ 0 → ‖l‖ ≤ D.θ₂ →
    ‖∑ k, (D.om k : ℂ) * Complex.exp (-(Complex.I * (⟪l, D.wt t k⟫ : ℝ)))‖ ≤ C * t := by sorry
-- N153, l. 7825
/-- **l. 7829–7836**: the change of the Fourier transform by the independent motions -/
theorem motion_transform (hD : D.OK) : ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ ξ : E d,
    ‖∑' j : D.ret a, (D.mass a j.1 : ℂ) * (Complex.exp (-(Complex.I * (⟪ξ, D.pos a X j.1⟫ : ℝ))) - Complex.exp (-(Complex.I * (⟪ξ, D.pos0 a j.1⟫ : ℝ))))‖ ≤
        ‖ξ‖ * D.r a * ∑' j : D.ret a, D.mass a j.1 ∧
      ‖ξ‖ * D.r a * ∑' j : D.ret a, D.mass a j.1 ≤ C * ‖ξ‖ * D.r a * (D.R a + 1) ^ d := by sorry
end SGF.Arr
section
open scoped ContDiff
namespace SGF.Arr
section
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}
-- N138, l. 6368; N142, l. 6605
/-- **l. 6328–6331** -/
theorem parameter_limits (hD : D.OK) : (∀ a : ℝ, 0 < a → D.l a * Real.exp (D.us ^ 2 / (2 * a ^ 2)) * (D.t a)⁻¹ ^ D.J = D.t a ^ (D.B - D.J) ∧
      D.r a / a * (D.t a)⁻¹ ^ D.J = D.t a ^ (D.L₁ - D.J) / a) ∧
    Tendsto (fun a => D.t a ^ (D.B - D.J)) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (fun a => D.t a ^ (D.L₁ - D.J) / a) (𝓝[>] 0) (𝓝 0) := by sorry
-- N138, l. 6368
/-- **l. 6335–6352**: for all small `a` the sites are distinct, a cube of side `a` carries mass at most `C a^d`, and every point of the box is within
`C a` of a retained site; uniformly in the motions -/
theorem array_geometry (hD : D.OK) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → Function.Injective (D.pos a X) ∧
    (∀ y : E d, {j | ∀ i, y i ≤ D.pos a X j i ∧ D.pos a X j i < y i + a}.Finite ∧
      ∑ᶠ j ∈ {j | ∀ i, y i ≤ D.pos a X j i ∧ D.pos a X j i < y i + a}, D.mass a j ≤ C * a ^ d) ∧
    ∀ y : E d, (∀ i, |y i| ≤ D.R a) → ∃ j ∈ D.ret a, ‖D.pos a X j - y‖ ≤ C * a := by sorry
-- N138, l. 6368
/-- **l. 6357–6365, (eq:low)** -/
theorem low_frequency (hD : D.OK) (hϑ : IsSymbol ϑ D.θ₁ D.θ₂) (j : ℕ) : ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ i ≤ j, ∀ y,
    ‖iteratedFDeriv ℝ i (fun y => D.Tμ ϑ a X y - 1) y‖ ≤ C * (a⁻¹ ^ j * D.t a + a⁻¹ ^ (j + 1) * D.r a) := by sorry
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N138, l. 6368
/-- **l. 6373–6381**: before the motions the Fourier coefficient at `l/a` is the displaced cubature sum; the displaced sums differ from the
original coefficients by `O(|l| t)`, and the latter vanish for the finitely many `l ≠ 0` with `|l| ≤ θ₂` -/
theorem array_coefficients (hD : D.OK) (hϑ : IsSymbol ϑ D.θ₁ D.θ₂) :
    (∀ a : ℝ, 0 < a → ∀ y, (D.Tμ ϑ a 0 y : ℂ) = ∑' l : frequencies D.𝓛, (ϑ l.1 : ℂ) *
        (∑ k, (D.om k : ℂ) * Complex.exp (-(Complex.I * (⟪l.1, D.wt (D.t a) k⟫ : ℝ)))) * Complex.exp (Complex.I * (⟪a⁻¹ • l.1, y⟫ : ℝ))) ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ l : E d, ‖∑ k, (D.om k : ℂ) * Complex.exp (-(Complex.I * (⟪l, D.wt t k⟫ : ℝ))) -
        ∑ k, (D.om k : ℂ) * Complex.exp (-(Complex.I * (⟪l, D.w k⟫ : ℝ)))‖ ≤ ‖l‖ * (D.C * t)) ∧
      {l ∈ frequencies D.𝓛 | ‖l‖ ≤ D.θ₂}.Finite ∧
      ∀ l ∈ frequencies D.𝓛, l ≠ 0 → ‖l‖ ≤ D.θ₂ → ∑ k, (D.om k : ℂ) * Complex.exp (-(Complex.I * (⟪l, D.w k⟫ : ℝ))) = 0 := by sorry
-- N138, l. 6368
/-- **l. 6388–6399**: the effect of the motions, by the mean value theorem on the kernel; the integral of the supremum of the
kernel, and then the bound of (eq:low) -/
theorem motion_effect (hD : D.OK) (hϑ : IsSymbol ϑ D.θ₁ D.θ₂) (j : ℕ) : ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ y,
    ‖iteratedFDeriv ℝ j (fun y => D.Tμ ϑ a X y - D.Tμ ϑ a 0 y) y‖ ≤
        D.r a * D.S a 0 (fun z => ⨆ e : Metric.closedBall (0 : E d) (D.r a), ‖iteratedFDeriv ℝ (j + 1) (ker ϑ a) (y - z + e.1)‖) ∧
      D.r a * D.S a 0 (fun z => ⨆ e : Metric.closedBall (0 : E d) (D.r a), ‖iteratedFDeriv ℝ (j + 1) (ker ϑ a) (y - z + e.1)‖) ≤
        C * D.r a * a⁻¹ ^ (j + 1) := by sorry
end
section
variable {d N : ℕ} {D : Data d N}
-- N143, l. 6632
theorem ratio_bound_tendsto (hD : D.OK) (k : ℕ) : Tendsto (fun a => D.R a ^ k * D.l a * (D.t a)⁻¹ ^ D.J) (𝓝[>] 0) (𝓝 0) := by sorry
end
section
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}
-- N143, l. 6632
/-- **l. 6664–6667**: `ρ_X` is the restriction of an entire function -/
theorem array_entire (hF : Full D ϑ χ) : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X →
    ∃ Φ : (Fin d → ℂ) → ℂ, Differentiable ℂ Φ ∧ ∀ y : E d, Φ (fun i => (y i : ℂ)) = D.ρ a X y := by sorry
end
section
variable {d N : ℕ} {D : Data d N}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N140, l. 6464
/-- **N140, l. 6446–6453**: the total variation of `μ_X - μ⁰` and of `u(μ_X - μ⁰)`, tested with functions bounded by one; the sum is that of the
differences, and only the retained points contribute -/
theorem motion_total_variation (hD : D.OK) : ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ (U : ℝ), (∀ w, |D.u w| ≤ U) →
    ∀ f₁ f₂ : E d → ℝ, (∀ w, |f₁ w| ≤ 1) → (∀ w, |f₂ w| ≤ 1) →
      ∑' j, D.mass a j * (f₁ (D.pos a X j) - f₁ (D.pos a 0 j)) = D.SR a X f₁ - D.SR a 0 f₁ ∧
      (D.SR a X f₁ - D.SR a 0 f₁) + (D.SR a X (fun w => D.u w * f₂ w) - D.SR a 0 (fun w => D.u w * f₂ w)) ≤ 2 * (1 + U) * D.SR a 0 (fun _ => 1) ∧
      D.SR a 0 (fun _ => 1) ≤ C * (D.R a + 1) ^ d := by sorry
end
end SGF.Arr
end
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N}
-- N141, l. 6560
/-- **l. 6571–6577** -/
theorem residual_exponents (hD : D.OK) : 0 < (D.θ₀ ^ 2 - D.us ^ 2) / 2 - (D.B + 2 * D.L₁) * D.b ∧ 0 < D.δ ^ 2 / 16 - (D.J + 2 * D.L₁) * D.b ∧
    ∀ a : ℝ, 0 < a → Real.exp (-(D.θ₀ ^ 2 / (2 * a ^ 2))) =
        D.l a * D.r a ^ 2 * Real.exp (-(((D.θ₀ ^ 2 - D.us ^ 2) / 2 - (D.B + 2 * D.L₁) * D.b) / a ^ 2)) ∧
      D.l a * (D.t a)⁻¹ ^ D.J * Real.exp (-(D.δ ^ 2 / (16 * a ^ 2))) =
        D.l a * D.r a ^ 2 * Real.exp (-((D.δ ^ 2 / 16 - (D.J + 2 * D.L₁) * D.b) / a ^ 2)) := by sorry
end SGF.Arr
section
open scoped ContDiff
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}
-- N142, l. 6605
/-- **l. 6580–6585** -/
theorem hessian_variation (hF : Full D ϑ χ) : ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ j : Fin N × D.𝓛, ∀ z : E d, ‖z - D.pos0 a j‖ ≤ 2 * D.r a →
    ‖iteratedFDeriv ℝ 2 (D.P (D.t a)) (a⁻¹ • z) - iteratedFDeriv ℝ 2 (D.P (D.t a)) (a⁻¹ • D.pos0 a j)‖ ≤ C * (D.t a)⁻¹ ^ D.J * (D.r a / a) := by sorry
end SGF.Arr
end

end

end
