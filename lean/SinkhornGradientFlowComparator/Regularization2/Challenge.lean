module

public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Stability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry
public import Mathlib
public import TauCeti.Statistics.ExponentialFamily.Basic

/-!
# Dependence of the Sinkhorn gradient flow on the regularization parameter, part 2 of 5

Statements from M. Rosenzweig, *Convergence and nonconvergence of the Wasserstein gradient flow of the Sinkhorn
divergence*, manuscript dated December 26, 2026. Lemma 8.3: Strict finite equilibria with sites separated on the
scale sqrt(eps/log(1/eps)) for targets close to a given one.

It also states 42 further claims of the text, the proofs and the appendices (l. 2316 to 10429 of the manuscript), for
example: decreasing eps can increase S_eps(q,p): for q a point mass the cross cost does not depend on eps, while
C_eps(p,p) increases with eps for nondegenerate p; dissipation inequality with jumps; self factor and midpoint law;
self midpoint entropy bound (eps^2/16) I(r_q); an entropy bound: the averaged entropy of the cross rows relative to
the self rows of p is at most 2 eps I(p).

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
/-- `C_ε(q,ν)` -/
def entropicCost (ε : Coeff) (q ν : PTwo V) : ℝ :=
  (entropicTransportCost halfSqCost (Coeff.nn ε) q.meas ν.meas).toReal
/-- `S_ε(q,p)` -/
def sinkhornDiv (ε : Coeff) (q p : PTwo V) : ℝ :=
  entropicCost ε q p - entropicCost ε q q / 2 - entropicCost ε p p / 2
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
/-- `∫ exp(a|x|²) dq < ∞` for some `a > 0` -/
def HasGaussianMoment (q : Measure V) : Prop := ∃ a > 0, Integrable (fun x => Real.exp (a * ‖x‖ ^ 2)) q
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
/-- the variance `∫ |x - mean|² dq` -/
def totalVar (q : PTwo V) : ℝ := ∫ x, ‖x - ∫ y, y ∂q.meas‖ ^ 2 ∂q.meas
/-- `‖φ‖_∞ + Lip φ ≤ 1` -/
def IsTest (φ : V → ℝ) : Prop := ∃ a b : ℝ≥0, a + b ≤ 1 ∧ (∀ x, |φ x| ≤ a) ∧ LipschitzWith b φ
end
/-- the Euclidean space `ℝ^d` -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `σ_q = e^{(|x|²/2 - f)/ε} q`, with `f` the symmetric self potential -/
def selfFactor (ε : Coeff) (q : PTwo V) (f : V → ℝ) : Measure V :=
  q.meas.withDensity fun x => ENNReal.ofReal (Real.exp ((‖x‖ ^ 2 / 2 - f x) / ε.1))
/-- `A(q,ν)` of (s2:payoff) -/
def payoff (ε : Coeff) (q ν : PTwo V) : ℝ :=
  (∫ x, ‖x‖ ^ 2 ∂q.meas) / 2 + (∫ x, ‖x‖ ^ 2 ∂ν.meas) / 2 - entropicCost ε q ν
end
end SGF
end
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N007, l. 737
theorem existsUnique_optimalPlan (ε : Coeff) (q ν : PTwo V) : ∃! π, IsOptimalPlan ε q ν π := by sorry
/-- the optimal plan `π_{q,ν}` of the entropic problem: the unique minimizer given by `existsUnique_optimalPlan` -/
def optimalPlan (ε : Coeff) (q ν : PTwo V) : Measure (V × V) :=
  (existsUnique_optimalPlan ε q ν).choose
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- existence statement behind a definition
theorem existsUnique_conditionalMean (ε : Coeff) (q ν : PTwo V) :
    ∃! B, IsConditionalMean ε q ν B := by sorry
/-- the conditional mean `B_{q,ν}(x) = E[Y | X = x]` for the optimal plan of `q` and `ν`: the unique function given by `existsUnique_conditionalMean` -/
def condMean (ε : Coeff) (q ν : PTwo V) : V → V := (existsUnique_conditionalMean ε q ν).choose
/-- `V_{q,p} = B_{q,p} - B_{q,q}` -/
def velocity (ε : Coeff) (q p : PTwo V) (x : V) : V := condMean ε q p x - condMean ε q q x
/-- `s` is stationary: the velocity `V_{s,p}` vanishes on the support of `s` -/
def IsStationary (ε : Coeff) (s p : PTwo V) : Prop := ∀ x ∈ s.meas.support, velocity ε s p x = 0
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
-- N021, l. 1132
/-- (s2:W) -/
def stationaryAbove (ε : Coeff) (p : PTwo V) : Set (PTwo V) := {s | IsStationary ε s p ∧ totalVar p ≤ totalVar s}
end SGF
end
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q ν : PTwo V} {f g : V → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
theorem measurable_rowLaw (ε : Coeff) (ν : PTwo V) (hg : Measurable g) : Measurable (rowLaw ε ν g) := by sorry
/-- the conditional laws as a kernel -/
def rowKernel (ε : Coeff) (ν : PTwo V) (hg : Measurable g) : Kernel V V := ⟨rowLaw ε ν g, measurable_rowLaw ε ν hg⟩
end
section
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
end
end SGF
section
open scoped ContDiff
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `q_k^{N,M}` from the first `N` initial and the first `M` target samples -/
def particleLaw {Ω : Type*} (ε : Coeff) (h : ℕ → ℝ) (ξ ζ : ℕ → Ω → V) (N M : ℕ) [NeZero N] [NeZero M] (k : ℕ) (w : Ω) : PTwo V :=
  iterate ε (empirical fun j : Fin M => ζ j w) h (empirical fun i : Fin N => ξ i w) k
end SGF
end
section
open Real
namespace SGF.Smoothing
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the Fourier profile `(1-r)³(1+3r)` on `[0,1]` -/
def prof (r : ℝ) : ℝ := 1 - 6 * r ^ 2 + 8 * r ^ 3 - 3 * r ^ 4
/-- `k_b(x) = ∫₀¹ (1-r)³(1+3r) e^{b r²/2} cos(x r) dr` -/
def kern (b x : ℝ) : ℝ := ∫ r in (0 : ℝ)..1, prof r * exp (b * r ^ 2 / 2) * cos (x * r)
end SGF.Smoothing
end
section
open Real
open scoped MatrixOrder
namespace SGF
namespace Smoothing
variable {d : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the normalizing mass of `j` -/
def mass : ℝ := ∫ x, kern 0 x
/-- the rescaled one-dimensional kernel `a⁻¹ k_b(t/a) / mass` -/
def k1 (a b t : ℝ) : ℝ := a⁻¹ * (kern b (t / a) / mass)
/-- the product kernel on `ℝ^d` -/
def kd (a b : ℝ) (x : E d) : ℝ := ∏ i, k1 a b (x i)
/-- the Gaussian with covariance `ε I` -/
abbrev gam (d : ℕ) (ε : ℝ≥0) : Measure (E d) := multivariateGaussian 0 ((ε : ℝ) • 1)
-- N213, l. 9913
/-- `H_ε K_a = J_a` -/
lemma integral_kd_gam {a : ℝ} (ha : 0 < a) {ε b : ℝ≥0} (hb : (b : ℝ) = ε / a ^ 2) (x : E d) :
    ∫ z, kd a b (x - z) ∂(gam d ε) = kd a 0 x := by sorry
-- N213, l. 9913
/-- `H_ε |K_a| ≤ K J_a` and `|K_a| ≤ K J_a` -/
lemma exists_kd_bounds : ∃ C : ℝ, 1 ≤ C ∧ ∀ (d : ℕ) (a : ℝ), 0 < a → ∀ ε b : ℝ≥0,
    (b : ℝ) = ε / a ^ 2 → ∀ x : E d,
    |kd a b x| ≤ (C * exp (6 * b)) ^ d * kd a 0 x ∧
    ∫ z, |kd a b (x - z)| ∂(gam d ε) ≤ (C * exp (6 * b)) ^ d * kd a 0 x := by sorry
end Smoothing
end SGF
end
section
open scoped ContDiff
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
theorem isCoupling_optimalPlan (ε : Coeff) (q ν : PTwo V) : IsCoupling (optimalPlan ε q ν) q.meas ν.meas := by sorry
instance (ε : Coeff) (q ν : PTwo V) : IsProbabilityMeasure (optimalPlan ε q ν) :=
  (isCoupling_optimalPlan ε q ν).isProbabilityMeasure
end SGF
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
section
open scoped ContDiff
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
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
/-- the conclusion of Theorem 2.11 with initial law `γ` and gap `κ` -/
def GaussianStartFailure {d : ℕ} (ε : Coeff) (δ κ : ℝ) (γ : PTwo (E d)) : Prop :=
  ∃ (p : PTwo (E d)) (U φ : E d → ℝ) (h₀ m : ℝ), HasPotential p U ∧ AnalyticOnNhd ℝ U univ ∧
    ∫ x, x ∂p.meas = 0 ∧ IsTest φ ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ 0 < m ∧ HessianGE m U ∧
    HessianLE ((1 + δ) * m) U ∧
    ∃ 𝒱 𝒰 : Set (PTwo (E d)), IsOpen 𝒱 ∧ γ ∈ 𝒱 ∧ IsOpen 𝒰 ∧ p ∈ 𝒰 ∧
      ∀ q₀ ∈ 𝒱, ∀ p' ∈ 𝒰 ∩ targetClass ⊤ m ((1 + δ) * m),
        (∀ q, IsFlow (fun _ => ε) p' q → q 0 = q₀ → ∀ t ≥ 0, κ ≤ gap φ (q t) p') ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (ξ ζ : ℕ → Ω → E d), IsSampling P q₀ p' ξ ζ → ∀ᵐ w ∂P, ∃ n₀ : ℕ,
          ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M → ∀ h : ℕ → ℝ,
          (∀ j, 0 < h j ∧ h j ≤ h₀) → ∀ k, κ ≤ gap φ (particleLaw ε h ξ ζ N M k w) p'
/-- `v` is bounded below by a positive constant and `v - 1` is Schwartz with compact Fourier support -/
def IsBandLimitedFactor {d : ℕ} (v : E d → ℝ) : Prop :=
  (∃ c > 0, ∀ x, c ≤ v x) ∧ ∃ (g : SchwartzMap (E d) ℂ) (R : ℝ), (∀ x, (v x : ℂ) = 1 + g x) ∧
    ∀ ξ, R < ‖ξ‖ → FourierTransform.fourier (g : E d → ℂ) ξ = 0
-- N215, l. 9994
/-- the density (sh:background) with precision `lam`, `1 - α² = ε lam α` -/
def IsScaledBackground {d : ℕ} (ε : Coeff) (lam α : ℝ) (v : E d → ℝ) (b : PTwo (E d)) : Prop :=
  b.meas = (multivariateGaussian 0 (lam⁻¹ • 1)).tilted fun y => Real.log (v y * heat (α * ε.1) v (α • y))
end SGF
end
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q : PTwo V}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the law of `((X, X'), G)`: the self plan times an independent standard Gaussian -/
def midSpace (ε : Coeff) (q : PTwo V) : Measure ((V × V) × V) := (optimalPlan ε q q).prod (stdGaussian V)
@[fun_prop]
theorem measurable_smoothMidpoint (ε : Coeff) : Measurable (smoothMidpoint ε : (V × V) × V → V) := by sorry
instance (ε : Coeff) (q : PTwo V) : IsProbabilityMeasure (midSpace ε q) := by unfold midSpace; infer_instance
end SGF
section
open scoped ContDiff
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q p : PTwo V} {f g : V → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `ζ(y) = ε log L(y)`, `L(y) = ∫ e^{(x·y - θ(x))/ε} dq(x)` -/
def rightPot (ε : Coeff) (q : PTwo V) (f : V → ℝ) (y : V) : ℝ :=
  ε.1 * Real.log (∫ x, Real.exp ((⟪y, x⟫ - f x) / ε.1) ∂q.meas)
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
open scoped ContDiff
namespace SGF.Dense
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `U'` is within `δ` of `U` on the ball of radius `R` through order `k` -/
def Near (R δ : ℝ) (k : ℕ) (U' U : V → ℝ) : Prop := ∀ i ≤ k, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ i U' x - iteratedFDeriv ℝ i U x‖ ≤ δ
end SGF.Dense
end
section
open scoped ContDiff Nat Real
namespace SGF
-- N218, l. 10116
/-- the heat integral of a weight that is small in a ball and controlled outside, uniformly in the contraction -/
theorem exists_exterior_unif (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (n : ℕ) : ∃ B > 0, ∀ a : ℝ, 0 ≤ a → a < 1 → ∀ (χ : V → ℝ), Measurable χ →
    ∀ (b₁ b₂ R δ : ℝ), 0 ≤ b₁ → 0 ≤ b₂ → 4 ≤ δ → (∀ w, ‖w‖ ≤ R → |χ w| ≤ b₁) →
      (∀ w, R < ‖w‖ → |χ w| ≤ b₂ * Real.exp ((max (a * ‖w‖ - R) 0 + 1) ^ 2 / 2)) → ∀ y : V, ‖y‖ + δ ≤ R →
        ‖iteratedFDeriv ℝ n (gconv (volume : Measure V) (fun w => w) χ) y‖ ≤ B * (b₁ + b₂ * Real.exp (-(δ ^ 2 / 8))) := by sorry
end SGF
end
section
open scoped ContDiff Real FourierTransform
namespace SGF
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `u` is the Fourier integral of the phase `θ` against the finite measure `ν` in the ball of radius `K` -/
structure FactorRep {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] (ν : Measure V)
    (θ : V → ℂ) (K : ℝ) (u : V → ℝ) : Prop where
  finite : IsFiniteMeasure ν
  meas : Measurable θ
  phase : ∀ x, ‖θ x‖ ≤ 1
  K_nonneg : 0 ≤ K
  band : ν (Metric.closedBall 0 K)ᶜ = 0
  fourier : ∀ w, (u w : ℂ) = ∫ x, Complex.exp (Complex.I * (⟪x, w⟫ : ℝ)) * θ x ∂ν
-- N217, l. 10100
/-- the factor of Lemma 8.3 is a Fourier integral -/
theorem IsBandLimitedFactor.exists_rep {d : ℕ} [NeZero d] {v : E d → ℝ} (hv : IsBandLimitedFactor v) :
    ∃ (ν : Measure (E d)) (θ : E d → ℂ) (K : ℝ), FactorRep ν θ K v := by sorry
end SGF
end
section
open scoped ContDiff
namespace SGF
-- N222, l. 10390
theorem mesh_linear {d : ℕ} (hd : 3 ≤ d) : ∃ cd > 0, ∃ CK > 0, ∀ L : ℝ, 1 < L → ∀ k : ℕ, 1 ≤ k →
    ∀ v : E d → ℝ, IsBandLimitedFactor v → ∀ δ > 0, ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ (ε : Coeff) (α : ℝ) (b : PTwo (E d)),
      ε.1 = e → 0 < α → α < 1 → 1 - α ^ 2 = e * ((1 + L) / 2) * α → IsScaledBackground ε ((1 + L) / 2) α v b →
      ∃ (p s : PTwo (E d)) (n : ℕ) (x : Fin n → E d) (a : Fin n → ℝ) (κ : ℝ) (g : E d → ℝ),
        HasAnalyticDensity p.meas ∧ IsStrictEquilibrium ε p x a s κ ∧ HasLogRatio p b g ∧
        (∀ i j, i ≠ j → cd * (√(CK * k * Real.log (1 / e)))⁻¹ * √e ≤ dist (x i) (x j)) ∧
        ∀ j ≤ k, ∀ y, ‖iteratedFDeriv ℝ j g y‖ ≤ δ := by sorry
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- Lemma 8.3, l. 10002–10014
theorem mesh {d : ℕ} (hd : 3 ≤ d) : ∃ cd > 0, ∀ L : ℝ, 1 < L → ∀ k : ℕ, 2 ≤ k → ∃ K > 0,
    ∀ v : E d → ℝ, IsBandLimitedFactor v → ∀ δ > 0, ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ (ε : Coeff) (α : ℝ) (b : PTwo (E d)),
      ε.1 = e → 0 < α → α < 1 → 1 - α ^ 2 = e * ((1 + L) / 2) * α → IsScaledBackground ε ((1 + L) / 2) α v b →
      ∃ (p s : PTwo (E d)) (n : ℕ) (x : Fin n → E d) (a : Fin n → ℝ) (κ : ℝ) (g : E d → ℝ),
        HasAnalyticDensity p.meas ∧ IsStrictEquilibrium ε p x a s κ ∧ HasLogRatio p b g ∧
        (∀ i j, i ≠ j → cd * (√(K * Real.log (1 / e)))⁻¹ * √e ≤ dist (x i) (x j)) ∧
        ∀ j ≤ k, ∀ y, ‖iteratedFDeriv ℝ j g y‖ ≤ δ := by sorry
end
end SGF
end
section
open InformationTheory
open scoped ContDiff Gradient
namespace SGF
variable {d : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the transition `x ↦ N(x, hI)` -/
def heatRow (d : ℕ) (h : ℝ) : Kernel (E d) (E d) :=
  ⟨fun x => multivariateGaussian x (h • 1), measurable_multivariateGaussian.comp (measurable_id.prodMk measurable_const)⟩
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
theorem hasFiniteMoment_conv_gaussian (h : ℝ) (q : PTwo (E d)) : HasFiniteMoment 2 (q.meas ∗ multivariateGaussian 0 (h • 1)) := by sorry
/-- `H_h q`, the convolution with `N(0, hI)` -/
def PTwo.heat (h : ℝ) (q : PTwo (E d)) : PTwo (E d) := WassersteinSpace.mk ⟨q.meas ∗ multivariateGaussian 0 (h • 1), inferInstance⟩ (hasFiniteMoment_conv_gaussian h q)
end SGF
end
section
open scoped ContDiff Gradient
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q : PTwo V} {f : V → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `e^{-|x|²/ε} dσ_q(x)` -/
def midBase (ε : Coeff) (q : PTwo V) (f : V → ℝ) : Measure V :=
  (selfFactor ε q f).withDensity fun x => ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / ε.1))
/-- the logarithm of the density of the midpoint -/
def midLog (ε : Coeff) (q : PTwo V) (f : V → ℝ) (z : V) : ℝ :=
  (Module.finrank ℝ V : ℝ) / 2 * Real.log (2 / (Real.pi * ε.1)) +
    2 * (-‖z‖ ^ 2 / ε.1 + logPartition (midBase ε q f) (fun x => (2 / ε.1) • x) z)
/-- the midpoint is square integrable -/
theorem hasFiniteMoment_mid (ε : Coeff) (q : PTwo V) : HasFiniteMoment 2 ((midSpace ε q).map (smoothMidpoint ε)) := by sorry
/-- the law `r_q` of the midpoint as an element of `PTwo` -/
def midLaw (ε : Coeff) (q : PTwo V) : PTwo V :=
  WassersteinSpace.mk ⟨(midSpace ε q).map (smoothMidpoint ε), (Measure.isProbabilityMeasure_map_iff (measurable_smoothMidpoint ε).aemeasurable).2 inferInstance⟩
    (hasFiniteMoment_mid ε q)
end SGF
end
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q p s : PTwo V} {m : ℝ}
-- N196, l. 9501
/-- **(sh:sign)**, l. 9489–9507 -/
theorem IsStationary.integral_norm_sub_sq (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hs : IsStationary ε s p) :
    ∫ z, ‖z.1 - z.2‖ ^ 2 ∂optimalPlan ε s p - ∫ z, ‖z.1 - z.2‖ ^ 2 ∂optimalPlan ε s s = totalVar p - totalVar s := by sorry
end SGF
section
open scoped ContDiff Gradient
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q : PTwo V} {f : V → ℝ}
section
variable (h : IsDualPair ε q q f f)
include h
-- N198, l. 9531
/-- **(sh:self)** -/
theorem IsDualPair.fisher_mid : Integrable (fun z => ‖∇ (midLog ε q f) z‖ ^ 2) (midLaw ε q).meas ∧
    ∫ z, ‖∇ (midLog ε q f) z‖ ^ 2 ∂(midLaw ε q).meas =
      4 / ε.1 ^ 2 * (Module.finrank ℝ V * ε.1 - ∫ z, ‖z.1 - z.2‖ ^ 2 ∂optimalPlan ε q q) := by sorry
end
end
section
variable {d : ℕ} {ε : Coeff} {q p s : PTwo (E d)} {U f : E d → ℝ} {m L : ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `b(y) = (E[X | Y = y] - y)/ε` -/
def crossDrift (ε : Coeff) (q p : PTwo (E d)) (y : E d) : E d := ε.1⁻¹ • (condMean ε p q y - y)
/-- the Fisher information `∫ |∇U|² dp` of `p ∝ e^{-U}` -/
def fisherInfo (U : E d → ℝ) (p : PTwo (E d)) : ℝ := ∫ y, ‖∇ U y‖ ^ 2 ∂p.meas
-- N199, l. 9548
/-- **(sh:cross)** -/
theorem cross_square (ε : Coeff) (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hp : HasPotential p U) (q : PTwo (E d)) :
    ∫ z, ‖z.1 - z.2‖ ^ 2 ∂optimalPlan ε q p =
      d * ε.1 + ε.1 ^ 2 * (∫ y, ‖crossDrift ε q p y + (2⁻¹ : ℝ) • ∇ U y‖ ^ 2 ∂p.meas - fisherInfo U p / 4) := by sorry
-- N200, l. 9555
/-- `I(r_s) + 4 |b - ξ/2|² ≤ I(p)`, `ξ = -∇U` -/
theorem IsStationary.fisher_add_le (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hp : HasPotential p U) (hs : s ∈ stationaryAbove ε p) (hf : IsDualPair ε s s f f) :
    ∫ z, ‖∇ (midLog ε s f) z‖ ^ 2 ∂(midLaw ε s).meas + 4 * ∫ y, ‖crossDrift ε s p y + (2⁻¹ : ℝ) • ∇ U y‖ ^ 2 ∂p.meas ≤ fisherInfo U p := by sorry
-- N200, l. 9555
/-- `I(r_s) ≤ I(p)` and `|ξ - b|² ≤ I(p)` -/
theorem IsStationary.fisher_mid_le (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hp : HasPotential p U) (hs : s ∈ stationaryAbove ε p) (hf : IsDualPair ε s s f f) :
    ∫ z, ‖∇ (midLog ε s f) z‖ ^ 2 ∂(midLaw ε s).meas ≤ fisherInfo U p ∧
    ∫ y, ‖crossDrift ε s p y + ∇ U y‖ ^ 2 ∂p.meas ≤ fisherInfo U p := by sorry
end
end SGF
end
section
open InformationTheory
open scoped ContDiff Gradient
namespace SGF
section
variable {d : ℕ} {ε : Coeff} {q p : PTwo (E d)} {U f g : E d → ℝ} {m L : ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the logarithm of the density of `p ∝ e^{-U}` -/
def potLog (U : E d → ℝ) (y : E d) : ℝ := -U y - Real.log (∫ x, Real.exp (-U x))
/-- `log a`: the logarithm of the density of the rows of the plan with respect to `N(x, εI)`, up to a function of `x` -/
def crossLog (ε : Coeff) (q : PTwo (E d)) (f U : E d → ℝ) (y : E d) : ℝ := (‖y‖ ^ 2 / 2 - rightPot ε q f y) / ε.1 + potLog U y
-- N203, l. 9600
/-- **(sh:first)** with the value of the relative entropy -/
theorem cross_transport (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U) (hp : HasPotential p U)
    (h : IsDualPair ε q p f g) :
    Integrable (potLog U) p.meas ∧ ∃ K : ℝ, 0 ≤ K ∧
      K = ((∫ x, ‖x‖ ^ 2 ∂q.meas) / 2 + (∫ y, ‖y‖ ^ 2 ∂p.meas) / 2 - payoff ε q p) / ε.1 + ∫ y, potLog U y ∂p.meas + d / 2 * Real.log (2 * Real.pi * ε.1) ∧
      dist p (PTwo.heat ε.1 q) ^ 2 ≤ 2 * ε.1 * K ∧ 2 * ε.1 * K ≤ ε.1 ^ 2 * ∫ y, ‖crossDrift ε q p y + ∇ U y‖ ^ 2 ∂p.meas := by sorry
end
section
variable {d : ℕ} {ε : Coeff} {q : PTwo (E d)} {f : E d → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `log A_q(x)`; the normalised potential of the self plan -/
def logA (ε : Coeff) (f : E d → ℝ) (x : E d) : ℝ := (f x - ‖x‖ ^ 2 / 2) / ε.1 - d / 4 * Real.log (2 * Real.pi * ε.1)
section
variable (h : IsDualPair ε q q f f)
include h
-- N204, l. 9615
/-- the joint law of `X` and the midpoint -/
theorem IsDualPair.map_fst_mid : (midSpace ε q).map (fun w => (w.1.1, smoothMidpoint ε w)) =
    (q.meas ⊗ₘ heatRow d (ε.1 / 2)).withDensity fun z => ENNReal.ofReal (Real.exp ((2⁻¹ : ℝ) * midLog ε q f z.2 - logA ε f z.1)) := by sorry
-- N204, l. 9615
/-- **(sh:mid)** -/
theorem IsDualPair.mid_transport :
    dist (midLaw ε q) (PTwo.heat (ε.1 / 2) q) ^ 2 ≤ (ε.1 / 4) ^ 2 * ∫ z, ‖∇ (midLog ε q f) z‖ ^ 2 ∂(midLaw ε q).meas ∧
    Integrable (midLog ε q f) (midLaw ε q).meas ∧
    ∫ x, logA ε f x ∂q.meas ≤ 2⁻¹ * ∫ z, midLog ε q f z ∂(midLaw ε q).meas := by sorry
end
end
section
variable {d : ℕ} {ε : Coeff} {q p s : PTwo (E d)} {U f g : E d → ℝ} {m L : ℝ}
-- N206, l. 9638; N207, l. 9641
/-- `W₂(r_s, p) ≤ (3ε/2) √I(p)` and `∫ r_s log r_s - ∫ p log p ≤ (3ε/2) I(p)` -/
theorem mid_entropy_sub_le (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hp : HasPotential p U) (hs : s ∈ stationaryAbove ε p) (hf : IsDualPair ε s s f f) :
    dist (midLaw ε s) p ≤ 3 * ε.1 / 2 * √(fisherInfo U p) ∧
    ∫ z, midLog ε s f z ∂(midLaw ε s).meas - ∫ y, potLog U y ∂p.meas ≤ 3 * ε.1 / 2 * fisherInfo U p := by sorry
-- N195, l. 9485
/-- **(sh:energy)**: `S_ε(s, p) ≤ 2 ε² I(p)` -/
theorem sinkhornDiv_stationary_le (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hp : HasPotential p U) (hs : s ∈ stationaryAbove ε p) : sinkhornDiv ε s p ≤ 2 * ε.1 ^ 2 * fisherInfo U p := by sorry
end
end SGF
end
section
open InformationTheory
open scoped ContDiff
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q p : PTwo V} {g : V → ℝ}
section
variable (h : IsDualPair ε p p g g)
include h
-- N211, l. 9734
/-- **(sh:cond)** -/
theorem IsDualPair.klDiv_optimalPlan_rows_le (q : PTwo V) :
    klDiv (optimalPlan ε q p) (q.meas ⊗ₘ rowKernel ε p h.measurable_left) ≠ ⊤ ∧
      ε.1 * (klDiv (optimalPlan ε q p) (q.meas ⊗ₘ rowKernel ε p h.measurable_left)).toReal ≤ sinkhornDiv ε q p := by sorry
end
end SGF
end
section
open InformationTheory
open scoped ContDiff Gradient
namespace SGF
variable {d : ℕ} {ε : Coeff} {q p : PTwo (E d)} {U g : E d → ℝ} {m L k Λ : ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the constant in (sh:smooth) as a function of `κ = L/m` -/
def smoothConst (κ : ℝ) : ℝ := 2 + (2 * κ + 2) * √(8 * κ)
-- N210, l. 9689
/-- **(sh:smooth)** -/
theorem dist_heat_heat_le_of_energy [NeZero d] (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hp : HasPotential p U) (hme : m * ε.1 ≤ 1) (q : PTwo (E d)) (hS : sinkhornDiv ε q p ≤ 2 * ε.1 ^ 2 * fisherInfo U p) :
    dist (PTwo.heat ε.1 q) (PTwo.heat ε.1 p) ≤ smoothConst (L / m) * (ε.1 * √(fisherInfo U p)) := by sorry
end SGF
end
section
open scoped ContDiff
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {q : ℝ → PTwo V}
-- N194, l. 9478
/-- along the flow `S_ε(q_t, p)` converges -/
theorem IsFlow.exists_tendsto_sinkhornDiv (hp : HasGaussianMoment p.meas) (hq : IsFlow (fun _ => ε) p q) :
    ∃ S : ℝ, Tendsto (fun t => sinkhornDiv ε (q t) p) atTop (𝓝 S) := by sorry
-- N194, l. 9478
/-- **N194**, l. 9476–9480: every limit along times tending to infinity has the value `lim S_ε(q_t, p)` -/
theorem IsFlow.sinkhornDiv_eq_lim {S : ℝ} (hS : Tendsto (fun t => sinkhornDiv ε (q t) p) atTop (𝓝 S)) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atTop)
    {s : PTwo V} (hs : Tendsto (fun j => q (τ j)) atTop (𝓝 s)) : sinkhornDiv ε s p = S := by sorry
end
variable {d : ℕ} {ε : Coeff} {p : PTwo (E d)} {q : ℝ → PTwo (E d)} {U : E d → ℝ} {m L : ℝ}
-- N195, l. 9485
/-- **(sh:energy) at every limit**, l. 9483–9489 -/
theorem IsFlow.sinkhornDiv_limit_le (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hp : HasPotential p U) (hq : IsFlow (fun _ => ε) p q) (hac : (q 0).meas ≪ volume) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atTop)
    {s : PTwo (E d)} (hs : Tendsto (fun j => q (τ j)) atTop (𝓝 s)) : sinkhornDiv ε s p ≤ 2 * ε.1 ^ 2 * fisherInfo U p := by sorry
end SGF
end
section
open InformationTheory
open scoped ContDiff Gradient Laplacian
namespace SGF
variable {d : ℕ} {ε : Coeff} {q p : PTwo (E d)} {U f g : E d → ℝ} {m L : ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N197, l. 9508
/-- the density `g_h` of `N(0, h I)` -/
def heatDensity (d : ℕ) (h : ℝ) (z : E d) : ℝ := (2 * Real.pi * h) ^ (-(d / 2 : ℝ)) * Real.exp (-‖z‖ ^ 2 / (2 * h))
-- N197, l. 9508
/-- `H_h a = g_h * a` -/
def heatConv (h : ℝ) (a : Measure (E d)) (z : E d) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (heatDensity d h (z - x)) ∂a
-- N197, l. 9508
/-- `a_q = (2πε)^{d/4} σ_q` -/
def heatFactor (ε : Coeff) (q : PTwo (E d)) (f : E d → ℝ) : Measure (E d) := ENNReal.ofReal ((2 * Real.pi * ε.1) ^ (d / 4 : ℝ)) • selfFactor ε q f
section
variable (h : IsDualPair ε q q f f)
include h
-- N197, l. 9508
/-- `dπ_{q,q}(x,x') = g_ε(x-x') da_q(x) da_q(x')` -/
theorem IsDualPair.optimalPlan_self_eq : optimalPlan ε q q = ((heatFactor ε q f).prod (heatFactor ε q f)).withDensity
    fun z => ENNReal.ofReal (heatDensity d ε.1 (z.1 - z.2)) := by sorry
-- N197, l. 9508
theorem IsDualPair.midLaw_eq_sq : (midLaw ε q).meas = volume.withDensity fun z => heatConv (ε.1 / 2) (heatFactor ε q f) z ^ 2 := by sorry
-- N208, l. 9669
/-- **(sh:costs), second identity** -/
theorem IsDualPair.entropicCost_self_eq : Integrable (logA ε f) q.meas ∧
    entropicCost ε q q / (2 * ε.1) = -∫ x, logA ε f x ∂q.meas - d / 4 * Real.log (2 * Real.pi * ε.1) := by sorry
end
-- N208, l. 9669
/-- `D_q = ∫ KL(π^x | G_{x,ε}) dq(x)` -/
def crossEnt (ε : Coeff) (q p : PTwo (E d)) : ℝ≥0∞ := ∫⁻ x, klDiv ((optimalPlan ε q p).condKernel x) (heatRow d ε.1 x) ∂q.meas
-- N208, l. 9669
theorem crossEnt_eq (ε : Coeff) (q p : PTwo (E d)) : crossEnt ε q p = klDiv (optimalPlan ε q p) (q.meas ⊗ₘ heatRow d ε.1) := by sorry
section
variable (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U) (hp : HasPotential p U) (h : IsDualPair ε q p f g)
include hm hmL hU h1 h2 hp h
-- N208, l. 9669
theorem klDiv_cross_ne_top : klDiv (optimalPlan ε q p) (q.meas ⊗ₘ heatRow d ε.1) ≠ ⊤ := by sorry
end
-- N208, l. 9669
/-- **(sh:costs), first identity**; `Ent(p) = ∫ log p dp` -/
theorem entropicCost_cross_eq (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U) (hp : HasPotential p U)
    (ε : Coeff) (q : PTwo (E d)) : crossEnt ε q p ≠ ⊤ ∧ Integrable (potLog U) p.meas ∧
      entropicCost ε q p / ε.1 = (crossEnt ε q p).toReal - ∫ y, potLog U y ∂p.meas - d / 2 * Real.log (2 * Real.pi * ε.1) := by sorry
end SGF
end
section
open scoped ContDiff Nat Real
namespace SGF
-- N219, l. 10248
/-- **(sh:loss)**: Lemma 8.3 with the rate `ε²` -/
theorem mesh_rate {d : ℕ} (hd : 3 ≤ d) : ∃ cd > 0, ∀ L : ℝ, 1 < L → ∀ k : ℕ, 2 ≤ k → ∃ K > 0, ∀ v : E d → ℝ, IsBandLimitedFactor v → ∃ C : ℝ,
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ (ε : Coeff) (α : ℝ) (b : PTwo (E d)), ε.1 = e → 0 < α → α < 1 → 1 - α ^ 2 = e * ((1 + L) / 2) * α →
      IsScaledBackground ε ((1 + L) / 2) α v b → ∃ (p s : PTwo (E d)) (n : ℕ) (x : Fin n → E d) (a : Fin n → ℝ) (κ : ℝ) (g : E d → ℝ),
        HasAnalyticDensity p.meas ∧ IsStrictEquilibrium ε p x a s κ ∧ HasLogRatio p b g ∧
        (∀ i j, i ≠ j → cd * (√(K * Real.log (1 / e)))⁻¹ * √e ≤ dist (x i) (x j)) ∧ ∀ j ≤ k, ∀ y, ‖iteratedFDeriv ℝ j g y‖ ≤ C * e ^ 2 := by sorry
end SGF
end
section
open InformationTheory
open scoped Gradient
namespace SGF.EnergyText
variable {d : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `g_h`, the density of `N(0, h I)` -/
def gd (h : ℝ) (z : E d) : ℝ := (2 * Real.pi * h) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * h))
/-- the density of `H_h μ` -/
def heatOf (h : ℝ) (μ : Measure (E d)) (z : E d) : ℝ := ∫ x, gd h (z - x) ∂μ
/-- `a_q = (2πε)^{d/4} σ_q`, (sh:factors) -/
def aOf (ε : Coeff) (q : PTwo (E d)) (f : E d → ℝ) : Measure (E d) := ENNReal.ofReal ((2 * Real.pi * ε.1) ^ ((d : ℝ) / 4)) • selfFactor ε q f
/-- `D_q`, l. 9564: the mean relative entropy of the rows of the cross plan to `N(x, ε I)` -/
def crossEntropy (ε : Coeff) (q p : PTwo (E d)) : ℝ≥0∞ := ∫⁻ x, klDiv ((optimalPlan ε q p).condKernel x) (multivariateGaussian x (ε.1 • 1)) ∂q.meas
/-- the joint law of `X` and the midpoint `Z` -/
def midPair (ε : Coeff) (q : PTwo (E d)) : Measure (E d × E d) := (midSpace ε q).map fun w => (w.1.1, smoothMidpoint ε w)
instance (ε : Coeff) (q : PTwo (E d)) : IsFiniteMeasure (midPair ε q) := by unfold midPair; infer_instance
-- N203, l. 9600
/-- **l. 9561–9565 and 9592–9603, (sh:first)**: with the mean relative entropy `D_q` in the middle -/
theorem first_bound {ε : Coeff} {q p : PTwo (E d)} {U : E d → ℝ} {m L : ℝ} (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U)
    (h2 : HessianLE L U) (hp : HasPotential p U) :
    crossEntropy ε q p ≠ ⊤ ∧ dist p (PTwo.heat ε.1 q) ^ 2 ≤ 2 * ε.1 * (crossEntropy ε q p).toReal ∧
      2 * ε.1 * (crossEntropy ε q p).toReal ≤ ε.1 ^ 2 * ∫ y, ‖crossDrift ε q p y + ∇ U y‖ ^ 2 ∂p.meas ∧
      (q ∈ stationaryAbove ε p → (crossEntropy ε q p).toReal ≤ ε.1 * fisherInfo U p / 2) := by sorry
-- N208, l. 9669
/-- **l. 9567–9572 and 9675–9683**: the divergence through `D_q` and the entropies, before (sh:energy) -/
theorem energy_split {ε : Coeff} {q p : PTwo (E d)} {U f g : E d → ℝ} {m L : ℝ} (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U)
    (h2 : HessianLE L U) (hp : HasPotential p U) (hf : IsDualPair ε q q f f) (hg : IsDualPair ε p p g g) :
    sinkhornDiv ε q p / ε.1 = (crossEntropy ε q p).toReal + ∫ x, logA ε f x ∂q.meas + ∫ y, logA ε g y ∂p.meas - ∫ y, potLog U y ∂p.meas ∧
      sinkhornDiv ε q p / ε.1 ≤ (crossEntropy ε q p).toReal +
        (∫ z, midLog ε q f z ∂(midLaw ε q).meas + ∫ z, midLog ε p g z ∂(midLaw ε p).meas) / 2 - ∫ y, potLog U y ∂p.meas := by sorry
-- N204, l. 9615
/-- **l. 9605–9616, (sh:mid)**: the mean relative entropy of the laws of `Z` given `X = x` -/
theorem mid_bound {ε : Coeff} {q : PTwo (E d)} {f : E d → ℝ} (h : IsDualPair ε q q f f) :
    let D : ℝ≥0∞ := ∫⁻ x, klDiv ((midPair ε q).condKernel x) (multivariateGaussian x ((ε.1 / 2) • 1)) ∂q.meas
    (∀ᵐ x ∂q.meas, (midPair ε q).condKernel x = (multivariateGaussian x ((ε.1 / 2) • 1)).withDensity
        fun z => ENNReal.ofReal (√(Real.exp (midLog ε q f z)) / Real.exp (logA ε f x))) ∧
      D ≠ ⊤ ∧ D.toReal = (∫ z, midLog ε q f z ∂(midLaw ε q).meas) / 2 - ∫ x, logA ε f x ∂q.meas ∧
      dist (midLaw ε q) (PTwo.heat (ε.1 / 2) q) ^ 2 ≤ ε.1 * D.toReal ∧ ε.1 * D.toReal ≤ ε.1 ^ 2 / 16 * ∫ z, ‖∇ (midLog ε q f) z‖ ^ 2 ∂(midLaw ε q).meas := by sorry
-- N197, l. 9508
/-- **l. 9505–9522, (sh:factors)**: the factor in the normalization of the Gaussian density, and the joint law of `(X, Z, X')` -/
theorem self_factors {ε : Coeff} {q : PTwo (E d)} {f : E d → ℝ} (h : IsDualPair ε q q f f) (hq : HasGaussianMoment q.meas) :
    IsFiniteMeasure (aOf ε q f) ∧ (∀ᵐ x ∂q.meas, heatOf ε.1 (aOf ε q f) x = Real.exp (logA ε f x)) ∧
      q.meas = (aOf ε q f).withDensity (fun x => ENNReal.ofReal (heatOf ε.1 (aOf ε q f) x)) ∧
      optimalPlan ε q q = ((aOf ε q f).prod (aOf ε q f)).withDensity (fun z => ENNReal.ofReal (gd ε.1 (z.1 - z.2))) ∧
      (midSpace ε q).map (fun w => (w.1.1, smoothMidpoint ε w, w.1.2)) =
        ((aOf ε q f).prod (volume.prod (aOf ε q f))).withDensity fun w => ENNReal.ofReal (gd (ε.1 / 2) (w.1 - w.2.1) * gd (ε.1 / 2) (w.2.2 - w.2.1)) := by sorry
end SGF.EnergyText
end
section
open SGF.Dense
open scoped ContDiff Convolution
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m L : ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- potentials of class `C^k` with curvature between `m` and `L` -/
def IsClassOf (k : ℕ∞) (m L : ℝ) (U : V → ℝ) : Prop := ContDiff ℝ k U ∧ HessianGE m U ∧ HessianLE L U
end SGF
end
section
open SGF.Dense
open scoped ContDiff
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m L : ℝ} {K : ℕ∞}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- derivatives through order `K`, as continuous functions -/
abbrev JetOf (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (K : ℕ∞) := ∀ i : {i : ℕ // (i : ℕ∞) ≤ K}, C(V, V [×i.1]→L[ℝ] ℝ)
-- N221, l. 10307
/-- **the normalized potentials of class `C^K`**, l. 10313–10318 -/
def NormPot (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (K : ℕ∞) (m L : ℝ) : Type := {U : V → ℝ // IsClassOf K m L U ∧ U 0 = 0}
/-- the derivatives of a normalized potential -/
def NormPot.jet (U : NormPot V K m L) : JetOf V K := fun i => ⟨iteratedFDeriv ℝ i U.1, U.2.1.1.continuous_iteratedFDeriv (by exact WithTop.coe_le_coe.2 i.2)⟩
/-- the local `C^K` topology -/
instance : TopologicalSpace (NormPot V K m L) := .induced NormPot.jet inferInstance
end
-- N221, l. 10307; N222, l. 10390
/-- **Baire's theorem in the space of potentials**, l. 10362–10377 -/
theorem NormPot.dense_gdelta {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m L : ℝ} {K : ℕ∞}
    (hK : 2 ≤ K) (hm : 0 < m) {G : ℕ → Set (PTwo V)} (hG : ∀ j, IsOpen (G j))
    (hd : ∀ U : V → ℝ, IsClassOf K m L U → ∀ (R δ : ℝ) (k : ℕ), 0 < δ → (k : ℕ∞) ≤ K → ∀ N : ℕ, ∃ j ≥ N, ∃ (p : PTwo V) (U' : V → ℝ),
      IsClassOf K m L U' ∧ HasPotential p U' ∧ Near R δ k U' U ∧ p ∈ G j) :
    IsGδ {U : NormPot V K m L | ∃ p, HasPotential p U.1 ∧ ∀ N : ℕ, ∃ j ≥ N, p ∈ G j} ∧
      Dense {U : NormPot V K m L | ∃ p, HasPotential p U.1 ∧ ∀ N : ℕ, ∃ j ≥ N, p ∈ G j} := by sorry
end SGF
end
namespace SGF.CoolStart
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the last time of the grid `a ℕ` up to `t` -/
def gridTime (a t : ℝ) : ℝ := a * ⌊t / a⌋
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the scheme of l. 10434–10439: the positions are frozen on the intervals of length `a`, the coefficient is not -/
def IsDelayed (e : ℝ → Coeff) (p : PTwo V) (a : ℝ) (X : ℝ → Lp V 2 P) : Prop :=
  ∀ t ≥ 0, IntervalIntegrable (fun s => drift (e s) p (X (gridTime a s))) volume 0 t ∧
    X t = X 0 + ∫ s in (0 : ℝ)..t, drift (e s) p (X (gridTime a s))
variable {a T : ℝ}
-- N225, l. 10429
/-- **l. 10434–10454**: the delayed curves exist, with bounds uniform in the delay in `L²` and along almost every path -/
theorem delayed_curves {p : PTwo V} (hp : HasGaussianMoment p.meas) (e : ℝ → Coeff) (he : AntitoneOn (fun t => (e t).1) (Ici 0)) (X₀ : Lp V 2 P) :
    (∀ a : ℝ, 0 < a → a ≤ 1 → ∃ X : ℝ → Lp V 2 P, X 0 = X₀ ∧ IsDelayed e p a X) ∧
    ∀ T ≥ 0, ∃ C : ℝ, ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ X : ℝ → Lp V 2 P, X 0 = X₀ → IsDelayed e p a X →
      (∀ t ∈ Icc 0 T, ‖X t‖ ≤ C ∧ ‖drift (e t) p (X (gridTime a t))‖ ≤ C) ∧
      ∃ Y : ℝ → Ω → V, (∀ t ∈ Icc 0 T, Y t =ᵐ[P] X t) ∧
        ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, ‖Y t w‖ + a⁻¹ * ‖Y t w - Y (gridTime a t) w‖ ≤ C * (1 + ‖X₀ w‖) := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
-- N225, l. 10429
/-- **l. 10455–10482**: along a subsequence the laws and the fields of the delayed curves converge, and the curves converge in `L²` to a characteristic curve -/
theorem delayed_limit {p : PTwo V} (hp : HasGaussianMoment p.meas) (e : ℝ → Coeff) (he : AntitoneOn (fun t => (e t).1) (Ici 0)) (X₀ : Lp V 2 P)
    (a : ℕ → ℝ) (ha : ∀ n, 0 < a n ∧ a n ≤ 1) (ha0 : Tendsto a atTop (𝓝 0)) (X : ℕ → ℝ → Lp V 2 P) (hX₀ : ∀ n, X n 0 = X₀)
    (hX : ∀ n, IsDelayed e p (a n) (X n)) :
    ∃ (σ : ℕ → ℕ) (Y : ℝ → Lp V 2 P), StrictMono σ ∧ Y 0 = X₀ ∧ IsCharacteristicCurve e p Y ∧ ContinuousOn (fun t => lawOf (Y t)) (Ici 0) ∧ ∀ T ≥ 0,
      TendstoUniformlyOn (fun n t => lawOf (X (σ n) t)) (fun t => lawOf (Y t)) atTop (Icc 0 T) ∧
      TendstoUniformlyOn (fun n t => lawOf (X (σ n) (gridTime (a (σ n)) t))) (fun t => lawOf (Y t)) atTop (Icc 0 T) ∧
      (∀ R δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, ∀ x : V, ‖x‖ ≤ R →
        ‖velocity (e t) (lawOf (X (σ n) (gridTime (a (σ n)) t))) p x - velocity (e t) (lawOf (Y t)) p x‖ ≤ δ) ∧
      TendstoUniformlyOn (fun n t => X (σ n) t) Y atTop (Icc 0 T) := by sorry
end
end SGF.CoolStart
section
open InformationTheory
open scoped Gradient
namespace SGF
namespace EnergyText
variable {d : ℕ}
-- N208, l. 9669
/-- **l. 9659–9667**: the densities of the two plans -/
theorem plan_densities {ε : Coeff} {q p : PTwo (E d)} {U f g f' : E d → ℝ} {m : ℝ} (hm : 0 < m) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (hp : HasPotential p U)
    (h : IsDualPair ε q p f g) (h' : IsDualPair ε q q f' f') :
    optimalPlan ε q p = (q.meas.prod p.meas).withDensity (fun z => ENNReal.ofReal
        (Real.exp (crossLog ε q f U z.2 - ((f z.1 - ‖z.1‖ ^ 2 / 2) / ε.1 - d / 2 * Real.log (2 * Real.pi * ε.1))) * gd ε.1 (z.1 - z.2) / Real.exp (potLog U z.2))) ∧
      optimalPlan ε q q = (q.meas.prod q.meas).withDensity fun z => ENNReal.ofReal (gd ε.1 (z.1 - z.2) / (Real.exp (logA ε f' z.1) * Real.exp (logA ε f' z.2))) := by sorry
end EnergyText
end SGF
end
namespace SGF.CoolText
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `L₀(e) = C (1 + log(1 + 1/e))`, l. 2328 and 10579 -/
def logCost (C e : ℝ) : ℝ := C * (1 + Real.log (1 + 1 / e))
/-- `F(e) = ∫₀ᵉ L₀(v) dv`, l. 2331 and 10609 -/
def costIntegral (C e : ℝ) : ℝ := ∫ v in (0 : ℝ)..e, logCost C v
/-- the corrected energy `𝓔(t) = S_{ε(t)}(q_t,p) + F(ε(t))`, l. 2343 and 10633 -/
def corrected (C : ℝ) (e : ℝ → Coeff) (p : PTwo V) (q : ℝ → PTwo V) (t : ℝ) : ℝ := sinkhornDiv (e t) (q t) p + costIntegral C (e t).1
-- N040, l. 2325; N228, l. 10576
/-- **l. 2322–2331 and 10575–10607, (sh:envelope)**: the entropic cost exceeds the quadratic cost by at most `e L₀(e)`, for all laws with second moments at most `M` and all
coefficients at most `E₀` -/
theorem cost_envelope (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (M E₀ : ℝ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C ≥ C₀, ∀ q p : PTwo V, ∫ x, ‖x‖ ^ 2 ∂q.meas ≤ M → ∫ y, ‖y‖ ^ 2 ∂p.meas ≤ M → ∀ e : Coeff, e.1 ≤ E₀ →
      let K := InformationTheory.klDiv (optimalPlan e q p) (q.meas.prod p.meas)
      K ≠ ⊤ ∧ e.1 * K.toReal ≤ entropicCost e q p - dist q p ^ 2 / 2 ∧ entropicCost e q p - dist q p ^ 2 / 2 ≤ e.1 * logCost C e.1 := by sorry
-- N040, l. 2325; N229, l. 10616
/-- **l. 2331–2339 and 10609–10624**: the change of the cost between two coefficients, also from the quadratic cost, and `S_e(q,p) + F(e)` is nondecreasing in `e` -/
theorem cost_monotone (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (M E₀ : ℝ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C ≥ C₀, (∀ e ≥ 0, IntervalIntegrable (logCost C) volume 0 e) ∧ Tendsto (costIntegral C) (𝓝[>] 0) (𝓝 0) ∧
      ∀ q p : PTwo V, ∫ x, ‖x‖ ^ 2 ∂q.meas ≤ M → ∫ y, ‖y‖ ^ 2 ∂p.meas ≤ M →
      (∀ b : Coeff, b.1 ≤ E₀ → entropicCost b q p - dist q p ^ 2 / 2 ≤ costIntegral C b.1) ∧
      ∀ a b : Coeff, a.1 < b.1 → b.1 ≤ E₀ →
        0 ≤ entropicCost b q p - entropicCost a q p ∧
        entropicCost b q p - entropicCost a q p ≤ (b.1 - a.1) * (InformationTheory.klDiv (optimalPlan a q p) (q.meas.prod p.meas)).toReal ∧
        entropicCost b q p - entropicCost a q p ≤ (b.1 - a.1) * logCost C a.1 ∧
        entropicCost b q p - entropicCost a q p ≤ costIntegral C b.1 - costIntegral C a.1 ∧
        sinkhornDiv a q p + costIntegral C a.1 ≤ sinkhornDiv b q p + costIntegral C b.1 := by sorry
-- N040, l. 2325; N230, l. 10626
/-- **l. 2348 and 10624–10629, (sh:comparison)**: the corrected divergence and the distance -/
theorem corrected_comparison (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (M E₀ : ℝ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C ≥ C₀, ∀ q p : PTwo V, ∫ x, ‖x‖ ^ 2 ∂q.meas ≤ M → ∫ y, ‖y‖ ^ 2 ∂p.meas ≤ M → ∀ e : Coeff, e.1 ≤ E₀ →
      dist q p ^ 2 / 2 ≤ sinkhornDiv e q p + costIntegral C e.1 ∧ sinkhornDiv e q p + costIntegral C e.1 ≤ dist q p ^ 2 / 2 + 2 * costIntegral C e.1 := by sorry
end
section
open CoolStart
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Ω : Type*} [MeasurableSpace Ω]
-- N040, l. 2325; N231, l. 10634; N232, l. 10655
/-- **l. 2339–2349 and 10631–10658, (sh:action)**: dissipation of the corrected energy for a nonincreasing coefficient with jumps, for every initial law with a second moment; if the
coefficient tends to zero, then the distance to the target has a limit -/
theorem corrected_action {p : PTwo V} (hp : HasGaussianMoment p.meas) (e : ℝ → Coeff) (he : AntitoneOn (fun t => (e t).1) (Ici 0)) {q : ℝ → PTwo V} (hq : IsFlow e p q) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C ≥ C₀, let v2 : ℝ → ℝ := fun t => ∫ x, ‖velocity (e t) (q t) p x‖ ^ 2 ∂(q t).meas
      (∀ a b : ℝ, 0 ≤ a → a < b → IntervalIntegrable v2 volume a b ∧ corrected C e p q b + (∫ t in a..b, v2 t) ≤ corrected C e p q a) ∧
      IntegrableOn v2 (Ici 0) ∧ (∫ t in Ici (0 : ℝ), v2 t) ≤ corrected C e p q 0 ∧
      (Tendsto (fun t => (e t).1) atTop (𝓝 0) → ∃ l : ℝ, Tendsto (fun t => dist (q t) p ^ 2 / 2) atTop (𝓝 l) ∧ Tendsto (corrected C e p q) atTop (𝓝 l)) := by sorry
end
end SGF.CoolText
section
open scoped ContDiff
namespace SGF
open SGF.CoolText
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- N039, l. 2316
/-- **l. 2316–2319**: for a point mass the cross cost does not depend on the coefficient; `C_ε(p,p)` is strictly increasing in `ε` if `p` is not a point mass;
so a smaller coefficient gives a larger divergence from a point mass -/
theorem smaller_coefficient_larger_divergence {ε ε' : Coeff} (hε : ε.1 < ε'.1) {s p : PTwo V} {a : V} (hs : s.meas = Measure.dirac a)
    (hp : ∀ b, p.meas ≠ Measure.dirac b) :
    entropicCost ε s p = entropicCost ε' s p ∧ entropicCost ε p p < entropicCost ε' p p ∧ sinkhornDiv ε' s p < sinkhornDiv ε s p := by sorry
end SGF
namespace SGF.Arr
variable {d : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the standard Gaussian density `g` -/
def g (x : E d) : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)
end SGF.Arr
namespace SGF.MeshText
section
variable {d : ℕ}
/-- `f` is the Fourier transform of a finite measure on `|ξ| ≤ K` of total variation at most `m` -/
def HasBand (K m : ℝ) (f : E d → ℝ) : Prop :=
  ∃ (ν : Measure (E d)) (θ : E d → ℂ), IsFiniteMeasure ν ∧ Measurable θ ∧ (∀ ξ, ‖θ ξ‖ ≤ 1) ∧ ν (Metric.closedBall 0 K)ᶜ = 0 ∧
    ν univ ≤ ENNReal.ofReal m ∧ ∀ y, (f y : ℂ) = ∫ ξ, Complex.exp (Complex.I * (⟪ξ, y⟫ : ℝ)) * θ ξ ∂ν
end
section
variable {d N : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `u(w) = v(√(αε) w)` -/
def uu (e α : ℝ) (v : E d → ℝ) (w : E d) : ℝ := v (√(α * e) • w)
-- N216, l. 10044; N217, l. 10100
/-- **l. 10058–10060**: the Fourier measure of `u` has the total variation of that of `v`, and its support lies in the unit ball for small `ε` -/
theorem scaled_band {K m lam : ℝ} {v : E d → ℝ} (hv : HasBand K m v) (hlam : 0 < lam) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e α : ℝ, 0 < e → e < e₀ → 0 < α → α < 1 → 1 - α ^ 2 = e * lam * α → HasBand 1 m (uu e α v) := by sorry
end
end SGF.MeshText
end

end

end
