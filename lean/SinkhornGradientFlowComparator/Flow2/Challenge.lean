module

public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Stability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry
public import Mathlib

/-!
# The Sinkhorn gradient flow and its approximation by particles, part 2 of 2

Statements from M. Rosenzweig, *Convergence and nonconvergence of the Wasserstein gradient flow of the Sinkhorn
divergence*, manuscript dated December 26, 2026. Theorem 2.2: The particle iteration approximates the flow on bounded
time intervals, and uniformly in time for steps up to 1/(5+4 log(2N)) whenever the flow converges to the target; this
holds almost surely for empirical measures. Lemma 3.2: The conditional means are real analytic and converge with all
derivatives, locally uniformly, under weak convergence of the marginals with a common Gaussian moment.

It also states 47 further claims of the text, the proofs and the appendices (l. 279 to 3709 of the manuscript), for
example: for the examples of Theorem 2.6: with probability tending to one, (1/N) sum phi(X_i^k) - (1/M) sum phi(Y_j)
>= 1/4 for every k >= 0, for all steps below a bound independent of N, M; fixed-k consistency (proof of s2:fixedk);
symmetrised relative entropy identity for two label plans; linear growth of the velocity on labels; dissipation
identity.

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
/-- the weight in (s2:row) at `x` and its first moment are finite -/
def RowFinite (ε : Coeff) (ν : PTwo V) (g : V → ℝ) (x : V) : Prop :=
  Integrable (fun y => Real.exp ((⟪x, y⟫ - g y) / ε.1)) ν.meas ∧
    Integrable (fun y => ‖y‖ * Real.exp ((⟪x, y⟫ - g y) / ε.1)) ν.meas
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
/-- `L_N = 5 + 4 log(2N)` -/
def descentConst (N : ℕ) : ℝ := 5 + 4 * Real.log (2 * N)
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
/-- `C^j` convergence on compact sets, all `j` -/
def TendstoLocallySmoothly (F : ℕ → V → V) (G : V → V) : Prop :=
  ∀ j : ℕ, TendstoLocallyUniformly (fun n => iteratedFDeriv ℝ j (F n)) (iteratedFDeriv ℝ j G) atTop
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
-- N012, l. 810
theorem step_empirical (ε : Coeff) (p : PTwo V) (h : ℝ) {N : ℕ} [NeZero N] (x : Fin N → V) :
    step ε p h (empirical x) = empirical (particleStep ε p h x) := by sorry
-- F8 (core fact); N012, l. 810
theorem iterate_empirical (ε : Coeff) (p : PTwo V) (h : ℕ → ℝ) {N : ℕ} [NeZero N] (x : Fin N → V) (k : ℕ) :
    iterate ε p h (empirical x) k = empirical (particles ε p h x k) := by sorry
end SGF
end
namespace SGF
section
variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {l₁ : Measure Ω₁} {l₂ : Measure Ω₂} [IsProbabilityMeasure l₁] [IsProbabilityMeasure l₂] {s s' : Ω₁ × Ω₂ → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the measure with density `e^s` with respect to the product of two laws of labels -/
def expPlan (l₁ : Measure Ω₁) (l₂ : Measure Ω₂) (s : Ω₁ × Ω₂ → ℝ) : Measure (Ω₁ × Ω₂) :=
  (l₁.prod l₂).withDensity fun z => ENNReal.ofReal (Real.exp (s z))
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {l₁ : Measure Ω₁} {l₂ : Measure Ω₂} [IsProbabilityMeasure l₁] [IsProbabilityMeasure l₂] {ε ε' : Coeff} {q ν q' ν' : PTwo V} {f g f' g' : V → ℝ} {X X' : Ω₁ → V} {Y Y' : Ω₂ → V}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the exponent of the dual density at the positions of two labels -/
def labelExp (ε : Coeff) (f g : V → ℝ) (X : Ω₁ → V) (Y : Ω₂ → V) (z : Ω₁ × Ω₂) : ℝ :=
  (⟪X z.1, Y z.2⟫ - f (X z.1) - g (Y z.2)) / ε.1
section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
theorem memLp_condMean_comp (ε : Coeff) (ν : PTwo V) (X : Lp V 2 P) :
    MemLp (fun w => condMean ε (lawOf X) ν (X w)) 2 P := by sorry
/-- `N_ν(X) = B_{q_X,ν}(X)` as an element of `L²` -/
def condMeanLp (ε : Coeff) (ν : PTwo V) (X : Lp V 2 P) : Lp V 2 P := (memLp_condMean_comp ε ν X).toLp _
/-- `F_p(X) = N_p(X) - M(X)`, the velocity on the space of labels -/
def drift (ε : Coeff) (p : PTwo V) (X : Lp V 2 P) : Lp V 2 P := condMeanLp ε p X - condMeanLp ε (lawOf X) X
end
end
end SGF
section
open scoped ContDiff
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {Ω Ω₁ Ω₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P : Measure Ω} {l₁ : Measure Ω₁} {l₂ : Measure Ω₂} [IsProbabilityMeasure P] [IsProbabilityMeasure l₁] [IsProbabilityMeasure l₂]
-- N054, l. 2986
/-- (supportself): the supporting inequality for half the self payoff -/
theorem inner_selfMean_le_payoff_sub (ε : Coeff) (X Z : Lp V 2 P) :
    ⟪Z - X, condMeanLp ε (lawOf X) X⟫ ≤
      payoff ε (lawOf Z) (lawOf Z) / 2 - payoff ε (lawOf X) (lawOf X) / 2 := by sorry
-- N054, l. 2986
/-- (selfmono): the self mean is monotone on the space of labels -/
theorem inner_sub_selfMean_sub_nonneg (ε : Coeff) (X Z : Lp V 2 P) :
    0 ≤ ⟪X - Z, condMeanLp ε (lawOf X) X - condMeanLp ε (lawOf Z) Z⟫ := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- Lemma 3.2, l. 2610–2619
theorem conditional_means_converge {εn : ℕ → Coeff} {ε : Coeff} {qn νn : ℕ → PTwo V} {q ν : PTwo V}
    (hε : Tendsto εn atTop (𝓝 ε))
    (hq : Tendsto (fun n => (qn n : ProbabilityMeasure V)) atTop (𝓝 q))
    (hν : Tendsto (fun n => (νn n : ProbabilityMeasure V)) atTop (𝓝 ν))
    (hmom : ∃ a > 0, ∃ C : ℝ≥0, ∀ n, ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂(νn n).meas ≤ C) :
    (∀ n, (∀ f g, IsDualPair (εn n) (qn n) (νn n) f g → ∀ x, RowFinite (εn n) (νn n) g x) ∧
      ∀ f g, IsDualPair (εn n) (qn n) (qn n) f g → ∀ x, RowFinite (εn n) (qn n) g x) ∧
    (∀ n, AnalyticOnNhd ℝ (condMean (εn n) (qn n) (νn n)) univ ∧
      AnalyticOnNhd ℝ (condMean (εn n) (qn n) (qn n)) univ) ∧
    TendstoLocallySmoothly (fun n => condMean (εn n) (qn n) (νn n)) (condMean ε q ν) ∧
    TendstoLocallySmoothly (fun n => condMean (εn n) (qn n) (qn n)) (condMean ε q q) := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m : ℝ} {p : PTwo V}
-- N056, l. 3022
/-- (lineargrowth) -/
theorem norm_drift_le (ε : Coeff) (p : PTwo V) (X : Lp V 2 P) : ‖drift ε p X‖ ≤ ‖X‖ + √(∫ y, ‖y‖ ^ 2 ∂p.meas) := by sorry
-- N057, l. 3024; N362, l. 15371
/-- (onesided) -/
theorem inner_sub_drift_sub_le (ε : Coeff) (hm : 0 < m) (hp : IsStronglyLogConcave m p) (X Z : Lp V 2 P) :
    ⟪X - Z, drift ε p X - drift ε p Z⟫ ≤ (m * ε.1)⁻¹ * ‖X - Z‖ ^ 2 := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : PTwo V}
-- N055, l. 3012
/-- **(labelgradient)**: the gradient of `S_ε(·,p)` on the space of labels is minus the velocity -/
theorem hasFDerivAt_sinkhornDiv (ε : Coeff) (p : PTwo V) (X : Lp V 2 P) :
    HasFDerivAt (fun Z : Lp V 2 P => sinkhornDiv ε (lawOf Z) p) (-innerSL ℝ (drift ε p X)) X := by sorry
-- N059, l. 3072
/-- **(diss)** along a characteristic curve with a coefficient depending on time, the coefficient of the divergence
being frozen -/
theorem IsCharacteristicCurve.hasDerivWithinAt_sinkhornDiv {ε : ℝ → Coeff} (hε : Continuous ε) {X : ℝ → Lp V 2 P}
    (h : IsCharacteristicCurve ε p X) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => sinkhornDiv (ε t) (lawOf (X s)) p) (-‖drift (ε t) p (X t)‖ ^ 2) (Ici 0) t := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {N : ℕ} [NeZero N] {ε : Coeff}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the entry `N² π_ij` of the self table with potentials `u` -/
def selfTable (ε : Coeff) (Z : Fin N → V) (u : Fin N → ℝ) (i j : Fin N) : ℝ :=
  Real.exp ((⟪Z i, Z j⟫ - u i - u j) / ε.1)
/-- the row sums -/
def selfRow (ε : Coeff) (Z : Fin N → V) (u : Fin N → ℝ) (i : Fin N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j, selfTable ε Z u i j
-- N017, l. 993
/-- the second moment of `v·(Z_J - Z_i)` in each row -/
theorem row_sq_le {Z : Fin N → V} {u : Fin N → ℝ} (hu : selfRow ε Z u = 1) (v : V) (i : Fin N) :
    (N : ℝ)⁻¹ * ∑ j, selfTable ε Z u i j * ⟪v, Z i - Z j⟫ ^ 2 ≤ 2 * ε.1 * (1 + Real.log (2 * N)) * ‖v‖ ^ 2 := by sorry
end
section
variable {I J : Type} [Fintype I] [Fintype J]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `e^{(c_ij - u_i - v_j)/ε}`, the table divided by the product of the weights -/
def gibbsTable (ε : Coeff) (c : I → J → ℝ) (w : (I → ℝ) × (J → ℝ)) (i : I) (j : J) : ℝ :=
  Real.exp ((c i j - w.1 i - w.2 j) / ε.1)
/-- the potentials `w = (u,v)` of the optimal table: the two marginals and the normalization -/
def IsPotential (ε : Coeff) (a : I → ℝ) (b : J → ℝ) (c : I → J → ℝ) (w : (I → ℝ) × (J → ℝ)) : Prop :=
  (∀ i, ∑ j, b j * gibbsTable ε c w i j = 1) ∧ (∀ j, ∑ i, a i * gibbsTable ε c w i j = 1) ∧
    ∑ i, a i * w.1 i = ∑ j, b j * w.2 j
end
section
variable {I J : Type} [Fintype I] [Fintype J] {ε : Coeff} {a : I → ℝ} {b : J → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the normalized potentials as a function of the matrix; they exist when the weights are positive with mass one -/
def potential (ε : Coeff) (a : I → ℝ) (b : J → ℝ) (c : I → J → ℝ) : (I → ℝ) × (J → ℝ) :=
  Classical.epsilon (IsPotential ε a b c)
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the table with the normalized potentials -/
def optimalTable (ε : Coeff) (a : I → ℝ) (b : J → ℝ) (c : I → J → ℝ) (i : I) (j : J) : ℝ :=
  a i * b j * gibbsTable ε c (potential ε a b c) i j
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {I J : Type} [Fintype I] [Fintype J]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `∑ a_i δ_{x_i}` -/
def weightedPoints {S : Type*} [MeasurableSpace S] (a : I → ℝ) (x : I → S) : Measure S :=
  ∑ i, ENNReal.ofReal (a i) • Measure.dirac (x i)
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {N : ℕ} [NeZero N]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the optimal self table of labelled points -/
def selfPlanTable (ε : Coeff) (X : Fin N → V) : Fin N → Fin N → ℝ :=
  optimalTable ε (fun _ => (N : ℝ)⁻¹) (fun _ => (N : ℝ)⁻¹) fun i j => ⟪X i, X j⟫
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N027, l. 1423; N031, l. 2027
/-- the first three rows of (s2:ranges) at `a = ε m` -/
def ExplicitRange (d : ℕ) (a : ℝ) : Prop :=
  (3 ≤ d ∧ a < 1 / √132) ∨ ((d = 4 ∨ d = 8) ∧ a < 1 / √56) ∨ (9 ≤ d ∧ a < 1 / √12)
/-- `B, φ, h_*, C` serve the target `p` with discrepancy `a`, for all coefficients in `J` -/
def FailsOnBall (J : Set Coeff) (r a : ℝ) (B : Set (PTwo V)) (φ : V → ℝ) (hs C : ℝ) (p : PTwo V) : Prop :=
  ∀ q₀ ∈ B, dist q₀ p < r ∧
    (∀ ε ∈ J, ∀ q, IsFlow (fun _ => ε) p q → q 0 = q₀ → ∀ t ≥ 0, a ≤ gap φ (q t) p) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ξ ζ : ℕ → Ω → V),
      IsSampling P q₀ p ξ ζ → ∀ N₀ : ℕ, 1 ≤ N₀ →
      P {w | ¬ ∀ (N M : ℕ) [NeZero N] [NeZero M], N₀ ≤ N → N₀ ≤ M → ∀ ε ∈ J, ∀ h : ℕ → ℝ,
        (∀ j, 0 < h j ∧ h j ≤ hs) → ∀ k, a ≤ gap φ (particleLaw ε h ξ ζ N M k w) p}
        ≤ ENNReal.ofReal (C / N₀)
/-- `B` is an open `W₂` ball containing positive analytic densities -/
def IsGoodBall (B : Set (PTwo V)) : Prop :=
  (∃ (c : PTwo V) (ρ : ℝ), 0 < ρ ∧ B = Metric.ball c ρ) ∧ ∃ q ∈ B, HasAnalyticDensity q.meas
/-- `O` is relatively open and dense in the class `K` -/
def IsRelOpenDense (K O : Set (PTwo V)) : Prop :=
  O ⊆ K ∧ (∃ G, IsOpen G ∧ O = K ∩ G) ∧ K ⊆ closure O
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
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
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {p s : PTwo V} {ε : Coeff} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ → Lp V 2 P}
-- N061, l. 3112
/-- **(duhamel)**, in `L²` of the label space -/
theorem IsCharacteristicCurve.duhamel (hX : IsCharacteristicCurve (fun _ => ε) p X) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => Real.exp (s - t) • (condMeanLp ε p (X s) + X s - condMeanLp ε (lawOf (X s)) (X s)))
        volume 0 t ∧
      X t = Real.exp (-t) • X 0 +
        ∫ s in (0 : ℝ)..t, Real.exp (s - t) • (condMeanLp ε p (X s) + X s - condMeanLp ε (lawOf (X s)) (X s)) := by sorry
-- N062, l. 3136
/-- **(moment:integral)**: the integral `Z_t` in the Duhamel formula has a Gaussian moment bounded uniformly in time -/
theorem IsCharacteristicCurve.integral_exp_sq_duhamel_le (hX : IsCharacteristicCurve (fun _ => ε) p X) {b : ℝ}
    (hb : 0 < b) (hb' : 8 * b * ε.1 < 1) (hp : Integrable (fun y => Real.exp (4 * b * ‖y‖ ^ 2)) p.meas) {t : ℝ}
    (ht : 0 ≤ t) :
    let Z : Lp V 2 P := ∫ s in (0 : ℝ)..t,
      Real.exp (s - t) • (condMeanLp ε p (X s) + X s - condMeanLp ε (lawOf (X s)) (X s))
    Integrable (fun w => Real.exp (b * ‖Z w‖ ^ 2)) P ∧
      ∫ w, Real.exp (b * ‖Z w‖ ^ 2) ∂P ≤ 1 + 1 / 2 * ∫ y, Real.exp (4 * b * ‖y‖ ^ 2) ∂p.meas +
        1 / 2 * (1 - 8 * b * ε.1) ^ (-(Module.finrank ℝ V : ℝ) / 2) := by sorry
end
end SGF
end
section
open Real Polynomial
open scoped ContDiff
namespace SGF.Line
variable (ε : Coeff)
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the variance `ε/2` -/
def gv : ℝ≥0 := Coeff.nn ε / 2
/-- the law `N(0, ε/2)` -/
def gam : Measure ℝ := gaussianReal 0 (gv ε)
/-- `∫ y^m P(σ(α + t y)) dγ` -/
def J (m : ℕ) (P : ℝ[X]) (p : ℝ × ℝ) : ℝ := ∫ y, y ^ m * P.eval (sigmoid (p.1 + p.2 * y)) ∂gam ε
end SGF.Line
end
section
open Real
namespace SGF.Line
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the two weights -/
def siteW (w : ℝ) : Fin 2 → ℝ := ![w, 1 - w]
/-- the two sites, upper first -/
def sitePos (w R : ℝ) : Fin 2 → ℝ := ![(1 - w) * R, -(w * R)]
/-- the optimal self table of the two sites -/
def selfTable (ε : Coeff) (w R : ℝ) : Fin 2 → Fin 2 → ℝ :=
  optimalTable ε (siteW w) (siteW w) fun i j => ⟪sitePos w R i, sitePos w R j⟫
/-- `s(R)`, the probability in the self plan of the upper site given the upper site -/
def selfProb (ε : Coeff) (w R : ℝ) : ℝ := selfTable ε w R 0 0 / w
variable {ε : Coeff} {w R : ℝ}
-- N070, l. 3529
/-- the table of the marginals, with the upper site listed first -/
lemma selfTable_eq (hw : 0 < w) (hw1 : w < 1) :
    selfTable ε w R 0 0 = w * selfProb ε w R ∧
    selfTable ε w R 0 1 = w * (1 - selfProb ε w R) ∧
    selfTable ε w R 1 0 = w * (1 - selfProb ε w R) ∧
    selfTable ε w R 1 1 = 1 - 2 * w + w * selfProb ε w R := by sorry
-- N070, l. 3529
/-- the ratio of the products on the two diagonals: equation `ratio` -/
lemma selfProb_ratio (hw : 0 < w) (hw1 : w < 1) :
    selfProb ε w R * (1 - 2 * w + w * selfProb ε w R) / (w * (1 - selfProb ε w R) ^ 2)
      = exp (R ^ 2 / ε.1) := by sorry
/-- two atoms with weights `w, 1-w` -/
def IsTwoSite (q : PTwo ℝ) (w R : ℝ) : Prop := q.meas = weightedPoints (siteW w) (sitePos w R)
-- N070, l. 3529
/-- the self plan of the two sites is the optimal table -/
lemma optimalPlan_twoSite (hw : 0 < w) (hw1 : w < 1) {q : PTwo ℝ} (hq : IsTwoSite q w R) :
    optimalPlan ε q q = weightedPoints (fun z : Fin 2 × Fin 2 => selfTable ε w R z.1 z.2)
      fun z => (sitePos w R z.1, sitePos w R z.2) := by sorry
/-- one particle at `(1-1/N)R`, the other `N-1` at `-R/N` -/
def config (N : ℕ) [NeZero N] (R : ℝ) : Fin N → ℝ := fun i =>
  if i = 0 then (1 - (N : ℝ)⁻¹) * R else -((N : ℝ)⁻¹ * R)
-- N070, l. 3529
/-- **Equation `ratio` (line 3529).**  For `N` particles on the line with one at `(1-w)R` and the
others at `-wR`, `w = 1/N`, the self plan is the table `[[ws, w(1-s)], [w(1-s), 1-2w+ws]]` with
`s ∈ (0,1)`, upper site first, and `s(1-2w+ws)/(w(1-s)²) = e^{R²/ε}`. -/
theorem two_site_self_plan (ε : Coeff) (N : ℕ) [NeZero N] (hN : 2 ≤ N) (R : ℝ) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∀ w : ℝ, w = (N : ℝ)⁻¹ →
      optimalPlan ε (empirical (config N R)) (empirical (config N R))
        = weightedPoints (fun z : Fin 2 × Fin 2 =>
            !![w * s, w * (1 - s); w * (1 - s), 1 - 2 * w + w * s] z.1 z.2)
          (fun z => (sitePos w R z.1, sitePos w R z.2)) ∧
      s * (1 - 2 * w + w * s) / (w * (1 - s) ^ 2) = exp (R ^ 2 / ε.1) := by sorry
end SGF.Line
end
section
open Real Polynomial
open scoped ContDiff
namespace SGF.Line
variable (ε : Coeff)
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `ℓ(y) = 1/(1 + e^{-α - Ry/ε})` -/
def ell (α R y : ℝ) : ℝ := (1 + exp (-α - R * y / ε.1))⁻¹
lemma ell_eq (α R y : ℝ) : ell ε α R y = sigmoid (α + R / ε.1 * y) := by sorry
-- N071, l. 3549
/-- the constraint `E ℓ = w` has exactly one solution `α` -/
lemma existsUnique_shift {w : ℝ} (hw : 0 < w) (hw1 : w < 1) (t : ℝ) :
    ∃! α, J ε 0 X (α, t) = w := by sorry
/-- `α(R)` -/
def crossShift (w R : ℝ) : ℝ := Function.invFun (fun a => J ε 0 X (a, R / ε.1)) w
variable {w : ℝ}
-- N071, l. 3549
lemma crossShift_spec (hw : 0 < w) (hw1 : w < 1) (R : ℝ) :
    J ε 0 X (crossShift ε w R, R / ε.1) = w := by sorry
-- N071, l. 3549
/-- `α` is smooth in `R` -/
lemma contDiff_crossShift (hw : 0 < w) (hw1 : w < 1) : ContDiff ℝ ∞ (crossShift ε w) := by sorry
/-- `b = E ℓ² / w` -/
def crossB (w R : ℝ) : ℝ := J ε 0 (X ^ 2) (crossShift ε w R, R / ε.1) / w
-- N071, l. 3549
lemma crossB_eq (w R : ℝ) :
    crossB ε w R = (∫ y, ell ε (crossShift ε w R) R y ^ 2 ∂gam ε) / w := by sorry
end SGF.Line
end
section
open Real Polynomial
namespace SGF.Line
variable (ε : Coeff)
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `F(R) = R/(1-w) ((1-b)/2 - s + w)` -/
def sepF (w R : ℝ) : ℝ := R / (1 - w) * ((1 - crossB ε w R) / 2 - selfProb ε w R + w)
variable {ε} {w R : ℝ}
-- N071, l. 3549
/-- Gaussian integration by parts: `E[Yℓ] / w = R(1-b)/2` -/
lemma cross_moment (hw : 0 < w) (hw1 : w < 1) (R : ℝ) :
    (∫ y, y * ell ε (crossShift ε w R) R y ∂gam ε) / w = R / 2 * (1 - crossB ε w R) := by sorry
-- N071, l. 3549
/-- the conditional means of the cross plan at the two sites -/
lemma condMean_cross (hw : 0 < w) (hw1 : w < 1) (hR : 0 < R) {q γ : PTwo ℝ}
    (hq : IsTwoSite q w R) (hγ : γ.meas = gam ε) :
    condMean ε q γ ((1 - w) * R) = R / 2 * (1 - crossB ε w R) ∧
    condMean ε q γ (-(w * R)) = -(w / (1 - w)) * (R / 2 * (1 - crossB ε w R)) := by sorry
-- N071, l. 3549
/-- for the cross plan the probability of the upper site given `Y ~ p` is `ℓ(Y)` -/
theorem crossPlan_upper (ε : Coeff) {w R : ℝ} (hw : 0 < w) (hw1 : w < 1) (hR : 0 < R)
    {q γ : PTwo ℝ} (hq : IsTwoSite q w R) (hγ : γ.meas = gaussianReal 0 (Coeff.nn ε / 2))
    (A : Set ℝ) (hA : MeasurableSet A) :
    (optimalPlan ε q γ).real ({(1 - w) * R} ×ˢ A)
      = ∫ y in A, ell ε (crossShift ε w R) R y ∂gaussianReal 0 (Coeff.nn ε / 2) := by sorry
-- N071, l. 3549
/-- the conditional means of the self plan at the two sites -/
lemma condMean_self (hw : 0 < w) (hw1 : w < 1) {q : PTwo ℝ} (hq : IsTwoSite q w R) :
    condMean ε q q ((1 - w) * R) = R * (selfProb ε w R - w) ∧
    condMean ε q q (-(w * R)) = -(w / (1 - w)) * (R * (selfProb ε w R - w)) := by sorry
-- N071, l. 3549
/-- the mean velocity vanishes and the separation velocity is `F(R)` -/
lemma velocity_twoSite (hw : 0 < w) (hw1 : w < 1) (hR : 0 < R) {q γ : PTwo ℝ}
    (hq : IsTwoSite q w R) (hγ : γ.meas = gam ε) :
    w * velocity ε q γ ((1 - w) * R) + (1 - w) * velocity ε q γ (-(w * R)) = 0 ∧
    velocity ε q γ ((1 - w) * R) - velocity ε q γ (-(w * R)) = sepF ε w R := by sorry
-- N071, l. 3549
/-- **Equation `sepvel` (line 3549).**  `N ≥ 2` particles, one at `(1-w)R` and the others at `-wR`,
`w = 1/N`, target `p = N(0, ε/2)`: the separation after an Euler step of size `h`, as a signed
difference, is `R + h F(R)`. -/
theorem two_site_separation (ε : Coeff) (N : ℕ) [NeZero N] (hN : 2 ≤ N) (R h : ℝ) (hR : 0 < R)
    {γ : PTwo ℝ} (hγ : γ.meas = gaussianReal 0 (Coeff.nn ε / 2)) (i : Fin N) (hi : i ≠ 0) :
    particleStep ε γ h (config N R) 0 - particleStep ε γ h (config N R) i
      = R + h * sepF ε (N : ℝ)⁻¹ R := by sorry
end SGF.Line
end
section
open Real Polynomial
open scoped ContDiff
namespace SGF.Line
section
variable (ε : Coeff)
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `D = w e^{RY/ε - R²/(4ε)}` -/
def Dv (w R y : ℝ) : ℝ := w * exp (R * y / ε.1 - R ^ 2 / (4 * ε.1))
/-- `c = e^{α + R²/(4ε)} / w` -/
def cv (w R : ℝ) : ℝ := exp (crossShift ε w R + R ^ 2 / (4 * ε.1)) / w
variable {w R : ℝ}
-- N072, l. 3597
/-- **The estimates for `b` (lines 3555-3593)**, uniform for `R²/ε = log(1/w) + a`, `|a| ≤ M`. -/
theorem crossB_estimates (ε : Coeff) (M : ℝ) : ∃ C > 0, ∃ w₀ > 0, ∀ w R : ℝ, 0 < w → w < w₀ →
    0 < R → |R ^ 2 / ε.1 - log (1 / w)| ≤ M →
    1 ≤ cv ε w R ∧ cv ε w R ≤ 1 + C * √w ∧ crossB ε w R ≤ C * √w ∧
      |deriv (crossShift ε w) R| ≤ C * (1 + R) ∧ |deriv (crossB ε w) R| ≤ C * (1 + R) * √w := by sorry
end
section
variable {ε : Coeff}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N072, l. 3597
/-- logarithmic differentiation of equation `ratio` -/
theorem hasDerivAt_selfProb {w : ℝ} (hw : 0 < w) (hw2 : w ≤ 1 / 2) (R : ℝ) :
    HasDerivAt (selfProb ε w) (deriv (selfProb ε w) R) R ∧
    deriv (selfProb ε w) R
        * (1 / selfProb ε w R + w / (1 - 2 * w + w * selfProb ε w R) + 2 / (1 - selfProb ε w R))
      = 2 * R / ε.1 := by sorry
/-- `R > 0` with `R²/ε = log N + a`, `a ∈ [log 2 - 1, log 2 + 1]` -/
def InWindow (ε : Coeff) (N : ℕ) (R : ℝ) : Prop :=
  0 < R ∧ R ^ 2 / ε.1 - log N ∈ Icc (log 2 - 1) (log 2 + 1)
-- N072, l. 3597
/-- for fixed `a`, `s/(1-s)² → e^a` -/
theorem tendsto_selfProb_fixed (ε : Coeff) (a : ℝ) :
    Tendsto (fun N : ℕ => selfProb ε (N : ℝ)⁻¹ (√(ε.1 * (log N + a)))
        / (1 - selfProb ε (N : ℝ)⁻¹ (√(ε.1 * (log N + a)))) ^ 2) atTop (𝓝 (exp a)) := by sorry
-- N072, l. 3597
/-- for all large `N` there is a zero `R_*` of `F` in the window -/
theorem exists_zero_sepF (ε : Coeff) :
    ∀ᶠ N : ℕ in atTop, ∃ R, InWindow ε N R ∧ sepF ε (N : ℝ)⁻¹ R = 0 := by sorry
-- N072, l. 3597
/-- **Equation `logslope` (line 3597).**  Along any choice of zeros of `F` in the window:
`s = (1-b)/2 + w → 1/2`, `s' ~ R/(3ε)`, `-F' = R/(1-w) (s' + b'/2) ~ R²/(3ε) ~ (log N)/3`. -/
theorem slope_at_zero (ε : Coeff) (R : ℕ → ℝ)
    (hR : ∀ᶠ N : ℕ in atTop, InWindow ε N (R N) ∧ sepF ε (N : ℝ)⁻¹ (R N) = 0) :
    (∀ᶠ N : ℕ in atTop, selfProb ε (N : ℝ)⁻¹ (R N)
        = (1 - crossB ε (N : ℝ)⁻¹ (R N)) / 2 + (N : ℝ)⁻¹ ∧
      -deriv (sepF ε (N : ℝ)⁻¹) (R N) = R N / (1 - (N : ℝ)⁻¹)
        * (deriv (selfProb ε (N : ℝ)⁻¹) (R N) + deriv (crossB ε (N : ℝ)⁻¹) (R N) / 2)) ∧
    Tendsto (fun N : ℕ => selfProb ε (N : ℝ)⁻¹ (R N)) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun N : ℕ => deriv (selfProb ε (N : ℝ)⁻¹) (R N) / (R N / (3 * ε.1))) atTop (𝓝 1) ∧
    Tendsto (fun N : ℕ => -deriv (sepF ε (N : ℝ)⁻¹) (R N) / (R N ^ 2 / (3 * ε.1))) atTop (𝓝 1) ∧
    Tendsto (fun N : ℕ => -deriv (sepF ε (N : ℝ)⁻¹) (R N) / log N) atTop (𝓝 (1 / 3)) := by sorry
end
end SGF.Line
end
section
open scoped ContDiff
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m : ℝ} {p : PTwo V} {ε : Coeff} {Ω : Type*} [MeasurableSpace Ω]
-- N075, l. 3709
/-- **(tracklocal)**: local tracking, uniformly over the lists of steps, the initial laws and the targets near `p` -/
theorem IsFlow.exists_local_tracking (hm : 0 < m) (hp : IsStronglyLogConcave m p) {q : ℝ → PTwo V}
    (hq : IsFlow (fun _ => ε) p q) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q₀ p' : PTwo V, dist q₀ (q 0) ≤ 1 → dist p' p ≤ 1 → ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ h : ℕ → ℝ,
      (∀ j, 0 ≤ h j ∧ h j ≤ τ) → ∀ k, time h k ≤ T →
        dist (iterate ε p' h q₀ k) (q (time h k)) ^ 2 ≤ C * (dist q₀ (q 0) ^ 2 + dist p' p + τ) := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- Theorem 2.2, l. 960–981
theorem tracking (ε : Coeff) {m : ℝ} (hm : 0 < m) {p : PTwo V} (hp : IsStronglyLogConcave m p)
    {q : ℝ → PTwo V} (hq : IsFlow (fun _ => ε) p q) :
    (∀ (N : ℕ → ℕ) [∀ n, NeZero (N n)] (x : ∀ n, Fin (N n) → V) (pn : ℕ → PTwo V),
      Tendsto N atTop atTop → (∀ n, (pn n).meas.support.Finite) →
      Tendsto (fun n => dist (empirical (x n)) (q 0) + dist (pn n) p) atTop (𝓝 0) →
      (∀ T : ℝ, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ h : ℕ → ℝ,
        (∀ j, 0 < h j ∧ h j ≤ τ) → ∀ k, time h k ≤ T →
        dist (iterate ε (pn n) h (empirical (x n)) k) (q (time h k)) ^ 2 ≤
          C * (dist (empirical (x n)) (q 0) ^ 2 + dist (pn n) p + τ)) ∧
      (Tendsto q atTop (𝓝 p) → ∀ δ > 0, ∀ᶠ n in atTop, ∀ h : ℕ → ℝ,
        (∀ j, 0 < h j ∧ h j ≤ (descentConst (N n))⁻¹) → ∀ k,
        dist (iterate ε (pn n) h (empirical (x n)) k) (q (time h k)) ≤ δ)) ∧
    (Tendsto q atTop (𝓝 p) → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (ξ ζ : ℕ → Ω → V), IsSampling P (q 0) p ξ ζ →
      ∀ᵐ w ∂P, ∀ δ > 0, ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
        ∀ h : ℕ → ℝ, (∀ j, 0 < h j ∧ h j ≤ (descentConst N)⁻¹) → ∀ k,
        dist (particleLaw ε h ξ ζ N M k w) (q (time h k)) ≤ δ) := by sorry
end
end SGF
namespace SGF.Line
-- N072, l. 3597
attribute [local instance 1001] PolynormableSpace.continuousSMul in
theorem two_site_energy (ε : Coeff) {γ : PTwo ℝ} (hγ : γ.meas = gaussianReal 0 (Coeff.nn ε / 2)) :
    (∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ R > 0,
      HasDerivAt (fun R => sinkhornDiv ε (empirical (config N R)) γ)
        (-((N : ℝ)⁻¹ * (1 - (N : ℝ)⁻¹)) * sepF ε (N : ℝ)⁻¹ R) R) ∧
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ R, InWindow ε N R → sepF ε (N : ℝ)⁻¹ R = 0 →
      let e : ℝ → ℝ := fun R => sinkhornDiv ε (empirical (config N R)) γ
      deriv e R = 0 ∧ HasDerivAt (deriv e) (-((N : ℝ)⁻¹ * (1 - (N : ℝ)⁻¹)) * deriv (sepF ε (N : ℝ)⁻¹) R) R ∧
        0 < deriv (deriv e) R := by sorry
end SGF.Line
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- N016, l. 938; N074, l. 3654
/-- **consistency** (lines 938 and 3654): for `q₀` of finite second moment, `p` with a Gaussian moment and fixed positive
steps, almost surely `W₂(q_k^{N,M}, Q_k) → 0` as `min(N,M) → ∞`, for every fixed `k` -/
theorem consistency (ε : Coeff) {q₀ p : PTwo V} (_hp : HasGaussianMoment p.meas) {h : ℕ → ℝ} (_hh : ∀ j, 0 < h j)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ ζ : ℕ → Ω → V}
    (hs : IsSampling P q₀ p ξ ζ) (k : ℕ) :
    ∀ᵐ w ∂P, ∀ δ > 0, ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ min N M →
      dist (particleLaw ε h ξ ζ N M k w) (iterate ε p h q₀ k) ≤ δ := by sorry
end SGF
end
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q ν p s : PTwo V} {f g : V → ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {l₁ : Measure Ω₁} {l₂ : Measure Ω₂} [IsProbabilityMeasure l₁] [IsProbabilityMeasure l₂]
-- N050, l. 2829
theorem payoff_label_isGreatest (ε : Coeff) (X : Lp V 2 l₁) (Y : Lp V 2 l₂) :
    IsGreatest {a : ℝ | ∃ π, IsCoupling π l₁ l₂ ∧ InformationTheory.klDiv π (l₁.prod l₂) ≠ ⊤ ∧
      a = ∫ z, ⟪X z.1, Y z.2⟫ ∂π - ε.1 * (InformationTheory.klDiv π (l₁.prod l₂)).toReal} (payoff ε (lawOf X) (lawOf Y)) ∧
    ∀ f g, IsDualPair ε (lawOf X) (lawOf Y) f g →
      IsCoupling (expPlan l₁ l₂ (labelExp ε f g X Y)) l₁ l₂ ∧
      (expPlan l₁ l₂ (labelExp ε f g X Y)).map (fun z => (X z.1, Y z.2)) = optimalPlan ε (lawOf X) (lawOf Y) ∧
      InformationTheory.klDiv (expPlan l₁ l₂ (labelExp ε f g X Y)) (l₁.prod l₂) =
        InformationTheory.klDiv (optimalPlan ε (lawOf X) (lawOf Y)) ((lawOf X).meas.prod (lawOf Y).meas) := by sorry
-- N051, l. 2850
theorem label_transfer_klDiv {q' ν' : PTwo V} {f' g' : V → ℝ} {X X' : Ω₁ → V} {Y Y' : Ω₂ → V}
    (h : IsDualPair ε q ν f g) (h' : IsDualPair ε q' ν' f' g')
    (hX : MeasurePreserving X l₁ q.meas) (hY : MeasurePreserving Y l₂ ν.meas)
    (hX' : MeasurePreserving X' l₁ q'.meas) (hY' : MeasurePreserving Y' l₂ ν'.meas) :
    InformationTheory.klDiv (expPlan l₁ l₂ (labelExp ε f' g' X' Y')) (expPlan l₁ l₂ (labelExp ε f g X Y)) ≠ ⊤ ∧
    InformationTheory.klDiv (expPlan l₁ l₂ (labelExp ε f g X Y)) (expPlan l₁ l₂ (labelExp ε f' g' X' Y')) ≠ ⊤ ∧
    ε.1 * ((InformationTheory.klDiv (expPlan l₁ l₂ (labelExp ε f' g' X' Y')) (expPlan l₁ l₂ (labelExp ε f g X Y))).toReal +
        (InformationTheory.klDiv (expPlan l₁ l₂ (labelExp ε f g X Y)) (expPlan l₁ l₂ (labelExp ε f' g' X' Y'))).toReal) =
      ∫ z, (⟪X' z.1, Y' z.2⟫ - ⟪X z.1, Y z.2⟫) ∂(expPlan l₁ l₂ (labelExp ε f' g' X' Y')) -
        ∫ z, (⟪X' z.1, Y' z.2⟫ - ⟪X z.1, Y z.2⟫) ∂(expPlan l₁ l₂ (labelExp ε f g X Y)) := by sorry
end SGF
section
open scoped ContDiff
namespace SGF.CoverText
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {N : ℕ} [NeZero N]
-- N408, l. 3442–3480
/-- **l. 3442-3480**: the first derivative and the exact second derivative of the self payoff; `Z = P Δ` is the
projection onto the functions with vanishing conditional means -/
theorem self_payoff_hessian (ε : Coeff) {N : ℕ} [NeZero N] (X H : Fin N → V) :
    let π := selfPlanTable ε X
    let Δ (i j : Fin N) : ℝ := ⟪H i, X j⟫ + ⟪X i, H j⟫
    let mean0 (Z : Fin N → Fin N → ℝ) : Prop := (∀ i, ∑ j, π i j * Z i j = 0) ∧ ∀ j, ∑ i, π i j * Z i j = 0
    fderiv ℝ (fun X : Fin N → V => payoff ε (empirical X) (empirical X) / 2) X H = 1 / 2 * ∑ i, ∑ j, π i j * Δ i j ∧
    ∃! Z : Fin N → Fin N → ℝ, mean0 Z ∧ (∀ Z', mean0 Z' → ∑ i, ∑ j, π i j * ((Δ i j - Z i j) * Z' i j) = 0) ∧
      (∀ i j, ε.1 * fderiv ℝ (fun X : Fin N → V => Real.log (selfPlanTable ε X i j)) X H = Z i j) ∧
      iteratedFDeriv ℝ 2 (fun X : Fin N → V => payoff ε (empirical X) (empirical X) / 2) X ![H, H] =
        ∑ i, ∑ j, π i j * ⟪H i, H j⟫ + (2 * ε.1)⁻¹ * ∑ i, ∑ j, π i j * Z i j ^ 2 := by sorry
end SGF.CoverText
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- N004, l. 536
/-- **l. 531–544 and 1529–1537**: the discrepancy between the two observed sample averages. `H` is the last conclusion of Theorem 2.6 for one pair `q₀, p`; with that
theorem the conclusion holds for the examples near a Gaussian, with the same `φ` and the same bound on the steps -/
theorem sample_observation (ε : Coeff) {q₀ p : PTwo V} {φ : V → ℝ} (hφ : IsCutoff φ) {hs : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ ζ : ℕ → Ω → V} (hS : IsSampling P q₀ p ξ ζ)
    (H : ∀ δ > 0, ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
      P {w | ¬ ∀ h : ℕ → ℝ, (∀ i, 0 < h i ∧ h i ≤ hs) → ∀ k, 1 / 2 ≤ gap φ (particleLaw ε h ξ ζ N M k w) p} ≤ ENNReal.ofReal δ) :
    ∀ δ > 0, ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
      P {w | ¬ ∀ h : ℕ → ℝ, (∀ i, 0 < h i ∧ h i ≤ hs) → ∀ k,
        1 / 4 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, φ (particles ε (empirical fun j : Fin M => ζ j w) h (fun i : Fin N => ξ i w) k i) -
          (M : ℝ)⁻¹ * ∑ j : Fin M, φ (ζ j w)} ≤ ENNReal.ofReal δ := by sorry
-- l. 520–523, 1081–1086
/-- **l. 520–523 and 1081–1086**: for a nondegenerate Gaussian target and an initial density, almost surely the particles are close to the target as soon as the two sample
sizes and the elapsed time are large, for every admissible choice of the steps and of the stopping time -/
theorem gaussian_samples {d : ℕ} [NeZero d] (ε : Coeff) (b : E d) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {γ q₀ : PTwo (E d)}
    (hγ : γ.meas = multivariateGaussian b S) (hq : q₀.meas ≪ volume) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ ζ : ℕ → Ω → E d} (hs : IsSampling P q₀ γ ξ ζ) :
    ∀ᵐ w ∂P, ∀ δ > 0, ∃ (n₀ : ℕ) (T : ℝ), ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M → ∀ h : ℕ → ℝ,
      (∀ j, 0 < h j ∧ h j ≤ (descentConst N)⁻¹) → ∀ k, T ≤ time h k → dist (particleLaw ε h ξ ζ N M k w) γ ≤ δ := by sorry
end
-- N004, l. 536
/-- **N004**, l. 531–544, 1529–1537: Theorem 2.6 with the observed average of the target sample in place of `p` -/
theorem near_gaussian_observation : ∃ D : ℝ → ℕ, ∀ (d : ℕ) (ε : Coeff) (Λ : Matrix (Fin d) (Fin d) ℝ),
    Λ.PosDef → ∀ lam, IsGreatest (spectrum ℝ Λ) lam →
    (ExplicitRange d (ε.1 * lam) ∨ (D (ε.1 * lam) ≤ d ∧ ε.1 * lam < 1 / √2)) →
    ∃ (p q₀ : ℕ → PTwo (E d)) (v : ℕ → E d → ℝ), (∀ j, ¬ IsGaussian (p j).meas) ∧
      (∀ j, HasAnalyticDensity (p j).meas ∧ HasAnalyticDensity (q₀ j).meas) ∧
      (∀ j, ContDiff ℝ ∞ (v j) ∧ (p j).meas = (multivariateGaussian 0 Λ⁻¹).withDensity
        fun x => ENNReal.ofReal (Real.exp (v j x))) ∧
      (∀ k : ℕ, ∀ δ > 0, ∀ᶠ j in atTop, ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i (v j) x‖ ≤ δ) ∧
      Tendsto (fun j => dist (q₀ j) (p j)) atTop (𝓝 0) ∧
      ∀ j, ∃ φ : E d → ℝ, IsCutoff φ ∧
        (∀ q, IsFlow (fun _ => ε) (p j) q → q 0 = q₀ j → ∀ t ≥ 0, 1 / 2 ≤ gap φ (q t) (p j)) ∧
        ∃ hs > 0, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (ξ ζ : ℕ → Ω → E d), IsSampling P (q₀ j) (p j) ξ ζ →
          (∀ δ > 0, ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
            P {w | ¬ ∀ (h : ℕ → ℝ), (∀ i, 0 < h i ∧ h i ≤ hs) → ∀ k,
              1 / 2 ≤ gap φ (particleLaw ε h ξ ζ N M k w) (p j)} ≤ ENNReal.ofReal δ) ∧
          ∀ δ > 0, ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
            P {w | ¬ ∀ (h : ℕ → ℝ), (∀ i, 0 < h i ∧ h i ≤ hs) → ∀ k,
              1 / 4 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, φ (particles ε (empirical fun j : Fin M => ζ j w) h (fun i : Fin N => ξ i w) k i) -
                (M : ℝ)⁻¹ * ∑ i : Fin M, φ (ζ i w)} ≤ ENNReal.ofReal δ := by sorry
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the flow from `q₀` stays at a distance `c > 0` from `p` while the coefficient is kept at `ε`, for as long as we please, and converges to `p` if the
coefficient then decreases to zero; `c` depends neither on the time `T` nor on the later coefficients -/
def KeptThenConverges (ε : Coeff) (p q₀ : PTwo V) : Prop :=
  ∃ c : ℝ, 0 < c ∧ (∀ q, IsFlow (fun _ => ε) p q → q 0 = q₀ → ∀ t ≥ 0, c ≤ dist (q t) p) ∧
    ∀ T ≥ 0, ∀ e : ℝ → Coeff, (∀ t ∈ Icc 0 T, e t = ε) → AntitoneOn (fun t => (e t).1) (Ici 0) → Tendsto (fun t => (e t).1) atTop (𝓝 0) →
      (∃ q, IsFlow e p q ∧ q 0 = q₀) ∧
        ∀ q, IsFlow e p q → q 0 = q₀ → (∀ t ∈ Icc 0 T, c ≤ dist (q t) p) ∧ Tendsto q atTop (𝓝 p)
-- l. 279–283; 698–701
/-- **l. 698–701**: a discrepancy seen by one Lipschitz function for all time is enough -/
theorem kept_of_gap (ε : Coeff) {p q₀ : PTwo V} (hp : HasGaussianMoment p.meas) (hq : q₀.meas ≪ volume) {φ : V → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ) {a : ℝ}
    (ha : 0 < a) (H : ∀ q, IsFlow (fun _ => ε) p q → q 0 = q₀ → ∀ t ≥ 0, a ≤ gap φ (q t) p) : KeptThenConverges ε p q₀ := by sorry
-- l. 279–283; 698–701
/-- **l. 698–701** for the counterexamples of Theorem 2.6; the first five clauses are those of the theorem -/
theorem near_gaussian_kept : ∃ D : ℝ → ℕ, ∀ (d : ℕ) (ε : Coeff) (Λ : Matrix (Fin d) (Fin d) ℝ),
    Λ.PosDef → ∀ lam, IsGreatest (spectrum ℝ Λ) lam →
    (ExplicitRange d (ε.1 * lam) ∨ (D (ε.1 * lam) ≤ d ∧ ε.1 * lam < 1 / √2)) →
    ∃ (p q₀ : ℕ → PTwo (E d)) (v : ℕ → E d → ℝ), (∀ j, ¬ IsGaussian (p j).meas) ∧
      (∀ j, HasAnalyticDensity (p j).meas ∧ HasAnalyticDensity (q₀ j).meas) ∧
      (∀ j, ContDiff ℝ ∞ (v j) ∧ (p j).meas = (multivariateGaussian 0 Λ⁻¹).withDensity
        fun x => ENNReal.ofReal (Real.exp (v j x))) ∧
      (∀ k : ℕ, ∀ δ > 0, ∀ᶠ j in atTop, ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i (v j) x‖ ≤ δ) ∧
      Tendsto (fun j => dist (q₀ j) (p j)) atTop (𝓝 0) ∧
      ∀ j, KeptThenConverges ε (p j) (q₀ j) := by sorry
-- l. 279–283; 698–701
/-- **l. 698–701** for the counterexamples of Theorem 2.7: the targets of an open dense set at each distance `r`, and one analytic target for all `r` -/
theorem generic_kept : ∃ D : ℝ → ℝ → ℕ, ∀ (d : ℕ) (ε : Coeff) (m L : ℝ), 0 < m → m < L →
    (ExplicitRange d (ε.1 * m) ∨ (D (ε.1 * m) (ε.1 * L) ≤ d ∧ ε.1 * m < 1 / √2)) →
    (∀ r > 0, ∃ O : Set (PTwo (E d)), IsRelOpenDense (targetClass ⊤ m L) O ∧
      ∀ p ∈ O, ∃ q₀ : PTwo (E d), HasAnalyticDensity q₀.meas ∧ dist q₀ p < r ∧ KeptThenConverges ε p q₀) ∧
    ∃ p ∈ targetClass ⊤ m L, HasAnalyticDensity p.meas ∧
      ∀ r > 0, ∃ q₀ : PTwo (E d), HasAnalyticDensity q₀.meas ∧ dist q₀ p < r ∧ KeptThenConverges ε p q₀ := by sorry
-- l. 279–283; 698–701
/-- **l. 698–701** for the counterexamples of Theorem 2.11 with Gaussian initial data: every absolutely continuous initial measure near the standard Gaussian,
in particular the Gaussian itself, and every target of the class near `p` -/
theorem gaussian_start_kept : ∀ᶠ d : ℕ in atTop, ∀ δ > 0, ∃ ε₀ : ℝ, ∀ ε : Coeff, ε₀ ≤ ε.1 →
    ∃ (p : PTwo (E d)) (U : E d → ℝ) (m : ℝ), HasPotential p U ∧ AnalyticOnNhd ℝ U univ ∧ ∫ x, x ∂p.meas = 0 ∧ 0 < m ∧ HessianGE m U ∧
      HessianLE ((1 + δ) * m) U ∧ ∀ γ : PTwo (E d), γ.meas = stdGaussian (E d) → KeptThenConverges ε p γ ∧
      ∃ 𝒱 𝒰 : Set (PTwo (E d)), IsOpen 𝒱 ∧ γ ∈ 𝒱 ∧ IsOpen 𝒰 ∧ p ∈ 𝒰 ∧
        ∀ q₀ ∈ 𝒱, q₀.meas ≪ volume → ∀ p' ∈ 𝒰 ∩ targetClass ⊤ m ((1 + δ) * m), KeptThenConverges ε p' q₀ := by sorry
-- l. 279–283; 698–701
/-- **l. 698–701** for the counterexamples of Corollary 7.2, with an anisotropic Gaussian as initial measure and every coefficient -/
theorem anisotropic_start_kept : ∀ᶠ d : ℕ in atTop, ∀ δ > 0, ∀ ε : Coeff,
    ∃ (S : Matrix (Fin d) (Fin d) ℝ) (γ p : PTwo (E d)) (U : E d → ℝ) (m : ℝ), S.PosDef ∧ (∀ c : ℝ, S ≠ c • 1) ∧ γ.meas = multivariateGaussian 0 S ∧
      HasPotential p U ∧ AnalyticOnNhd ℝ U univ ∧ 0 < m ∧ HessianGE m U ∧ HessianLE ((1 + δ) * m) U ∧ KeptThenConverges ε p γ := by sorry
-- l. 279–283; 698–701
/-- **l. 698–701** for the lower bound of Theorem 2.13: absolutely continuous initial measures in the ball `B`, all targets of the class near `p` -/
theorem sharp_kept (d : ℕ) (hd : 3 ≤ d) (Λ : ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ (m L : ℝ) (ε : Coeff), 0 < m → m < L → L / m = Λ → m * ε.1 < δ →
    ∃ p ∈ targetClass (V := E d) ⊤ m L, HasAnalyticDensity p.meas ∧ ∃ B 𝒰 : Set (PTwo (E d)), IsGoodBall B ∧ IsOpen 𝒰 ∧ p ∈ 𝒰 ∧
      ∀ p' ∈ 𝒰 ∩ targetClass ⊤ m L, ∀ q₀ ∈ B, q₀.meas ≪ volume → KeptThenConverges ε p' q₀ := by sorry
end
end SGF
end

end

end
