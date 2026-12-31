module

public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Stability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry
public import Mathlib

/-!
# The Sinkhorn gradient flow and its approximation by particles, part 1 of 2

Statements from M. Rosenzweig, *Convergence and nonconvergence of the Wasserstein gradient flow of the Sinkhorn
divergence*, manuscript dated December 26, 2026. Theorem 2.1: For a target p ~ exp(-U) with U in C^2 and Hess U >= m
> 0, the characteristic equation of the flow has a unique global solution from every initial law with finite second
moment; it is stable in W_2 with constant exp(t/(m eps)), dissipates the divergence, has relatively compact orbits
with stationary limits, and preserves absolute continuity at finite times. Lemma 3.1: The Sinkhorn divergence is
bounded from below by a squared L^2 distance of smoothed self potentials, so it vanishes only if the two laws agree;
the self plan has sub-Gaussian displacements. Lemma 3.3: The cross term of the velocity is Lipschitz in L^2 with
constant 1/(m eps), the self term is monotone, and the velocity depends continuously on the target. Lemma 3.4: Along
the flow from an absolutely continuous law the time average of the mean divergence of the velocity has nonpositive
upper limit; so some stationary limit has at least the variance of the target. Proposition 3.5: One particle step of
size h decreases the Sinkhorn divergence by at least h(1 - h L_N/2) times the squared velocity, with L_N = 5 + 4
log(2N). Proposition 3.6: The logarithm in the restriction on the step is needed: for steps with liminf h_N log N > 6
there are configurations whose divergence increases in one step.

It also states 77 further claims of the text, the proofs and the appendices (l. 200 to 3658 of the manuscript), for
example: C_eps(p,p) > 0 unless p is a point mass; dual potentials and the everywhere-defined conditional law;
B_{q,nu}; cooling fails from a point mass: absolute continuity of q_0 cannot be dropped; stability of the velocity
under trimming a small mass; Jacobian formula for the characteristic map; absolute continuity preserved.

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
/-- `∫ φ d(q-p)` -/
def gap (φ : V → ℝ) (q p : PTwo V) : ℝ := ∫ x, φ x ∂q.meas - ∫ x, φ x ∂p.meas
/-- the variance `∫ |x - mean|² dq` -/
def totalVar (q : PTwo V) : ℝ := ∫ x, ‖x - ∫ y, y ∂q.meas‖ ^ 2 ∂q.meas
/-- `L_N = 5 + 4 log(2N)` -/
def descentConst (N : ℕ) : ℝ := 5 + 4 * Real.log (2 * N)
end
/-- the Euclidean space `ℝ^d` -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `σ_q = e^{(|x|²/2 - f)/ε} q`, with `f` the symmetric self potential -/
def selfFactor (ε : Coeff) (q : PTwo V) (f : V → ℝ) : Measure V :=
  q.meas.withDensity fun x => ENNReal.ofReal (Real.exp ((‖x‖ ^ 2 / 2 - f x) / ε.1))
/-- `k * σ` -/
def smoothFactor (ε : Coeff) (σ : Measure V) (z : V) : ℝ :=
  ∫ x, (2 / (Real.pi * ε.1)) ^ ((Module.finrank ℝ V : ℝ) / 4) * Real.exp (-‖z - x‖ ^ 2 / ε.1) ∂σ
/-- divergence of a vector field -/
def divergence (F : V → V) (x : V) : ℝ := LinearMap.trace ℝ V (fderiv ℝ F x).toLinearMap
/-- `A(q,ν)` of (s2:payoff) -/
def payoff (ε : Coeff) (q ν : PTwo V) : ℝ :=
  (∫ x, ‖x‖ ^ 2 ∂q.meas) / 2 + (∫ x, ‖x‖ ^ 2 ∂ν.meas) / 2 - entropicCost ε q ν
-- F1 (core fact)
theorem dist_sq_isLeast (q p : PTwo V) :
    (∃ π, IsCoupling π q.meas p.meas ∧ ENNReal.ofReal (dist q p ^ 2) = ∫⁻ z, ‖z.1 - z.2‖ₑ ^ 2 ∂π) ∧
    ∀ π, IsCoupling π q.meas p.meas → ENNReal.ofReal (dist q p ^ 2) ≤ ∫⁻ z, ‖z.1 - z.2‖ₑ ^ 2 ∂π := by sorry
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
end SGF
section
open scoped ContDiff
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- F6 (core fact)
theorem target_moments {U : V → ℝ} {m : ℝ} (hm : 0 < m) (hU : ContDiff ℝ 2 U) (h : HessianGE m U) :
    Integrable (fun x => Real.exp (-U x)) volume ∧ IsProbabilityMeasure (volume.tilted fun x : V => -U x) ∧
      HasFiniteMoment 2 (volume.tilted fun x : V => -U x) ∧ HasGaussianMoment (volume.tilted fun x : V => -U x) := by sorry
end SGF
end
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q ν : PTwo V} {f g f' g' : V → ℝ}
namespace IsDualPair
-- N041, l. 2430
/-- potentials are unique up to an additive constant -/
theorem unique (h : IsDualPair ε q ν f g) (h' : IsDualPair ε q ν f' g') :
    ∃ a, f =ᵐ[q.meas] (fun x => f' x + a) ∧ g =ᵐ[ν.meas] fun y => g' y - a := by sorry
end IsDualPair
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
/-- `s` is stationary: the velocity `V_{s,p}` vanishes on the support of `s` -/
def IsStationary (ε : Coeff) (s p : PTwo V) : Prop := ∀ x ∈ s.meas.support, velocity ε s p x = 0
end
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
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- existence statement behind a definition
/-- the image of a law of finite second moment under one step has finite second moment -/
theorem hasFiniteMoment_step (ε : Coeff) (p : PTwo V) (h : ℝ) (q : PTwo V) :
    AEMeasurable (fun x => x + h • velocity ε q p x) q.meas ∧
      HasFiniteMoment 2 (q.meas.map fun x => x + h • velocity ε q p x) := by sorry
end SGF
section
open scoped ContDiff
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- one step of (eq:iteration) on labelled positions -/
def particleStep (ε : Coeff) (p : PTwo V) (h : ℝ) {N : ℕ} [NeZero N] (x : Fin N → V) : Fin N → V :=
  fun i => x i + h • velocity ε (empirical x) p (x i)
-- F2 (core fact)
theorem entropicCost_isLeast (ε : Coeff) (q ν : PTwo V) :
    ENNReal.ofReal (entropicCost ε q ν) = ∫⁻ z, halfSqCost z ∂optimalPlan ε q ν +
        (Coeff.nn ε : ℝ≥0∞) * InformationTheory.klDiv (optimalPlan ε q ν) (q.meas.prod ν.meas) ∧
    IsCoupling (optimalPlan ε q ν) q.meas ν.meas ∧
    ∀ π, IsCoupling π q.meas ν.meas → ENNReal.ofReal (entropicCost ε q ν) ≤ ∫⁻ z, halfSqCost z ∂π +
        (Coeff.nn ε : ℝ≥0∞) * InformationTheory.klDiv π (q.meas.prod ν.meas) := by sorry
-- F3 (core fact); N008, l. 748; N041, l. 2430
theorem isDualPair_spec (ε : Coeff) (q ν : PTwo V) :
    (∃ f g, IsDualPair ε q ν f g) ∧ (∃ f, IsDualPair ε q q f f) ∧
    ∀ f g, IsDualPair ε q ν f g → Integrable f q.meas ∧ Integrable g ν.meas ∧
      optimalPlan ε q ν = (q.meas.prod ν.meas).withDensity fun z =>
        ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - f z.1 - g z.2) / ε.1)) := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {f g : V → ℝ}
-- N007, l. 737; F9 (core fact); N041, l. 2430
theorem payoff_spec (ε : Coeff) (q ν : PTwo V) :
    (∀ f g, IsDualPair ε q ν f g → payoff ε q ν = ∫ x, f x ∂q.meas + ∫ y, g y ∂ν.meas) ∧
    IsGreatest {a : ℝ | ∃ π, IsCoupling π q.meas ν.meas ∧
      InformationTheory.klDiv π (q.meas.prod ν.meas) ≠ ⊤ ∧
      a = ∫ z, ⟪z.1, z.2⟫ ∂π - ε.1 * (InformationTheory.klDiv π (q.meas.prod ν.meas)).toReal}
      (payoff ε q ν) := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `K(x,y) = e^{-|x-y|²/(2ε)}` as an extended nonnegative number -/
def gaussK (ε : Coeff) (x y : V) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (2 * ε.1)))
/-- `k(z) = (2/(πε))^{d/4} e^{-|z|²/ε}` -/
def gaussk (ε : Coeff) (z : V) : ℝ :=
  (2 / (Real.pi * ε.1)) ^ ((Module.finrank ℝ V : ℝ) / 4) * Real.exp (-‖z‖ ^ 2 / ε.1)
-- N043, l. 2534
theorem lintegral_gaussk_mul (ε : Coeff) (x y : V) :
    ∫⁻ z, ENNReal.ofReal (gaussk ε (z - x)) * ENNReal.ofReal (gaussk ε (z - y)) = gaussK ε x y := by sorry
/-- `k * σ` as an extended nonnegative function -/
def gaussConv (ε : Coeff) (σ : Measure V) (z : V) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (gaussk ε (z - x)) ∂σ
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q ν : PTwo V} {f g : V → ℝ}
-- N043, l. 2534
/-- `‖k * σ_q‖₂ = 1`, (selfnorm) -/
theorem IsDualPair.lintegral_gaussConv_sq (h : IsDualPair ε q q f f) :
    ∫⁻ z, gaussConv ε (selfFactor ε q f) z ^ 2 = 1 := by sorry
-- N043, l. 2534
/-- `K σ_q ≤ 1` everywhere, (selfnorm) -/
theorem IsDualPair.lintegral_gaussK_le_one (h : IsDualPair ε q q f f) (x : V) :
    ∫⁻ y, gaussK ε x y ∂(selfFactor ε q f) ≤ 1 := by sorry
-- N007, l. 737
theorem sinkhornDiv_eq_payoff (ε : Coeff) (q ν : PTwo V) :
    sinkhornDiv ε q ν = payoff ε q q / 2 + payoff ε ν ν / 2 - payoff ε q ν := by sorry
-- N043, l. 2534
/-- `q = (K σ_q) σ_q` -/
theorem IsDualPair.eq_withDensity_factor (h : IsDualPair ε q q f f) :
    q.meas = (selfFactor ε q f).withDensity fun x => ∫⁻ y, gaussK ε x y ∂(selfFactor ε q f) := by sorry
-- Lemma 3.1, l. 2497–2516; N013, l. 882
theorem self_factor (ε : Coeff) :
    (∀ (q : PTwo V) (v : V), ∫⁻ z, ENNReal.ofReal (Real.exp ⟪v, z.1 - z.2⟫) ∂optimalPlan ε q q ≤
      ENNReal.ofReal (Real.exp (ε.1 * ‖v‖ ^ 2 / 2))) ∧
    (∀ (q : PTwo V) (a : ℝ), 0 < a → a < 1 / (2 * ε.1) →
      ∫⁻ z, ENNReal.ofReal (Real.exp (a * ‖z.1 - z.2‖ ^ 2)) ∂optimalPlan ε q q ≤
        ENNReal.ofReal ((1 - 2 * a * ε.1) ^ (-(Module.finrank ℝ V : ℝ) / 2))) ∧
    (∀ (q ν : PTwo V) (f g : V → ℝ), IsDualPair ε q q f f → IsDualPair ε ν ν g g →
      MemLp (smoothFactor ε (selfFactor ε q f) - smoothFactor ε (selfFactor ε ν g)) 2 volume ∧
      ε.1 / 2 * ∫ z, (smoothFactor ε (selfFactor ε q f) z - smoothFactor ε (selfFactor ε ν g) z) ^ 2
        ≤ sinkhornDiv ε q ν) ∧
    ∀ q ν : PTwo V, sinkhornDiv ε q ν = 0 ↔ q = ν := by sorry
end
end SGF
end
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q ν : PTwo V} {f g : V → ℝ} {x₀ : V}
-- N008, l. 748; N044, l. 2640
theorem rowLaw_eq_tilted (hx : Integrable (fun y => Real.exp ((⟪x₀, y⟫ - g y) / ε.1)) ν.meas) (x : V) :
    rowLaw ε ν g x = (rowLaw ε ν g x₀).tilted fun y => ⟪(ε.1)⁻¹ • (x - x₀), y⟫ := by sorry
end SGF
section
open scoped ContDiff
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- F4 (core fact)
theorem condMean_spec (ε : Coeff) (q ν : PTwo V) :
    (∀ f g, IsDualPair ε q ν f g → ∀ x, condMean ε q ν x = ∫ y, y ∂(rowLaw ε ν g x)) ∧
    ((optimalPlan ε q ν)[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[optimalPlan ε q ν]
      fun z => condMean ε q ν z.1) ∧
    ∀ f g, IsDualPair ε q ν f g →
      (∀ᵐ x ∂q.meas, RowFinite ε ν g x) ∧ (HasGaussianMoment ν.meas ∨ ν = q → ∀ x, RowFinite ε ν g x) := by sorry
-- F5 (core fact)
theorem isStationary_iff (ε : Coeff) {s p : PTwo V} (hp : HasGaussianMoment p.meas) :
    IsStationary ε s p ↔ ∀ᵐ x ∂s.meas, velocity ε s p x = 0 := by sorry
end SGF
end
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q p : PTwo V} {f g : V → ℝ} {m : ℝ}
-- N052, l. 2906
/-- the covariance of every conditional law of the cross plan is at most `I/m` -/
theorem IsDualPair.variance_inner_rowLaw_cross_le (h : IsDualPair ε q p f g) (hp : IsStronglyLogConcave m p)
    (hm : 0 < m) (x v : V) : variance (fun y => ⟪v, y⟫) (rowLaw ε p g x) ≤ ‖v‖ ^ 2 / m := by sorry
-- N052, l. 2906
/-- the centred exponential moments of every conditional law of the cross plan -/
theorem IsDualPair.integral_exp_inner_sub_rowLaw_cross_le (h : IsDualPair ε q p f g)
    (hp : IsStronglyLogConcave m p) (hm : 0 < m) (x v : V) :
    ∫ y, Real.exp (⟪v, y⟫ - ∫ z, ⟪v, z⟫ ∂(rowLaw ε p g x)) ∂(rowLaw ε p g x) ≤ Real.exp (‖v‖ ^ 2 / (2 * m)) := by sorry
end SGF
section
open scoped ContDiff
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {Ω Ω₁ Ω₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P : Measure Ω} {l₁ : Measure Ω₁} {l₂ : Measure Ω₂} [IsProbabilityMeasure P] [IsProbabilityMeasure l₁] [IsProbabilityMeasure l₂]
-- Lemma 3.3, l. 2869–2881
theorem cross_lipschitz_self_monotone (ε : Coeff) {m : ℝ} (hm : 0 < m) {p : PTwo V}
    (hp : IsStronglyLogConcave m p) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Z : Lp V 2 P) :
    eLpNorm (fun w => condMean ε (lawOf X) p (X w) - condMean ε (lawOf Z) p (Z w)) 2 P ≤
      ENNReal.ofReal ((m * ε.1)⁻¹ * ‖X - Z‖) ∧
    0 ≤ ∫ w, ⟪X w - Z w, condMean ε (lawOf X) (lawOf X) (X w) -
      condMean ε (lawOf Z) (lawOf Z) (Z w)⟫ ∂P ∧
    ∀ p' : PTwo V, eLpNorm (fun w => velocity ε (lawOf X) p' (X w) - velocity ε (lawOf X) p (X w)) 2 P ≤
      ENNReal.ofReal (dist p p' + √(4 * ‖X‖ * dist p p' / (m * ε.1))) := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m : ℝ} {p : PTwo V}
namespace IsCharacteristicCurve
variable {X Y : ℝ → Lp V 2 P}
-- N058, l. 3058
/-- (stability) for a constant coefficient -/
theorem norm_sub_le {ε : Coeff} (hm : 0 < m) (hp : IsStronglyLogConcave m p)
    (hX : IsCharacteristicCurve (fun _ => ε) p X) (hY : IsCharacteristicCurve (fun _ => ε) p Y) {t : ℝ} (ht : 0 ≤ t) :
    ‖X t - Y t‖ ≤ Real.exp (t / (m * ε.1)) * ‖X 0 - Y 0‖ := by sorry
end IsCharacteristicCurve
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
-- F7 (core fact); N010, l. 786
/-- **F7** -/
theorem isFlow_iff (ε : Coeff) {m : ℝ} (hm : 0 < m) {p : PTwo V} (hp : IsStronglyLogConcave m p) (q : ℝ → PTwo V)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X₀ : Lp V 2 P) (h₀ : lawOf X₀ = q 0) :
    IsFlow (fun _ => ε) p q ↔
      ∃ X : ℝ → Lp V 2 P, X 0 = X₀ ∧ IsCharacteristicCurve (fun _ => ε) p X ∧ ∀ t ≥ 0, q t = lawOf (X t) := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Ω : Type*} [MeasurableSpace Ω] {p : PTwo V}
-- N059, l. 3072
/-- **(diss)** -/
theorem IsFlow.hasDerivWithinAt_sinkhornDiv {ε : Coeff} {q : ℝ → PTwo V} (hq : IsFlow (fun _ => ε) p q) {t : ℝ}
    (ht : 0 ≤ t) : HasDerivWithinAt (fun s => sinkhornDiv ε (q s) p)
      (-∫ x, ‖velocity ε (q t) p x‖ ^ 2 ∂(q t).meas) (Ici 0) t := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
-- Theorem 2.1, l. 843–857
theorem wellposed.{u} (ε : Coeff) {m : ℝ} (hm : 0 < m) {p : PTwo V} (hp : IsStronglyLogConcave m p) :
    (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X₀ : Lp V 2 P),
      (∃ X : ℝ → Lp V 2 P, X 0 = X₀ ∧ IsCharacteristicCurve (fun _ => ε) p X ∧
        ContDiffOn ℝ 1 X (Ici 0)) ∧
      ∀ X Y : ℝ → Lp V 2 P, X 0 = X₀ → Y 0 = X₀ → IsCharacteristicCurve (fun _ => ε) p X →
        IsCharacteristicCurve (fun _ => ε) p Y → EqOn X Y (Ici 0)) ∧
    (∀ q₀ : PTwo V, ∃ q, IsFlow (fun _ => ε) p q ∧ q 0 = q₀) ∧
    (∀ q q', IsFlow (fun _ => ε) p q → IsFlow (fun _ => ε) p q' →
      ∀ t ≥ 0, dist (q t) (q' t) ≤ Real.exp (t / (m * ε.1)) * dist (q 0) (q' 0)) ∧
    ∀ q, IsFlow (fun _ => ε) p q →
      (∀ t ≥ 0, HasDerivWithinAt (fun s => sinkhornDiv ε (q s) p)
        (-∫ x, ‖velocity ε (q t) p x‖ ^ 2 ∂(q t).meas) (Ici 0) t) ∧
      IsCompact (closure (q '' Ici 0)) ∧
      (∀ s, MapClusterPt s atTop q → IsStationary ε s p ∧ HasGaussianMoment s.meas) ∧
      ((q 0).meas ≪ volume → ∀ t ≥ 0, (q t).meas ≪ volume) := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- Proposition 3.5, l. 3400–3411; N017, l. 993
theorem empirical_descent (ε : Coeff) {N : ℕ} [NeZero N] (ν : PTwo V) :
    (ContDiff ℝ 2 (fun X : Fin N → V => payoff ε (empirical X) (empirical X) / 2) ∧
      ∀ X H : Fin N → V,
        0 ≤ iteratedFDeriv ℝ 2 (fun X : Fin N → V => payoff ε (empirical X) (empirical X) / 2) X ![H, H] ∧
        iteratedFDeriv ℝ 2 (fun X : Fin N → V => payoff ε (empirical X) (empirical X) / 2) X ![H, H] ≤
          descentConst N * ((N : ℝ)⁻¹ * ∑ i, ‖H i‖ ^ 2)) ∧
    ∀ (X : Fin N → V) (h : ℝ), 0 < h →
      sinkhornDiv ε (empirical (particleStep ε ν h X)) ν - sinkhornDiv ε (empirical X) ν ≤
        -h * (1 - h * descentConst N / 2) *
          ((N : ℝ)⁻¹ * ∑ i, ‖velocity ε (empirical X) ν (X i)‖ ^ 2) := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {q ν p : PTwo V} {m : ℝ}
-- N014, l. 895
/-- `E |X - X'|² ≤ d ε` for the self plan, from the exponential bound (eq:subgauss) at zero -/
theorem integral_norm_sub_sq_self_le (ε : Coeff) (q : PTwo V) :
    ∫ z, ‖z.1 - z.2‖ ^ 2 ∂optimalPlan ε q q ≤ Module.finrank ℝ V * ε.1 := by sorry
-- N067, l. 3310
/-- N067: `div V ≤ d / (m ε)` everywhere -/
theorem divergence_velocity_le (ε : Coeff) (q : PTwo V) (hm : 0 < m) (hp : IsStronglyLogConcave m p)
    (hp' : HasGaussianMoment p.meas) (x : V) : divergence (velocity ε q p) x ≤ Module.finrank ℝ V / (m * ε.1) := by sorry
-- N067, l. 3310
/-- N067: the negative part of the divergence of the velocity has integral at most `d` -/
theorem integral_negPart_divergence_velocity_le (ε : Coeff) (q : PTwo V) (hp : HasGaussianMoment p.meas) :
    ε.1 * ∫ x, (divergence (velocity ε q p) x)⁻ ∂q.meas ≤ Module.finrank ℝ V * ε.1 := by sorry
-- N067a, l. 3321–3328, 1127–1128
/-- the mean divergence of the velocity (the total variance identity, lines 3326–3331) -/
theorem integral_divergence_velocity (ε : Coeff) (q : PTwo V) (hp : HasGaussianMoment p.meas) :
    Integrable (divergence (velocity ε q p)) q.meas ∧ ε.1 * ∫ x, divergence (velocity ε q p) x ∂q.meas =
      (∫ y, ‖y‖ ^ 2 ∂p.meas - ∫ x, ‖condMean ε q p x‖ ^ 2 ∂q.meas) -
        (∫ x, ‖x‖ ^ 2 ∂q.meas - ∫ x, ‖condMean ε q q x‖ ^ 2 ∂q.meas) := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q ν p s : PTwo V}
-- N067a, l. 3321–3328, 1127–1128; N176, l. 8917
/-- **the mean divergence is continuous in `W₂`** -/
theorem continuous_integral_divergence (ε : Coeff) (hp : HasGaussianMoment p.meas) :
    Continuous fun q : PTwo V => ∫ x, divergence (velocity ε q p) x ∂q.meas := by sorry
-- N064, l. 3193
/-- **(trace)** before taking the trace, as an identity of quadratic forms (N064) -/
theorem IsStationary.integral_inner_fderiv_velocity_eq (hp : HasGaussianMoment p.meas) (hs : IsStationary ε s p) (v : V) :
    ε.1 * ∫ x, ⟪v, fderiv ℝ (velocity ε s p) x v⟫ ∂s.meas =
      variance (fun y => ⟪v, y⟫) p.meas - variance (fun x => ⟪v, x⟫) s.meas := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- Lemma 3.4, l. 3251–3259; N020, l. 1104; N066, l. 3253
/-- **Lemma 3.4 of the manuscript** (`select`) -/
theorem stationary_selection (ε : Coeff) {m : ℝ} (hm : 0 < m) {p : PTwo V}
    (hp : IsStronglyLogConcave m p) {q : ℝ → PTwo V} (hq : IsFlow (fun _ => ε) p q)
    (hac : (q 0).meas ≪ volume) :
    limsup (fun T : ℝ => ((T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ x, divergence (velocity ε (q t) p) x ∂(q t).meas : ℝ) : EReal))
      atTop ≤ 0 ∧
    ∃ (τ : ℕ → ℝ) (s : PTwo V), Tendsto τ atTop atTop ∧ Tendsto (fun j => q (τ j)) atTop (𝓝 s) ∧
      s ∈ stationaryAbove ε p := by sorry
end
end SGF
end
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q ν : PTwo V} {f g : V → ℝ}
-- N009, l. 773
/-- **`rowcov`**, in coordinates: second moments minus products of means, and the conditional covariance -/
theorem IsDualPair.inner_fderiv_condMean_eq_covariance (h : IsDualPair ε q ν f g) (hν : HasGaussianMoment ν.meas ∨ ν = q) (x v w : V) :
    ε.1 * ⟪fderiv ℝ (condMean ε q ν) x v, w⟫ =
        ∫ y, ⟪y, v⟫ * ⟪y, w⟫ ∂(rowLaw ε ν g x) - ⟪condMean ε q ν x, v⟫ * ⟪condMean ε q ν x, w⟫ ∧
      ε.1 * ⟪fderiv ℝ (condMean ε q ν) x v, w⟫ = cov[fun y => ⟪y, v⟫, fun y => ⟪y, w⟫; rowLaw ε ν g x] := by sorry
end SGF
section
open scoped ContDiff Nat
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `w` is the logarithm of the forward partition function `∫ e^{(x·y - g(y))/ε} dν(y)` with `w(0) = 0` -/
def IsLogPartition (ε : Coeff) (q ν : PTwo V) (w : V → ℝ) : Prop :=
  ∃ f g, IsDualPair ε q ν f g ∧ ∀ x, w x = Real.log
    ((∫ y, Real.exp ((⟪x, y⟫ - g y) / ε.1) ∂ν.meas) / ∫ y, Real.exp ((⟪(0 : V), y⟫ - g y) / ε.1) ∂ν.meas)
-- existence statement behind a definition
theorem existsUnique_logPartition (ε : Coeff) (q ν : PTwo V) : ∃! w, IsLogPartition ε q ν w := by sorry
end SGF
end
section
open scoped ContDiff
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p q s ν : PTwo V} {m : ℝ}
-- N065, l. 3197
/-- **a stationary measure having a density is the target** (lines 3197–3228) -/
theorem IsStationary.eq_of_absolutelyContinuous (hm : 0 < m) (hp : IsStronglyLogConcave m p)
    (hs : IsStationary ε s p) (hac : s.meas ≪ volume) : s = p := by sorry
-- N065, l. 3197
/-- **if one limit of the flow has a density, the flow converges to the target** (lines 3230–3243) -/
theorem IsFlow.tendsto_of_limit_absolutelyContinuous (hm : 0 < m) (hp : IsStronglyLogConcave m p) {q : ℝ → PTwo V}
    (hq : IsFlow (fun _ => ε) p q) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atTop)
    (hs : Tendsto (fun j => q (τ j)) atTop (𝓝 s)) (hac : s.meas ≪ volume) : Tendsto q atTop (𝓝 p) := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p s : PTwo V} {q : ℝ → PTwo V} {m : ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N068, l. 3346; N157, l. 8144
/-- the set `Ω` of `W₂` limits of `q_t` as `t → ∞` (line 3346) -/
def limitSet (q : ℝ → PTwo V) : Set (PTwo V) :=
  {s | ∃ τ : ℕ → ℝ, Tendsto τ atTop atTop ∧ Tendsto (fun j => q (τ j)) atTop (𝓝 s)}
-- N068, l. 3346
/-- **the lower limit of the mean divergence** (lines 3346–3353) -/
theorem IsFlow.liminf_integral_divergence (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hq : IsFlow (fun _ => ε) p q) :
    ∃ M : ℝ, IsGreatest (totalVar '' limitSet q) M ∧
      IsLeast ((fun s => ε.1 * ∫ x, divergence (velocity ε s p) x ∂s.meas) '' limitSet q) (totalVar p - M) ∧
      (ε.1 : EReal) * liminf (fun t => ((∫ x, divergence (velocity ε (q t) p) x ∂(q t).meas : ℝ) : EReal)) atTop =
        ((totalVar p - M : ℝ) : EReal) := by sorry
-- N068, l. 3346
/-- **the limits obtained by the choice of times in Lemma 3.4** are precisely those of maximal total variance
(lines 3354–3356) -/
theorem IsFlow.exists_tendsto_liminf_iff (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hq : IsFlow (fun _ => ε) p q)
    (s : PTwo V) :
    (∃ τ : ℕ → ℝ, Tendsto τ atTop atTop ∧
      Tendsto (fun j => ((∫ x, divergence (velocity ε (q (τ j)) p) x ∂(q (τ j)).meas : ℝ) : EReal)) atTop
        (𝓝 (liminf (fun t => ((∫ x, divergence (velocity ε (q t) p) x ∂(q t).meas : ℝ) : EReal)) atTop)) ∧
      Tendsto (fun j => q (τ j)) atTop (𝓝 s)) ↔
    s ∈ limitSet q ∧ ∀ s' ∈ limitSet q, totalVar s' ≤ totalVar s := by sorry
-- N068, l. 3346
/-- **the mean divergence and the total variance balance along the flow** (lines 3360–3365) -/
theorem IsFlow.tendsto_divergence_add_totalVar (hm : 0 < m) (hp : IsStronglyLogConcave m p)
    (hq : IsFlow (fun _ => ε) p q) :
    Tendsto (fun t => ε.1 * ∫ x, divergence (velocity ε (q t) p) x ∂(q t).meas + totalVar (q t) - totalVar p) atTop
      (𝓝 0) := by sorry
-- N068, l. 3346
/-- **the time average of the total variance** (lines 3366–3373), the equality -/
theorem IsFlow.liminf_average_totalVar (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hq : IsFlow (fun _ => ε) p q) :
    liminf (fun T : ℝ => ((T⁻¹ * ∫ t in (0 : ℝ)..T, totalVar (q t) : ℝ) : EReal)) atTop =
      (totalVar p : EReal) - (ε.1 : EReal) * limsup (fun T : ℝ =>
        ((T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ x, divergence (velocity ε (q t) p) x ∂(q t).meas : ℝ) : EReal)) atTop := by sorry
-- N068, l. 3346
/-- **the time average of the total variance** (lines 3366–3373), the lower bound -/
theorem IsFlow.totalVar_le_liminf_average (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hq : IsFlow (fun _ => ε) p q)
    (hac : (q 0).meas ≪ volume) :
    (totalVar p : EReal) ≤ liminf (fun T : ℝ => ((T⁻¹ * ∫ t in (0 : ℝ)..T, totalVar (q t) : ℝ) : EReal)) atTop := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m : ℝ} {p s : PTwo V} {ε : Coeff} {Ω : Type*} [MeasurableSpace Ω]
-- N063, l. 3184
/-- a common Gaussian moment for all stationary measures, from `x = B_{s,p}(x) + x - B_{s,s}(x)` for `s`-almost every
`x` (line 2058) -/
theorem exists_forall_isStationary_integral_exp_sq_le (ε : Coeff) (hp : HasGaussianMoment p.meas) :
    ∃ b > 0, ∃ C : ℝ, ∀ s, IsStationary ε s p → Integrable (fun x => Real.exp (b * ‖x‖ ^ 2)) s.meas ∧
      ∫ x, Real.exp (b * ‖x‖ ^ 2) ∂s.meas ≤ C := by sorry
-- N063, l. 3184
/-- **every stationary measure has a Gaussian moment** (line 3184) -/
theorem IsStationary.hasGaussianMoment (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hs : IsStationary ε s p) :
    HasGaussianMoment s.meas := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- N009, l. 773; N045, l. 2662
theorem row_covariance {ε : Coeff} {q ν : PTwo V} {f g : V → ℝ} (h : IsDualPair ε q ν f g)
    (hν : HasGaussianMoment ν.meas ∨ ν = q) :
    AnalyticOnNhd ℝ (condMean ε q ν) univ ∧
    ∀ x v w, ε.1 * ⟪fderiv ℝ (condMean ε q ν) x v, w⟫ =
        ∫ y, ⟪y, v⟫ * ⟪y, w⟫ ∂(rowLaw ε ν g x) - ⟪condMean ε q ν x, v⟫ * ⟪condMean ε q ν x, w⟫ ∧
      ε.1 * ⟪fderiv ℝ (condMean ε q ν) x v, w⟫ = cov[fun y => ⟪y, v⟫, fun y => ⟪y, w⟫; rowLaw ε ν g x] := by sorry
-- N047, l. 2756
theorem row_growth {K : Set (PTwo V)} (hK : IsTightMeasureSet ((fun q : PTwo V => q.meas) '' K))
    {a : ℝ} (ha : 0 < a) {M : ℝ≥0∞} (hM : M ≠ ⊤) {e₀ e₁ : ℝ} (he : 0 < e₀) (j : ℕ) (hj : 1 ≤ j) :
    ∃ C : ℝ, ∀ ε : Coeff, ε.1 ∈ Icc e₀ e₁ → ∀ q ∈ K, ∀ r : PTwo V,
      (∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂r.meas ≤ M ∨ r = q) → ∀ f g, IsDualPair ε q r f g → ∀ x,
        Integrable (fun y => ‖y‖ ^ j) (rowLaw ε r g x) ∧ ∫ y, ‖y‖ ^ j ∂(rowLaw ε r g x) ≤ C * (1 + ‖x‖ ^ j) := by sorry
-- N069, l. 3424
theorem self_table (ε : Coeff) (N : ℕ) [NeZero N] : ∃ T : (Fin N → V) → Fin N → Fin N → ℝ,
    (∀ i j, AnalyticOnNhd ℝ (fun X => T X i j) univ) ∧ ∀ X,
      (∀ i j, 0 < T X i j) ∧ (∀ i, ∑ j, T X i j = (N : ℝ)⁻¹) ∧ (∀ j, ∑ i, T X i j = (N : ℝ)⁻¹) ∧
      optimalPlan ε (empirical X) (empirical X) = ∑ i, ∑ j, ENNReal.ofReal (T X i j) • Measure.dirac (X i, X j) ∧
      ∀ R : Fin N → Fin N → ℝ, (∀ i j, 0 ≤ R i j) → (∀ i, ∑ j, R i j = (N : ℝ)⁻¹) →
        (∀ j, ∑ i, R i j = (N : ℝ)⁻¹) →
        ∑ i, ∑ j, R i j * (⟪X i, X j⟫ - ε.1 * Real.log (N ^ 2 * R i j)) ≤
          ∑ i, ∑ j, T X i j * (⟪X i, X j⟫ - ε.1 * Real.log (N ^ 2 * T X i j)) ∧
        (∑ i, ∑ j, R i j * (⟪X i, X j⟫ - ε.1 * Real.log (N ^ 2 * R i j)) =
          ∑ i, ∑ j, T X i j * (⟪X i, X j⟫ - ε.1 * Real.log (N ^ 2 * T X i j)) → R = T X) := by sorry
-- Proposition 3.6, l. 3509–3516
theorem log_step_necessary (ε : Coeff) (hN : ℕ → ℝ)
    (hlog : (6 : EReal) < liminf (fun N : ℕ => ((hN N * Real.log N : ℝ) : EReal)) atTop)
    {γ : PTwo ℝ} (hγ : γ.meas = gaussianReal 0 (Coeff.nn ε / 2)) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∃ X : Fin N → ℝ,
      sinkhornDiv ε (empirical X) γ < sinkhornDiv ε (empirical (particleStep ε γ (hN N) X)) γ ∧
      ∃ ρ > 0, ∀ ν : PTwo ℝ, ν.meas.support.Finite → dist ν γ < ρ →
        sinkhornDiv ε (empirical X) ν < sinkhornDiv ε (empirical (particleStep ε ν (hN N) X)) ν := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {p : PTwo V}
variable {ε : ℝ → Coeff} {q : ℝ → PTwo V}
-- N068a, l. 3381–3389
/-- **`ṁ_t = m_p - m_t`** (line 3381) -/
theorem IsFlow.hasDerivWithinAt_mean (hε : Continuous ε) (hq : IsFlow ε p q) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => ∫ x, x ∂(q t).meas) (∫ y, y ∂p.meas - ∫ x, x ∂(q t).meas) (Ici 0) t := by sorry
-- N068a, l. 3381–3389
/-- **the time average of the second moment about the mean of the target** (lines 3382–3389) -/
theorem IsFlow.average_integral_norm_sub_sq_eq (hε : Continuous ε) (hq : IsFlow ε p q) {T : ℝ} (hT : 0 < T) :
    T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ x, ‖x - ∫ y, y ∂p.meas‖ ^ 2 ∂(q t).meas =
        T⁻¹ * ∫ t in (0 : ℝ)..T, (totalVar (q t) +
          Real.exp (-(2 * t)) * ‖∫ x, x ∂(q 0).meas - ∫ y, y ∂p.meas‖ ^ 2) ∧
      T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ x, ‖x - ∫ y, y ∂p.meas‖ ^ 2 ∂(q t).meas =
        T⁻¹ * (∫ t in (0 : ℝ)..T, totalVar (q t)) +
          (1 - Real.exp (-(2 * T))) / (2 * T) * ‖∫ x, x ∂(q 0).meas - ∫ y, y ∂p.meas‖ ^ 2 := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
-- N049, l. 2792
/-- **(rowL2)**: under the hypotheses of Lemma 3.2, if the positions converge in `L²`, then so do both conditional means
at the positions. The hypothesis `q_n ⇀ q` of the lemma follows from the convergence of the positions. -/
theorem conditional_means_tendsto_L2 {εn : ℕ → Coeff} {ε : Coeff} {qn νn : ℕ → PTwo V} {q ν : PTwo V}
    (hε : Tendsto εn atTop (𝓝 ε)) (hν : Tendsto (fun n => (νn n : ProbabilityMeasure V)) atTop (𝓝 ν))
    (hmom : ∃ a > 0, ∃ C : ℝ≥0, ∀ n, ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂(νn n).meas ≤ C)
    {X : ℕ → Ω → V} {X₀ : Ω → V} (hX : ∀ n, HasLaw (X n) (qn n).meas P) (hX₀ : HasLaw X₀ q.meas P)
    (h : Tendsto (fun n => eLpNorm (fun w => X n w - X₀ w) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun w => condMean (εn n) (qn n) (νn n) (X n w) - condMean ε q ν (X₀ w)) 2 P) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun w => condMean (εn n) (qn n) (qn n) (X n w) - condMean ε q q (X₀ w)) 2 P) atTop (𝓝 0) := by sorry
end
end SGF
namespace SGF.Line
-- N073, l. 3629
theorem log_step_bound (ε : Coeff) (c : ℕ → ℝ)
    (hc : ∀ (N : ℕ) [NeZero N] (X : Fin N → ℝ) (ν : PTwo ℝ), ν.meas.support.Finite →
      sinkhornDiv ε (empirical (particleStep ε ν (c N) X)) ν ≤ sinkhornDiv ε (empirical X) ν) :
    limsup (fun N : ℕ => ((c N * Real.log N : ℝ) : EReal)) atTop ≤ 6 := by sorry
end SGF.Line
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- N074a, l. 3658–3664
theorem ae_tendsto_integral_exp_sq_empirical {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : PTwo V} {ζ : ℕ → Ω → V} (hζ : ∀ j, HasLaw (ζ j) p.meas P) (hi : iIndepFun ζ P) {a : ℝ}
    (ha : Integrable (fun y => Real.exp (a * ‖y‖ ^ 2)) p.meas) :
    ∀ᵐ w ∂P, Tendsto (fun M : ℕ => ∫ y, Real.exp (a * ‖y‖ ^ 2) ∂(empirical fun j : Fin (M + 1) => ζ j w).meas) atTop
      (𝓝 (∫ y, Real.exp (a * ‖y‖ ^ 2) ∂p.meas)) := by sorry
-- N073c, l. 3635–3637
theorem descent_step_order (ε : Coeff) :
    (∀ (N : ℕ) [NeZero N] (ν : PTwo V) (X : Fin N → V),
      sinkhornDiv ε (empirical (particleStep ε ν (2 / descentConst N) X)) ν ≤ sinkhornDiv ε (empirical X) ν) ∧
    Tendsto (fun N : ℕ => 2 / descentConst N * (2 * Real.log N)) atTop (𝓝 1) := by sorry
end SGF
end
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q ν p s : PTwo V} {f g : V → ℝ} {Ω : Type*} [MeasurableSpace Ω]
-- N015, l. 927; N043, l. 2534
theorem selfFactor_finite (h : IsDualPair ε q q f f) :
    (∀ D : Set V, Bornology.IsBounded D → selfFactor ε q f D < ⊤) ∧
      (HasGaussianMoment q.meas → IsFiniteMeasure (selfFactor ε q f)) := by sorry
-- N046, l. 2707
theorem log_partition_bounds {β : Measure V} (hβ0 : β ≠ 0) (hβ : HasGaussianMoment β) (ε : Coeff) :
    ∃ C : ℝ, ∀ x, -(C * (1 + ‖x‖)) ≤ Real.log (∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂β) ∧
      Real.log (∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂β) ≤ C * (1 + ‖x‖ ^ 2) := by sorry
-- N046, l. 2707
theorem IsDualPair.log_partition_bounds (h : IsDualPair ε q ν f g) (hν : HasGaussianMoment ν.meas ∨ ν = q) :
    ∃ C : ℝ, ∀ x, -(C * (1 + ‖x‖)) ≤ Real.log (∫ y, Real.exp ((⟪x, y⟫ - g y) / ε.1) ∂ν.meas) ∧
      Real.log (∫ y, Real.exp ((⟪x, y⟫ - g y) / ε.1) ∂ν.meas) ≤ C * (1 + ‖x‖ ^ 2) := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {q ν p s : PTwo V} {m : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {l₁ : Measure Ω₁} {l₂ : Measure Ω₂} [IsProbabilityMeasure l₁] [IsProbabilityMeasure l₂]
-- N042, l. 2451
theorem payoff_lipschitz (ε : Coeff) {q q' ν ν' : PTwo V} {R : ℝ} (hR : 0 ≤ R) (h1 : ∫ x, ‖x‖ ^ 2 ∂q.meas ≤ R ^ 2)
    (h2 : ∫ x, ‖x‖ ^ 2 ∂q'.meas ≤ R ^ 2) (h3 : ∫ x, ‖x‖ ^ 2 ∂ν.meas ≤ R ^ 2) (h4 : ∫ x, ‖x‖ ^ 2 ∂ν'.meas ≤ R ^ 2) :
    |payoff ε q ν - payoff ε q' ν'| ≤ R * (dist q q' + dist ν ν') ∧
      |sinkhornDiv ε q ν - sinkhornDiv ε q' ν'| ≤ 2 * R * (dist q q' + dist ν ν') := by sorry
-- N053, l. 2921
theorem half_mul_norm_mean_sub_sq_le_klDiv {W : V → ℝ} (hW : StrongConvexOn univ m W) (hm : 0 < m) (r : Measure V)
    [IsProbabilityMeasure r] :
    ENNReal.ofReal (m / 2 * ‖∫ y, y ∂r - ∫ y, y ∂(volume.tilted fun y : V => -W y)‖ ^ 2) ≤
      InformationTheory.klDiv r (volume.tilted fun y : V => -W y) := by sorry
-- N055, l. 3012
theorem label_payoff_convex (ε : Coeff) :
    (∀ ν : PTwo V, ConvexOn ℝ univ (fun X : Lp V 2 P => payoff ε (lawOf X) ν) ∧
      ContDiff ℝ 1 fun X : Lp V 2 P => payoff ε (lawOf X) ν) ∧
    ConvexOn ℝ univ (fun X : Lp V 2 P => payoff ε (lawOf X) (lawOf X) / 2) ∧
      ContDiff ℝ 1 fun X : Lp V 2 P => payoff ε (lawOf X) (lawOf X) / 2 := by sorry
end
end SGF
section
open scoped BoundedContinuousFunction
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- N048, l. 2777
theorem velocity_trim (ε : Coeff) {a : ℝ} (ha : 0 < a) (C : ℝ≥0) (R R' : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ q q₁ p' p₁ : PTwo V,
      ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂p'.meas ≤ C →
      ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂p₁.meas ≤ C →
      ((∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (X X₁ : Ω → V),
          HasLaw X q.meas P ∧ HasLaw X₁ q₁.meas P ∧ (∀ᵐ w ∂P, ‖X₁ w‖ ≤ R) ∧
            P.real {w | X w ≠ X₁ w} + dist p' p₁ ≤ δ) ∨
        ((∀ᵐ x ∂q.meas, ‖x‖ ≤ R) ∧ (∀ᵐ x ∂q₁.meas, ‖x‖ ≤ R) ∧ dist q q₁ + dist p' p₁ ≤ δ)) →
      ∀ x, ‖x‖ ≤ R' → ‖velocity ε q p' x - velocity ε q₁ p₁ x‖ ≤ η ∧
        ‖fderiv ℝ (velocity ε q p') x - fderiv ℝ (velocity ε q₁ p₁) x‖ ≤ η := by sorry
end SGF
end
section
open scoped ContDiff
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : PTwo V}
-- N060, l. 3091
/-- **the characteristic flow** (lines 3079–3110) of a characteristic solution `q` of (flow). The velocity has linear
growth; the maps `Φ_t` solve the characteristic equation, every solution of this equation on an interval `[0,T]` is
one of the curves `t ↦ Φ_t(x)`, each `Φ_t` is a `C¹` diffeomorphism, its derivative solves the variational equation,
**(jac)** holds, `X_t = Φ_t(X_0)` almost surely for every characteristic curve with these laws, `q_t = (Φ_t)_# q_0`,
and `q_t` has a density if `q_0` has one. -/
theorem characteristic_flow.{u} {ε : ℝ → Coeff} (hε : Continuous ε) (hp : HasGaussianMoment p.meas) {q : ℝ → PTwo V}
    (hq : IsFlow ε p q) :
    (∀ T, ∃ C, ∀ t ∈ Icc 0 T, ∀ x, ‖velocity (ε t) (q t) p x‖ ≤ C * (1 + ‖x‖)) ∧
    ∃ Φ : ℝ → V → V, (∀ x, Φ 0 x = x) ∧
      (∀ t ≥ 0, ∀ x, HasDerivWithinAt (fun s => Φ s x) (velocity (ε t) (q t) p (Φ t x)) (Ici 0) t) ∧
      (∀ T ≥ 0, ∀ y : ℝ → V, (∀ t ∈ Icc 0 T, HasDerivWithinAt y (velocity (ε t) (q t) p (y t)) (Icc 0 T) t) →
        ∀ t ∈ Icc 0 T, y t = Φ t (y 0)) ∧
      ContDiffOn ℝ 1 (Function.uncurry Φ) (Ici 0 ×ˢ univ) ∧
      (∀ t ≥ 0, ContDiff ℝ 1 (Φ t) ∧ ∃ Ψ : V → V, ContDiff ℝ 1 Ψ ∧ Function.LeftInverse Ψ (Φ t) ∧
        Function.RightInverse Ψ (Φ t)) ∧
      (∀ t ≥ 0, ∀ x, HasDerivWithinAt (fun s => fderiv ℝ (Φ s) x)
        (fderiv ℝ (velocity (ε t) (q t) p) (Φ t x) ∘L fderiv ℝ (Φ t) x) (Ici 0) t) ∧
      (∀ t ≥ 0, ∀ x, (fderiv ℝ (Φ t) x).det =
        Real.exp (∫ s in (0 : ℝ)..t, divergence (velocity (ε s) (q s) p) (Φ s x))) ∧
      (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ → Lp V 2 P),
        IsCharacteristicCurve ε p X → (∀ t ≥ 0, q t = lawOf (X t)) → ∀ t ≥ 0, X t =ᵐ[P] fun w => Φ t (X 0 w)) ∧
      (∀ t ≥ 0, (q t).meas = (q 0).meas.map (Φ t)) ∧
      ((q 0).meas ≪ volume → ∀ t ≥ 0, (q t).meas ≪ volume) := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- N073b, l. 3629–3634
theorem log_step_bound_space [Nontrivial V] (ε : Coeff) (c : ℕ → ℝ)
    (hc : ∀ (N : ℕ) [NeZero N] (X : Fin N → V) (ν : PTwo V), ν.meas.support.Finite →
      sinkhornDiv ε (empirical (particleStep ε ν (c N) X)) ν ≤ sinkhornDiv ε (empirical X) ν) :
    limsup (fun N : ℕ => ((c N * Real.log N : ℝ) : EReal)) atTop ≤ 6 := by sorry
end
end SGF
end
section
open InformationTheory
open scoped ContDiff
namespace SGF
section
variable {d : ℕ} {ε : Coeff} {q p : PTwo (E d)} {f g : E d → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the cube `n + [0,1)^d` -/
def unitCube (n : Fin d → ℤ) : Set (E d) := {x | ∀ i, (n i : ℝ) ≤ x i ∧ x i < n i + 1}
-- N015, l. 927
/-- l. 4494–4500 -/
theorem IsDualPair.selfFactor_cube_le (hf : IsDualPair ε q q f f) (n : Fin d → ℤ) :
    ENNReal.ofReal (Real.exp (-(d / (2 * ε.1)))) * selfFactor ε q f (unitCube n) ^ 2 ≤
        optimalPlan ε q q (unitCube n ×ˢ unitCube n) ∧
      selfFactor ε q f (unitCube n) ^ 2 ≤ ENNReal.ofReal (Real.exp (d / (2 * ε.1))) * q.meas (unitCube n) := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m L : ℝ} {U : V → ℝ} {x₀ : V}
-- N006, l. 727
/-- l. 5967–5969: the normaliser and the density -/
theorem target_density_le (hm : 0 < m) (hL : 0 < L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hx : IsMinOn U univ x₀) :
    Real.exp (-U x₀) * (2 * Real.pi / L) ^ ((Module.finrank ℝ V : ℝ) / 2) ≤ ∫ y, Real.exp (-U y) ∧
      ∀ y, Real.exp (-U y) / ∫ z, Real.exp (-U z) ≤
        (L / (2 * Real.pi)) ^ ((Module.finrank ℝ V : ℝ) / 2) * Real.exp (-(m * ‖y - x₀‖ ^ 2) / 2) := by sorry
end
end SGF
end
namespace SGF.StartText
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- N004, l. 536
theorem abs_gap_le_mul_dist {φ : V → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ) (q p : PTwo V) : |gap φ q p| ≤ K * dist q p := by sorry
end SGF.StartText
section
open scoped ContDiff
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- N007, l. 737
/-- **l. 745**: the optimal plan is the unique maximiser in the definition of `A(q,ν)` -/
theorem payoff_maximizer_unique (ε : Coeff) (q ν : PTwo V) (π : Measure (V × V)) (hπ : IsCoupling π q.meas ν.meas)
    (hk : InformationTheory.klDiv π (q.meas.prod ν.meas) ≠ ⊤) :
    ∫ z, ⟪z.1, z.2⟫ ∂π - ε.1 * (InformationTheory.klDiv π (q.meas.prod ν.meas)).toReal ≤ payoff ε q ν ∧
      (∫ z, ⟪z.1, z.2⟫ ∂π - ε.1 * (InformationTheory.klDiv π (q.meas.prod ν.meas)).toReal = payoff ε q ν ↔ π = optimalPlan ε q ν) := by sorry
-- N001, l. 203
/-- **l. 203–206**: `C_ε(p,p) > 0` unless `p` is a point mass; for a point mass it is zero -/
theorem entropicCost_self_pos (ε : Coeff) (p : PTwo V) : 0 ≤ entropicCost ε p p ∧ (0 < entropicCost ε p p ↔ ∀ a, p.meas ≠ Measure.dirac a) := by sorry
-- N002, l. 269
/-- **l. 267–276**: the means of the particles after one step, and particles that all start at the mean of the target -/
theorem mean_step (ε : Coeff) (ν : PTwo V) {N : ℕ} [NeZero N] (x : Fin N → V) (h : ℝ) :
    ((N : ℝ)⁻¹ • ∑ i, condMean ε (empirical x) ν (x i) = ∫ y, y ∂ν.meas) ∧
    ((N : ℝ)⁻¹ • ∑ i, condMean ε (empirical x) (empirical x) (x i) = (N : ℝ)⁻¹ • ∑ i, x i) ∧
    ((N : ℝ)⁻¹ • ∑ i, particleStep ε ν h x i - ∫ y, y ∂ν.meas = (1 - h) • ((N : ℝ)⁻¹ • ∑ i, x i - ∫ y, y ∂ν.meas)) ∧
    ((∀ i, x i = ∫ y, y ∂ν.meas) → (∀ i, condMean ε (empirical x) ν (x i) = x i ∧ condMean ε (empirical x) (empirical x) (x i) = x i) ∧
      IsStationary ε (empirical x) ν ∧ ∀ t : ℝ, particleStep ε ν t x = x) := by sorry
-- N011, l. 795; N224, l. 10424
/-- **l. 279–295, 792–799 and 10424–10427**: the point mass at the mean of `p` is stationary; its cross and self conditional laws at the mean `a` are `p` and
`δ_a`; the velocity vanishes at `a` with derivative `Cov(p)/ε`; it does not move under any coefficient; if `p` is not a point mass, then the derivative is not zero
and `S_ε(s,p) > 0` -/
theorem point_mass_stationary (ε : Coeff) {s p : PTwo V} (hp : HasGaussianMoment p.meas) {a : V} (ha : a = ∫ y, y ∂p.meas) (hs : s.meas = Measure.dirac a) :
    IsStationary ε s p ∧ (∀ f g, IsDualPair ε s p f g → rowLaw ε p g a = p.meas) ∧ (∀ f g, IsDualPair ε s s f g → rowLaw ε s g a = Measure.dirac a) ∧
    velocity ε s p a = 0 ∧ (∀ v w, ε.1 * ⟪fderiv ℝ (velocity ε s p) a v, w⟫ = covarianceBilin p.meas v w) ∧
    (∀ e : ℝ → Coeff, IsFlow e p fun _ => s) ∧
    ((∀ b, p.meas ≠ Measure.dirac b) → fderiv ℝ (velocity ε s p) a ≠ 0 ∧ 0 < sinkhornDiv ε s p) := by sorry
end SGF
end
section
open scoped ContDiff unitInterval BoundedContinuousFunction
namespace SGF.CoverText
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- N407, l. 2455–2475
/-- **l. 2455-2475**: the transferred coupling in the proof of (Acont) -/
theorem transferred_coupling (ε : Coeff) (q ν q' ν' : PTwo V) : ∃ π : Measure ((V × V) × (V × V)),
    π.map (fun z => (z.1.1, z.2.1)) = optimalPlan ε q ν ∧
    IsCoupling (π.map fun z => (z.1.2, z.2.2)) q'.meas ν'.meas ∧
    ∫ z, ‖z.1.1 - z.1.2‖ ^ 2 ∂π = dist q q' ^ 2 ∧ ∫ z, ‖z.2.1 - z.2.2‖ ^ 2 ∂π = dist ν ν' ^ 2 ∧
    InformationTheory.klDiv (π.map fun z => (z.1.2, z.2.2)) (q'.meas.prod ν'.meas) ≤
      InformationTheory.klDiv (optimalPlan ε q ν) (q.meas.prod ν.meas) := by sorry
end SGF.CoverText
end
section
open scoped ContDiff BoundedContinuousFunction
namespace SGF.CoverText
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- N406, l. 2674–2687
/-- **l. 2674-2687**, in the setting of Lemma 3.2: the conditional expectations of a continuous function of polynomial
growth converge with all derivatives on compact sets -/
theorem row_integrals_converge {εn : ℕ → Coeff} {ε : Coeff} {qn νn : ℕ → PTwo V} {q ν : PTwo V} (hε : Tendsto εn atTop (𝓝 ε))
    (hq : Tendsto (fun n => (qn n : ProbabilityMeasure V)) atTop (𝓝 q))
    (hν : Tendsto (fun n => (νn n : ProbabilityMeasure V)) atTop (𝓝 ν))
    (hmom : ∃ a > 0, ∃ C : ℝ≥0, ∀ n, ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂(νn n).meas ≤ C)
    {φ : V → ℝ} (hφ : Continuous φ) (hg : ∃ (A : ℝ) (j : ℕ), ∀ y, |φ y| ≤ A * (1 + ‖y‖) ^ j) :
    (∀ (fn gn : ℕ → V → ℝ) (f g : V → ℝ), (∀ n, IsDualPair (εn n) (qn n) (νn n) (fn n) (gn n)) → IsDualPair ε q ν f g →
      ∀ i : ℕ, TendstoLocallyUniformly (fun n => iteratedFDeriv ℝ i fun x => ∫ y, φ y ∂rowLaw (εn n) (νn n) (gn n) x)
        (iteratedFDeriv ℝ i fun x => ∫ y, φ y ∂rowLaw ε ν g x) atTop) ∧
    ∀ (fn gn : ℕ → V → ℝ) (f g : V → ℝ), (∀ n, IsDualPair (εn n) (qn n) (qn n) (fn n) (gn n)) → IsDualPair ε q q f g →
      ∀ i : ℕ, TendstoLocallyUniformly (fun n => iteratedFDeriv ℝ i fun x => ∫ y, φ y ∂rowLaw (εn n) (qn n) (gn n) x)
        (iteratedFDeriv ℝ i fun x => ∫ y, φ y ∂rowLaw ε q g x) atTop := by sorry
-- N405, l. 2689–2696, 2744–2747
/-- **l. 2689-2696 and 2744-2747**: the optimal plans converge weakly, under the hypotheses of Lemma 3.2 -/
theorem optimalPlan_tendsto {εn : ℕ → Coeff} {ε : Coeff} {qn νn : ℕ → PTwo V} {q ν : PTwo V} (hε : Tendsto εn atTop (𝓝 ε))
    (hq : Tendsto (fun n => (qn n : ProbabilityMeasure V)) atTop (𝓝 q))
    (hν : Tendsto (fun n => (νn n : ProbabilityMeasure V)) atTop (𝓝 ν))
    (hmom : ∃ a > 0, ∃ C : ℝ≥0, ∀ n, ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂(νn n).meas ≤ C) (φ : (V × V) →ᵇ ℝ) :
    Tendsto (fun n => ∫ z, φ z ∂optimalPlan (εn n) (qn n) (νn n)) atTop (𝓝 (∫ z, φ z ∂optimalPlan ε q ν)) ∧
      Tendsto (fun n => ∫ z, φ z ∂optimalPlan (εn n) (qn n) (qn n)) atTop (𝓝 (∫ z, φ z ∂optimalPlan ε q q)) := by sorry
end SGF.CoverText
end
section
open scoped ContDiff
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N009, l. 773
/-- **l. 764–770**: the pointwise bound by the exponentials at the vertices of a cube; `σ i = ±1` -/
theorem vertex_bound (d : ℕ) (ε : Coeff) {a : ℝ} (ha : 0 < a) : ∃ C : ℝ, ∀ x x' y : E d, (∀ i, |x' i - x i| ≤ a / 2) →
    (1 + ‖y‖ ^ 2) * Real.exp (⟪x', y⟫ / ε.1) ≤
      C * ∑ σ : Fin d → Bool, Real.exp (⟪x + WithLp.toLp 2 (fun i => if σ i then a else -a), y⟫ / ε.1) := by sorry
-- N009, l. 773
/-- **l. 762–776**: at every point near which the denominator of (s2:row) is finite the conditional mean defined by (s2:row) is differentiable, and its derivative
is the conditional covariance divided by `ε`. No Gaussian moment is assumed -/
theorem local_row_derivative (ε : Coeff) {β : Measure V} [SFinite β] (hβ : β ≠ 0) {x : V}
    (hx : ∀ᶠ x' in 𝓝 x, Integrable (fun y => Real.exp (⟪x', y⟫ / ε.1)) β) :
    let κ : V → Measure V := fun x' => β.tilted fun y => ⟪x', y⟫ / ε.1
    let B : V → V := fun x' => ∫ y, y ∂κ x'
    Integrable (fun y => ‖y‖ ^ 2) (κ x) ∧ DifferentiableAt ℝ B x ∧
      ∀ v w, ε.1 * ⟪fderiv ℝ B x v, w⟫ = ∫ y, ⟪y - B x, v⟫ * ⟪y - B x, w⟫ ∂κ x := by sorry
end
-- N015, l. 927
/-- **l. 924–930**: for Gaussian moments the square roots of the masses of the unit lattice cubes are summable, both factors are finite, and the expanded square
bounds `S_ε` from below; `K(x,y) = e^{-|x-y|²/(2ε)}` -/
theorem kernel_lower_bound {d : ℕ} (ε : Coeff) {q p : PTwo (E d)} (hq : HasGaussianMoment q.meas) (hp : HasGaussianMoment p.meas) {f g : E d → ℝ}
    (hf : IsDualPair ε q q f f) (hg : IsDualPair ε p p g g) :
    let K : Measure (E d) → Measure (E d) → ℝ := fun μ ν => ∫ x, ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * ε.1)) ∂ν ∂μ
    let σq := selfFactor ε q f
    let σp := selfFactor ε p g
    Summable (fun n : Fin d → ℤ => √(q.meas.real (unitCube n))) ∧ IsFiniteMeasure σq ∧ IsFiniteMeasure σp ∧
      ε.1 / 2 * (K σq σq - K σq σp - K σp σq + K σp σp) ≤ sinkhornDiv ε q p := by sorry
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- l. 279–283; 698–701
/-- **l. 279–283**: the point mass at the mean of `p` is stationary, and the constant flow is a flow, for every target in `𝒫₂` and all coefficients -/
theorem point_mass_flow (p : PTwo V) : ∃ s : PTwo V, s.meas = Measure.dirac (∫ y, y ∂p.meas) ∧ (∀ ε : Coeff, IsStationary ε s p) ∧
    ∀ e : ℝ → Coeff, IsFlow e p fun _ => s := by sorry
end
end SGF
end

end

end
