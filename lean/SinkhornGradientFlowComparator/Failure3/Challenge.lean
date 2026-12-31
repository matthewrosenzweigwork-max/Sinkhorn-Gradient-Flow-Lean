module

public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Stability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry
public import Mathlib
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic

/-!
# Lyapunov stability and failure of convergence for the Sinkhorn gradient flow, part 3 of 7

Statements from M. Rosenzweig, *Convergence and nonconvergence of the Wasserstein gradient flow of the Sinkhorn
divergence*, manuscript dated December 26, 2026. Lemma 5.1: Near a strict finite equilibrium the particle iteration
with a small bounded forcing stays near the equilibrium for all time. Corollary 5.3: In that situation the relative
entropy with respect to the target grows at least linearly and the total variation distance tends to one. Corollary
5.4: There is also a counterexample on a compact convex ball.

It also states 37 further claims of the text, the proofs and the appendices (l. 414 to 7715 of the manuscript), for
example: dilation covariance of plans, velocity, flow and iteration; concentration arbitrarily close to a fixed
target; TV -> 1, KL two-sided; grad P, H -> P f_H and H -> grad P f_H are Hilbert-Schmidt; the linearised operator is
compact; directional derivative of the label velocity; first-order expansion of the plans.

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
/-- `A(q,ν)` of (s2:payoff) -/
def payoff (ε : Coeff) (q ν : PTwo V) : ℝ :=
  (∫ x, ‖x‖ ^ 2 ∂q.meas) / 2 + (∫ x, ‖x‖ ^ 2 ∂ν.meas) / 2 - entropicCost ε q ν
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
end SGF
end
section
open scoped Nat
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {w : V → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `∫ e^{t·y} w(y) dμ(y)` -/
def laplace (w : V → ℝ) (μ : Measure V) (t : V) : ℝ := ∫ y, Real.exp ⟪t, y⟫ * w y ∂μ
end SGF
end
section
open scoped ContDiff
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {I J : Type} [Fintype I] [Fintype J]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `∑ a_i δ_{x_i}` -/
def weightedPoints {S : Type*} [MeasurableSpace S] (a : I → ℝ) (x : I → S) : Measure S :=
  ∑ i, ENNReal.ofReal (a i) • Measure.dirac (x i)
end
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
/-- convolution with the centred Gaussian of variance `a` -/
def heat (a : ℝ) (u : V → ℝ) (x : V) : ℝ := ∫ g, u (x + √a • g) ∂stdGaussian V
end
end SGF
end
section
open scoped ContDiff Nat
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- F11 (core fact); N172, l. 8769
theorem dilation {l : ℝ} (hl : 0 < l) {ε ε' : Coeff} (hε : ε'.1 = l ^ 2 * ε.1) :
    (∀ q : PTwo V, ∃ q' : PTwo V, q'.meas = q.meas.map fun x => l • x) ∧
    ∀ q ν q' ν' : PTwo V, (q'.meas = q.meas.map fun x => l • x) → (ν'.meas = ν.meas.map fun x => l • x) →
      dist q' ν' = l * dist q ν ∧ sinkhornDiv ε' q' ν' = l ^ 2 * sinkhornDiv ε q ν ∧
      (optimalPlan ε' q' ν' = (optimalPlan ε q ν).map fun z => (l • z.1, l • z.2)) ∧
      (∀ x, condMean ε' q' ν' (l • x) = l • condMean ε q ν x) ∧
      (∀ x, velocity ε' q' ν' (l • x) = l • velocity ε q ν x) ∧
      (IsStationary ε' q' ν' ↔ IsStationary ε q ν) := by sorry
end SGF
end
section
open scoped ContDiff
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the law of the labels -/
def weightLaw (a : Weights n) : Measure (Fin n) := weightedPoints a.1 id
instance (a : Weights n) : IsProbabilityMeasure (weightLaw a) := ⟨by
  simp only [weightLaw, weightedPoints, sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => a.2.1 i, a.2.2, ENNReal.ofReal_one]⟩
/-- labelled points as an element of `L²` of the labels -/
def labelMap (a : Weights n) : (Fin n → V) →L[ℝ] Lp V 2 (weightLaw a) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => (MemLp.of_discrete (f := u)).toLp u
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
variable (V) in
/-- the inner product `⟨b,c⟩_a` -/
def weightedForm (a : Weights n) : (Fin n → V) →L[ℝ] (Fin n → V) →L[ℝ] ℝ :=
  (innerSL ℝ (E := Lp V 2 (weightLaw a))).bilinearComp (labelMap a) (labelMap a)
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q ν : PTwo V} {f g : V → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `F(x) = ε log ∫ e^{(x·y - g(y))/ε} dν(y)` -/
def rowPotential (ε : Coeff) (ν : PTwo V) (g : V → ℝ) (x : V) : ℝ :=
  ε.1 * Real.log (∫ y, Real.exp ((⟪x, y⟫ - g y) / ε.1) ∂ν.meas)
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {q p : PTwo V} {n : ℕ} {a : Weights n}
-- N130, l. 5535
theorem hasFDerivAt_centerVelocity (ε : Coeff) (p : PTwo V) (ha : ∀ i, 0 < a.1 i) (z : Fin n → V) :
    HasFDerivAt (centerVelocity ε p a) (fderiv ℝ (centerVelocity ε p a) z) z := by sorry
-- N130, l. 5535
/-- `D𝒱(z)` is self-adjoint for `⟨·,·⟩_a` -/
theorem weightedForm_fderiv_comm (ε : Coeff) (p : PTwo V) (ha : ∀ i, 0 < a.1 i) (z b c : Fin n → V) :
    weightedForm V a (fderiv ℝ (centerVelocity ε p a) z b) c = weightedForm V a (fderiv ℝ (centerVelocity ε p a) z c) b := by sorry
-- N130, l. 5535
/-- comparison with the derivatives of the velocity field of the fixed law -/
theorem weightedForm_fderiv_le (ε : Coeff) (hp : HasGaussianMoment p.meas) (ha : ∀ i, 0 < a.1 i) (z b : Fin n → V) :
    weightedForm V a (fderiv ℝ (centerVelocity ε p a) z b) b ≤
      ∑ i, a.1 i * ⟪fderiv ℝ (velocity ε (discrete a z) p) (z i) (b i), b i⟫ := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- Lemma 5.1, l. 5646–5661
theorem stability_under_forcing (ε : Coeff) {p : PTwo V} (hp : HasGaussianMoment p.meas) {n : ℕ}
    {z : Fin n → V} {a : Weights n} {κ : ℝ}
    (hs : IsStrictEquilibrium ε p z a.1 (discrete a z) κ) {hs' r : ℝ} (hh : 0 < hs')
    (hh2 : hs' < 2 / forceBound ε p a z) (hr : 0 < r) :
    ∃ b₀ c₀ : ℝ, 0 < b₀ ∧ 0 < c₀ ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (grp : Ω → Fin n), Measurable grp → (∀ i, P (grp ⁻¹' {i}) = ENNReal.ofReal (a.1 i)) →
      ∀ (A : ℕ → Lp V 2 P) (f : ℕ → Ω → V) (h : ℕ → ℝ), (∀ k, 0 < h k ∧ h k ≤ hs') →
        (∀ k, ∀ᵐ w ∂P, ‖f k w‖ ≤ b₀) →
        (∀ k, A (k + 1) =ᵐ[P] fun w => A k w + h k • (velocity ε (lawOf (A k)) p (A k w) + f k w)) →
        (∀ᵐ w ∂P, ‖A 0 w - z (grp w)‖ ≤ c₀) →
        ∃ r' < r, ∀ k, ∀ᵐ w ∂P, ‖A k w - z (grp w)‖ ≤ r' := by sorry
-- Corollary 5.3, l. 5982–5995
theorem compression [Nontrivial V] (ε : Coeff) {m L : ℝ} (hm : 0 < m) (hmL : m < L) {ps : PTwo V}
    (hps : ps ∈ targetClass ⊤ m L) {n : ℕ} {z : Fin n → V} {a : Weights n} {κ : ℝ}
    (hs : IsStrictEquilibrium ε ps z a.1 (discrete a z) κ)
    {𝒰' : Set (PTwo V)} {G' : Set (ProbabilityMeasure V)} (hU' : IsOpen 𝒰') (hpU : ps ∈ 𝒰')
    (hG' : IsOpen G') (hsG : (discrete a z : ProbabilityMeasure V) ∈ G') :
    (∃ 𝒰 ⊆ 𝒰', ∃ G ⊆ G', IsOpen 𝒰 ∧ ps ∈ 𝒰 ∧ IsOpen G ∧ (discrete a z : ProbabilityMeasure V) ∈ G ∧
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p ∈ 𝒰 ∩ targetClass ⊤ m L, ∀ q, IsFlow (fun _ => ε) p q →
        (q 0 : ProbabilityMeasure V) ∈ G →
        (∀ t ≥ 0, ENNReal.ofReal (c * t - C) ≤ InformationTheory.klDiv (q t).meas p.meas) ∧
        Tendsto (fun t => ⨆ A : {A : Set V // MeasurableSet A}, |(q t).meas.real A.1 - p.meas.real A.1|)
          atTop (𝓝 1)) ∧
      ∃ q₀ : PTwo V, (q₀ : ProbabilityMeasure V) ∈ G ∧
        (∃ (ρ : V → ℝ) (b B : ℝ), 0 < b ∧ Measurable ρ ∧ (∀ x, b ≤ ρ x ∧ ρ x ≤ B) ∧
          q₀.meas = ps.meas.withDensity fun x => ENNReal.ofReal (ρ x)) ∧
        (HasAnalyticDensity ps.meas → HasAnalyticDensity q₀.meas)) ∧
    ∀ p ∈ targetClass ⊤ m L, ∀ q, IsFlow (fun _ => ε) p q →
      (∀ R : ℝ, 0 < (q 0).meas (Metric.closedBall 0 R)ᶜ) → ¬ Tendsto q atTop (𝓝 (discrete a z)) := by sorry
-- Corollary 5.4, l. 6068–6073
theorem ball_counterexample [Nontrivial V] (ε : Coeff) {m L : ℝ} (hm : 0 < m) (hmL : m < L) {ps : PTwo V}
    (hps : ps ∈ targetClass ⊤ m L) {n : ℕ} {z : Fin n → V} {a : Weights n} {κ : ℝ}
    (hs : IsStrictEquilibrium ε ps z a.1 (discrete a z) κ) :
    ∃ R > 0, ∃ pR q₀ : PTwo V, pR.meas = ps.meas[|Metric.closedBall 0 R] ∧
      (∃ ρ : V → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ x, 0 ≤ ρ x) ∧ HasCompactSupport ρ ∧
        tsupport ρ ⊆ Metric.ball 0 R ∧ q₀.meas = volume.withDensity fun x => ENNReal.ofReal (ρ x)) ∧
      (∃ q, IsFlow (fun _ => ε) pR q ∧ q 0 = q₀) ∧
      (∀ q q', IsFlow (fun _ => ε) pR q → IsFlow (fun _ => ε) pR q' → q 0 = q₀ → q' 0 = q₀ → EqOn q q' (Ici 0)) ∧
      ∃ K : Set V, IsCompact K ∧ K ⊆ Metric.ball 0 R ∧ pR.meas K < 1 / 2 ∧
        ∀ q, IsFlow (fun _ => ε) pR q → q 0 = q₀ → ∀ t ≥ 0, (q t).meas K = 1 := by sorry
end
end SGF
end
section
open InformationTheory
open scoped ContDiff
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V}
-- N131, l. 5619
/-- the affine lower bound, l. 5619–5624; `H_* = ε log(G_s/F_*)` is `rowPotential ε s f - rowPotential ε p g` -/
theorem sinkhornDiv_affine_lower (hp : HasGaussianMoment p.meas) {s : PTwo V} {f φ g : V → ℝ} (hf : IsDualPair ε s s f f)
    (h : IsDualPair ε s p φ g) :
    (∀ x, HasFDerivAt (fun x => rowPotential ε s f x - rowPotential ε p g x) (-innerSL ℝ (velocity ε s p x)) x) ∧
    ∀ (N : ℕ) (c : Weights N) (u : Fin N → V),
      ∫ x, (rowPotential ε s f x - rowPotential ε p g x) ∂(discrete c u).meas -
          ∫ x, (rowPotential ε s f x - rowPotential ε p g x) ∂s.meas ≤
        sinkhornDiv ε (discrete c u) p - sinkhornDiv ε s p := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n : ℕ}
-- l. 5564–5615, 5871–5919, 6007–6048
theorem contDiff_centerVelocity_infty (ε : Coeff) {p : PTwo V} (hp : HasGaussianMoment p.meas) {a : Weights n} (ha : ∀ i, 0 < a.1 i) :
    ContDiff ℝ ∞ (centerVelocity ε p a) := by sorry
end
end SGF
end
section
open scoped ContDiff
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
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ι : Type} [Fintype ι]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `-ρ⁻¹ div(ρ ∇φ)` in the coordinates of an orthonormal basis -/
def divF (b : OrthonormalBasis ι ℝ V) (ρ φ : V → ℝ) (x : V) : ℝ :=
  -(ρ x)⁻¹ * ∑ i, fderiv ℝ (fun y => ρ y * ⟪b i, gradient φ y⟫) x (b i)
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
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {m L : ℝ} {ι : Type} [Fintype ι]
-- N121, l. 5161
/-- **the linearized operator** -/
theorem exists_linearized_operator (b : OrthonormalBasis ι ℝ V) (hm : 0 < m) (hmL : m < L) (hpc : p ∈ targetClass ⊤ m L) {U : V → ℝ}
    (hU : IsPotential m L p U) :
    ∃ A : GradientFields p →L[ℝ] GradientFields p,
      IsCompactOperator A ∧ (∀ H K, ⟪A H, K⟫ = ⟪H, A K⟫) ∧ (∀ H, ⟪A H, H⟫ ≤ 0) ∧ (∀ H, A H = 0 → H = 0) ∧
      ∀ (φ : V → ℝ) (hφ : IsTest φ), ∃ u : V → ℝ, MemLp u 2 p.meas ∧ ∫ x, u x ∂p.meas = 0 ∧
        (∀ᵐ x ∂p.meas, u x - avg ε p (avg ε p u) x = divF b (fun x => Real.exp (-U x)) φ x) ∧
        (A (hφ.field p)).toLp =ᵐ[p.meas] fun x => -ε.1 • gradient (avg ε p u) x := by sorry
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
variable {d : ℕ} {ε : Coeff} {p : PTwo (E d)} {m L : ℝ} {U : E d → ℝ} {A : GradientFields p →L[ℝ] GradientFields p}
-- N121, l. 5161
/-- (linformula), (linpf) for every normalized dual pair and density -/
theorem linformula_clause (hm : 0 < m) (hU : IsPotential m L p U)
    (hlin : ∀ (φ : E d → ℝ) (hφ : IsTest φ), ∃ u : E d → ℝ, MemLp u 2 p.meas ∧ ∫ x, u x ∂p.meas = 0 ∧
        (∀ᵐ x ∂p.meas, u x - avg ε p (avg ε p u) x = divF (EuclideanSpace.basisFun (Fin d) ℝ) (fun x => Real.exp (-U x)) φ x) ∧
        (A (hφ.field p)).toLp =ᵐ[p.meas] fun x => -ε.1 • gradient (avg ε p u) x)
    {φ : E d → ℝ} {H : GradientFields p} (h1 : ContDiff ℝ ∞ φ) (h2 : HasCompactSupport φ) (h3 : H.toLp =ᵐ[p.meas] gradient φ)
    {f g ρ : E d → ℝ} (hfg : IsDualPair ε p p f g) (hρ : ∀ x, 0 < ρ x) (hρc : ContDiff ℝ ∞ ρ)
    (hρp : p.meas = volume.withDensity (fun x => ENNReal.ofReal (ρ x))) :
    ∃ u : E d → ℝ, MemLp u 2 p.meas ∧ ∫ x, u x ∂p.meas = 0 ∧
      (∀ᵐ x ∂p.meas, u x - rowAverage ε p g (rowAverage ε p g u) x =
        -(ρ x)⁻¹ * ∑ i, fderiv ℝ (fun y => ρ y * gradient φ y i) x (EuclideanSpace.single i 1)) ∧
      Differentiable ℝ (rowAverage ε p g u) ∧ (A H).toLp =ᵐ[p.meas] fun x => -ε.1 • gradient (rowAverage ε p g u) x := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m L : ℝ} {ε : Coeff} {p : PTwo V}
-- N121, l. 5161
/-- `(I - P²)⁻¹` on the functions of mean zero in `L²(p)`: existence and uniqueness -/
theorem mean_zero_solution (hm : 0 < m) (hmL : m < L) (hp : p ∈ targetClass ⊤ m L) {F : V → ℝ} (hF : MemLp F 2 p.meas)
    (hF0 : ∫ x, F x ∂p.meas = 0) :
    ∃ u : V → ℝ, (MemLp u 2 p.meas ∧ ∫ x, u x ∂p.meas = 0 ∧ ∀ᵐ x ∂p.meas, u x - avg ε p (avg ε p u) x = F x) ∧
      ∀ u' : V → ℝ, MemLp u' 2 p.meas → ∫ x, u' x ∂p.meas = 0 → (∀ᵐ x ∂p.meas, u' x - avg ε p (avg ε p u') x = F x) → u' =ᵐ[p.meas] u := by sorry
end
end SGF.Lin
end
namespace SGF.Lin
variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `T` has finite Hilbert–Schmidt energy in an orthonormal basis -/
def IsHilbertSchmidt (T : E →L[ℝ] F) : Prop := ∃ (w : Set E) (b : HilbertBasis w ℝ E), T.hilbertSchmidtEnergy b ≠ ∞
end SGF.Lin
section
open scoped ContDiff
namespace SGF.Lin
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {m L : ℝ} {U : V → ℝ} {H J : V → V}
-- N127, l. 5410
/-- **(conditional-derivative)**, l. 5345–5412. Let `T_δ(X)` be the conditional mean of `Y + δ J(Y)` given `X` under the optimal plan of the
displaced marginals. Then `(T_δ - B)/δ → P J + E[(Y - B(X)) 𝖯 D | X]` in `L²(p)`, where `D = (H(X)·Y + X·J(Y))/ε` and `Z = 𝖯 D` is the
orthogonal projection onto the functions with both conditional means zero. -/
theorem conditional_derivative (hm : 0 < m) (hmL : m < L) (hp : p ∈ targetClass ⊤ m L) {f g : V → ℝ} (hfg : IsDualPair ε p p f g)
    (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J) :
    ∃ Z : V × V → ℝ, MemLp Z 2 (optimalPlan ε p p) ∧
      (∀ᵐ x ∂p.meas, ∫ y, Z (x, y) ∂(rowLaw ε p g x) = 0) ∧ (∀ᵐ y ∂p.meas, ∫ x, Z (x, y) ∂(rowLaw ε p f y) = 0) ∧
      (∃ a b : V → ℝ, MemLp a 2 p.meas ∧ MemLp b 2 p.meas ∧ ∀ z : V × V, (ε.1)⁻¹ * (⟪H z.1, z.2⟫ + ⟪z.1, J z.2⟫) - Z z = a z.1 + b z.2) ∧
      (∀ r : V × V → ℝ, MemLp r 2 (optimalPlan ε p p) → (∀ᵐ x ∂p.meas, ∫ y, r (x, y) ∂(rowLaw ε p g x) = 0) →
        (∀ᵐ y ∂p.meas, ∫ x, r (x, y) ∂(rowLaw ε p f y) = 0) →
        ∫ z, ((ε.1)⁻¹ * (⟪H z.1, z.2⟫ + ⟪z.1, J z.2⟫) - Z z) * r z ∂(optimalPlan ε p p) = 0) ∧
      ∀ q ν : ℝ → PTwo V, (∀ δ, (q δ).meas = p.meas.map fun x => x + δ • H x) → (∀ δ, (ν δ).meas = p.meas.map fun x => x + δ • J x) →
        Tendsto (fun δ : ℝ => eLpNorm (fun x => δ⁻¹ • (condMean ε (q δ) (ν δ) (x + δ • H x) - condMean ε p p x) -
          (∫ y, J y ∂(rowLaw ε p g x) + ∫ y, Z (x, y) • (y - condMean ε p p x) ∂(rowLaw ε p g x))) 2 p.meas) (𝓝[≠] 0) (𝓝 0) := by sorry
-- N128, l. 5458
/-- **(directional)**, l. 5456–5475: `δ⁻¹ F_p(G + δ H(G)) → (A H)(G)` in `L²`, uniformly for `H` in a compact subset of `𝒢_p` (in particular of
the span of finitely many test gradients) and over all spaces of labels -/
theorem directional {A : GradientFields p →L[ℝ] GradientFields p} (hm : 0 < m) (hU : IsPotential m L p U) (hA : IsLinearization ε p U A)
    {𝒦 : Set (GradientFields p)} (hK : IsCompact 𝒦) {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ > 0, ∀ δ : ℝ, δ ≠ 0 → |δ| ≤ δ₀ → ∀ E ∈ 𝒦, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (G X : Lp V 2 P),
      lawOf G = p → X =ᵐ[P] (fun w => G w + δ • E.toLp (G w)) →
      eLpNorm (fun w => δ⁻¹ • velocity ε (lawOf X) p (X w) - (A E).toLp (G w)) 2 P ≤ ENNReal.ofReal η := by sorry
-- N128, l. 5458
/-- (directional) for one test gradient, as a limit -/
theorem tendsto_directional {A : GradientFields p →L[ℝ] GradientFields p} (hm : 0 < m) (hU : IsPotential m L p U) (hA : IsLinearization ε p U A)
    {φ : V → ℝ} (hφ : IsTest φ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (G : Lp V 2 P) (hG : lawOf G = p)
    (X : ℝ → Lp V 2 P) (hX : ∀ δ, X δ =ᵐ[P] fun w => G w + δ • gradient φ (G w)) :
    Tendsto (fun δ : ℝ => eLpNorm (fun w => δ⁻¹ • velocity ε (lawOf (X δ)) p (X δ w) - (A (hφ.field p)).toLp (G w)) 2 P) (𝓝[≠] 0) (𝓝 0) := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {m L : ℝ} {U : V → ℝ} {A : GradientFields p →L[ℝ] GradientFields p}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N124, l. 5225
/-- **(lin:sign)**, the pairing for test gradients: `-⟨∇ψ, A ∇φ⟩ = ε ⟨f_ψ, P (I-P²)⁻¹ f_φ⟩` -/
theorem lin_sign_test (hm : 0 < m) (hU : IsPotential m L p U) (hA : IsLinearization ε p U A) {f g : V → ℝ} (hfg : IsDualPair ε p p f g)
    {φ ψ : V → ℝ} (hφ : IsTest φ) (hψ : IsTest ψ) :
    ∃ u : V → ℝ, MemLp u 2 p.meas ∧ ∫ x, u x ∂p.meas = 0 ∧
      (∀ᵐ x ∂p.meas, u x - rowAverage ε p g (rowAverage ε p g u) x = score U (gradient φ) x) ∧
      -⟪hψ.field p, A (hφ.field p)⟫ = ε.1 * ∫ x, score U (gradient ψ) x * rowAverage ε p g u x ∂p.meas := by sorry
-- N123, l. 5216; N124, l. 5225
/-- **compactness and sign of the linearized operator** (l. 5216–5232). `Q` is the extension of `H ↦ P f_H` to `𝒢_p` given by (linpf),
`R` that of `H ↦ ∇ P f_H`, and `D = ∇P`. -/
theorem linearized_operator_decomposition (hm : 0 < m) (hmL : m < L) (hp : p ∈ targetClass ⊤ m L) (hU : IsPotential m L p U)
    (hA : IsLinearization ε p U A) {f g : V → ℝ} (hfg : IsDualPair ε p p f g) :
    ∃ (P : Lp ℝ 2 p.meas →L[ℝ] Lp ℝ 2 p.meas) (D : Lp ℝ 2 p.meas →L[ℝ] Lp V 2 p.meas) (Q : Lp V 2 p.meas →L[ℝ] Lp ℝ 2 p.meas)
      (R : Lp V 2 p.meas →L[ℝ] Lp V 2 p.meas),
      IsHilbertSchmidt P ∧ IsHilbertSchmidt D ∧ IsHilbertSchmidt Q ∧ IsHilbertSchmidt R ∧ IsHilbertSchmidt A ∧
      (∀ u, P u =ᵐ[p.meas] rowAverage ε p g u) ∧ (∀ u, D u =ᵐ[p.meas] gradient (rowAverage ε p g u)) ∧
      (∀ h, Q h =ᵐ[p.meas] fun x => (ε.1)⁻¹ * ∫ y, ⟪h y, x - condMean ε p p y⟫ ∂(rowLaw ε p g x)) ∧
      (∀ (φ : V → ℝ) (hφ : IsTest φ), Q (hφ.field p).toLp =ᵐ[p.meas] rowAverage ε p g (score U (gradient φ)) ∧
        R (hφ.field p).toLp =ᵐ[p.meas] gradient (rowAverage ε p g (score U (gradient φ)))) ∧
      (∀ H : GradientFields p, ∃ w : Lp ℝ 2 p.meas, ∫ x, w x ∂p.meas = 0 ∧ w - P (P w) = Q H.toLp ∧ (A H).toLp = (-ε.1) • (R H.toLp + D (P w))) ∧
      ∀ H : GradientFields p, ε.1 * ‖Q H.toLp‖ ^ 2 ≤ -⟪H, A H⟫ := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m L : ℝ} {ε : Coeff} {p : PTwo V} {U : V → ℝ}
-- N120, l. 5152; N123, l. 5216; N124, l. 5225; N128, l. 5458
/-- **the operator `𝒜` of l. 5161 exists and is unique** -/
theorem existsUnique_isLinearization (hm : 0 < m) (hmL : m < L) (hp : p ∈ targetClass ⊤ m L) (hU : IsPotential m L p U) :
    ∃! A : GradientFields p →L[ℝ] GradientFields p, IsLinearization ε p U A := by sorry
-- N120, l. 5152; N123, l. 5216; N124, l. 5225; N128, l. 5458
/-- every operator for which the formula in Theorem 2.5 holds is the operator `𝒜`: the hypothesis `IsLinearization` is this formula -/
theorem isLinearization_iff {d : ℕ} {p : PTwo (E d)} {U : E d → ℝ} (hm : 0 < m) (hU : IsPotential m L p U)
    {A : GradientFields p →L[ℝ] GradientFields p} :
    IsLinearization ε p U A ↔
      ∀ (φ : E d → ℝ) (H : GradientFields p), ContDiff ℝ ∞ φ → HasCompactSupport φ → H.toLp =ᵐ[p.meas] gradient φ →
        ∀ f g (ρ : E d → ℝ), IsDualPair ε p p f g → (∀ x, 0 < ρ x) → ContDiff ℝ ∞ ρ →
          p.meas = volume.withDensity (fun x => ENNReal.ofReal (ρ x)) →
          ∃ u : E d → ℝ, MemLp u 2 p.meas ∧ ∫ x, u x ∂p.meas = 0 ∧
            (∀ᵐ x ∂p.meas, u x - rowAverage ε p g (rowAverage ε p g u) x =
              -(ρ x)⁻¹ * ∑ i, fderiv ℝ (fun y => ρ y * gradient φ y i) x (EuclideanSpace.single i 1)) ∧
            Differentiable ℝ (rowAverage ε p g u) ∧
            (A H).toLp =ᵐ[p.meas] fun x => -ε.1 • gradient (rowAverage ε p g u) x := by sorry
end
end SGF.Lin
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {H J : V → V}
-- N127, l. 5410
/-- **the object `T_δ` of (conditional-derivative)**, l. 5279–5285 and 5381–5382. For small `δ` every coupling of the displaced marginals
is lifted to the labels in exactly one way, with the same relative entropy with respect to the product; and the conditional mean of
`Y + δJ(Y)` under the lifted optimal plan given `X` is `B_{q_δ,ν_δ}(X + δH(X))` -/
theorem displaced_condMean (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, |δ| < δ₀ → ∀ q ν : PTwo V, q.meas = p.meas.map (fun x => x + δ • H x) →
      ν.meas = p.meas.map (fun y => y + δ • J y) →
      (∀ ϖ : Measure (V × V), IsCoupling ϖ p.meas p.meas →
        IsCoupling (ϖ.map fun z => (z.1 + δ • H z.1, z.2 + δ • J z.2)) q.meas ν.meas ∧
        InformationTheory.klDiv (ϖ.map fun z => (z.1 + δ • H z.1, z.2 + δ • J z.2)) (q.meas.prod ν.meas) = InformationTheory.klDiv ϖ (p.meas.prod p.meas)) ∧
      (∀ γ : Measure (V × V), IsCoupling γ q.meas ν.meas →
        ∃! ϖ : Measure (V × V), IsCoupling ϖ p.meas p.meas ∧ (ϖ.map fun z => (z.1 + δ • H z.1, z.2 + δ • J z.2)) = γ) ∧
      ∀ ϖ : Measure (V × V), IsCoupling ϖ p.meas p.meas → (ϖ.map fun z => (z.1 + δ • H z.1, z.2 + δ • J z.2)) = optimalPlan ε q ν →
        ϖ[fun z => z.2 + δ • J z.2 | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[ϖ] fun z => condMean ε q ν (z.1 + δ • H z.1) := by sorry
end SGF
namespace SGF.Lin
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {m L : ℝ} {U : V → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `W_x`, the negative log density of the conditional law `P(x,·)` -/
def rowW (ε : Coeff) (p : PTwo V) (U : V → ℝ) (x y : V) : ℝ := U y - (⟪x, y⟫ - selfPot ε p x - selfPot ε p y) / ε.1
-- l. 5173–5200
/-- **l. 5175–5178**, the bounds of the Hessian: `W_x` is smooth, `P(x,·) = e^{-W_x} dy`, and `mI ⪯ D²W_x ⪯ (L + (mε²)⁻¹) I` -/
theorem rowW_spec (hm : 0 < m) (hU : IsPotential m L p U) (x : V) :
    ContDiff ℝ ∞ (rowW ε p U x) ∧
      rowLaw ε p (selfPot ε p) x = volume.withDensity (fun y => ENNReal.ofReal (Real.exp (-rowW ε p U x y))) ∧
      ∫ y, Real.exp (-rowW ε p U x y) = 1 ∧ HessianGE m (rowW ε p U x) ∧ HessianLE (L + (m * ε.1 ^ 2)⁻¹) (rowW ε p U x) := by sorry
-- l. 5173–5200
/-- **l. 5184–5190**, with the minimum of `U` at the origin -/
theorem rowW_minimiser_growth (hm : 0 < m) (hL : 0 < L) (hU : IsPotential m L p U) (h0 : IsMinOn U univ 0) {x y₀ : V}
    (hy : IsMinOn (rowW ε p U x) univ y₀) :
    ε.1 * m * ‖y₀‖ ≤ ‖x - condMean ε p p y₀‖ ∧
      ‖x - condMean ε p p y₀‖ ≤ ‖x - y₀‖ + ‖y₀ - condMean ε p p x‖ + ‖condMean ε p p x - condMean ε p p y₀‖ ∧
      ‖x - y₀‖ + ‖y₀ - condMean ε p p x‖ + ‖condMean ε p p x - condMean ε p p y₀‖ ≤
        (1 + (m * ε.1)⁻¹) * ‖x - y₀‖ + √(Module.finrank ℝ V / m) ∧
      ε.1 * m / (ε.1 * m + 1 + (m * ε.1)⁻¹) * ‖x‖ - √(Module.finrank ℝ V / m) / (ε.1 * m + 1 + (m * ε.1)⁻¹) ≤ ‖x - y₀‖ := by sorry
-- l. 5173–5200
/-- **l. 5196**, the last inequality -/
theorem exists_diagonal_decay (hm : 0 < m) (hmL : m < L) (hU : IsPotential m L p U) :
    ∃ C > 0, ∃ c > 0, ∀ x, Real.exp (-rowW ε p U x x) ≤ C * Real.exp (-c * ‖x‖ ^ 2) := by sorry
-- l. 5173–5200
/-- **l. 5198–5200**: the kernel of `P` after conjugation by `√p` -/
theorem conjugated_kernel (hm : 0 < m) (hmL : m < L) (hU : IsPotential m L p U) {s A₀ : V → ℝ}
    (hs : s = fun y => Real.exp ((‖y‖ ^ 2 / 2 - selfPot ε p y) / ε.1) * Real.exp (-U y)) (hA : A₀ = fun x => ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * ε.1)) * s y) :
    (∀ x y, √(Real.exp (-U x)) * kern ε p x y * √(Real.exp (-U y)) = Real.exp (-‖x - y‖ ^ 2 / (2 * ε.1)) * √(s x * s y / (A₀ x * A₀ y))) ∧
      ∀ N : ℕ, MemLp (fun z : V × V => (1 + ‖z.1‖ + ‖z.2‖) ^ N * (√(Real.exp (-U z.1)) * kern ε p z.1 z.2 * √(Real.exp (-U z.2)))) 2 (volume.prod volume) := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m L : ℝ} {ε : Coeff} {p : PTwo V} {f g : V → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- both conditional means of `r` under the self plan vanish -/
def IsCentred (ε : Coeff) (p : PTwo V) (f g : V → ℝ) (r : V × V → ℝ) : Prop :=
  (∀ᵐ x ∂p.meas, ∫ y, r (x, y) ∂(rowLaw ε p g x) = 0) ∧ ∀ᵐ y ∂p.meas, ∫ x, r (x, y) ∂(rowLaw ε p f y) = 0
/-- `Z = 𝖯 D`: the orthogonal projection of `D` in `L²(π)` onto the functions with vanishing conditional means -/
def IsProjection (ε : Coeff) (p : PTwo V) (f g : V → ℝ) (D Z : V × V → ℝ) : Prop :=
  MemLp Z 2 (optimalPlan ε p p) ∧ IsCentred ε p f g Z ∧
    ∀ r : V × V → ℝ, MemLp r 2 (optimalPlan ε p p) → IsCentred ε p f g r → ∫ z, (D z - Z z) * r z ∂(optimalPlan ε p p) = 0
-- l. 5399–5455
/-- `𝖯 D` is unique -/
theorem IsProjection.unique {D Z Z' : V × V → ℝ} (hfg : IsDualPair ε p p f g) (hD : MemLp D 2 (optimalPlan ε p p))
    (h : IsProjection ε p f g D Z) (h' : IsProjection ε p f g D Z') : Z =ᵐ[optimalPlan ε p p] Z' := by sorry
-- l. 5399–5455
/-- **l. 5407–5408**: `r ↦ E[Y r | X]` is bounded into `L²(p)`. The first two clauses hold for every `r ∈ L²(π)`, with `Y - B(X)` in place of `Y`; the
last one is the case of vanishing conditional means -/
theorem conditional_moment_bound (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hfg : IsDualPair ε p p f g) {r : V × V → ℝ}
    (hr : MemLp r 2 (optimalPlan ε p p)) :
    MemLp (fun x => ∫ y, r (x, y) • (y - condMean ε p p x) ∂(rowLaw ε p g x)) 2 p.meas ∧
      ∫ x, ‖∫ y, r (x, y) • (y - condMean ε p p x) ∂(rowLaw ε p g x)‖ ^ 2 ∂p.meas ≤ m⁻¹ * ∫ z, r z ^ 2 ∂(optimalPlan ε p p) ∧
      ((∀ᵐ x ∂p.meas, ∫ y, r (x, y) ∂(rowLaw ε p g x) = 0) →
        ∀ᵐ x ∂p.meas, ∫ y, r (x, y) • (y - condMean ε p p x) ∂(rowLaw ε p g x) = ∫ y, r (x, y) • y ∂(rowLaw ε p g x)) := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {m L : ℝ} {U : V → ℝ} {A : GradientFields p →L[ℝ] GradientFields p}
-- l. 5479–5498
/-- **l. 5493–5498**: the estimate of the upper limit, with bounds `a` and `c` in place of the two suprema; in the text `K = H_n` -/
theorem characteristic_limsup_bound (hm : 0 < m) (hU : IsPotential m L p U) (hA : IsLinearization ε p U A) (H : GradientFields p) {T : ℝ}
    (hT : 0 ≤ T) {K K' : ℝ → GradientFields p} (hK : ∀ t ∈ Icc 0 T, HasDerivWithinAt K (K' t) (Icc 0 T) t) (hK' : ContinuousOn K' (Icc 0 T))
    {a c : ℝ} (ha : ∀ t ∈ Icc 0 T, ‖K t - NormedSpace.exp (t • A) H‖ ≤ a) (hc : ∀ t ∈ Icc 0 T, ‖K' t - A (K t)‖ ≤ c) {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ > 0, ∀ δ : ℝ, |δ| ≤ δ₀ → δ ≠ 0 → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (G : Lp V 2 P), lawOf G = p →
      ∀ X : ℝ → Lp V 2 P, IsCharacteristicCurve (fun _ => ε) p X → X 0 = G + δ • compL H.toLp G → ∀ t ∈ Icc 0 T,
        ‖δ⁻¹ • (X t - G) - compL (NormedSpace.exp (t • A) H).toLp G‖ ≤ a + Real.exp (T / (m * ε.1)) * (‖H - K 0‖ + T * c) + η := by sorry
end
end SGF.Lin
end
section
open scoped ContDiff SchwartzMap
namespace SGF.Scaling
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N147, l. 7423; N148, l. 7461
/-- `P h(x) = E h(αx + √s g)` -/
def avg (α s : ℝ) (h : V → ℝ) (x : V) : ℝ := heat s h (α • x)
end SGF.Scaling
end
section
open scoped ContDiff
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N135, l. 6151
/-- the atomic factor -/
def atomic (c : Fin n → ℝ) (x : Fin n → V) : Measure V := ∑ i, ENNReal.ofReal (c i) • Measure.dirac (x i)
/-- the Laplace transform at `x/ε` -/
def lap (ε : Coeff) (μ : Measure V) (x : V) : ℝ := laplace (fun _ => 1) μ ((ε.1)⁻¹ • x)
/-- the normalising constant `Z` -/
def facZ (ε : Coeff) (c : Fin n → ℝ) (x : Fin n → V) : ℝ := ∑ i, c i * lap ε (atomic c x) (x i)
/-- the density `H` of the second law, without the constant -/
def facH (ε : Coeff) (β : Measure V) (c : Fin n → ℝ) (x : Fin n → V) (y : V) : ℝ :=
  ∑ i, c i * (lap ε (atomic c x) (x i) / lap ε β (x i) * Real.exp (⟪x i, y⟫ / ε.1))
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
open scoped ContDiff
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n : ℕ} {c : Fin n → ℝ} {x : Fin n → V} {β : Measure V} [NeZero β] {b : ℝ} {ε : Coeff} [Nonempty (Fin n)] {s p : PTwo V}
-- N135, l. 6151
omit [NeZero β] in
/-- **l. 6166–6167**: the density of the self plan -/
theorem selfPlan_density (hc : ∀ i, 0 < c i)
    (hs : s.meas = ∑ i, ENNReal.ofReal (c i * (lap ε (atomic c x) (x i) / facZ ε c x)) • Measure.dirac (x i)) :
    optimalPlan ε s s = (s.meas.prod s.meas).withDensity fun z => ENNReal.ofReal
      (facZ ε c x * Real.exp (⟪z.1, z.2⟫ / ε.1) / (lap ε (atomic c x) z.1 * lap ε (atomic c x) z.2)) := by sorry
-- N135, l. 6151
/-- **l. 6168–6170**: the density of the cross plan -/
theorem crossPlan_density (hc : ∀ i, 0 < c i) (hb : 0 < b) (hβ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) β)
    (hs : s.meas = ∑ i, ENNReal.ofReal (c i * (lap ε (atomic c x) (x i) / facZ ε c x)) • Measure.dirac (x i))
    (hp : p.meas = β.withDensity fun y => ENNReal.ofReal (facH ε β c x y / facZ ε c x)) :
    optimalPlan ε s p = (s.meas.prod p.meas).withDensity fun z => ENNReal.ofReal (Real.exp (⟪z.1, z.2⟫ / ε.1) /
      (lap ε β z.1 * ∑ j, c j * (lap ε (atomic c x) (x j) / facZ ε c x) * Real.exp (⟪x j, z.2⟫ / ε.1) / lap ε β (x j))) := by sorry
-- N135, l. 6151
omit [NeZero β] in
/-- **l. 6158–6159**: the self plan `Z_σ⁻¹ e^{x·y/ε} σ(dx) σ(dy)` -/
theorem selfPlan_eq (hc : ∀ i, 0 < c i)
    (hs : s.meas = ∑ i, ENNReal.ofReal (c i * (lap ε (atomic c x) (x i) / facZ ε c x)) • Measure.dirac (x i)) :
    optimalPlan ε s s = ((atomic c x).prod (atomic c x)).withDensity fun z => ENNReal.ofReal ((facZ ε c x)⁻¹ * Real.exp (⟪z.1, z.2⟫ / ε.1)) := by sorry
-- N135, l. 6151
/-- **l. 6160–6162**: the cross plan `∑_i (s_i / F(x_i)) δ_{x_i}(dx) e^{x_i·y/ε} β(dy)` -/
theorem crossPlan_eq (hc : ∀ i, 0 < c i) (hb : 0 < b) (hβ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) β)
    (hs : s.meas = ∑ i, ENNReal.ofReal (c i * (lap ε (atomic c x) (x i) / facZ ε c x)) • Measure.dirac (x i))
    (hp : p.meas = β.withDensity fun y => ENNReal.ofReal (facH ε β c x y / facZ ε c x)) :
    optimalPlan ε s p = ∑ i, ENNReal.ofReal (c i * (lap ε (atomic c x) (x i) / facZ ε c x) / lap ε β (x i)) •
      (Measure.dirac (x i)).prod (β.withDensity fun y => ENNReal.ofReal (Real.exp (⟪x i, y⟫ / ε.1))) := by sorry
end SGF
end
section
open SGF.Scaling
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
/-- `P_α h` at complex points, l. 7746–7750 -/
def avgC (α s : ℝ) (h : E d → ℝ) (z : CE d) : ℂ :=
  ((2 * Real.pi * s) ^ (-(d : ℝ) / 2) : ℝ) * ∫ y : E d, Complex.exp (-(∑ i, ((y i : ℂ) - α * z i) ^ 2) / (2 * s)) * (h y : ℂ)
/-- `p_cut` in terms of a solution of (eq:relative-scaling), l. 7728–7737: the density is `c e^{-λ|x|²/2} h P_α h`, `h = e^v` -/
structure IsScaled (ε : Coeff) (lam α : ℝ) (v : E d → ℝ) (c : ℝ) (p : PTwo (E d)) (g : E d → ℝ) : Prop where
  alpha : 0 < α ∧ α < 1 ∧ ε.1 * lam = (1 - α ^ 2) / α
  cont : Continuous v ∧ ∃ M, ∀ x, |v x| ≤ M
  pos : 0 < c
  dens : IsDens p g
  eq : ∀ x, g x = c * Real.exp (-(lam * ‖x‖ ^ 2) / 2) * (Real.exp (v x) * avg α (α * ε.1) (fun y => Real.exp (v y)) x)
-- N151, l. 7715
/-- **l. 7762**: no zeros in the strip of width `ε√m`; the text uses the smaller `2ϱ < ε√m/4` -/
theorem avgC_ne_zero (hm : 0 < m) {v : E d → ℝ} {c : ℝ} {p : PTwo (E d)} {g : E d → ℝ} (h : IsScaled ε lam α v c p g) (hp : IsStronglyLogConcave m p)
    (x θ : E d) (hθ : ‖θ‖ < ε.1 * √m) : avgC α (α * ε.1) (fun y => Real.exp (v y)) (toC x + Complex.I • toC θ) ≠ 0 := by sorry
-- N151, l. 7715
/-- **l. 7762–7768**: the holomorphic extension of `h = e^v` -/
theorem factor_extends (hm : 0 < m) {v : E d → ℝ} {c : ℝ} {p : PTwo (E d)} {g : E d → ℝ} (h : IsScaled ε lam α v c p g) (hp : IsStronglyLogConcave m p)
    {j ϱ : ℝ} (hϱ : ϱ < ε.1 * √m) {F : CE d → ℂ} (hF : ExtendsPast g (box d j ϱ) F) :
    ExtendsPast (fun x => Real.exp (v x)) (box d j ϱ) fun z =>
      F z / (c * Complex.exp (-(lam * ∑ i, z i ^ 2) / 2) * avgC α (α * ε.1) (fun y => Real.exp (v y)) z) := by sorry
end SGF.OneTarget
end
section
open InformationTheory
open scoped ContDiff
namespace SGF.OneTarget
variable {d : ℕ} {ε : Coeff}
-- N003, l. 453; N155, l. 7940
/-- **l. 7987–7993**: the negative part of the divergence -/
theorem negative_divergence {p q : PTwo (E d)} (hp : HasGaussianMoment p.meas) :
    ε.1 * ∫ x, max (-divergence (velocity ε q p) x) 0 ∂q.meas ≤ ∫ z, ‖z.2 - condMean ε q q z.1‖ ^ 2 ∂(optimalPlan ε q q) ∧
      ∫ z, ‖z.2 - condMean ε q q z.1‖ ^ 2 ∂(optimalPlan ε q q) ≤ ∫ z, ‖z.2 - z.1‖ ^ 2 ∂(optimalPlan ε q q) ∧
      ∫ z, ‖z.2 - z.1‖ ^ 2 ∂(optimalPlan ε q q) ≤ d * ε.1 := by sorry
end SGF.OneTarget
end
section
open scoped ContDiff
namespace SGF.OneTarget
variable {d : ℕ} {m L : ℝ}
-- N003, l. 453; N155, l. 7940
/-- **l. 7964–7982**: the mixture near a finite law, positive and analytic, with density ratio to `p` bounded above and below -/
theorem mixture_initial {n : ℕ} (a : Weights n) (z : Fin n → E d) (hm : 0 < m) {p : PTwo (E d)} (hp : p ∈ targetClass ⊤ m L) (hpa : HasAnalyticDensity p.meas)
    {δ σ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hσ : 0 < σ) :
    ∃ q₀ : PTwo (E d), q₀.meas = ENNReal.ofReal (1 - δ) • ((discrete a z).meas ∗ (stdGaussian (E d)).map (σ • ·)) + ENNReal.ofReal δ • p.meas ∧
      dist q₀ (discrete a z) ^ 2 ≤ (1 - δ) * d * σ ^ 2 + δ * dist p (discrete a z) ^ 2 ∧ HasAnalyticDensity q₀.meas ∧
      (L < (σ ^ 2)⁻¹ → ∃ (K : ℝ) (ρ : E d → ℝ), Measurable ρ ∧ (∀ x, δ ≤ ρ x ∧ ρ x ≤ K) ∧ q₀.meas = p.meas.withDensity fun x => ENNReal.ofReal (ρ x)) := by sorry
end SGF.OneTarget
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N126, l. 5306
/-- both conditional means of `r` under `π` vanish: the range of `𝖯`, l. 5304 -/
def HasZeroMeans (π : Measure (V × V)) (r : V × V → ℝ) : Prop :=
  π[r | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[π] 0 ∧ π[r | MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[π] 0
end SGF
end
section
open InformationTheory Asymptotics SGF.Lin
open scoped ContDiff
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- N126, l. 5306
/-- the density used for (planexpand), l. 5333–5370: the products `u(X)v(Y)/ℓ(X,Y)` have vanishing conditional means; what is orthogonal to
them is a sum `a(X) + b(Y)` with `a, b ∈ L²(p)`; and bounded functions are dense in the range of `𝖯` -/
theorem zeroMeans_dense (ε : Coeff) {p : PTwo V} {m L : ℝ} (hm : 0 < m) (hmL : m < L) (hp : p ∈ targetClass ⊤ m L)
    {l : V × V → ℝ} (hlc : Continuous l) (hl0 : ∀ z, 0 < l z)
    (hl : optimalPlan ε p p = (p.meas.prod p.meas).withDensity fun z => ENNReal.ofReal (l z)) :
    (∀ u v : V → ℝ, Measurable u → Measurable v → HasCompactSupport u → HasCompactSupport v → (∃ C, ∀ x, |u x| ≤ C) → (∃ C, ∀ x, |v x| ≤ C) →
      ∫ x, u x ∂p.meas = 0 → ∫ x, v x ∂p.meas = 0 →
        (∃ C, ∀ z : V × V, |u z.1 * v z.2 / l z| ≤ C) ∧ HasZeroMeans (optimalPlan ε p p) fun z => u z.1 * v z.2 / l z) ∧
    (∀ z : V × V → ℝ, MemLp z 2 (optimalPlan ε p p) →
      (∀ u v : V → ℝ, Measurable u → Measurable v → HasCompactSupport u → HasCompactSupport v → (∃ C, ∀ x, |u x| ≤ C) → (∃ C, ∀ x, |v x| ≤ C) →
        ∫ x, u x ∂p.meas = 0 → ∫ x, v x ∂p.meas = 0 → ∫ y, z y * (u y.1 * v y.2 / l y) ∂optimalPlan ε p p = 0) →
      ∃ a b : V → ℝ, MemLp a 2 p.meas ∧ MemLp b 2 p.meas ∧ z =ᵐ[optimalPlan ε p p] fun y => a y.1 + b y.2) ∧
    ∀ w : V × V → ℝ, MemLp w 2 (optimalPlan ε p p) → HasZeroMeans (optimalPlan ε p p) w → ∀ η : ℝ, 0 < η →
      ∃ r : V × V → ℝ, Measurable r ∧ (∃ C, ∀ z, |r z| ≤ C) ∧ HasZeroMeans (optimalPlan ε p p) r ∧
        ∫ z, (w z - r z) ^ 2 ∂optimalPlan ε p p < η := by sorry
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N126, l. 5306
/-- `D = (H(X)·Y + X·J(Y))/ε`, l. 5290 -/
def planSlope (ε : Coeff) (H J : V → V) (z : V × V) : ℝ := (⟪H z.1, z.2⟫ + ⟪z.1, J z.2⟫) / ε.1
-- N126, l. 5306
/-- `𝒥_δ(π') = ∫ (δD + δ²E) dπ' - KL(π'|π)` with `E = H(X)·J(Y)/ε`, l. 5288 -/
def planGain (ε : Coeff) (p : PTwo V) (H J : V → V) (δ : ℝ) (ϖ : Measure (V × V)) : ℝ :=
  (∫ z, (δ * planSlope ε H J z + δ ^ 2 * (⟪H z.1, J z.2⟫ / ε.1)) ∂ϖ) - (klDiv ϖ (optimalPlan ε p p)).toReal
-- N126, l. 5306
/-- the upper bound in (planexpand), l. 5310–5321. The first clause holds for every
coupling, in particular for `π_δ`; the last one is the minimization over `a, b` with `w = 𝖯D` -/
theorem plan_expansion_upper (ε : Coeff) {p : PTwo V} {m L : ℝ} (hm : 0 < m) (hmL : m < L) (hp : p ∈ targetClass ⊤ m L) {H J : V → V}
    (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J) :
    (∀ a b : V → ℝ, Measurable a → Measurable b → (∃ C, ∀ x, |a x| ≤ C) → (∃ C, ∀ x, |b x| ≤ C) →
      let D₀ := fun z : V × V => planSlope ε H J z - a z.1 - b z.2
      let F := fun (δ : ℝ) (z : V × V) => δ * D₀ z + δ ^ 2 * (⟪H z.1, J z.2⟫ / ε.1)
      (∀ (δ : ℝ) (ϖ : Measure (V × V)), IsCoupling ϖ p.meas p.meas → klDiv ϖ (optimalPlan ε p p) ≠ ⊤ →
        Integrable (fun z => Real.exp (F δ z)) (optimalPlan ε p p) ∧
        planGain ε p H J δ ϖ - planGain ε p H J δ (optimalPlan ε p p) ≤
          Real.log (∫ z, Real.exp (F δ z) ∂optimalPlan ε p p) - ∫ z, F δ z ∂optimalPlan ε p p) ∧
      (fun δ : ℝ => Real.log (∫ z, Real.exp (F δ z) ∂optimalPlan ε p p) - (∫ z, F δ z ∂optimalPlan ε p p) -
        2⁻¹ * δ ^ 2 * variance D₀ (optimalPlan ε p p)) =o[𝓝 0] (fun δ => δ ^ 2)) ∧
    ∀ w : V × V → ℝ, MemLp w 2 (optimalPlan ε p p) → HasZeroMeans (optimalPlan ε p p) w →
      (∀ r, MemLp r 2 (optimalPlan ε p p) → HasZeroMeans (optimalPlan ε p p) r →
        ∫ z, (planSlope ε H J z - w z) * r z ∂optimalPlan ε p p = 0) →
      (∀ a b : V → ℝ, MemLp a 2 p.meas → MemLp b 2 p.meas → ∫ z, w z ^ 2 ∂optimalPlan ε p p ≤
        variance (fun z : V × V => planSlope ε H J z - a z.1 - b z.2) (optimalPlan ε p p)) ∧
      ∀ η : ℝ, 0 < η → ∃ a b : V → ℝ, Measurable a ∧ Measurable b ∧ (∃ C, ∀ x, |a x| ≤ C) ∧ (∃ C, ∀ x, |b x| ≤ C) ∧
        variance (fun z : V × V => planSlope ε H J z - a z.1 - b z.2) (optimalPlan ε p p) < (∫ z, w z ^ 2 ∂optimalPlan ε p p) + η := by sorry
-- N126, l. 5306
/-- **N126 (planexpand)**, l. 5306, with the statements of l. 5279–5303, 5323–5331 and 5374–5380. The function `w` is `𝖯D` -/
theorem plan_expansion (ε : Coeff) {p : PTwo V} {m L : ℝ} (hm : 0 < m) (hmL : m < L) (hp : p ∈ targetClass ⊤ m L) {H J : V → V}
    (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J) :
    ∃ (δ₀ : ℝ) (π' : ℝ → Measure (V × V)) (w : V × V → ℝ), 0 < δ₀ ∧
      -- `w = 𝖯D`
      (MemLp (planSlope ε H J) 2 (optimalPlan ε p p) ∧ MemLp w 2 (optimalPlan ε p p) ∧ HasZeroMeans (optimalPlan ε p p) w ∧
        ∀ r, MemLp r 2 (optimalPlan ε p p) → HasZeroMeans (optimalPlan ε p p) r →
          ∫ z, (planSlope ε H J z - w z) * r z ∂optimalPlan ε p p = 0) ∧
      -- `π_δ` is the optimal plan of the displaced marginals, lifted to the labels, and it maximizes `𝒥_δ`
      (∀ δ : ℝ, |δ| < δ₀ → ∀ q ν : PTwo V, q.meas = p.meas.map (fun x => x + δ • H x) → ν.meas = p.meas.map (fun y => y + δ • J y) →
        (π' δ).map (fun z => (z.1 + δ • H z.1, z.2 + δ • J z.2)) = optimalPlan ε q ν ∧
        payoff ε q ν - payoff ε p p = ε.1 * planGain ε p H J δ (π' δ)) ∧
      (∀ δ : ℝ, |δ| < δ₀ → IsCoupling (π' δ) p.meas p.meas ∧ klDiv (π' δ) (optimalPlan ε p p) ≠ ⊤ ∧
        ∀ ϖ, IsCoupling ϖ p.meas p.meas → klDiv ϖ (optimalPlan ε p p) ≠ ⊤ → klDiv ϖ (π' δ) ≠ ⊤ ∧ planGain ε p H J δ (π' δ) - planGain ε p H J δ ϖ = (klDiv ϖ (π' δ)).toReal) ∧
      -- (planexpand)
      (fun δ : ℝ => planGain ε p H J δ (π' δ) - planGain ε p H J δ (optimalPlan ε p p) - 2⁻¹ * δ ^ 2 * ∫ z, w z ^ 2 ∂optimalPlan ε p p)
        =o[𝓝 0] (fun δ => δ ^ 2) ∧
      -- the trial plans `(1 + δr)π`
      ∀ (r : V × V → ℝ) (R : ℝ), Measurable r → (∀ z, |r z| ≤ R) → HasZeroMeans (optimalPlan ε p p) r →
        (∀ δ : ℝ, |δ| * R < 1 → IsCoupling ((optimalPlan ε p p).withDensity fun z => ENNReal.ofReal (1 + δ * r z)) p.meas p.meas) ∧
        (fun δ : ℝ => planGain ε p H J δ ((optimalPlan ε p p).withDensity fun z => ENNReal.ofReal (1 + δ * r z)) -
          planGain ε p H J δ (optimalPlan ε p p) -
          2⁻¹ * δ ^ 2 * (∫ z, w z ^ 2 ∂optimalPlan ε p p - ∫ z, (r z - w z) ^ 2 ∂optimalPlan ε p p)) =o[𝓝 0] (fun δ => δ ^ 2) ∧
        (fun δ : ℝ => (klDiv ((optimalPlan ε p p).withDensity fun z => ENNReal.ofReal (1 + δ * r z)) (π' δ)).toReal -
          2⁻¹ * δ ^ 2 * ∫ z, (w z - r z) ^ 2 ∂optimalPlan ε p p) =o[𝓝 0] (fun δ => δ ^ 2) := by sorry
end SGF
end
section
open InformationTheory
open scoped ContDiff
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- l. 5382–5406
/-- **l. 5395–5406**, the first inequality of the display: `r` is bounded with vanishing conditional means, `(1+δr)π` is the trial plan, and `π' δ` is the
optimal plan of the displaced marginals lifted to the labels -/
theorem conditional_mean_entropy {ε : Coeff} {p : PTwo V} {m L : ℝ} (hm : 0 < m) (hmL : m < L) (hp : p ∈ targetClass ⊤ m L) {H J : V → V}
    (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J) {f g : V → ℝ} (hfg : IsDualPair ε p p f g)
    {r : V × V → ℝ} (hr : Measurable r) {R : ℝ} (hR : ∀ z, |r z| ≤ R) (hr1 : ∀ᵐ x ∂p.meas, ∫ y, r (x, y) ∂(rowLaw ε p g x) = 0)
    (hr2 : ∀ᵐ y ∂p.meas, ∫ x, r (x, y) ∂(rowLaw ε p f y) = 0) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, |δ| < δ₀ → ∀ q ν : PTwo V, q.meas = p.meas.map (fun x => x + δ • H x) → ν.meas = p.meas.map (fun y => y + δ • J y) →
      ∀ ϖ : Measure (V × V), IsCoupling ϖ p.meas p.meas → (ϖ.map fun z => (z.1 + δ • H z.1, z.2 + δ • J z.2)) = optimalPlan ε q ν →
        ∫⁻ x, ENNReal.ofReal (‖(∫ y, (1 + δ * r (x, y)) • (y + δ • J y) ∂(rowLaw ε p g x)) - condMean ε q ν (x + δ • H x)‖ ^ 2) ∂p.meas ≤
          ENNReal.ofReal (4 / m) * klDiv ((optimalPlan ε p p).withDensity fun z => ENNReal.ofReal (1 + δ * r z)) ϖ := by sorry
end SGF.Lin
end

end

end
