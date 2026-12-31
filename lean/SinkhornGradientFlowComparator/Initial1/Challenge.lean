module

public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Stability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry
public import Mathlib

/-!
# The Sinkhorn gradient flow from Gaussian initial laws, part 1 of 11

Statements from M. Rosenzweig, *Convergence and nonconvergence of the Wasserstein gradient flow of the Sinkhorn
divergence*, manuscript dated December 26, 2026. Theorem 2.11: In every sufficiently high dimension and for every
sufficiently large eps there are targets whose Hessian bounds have ratio at most 1+delta, for which the flow and,
almost surely for large samples and small steps, the particle iteration from the standard Gaussian stay separated
from the target for all time. Theorem 2.12: Let the initial law be the standard Gaussian, the target centered and
analytic with Hessian and covariance between 1/2 and 2, and eps at most min(1, lambda_min(Cov p)). For small constant
steps h, the probability that the average of a test function exceeds that of the target by more than an explicit
maximum over stationary laws, at every iterate from the K-th on, tends to zero for all K up to exp(b/(2h)); for
products of one-dimensional or radial factors this holds for every K. Proposition 7.1: In high dimension there are
nearly Gaussian analytic targets for which the iteration from a small Gaussian keeps 98 percent of its mass in a
small tube around finitely many curves. Lemma C.1: Quantitative comparison of the velocities of two coupled laws with
different targets on balls, for a large regularization parameter. Lemma C.4: Gaussian quadrature with equal weights
at distinct real nodes indexed by a cyclic group, with a rank property for polynomials with twisted coefficients.

It also states 57 further claims of the text, the proofs and the appendices (l. 2043 to 18630 of the manuscript), for
example: if 1/2 <= m < 1 < L <= 2 and eps <= 1, the second case of Proposition 2.4 satisfies (s2:matched); averaged
bound for D(Q_j) by J, 1/(nh), mean divergence and speed; mass of labels leaving the ball delta/sqrt(h); perturbation
realised in the Hermite basis; L^2 bound of f(H) - kappa(2-rho)(F - rho H) by C times the distance of H to Y; also a
sup-norm version.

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
/-- the time `t_k = h_0 + ... + h_{k-1}` -/
def time (h : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, h j
/-- `‖φ‖_∞ + Lip φ ≤ 1` -/
def IsTest (φ : V → ℝ) : Prop := ∃ a b : ℝ≥0, a + b ≤ 1 ∧ (∀ x, |φ x| ≤ a) ∧ LipschitzWith b φ
/-- `W₁` -/
def W1 (q p : PTwo V) : ℝ := (wassersteinEDist 1 q.meas p.meas).toReal
end
/-- the Euclidean space `ℝ^d` -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- divergence of a vector field -/
def divergence (F : V → V) (x : V) : ℝ := LinearMap.trace ℝ V (fderiv ℝ F x).toLinearMap
/-- centred isotropic Gaussian -/
def scaledGaussian (d : ℕ) (σ : ℝ) : Measure (E d) := (stdGaussian (E d)).map fun x => σ • x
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
/-- `q_k^{N,M}` from the first `N` initial and the first `M` target samples -/
def particleLaw {Ω : Type*} (ε : Coeff) (h : ℕ → ℝ) (ξ ζ : ℕ → Ω → V) (N M : ℕ) [NeZero N] [NeZero M] (k : ℕ) (w : Ω) : PTwo V :=
  iterate ε (empirical fun j : Fin M => ζ j w) h (empirical fun i : Fin N => ξ i w) k
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- after a rotation `p` is a product of one-dimensional or radial factors -/
def IsProductOfLineOrRadial (p : PTwo V) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (W : ι → Submodule ℝ V),
    OrthogonalFamily ℝ (fun i => W i) (fun i => (W i).subtypeₗᵢ) ∧ (⨆ i, W i) = ⊤ ∧
    iIndepFun (fun i x => (W i).orthogonalProjectionOnto x) p.meas ∧
    ∀ i, Module.finrank ℝ (W i) = 1 ∨ ∀ R : W i ≃ₗᵢ[ℝ] W i,
      (p.meas.map fun x => (W i).orthogonalProjectionOnto x).map R =
        p.meas.map fun x => (W i).orthogonalProjectionOnto x
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N027, l. 1423; N031, l. 2027; N035, l. 2055
/-- standing assumptions (s2:matched) of Section 7.2 -/
structure IsMatchedTarget {d : ℕ} (ε : Coeff) (p : PTwo (E d)) (U : E d → ℝ) : Prop where
  analytic : AnalyticOnNhd ℝ U univ
  potential : HasPotential p U
  lower : HessianGE (1 / 2) U
  upper : HessianLE 2 U
  centred : ∫ x, x ∂p.meas = 0
  cov : ∀ v : E d, 1 / 2 * ‖v‖ ^ 2 ≤ covarianceBilin p.meas v v ∧ covarianceBilin p.meas v v ≤ 2 * ‖v‖ ^ 2
  coeff : ε.1 ≤ 1 ∧ ∀ v : E d, ε.1 * ‖v‖ ^ 2 ≤ covarianceBilin p.meas v v
-- N186, l. 9211
/-- `ψ = ∇ log (p/γ)` for the centred Gaussian `γ` of the same covariance -/
def relativeScore {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℝ V) (β : ι → ℝ) (U : V → ℝ) (y : V) : V :=
  ∑ i, (⟪e i, y⟫ / β i) • e i - gradient U y
-- Lemma C.4, l. 15878–15893
theorem code_quadrature (B : ℝ) (hB : 0 < B) (r : ℕ) (hr : 120 ≤ r) : ∃ J₀ : ℕ, ∀ J : ℕ, J.Prime → J₀ ≤ J →
    ∀ [NeZero J], ∃ h : ZMod J → ℝ, Function.Injective h ∧
      (∀ k ≤ r, (J : ℝ)⁻¹ * ∑ s, h s ^ k = ∫ x, x ^ k ∂(gaussianReal 0 ⟨B ^ 2, sq_nonneg B⟩)) ∧
      ∀ n : ZMod J, n ≠ 0 → ∀ P Q : Polynomial ℂ, P.natDegree ≤ 52 → Q.natDegree ≤ 52 →
        (∀ s : ZMod J, P.eval (h s : ℂ) +
          Complex.exp (2 * Real.pi * Complex.I * (n * s : ZMod J).val / J) * Q.eval (h s : ℂ) = 0) →
        P = 0 ∧ Q = 0 := by sorry
end SGF
end
section
open scoped ContDiff Nat
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `∫ e^{a|y|²} dp ≤ C₁` -/
def GaussianMomentLE {V : Type} [NormedAddCommGroup V] [MeasurableSpace V] (a C₁ : ℝ) (p : Measure V) : Prop :=
  ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂p ≤ ENNReal.ofReal C₁
section
variable {ι κ : Type} [Fintype ι] [Fintype κ]
/-- `(x, H)` as one vector -/
def joinE (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) : EuclideanSpace ℝ (ι ⊕ κ) :=
  WithLp.toLp 2 (Sum.elim x y)
/-- law of an independent pair -/
def prodLaw (μ : Measure (EuclideanSpace ℝ ι)) (ν : Measure (EuclideanSpace ℝ κ)) :
    Measure (EuclideanSpace ℝ (ι ⊕ κ)) := (μ.prod ν).map fun z => joinE z.1 z.2
end
end SGF
end
section
open scoped ContDiff BoundedContinuousFunction
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
variable (V) in
/-- laws with `∫ e^{b|y|²} ≤ M` -/
def gaussianSet (b : ℝ) (M : ℝ≥0∞) : Set (PTwo V) :=
  {q | ∫⁻ x, ENNReal.ofReal (Real.exp (b * ‖x‖ ^ 2)) ∂q.meas ≤ M}
-- N176, l. 8917
theorem isCompact_gaussianSet {b : ℝ} (hb : 0 < b) {M : ℝ≥0∞} (hM : M ≠ ⊤) : IsCompact (gaussianSet V b M) := by sorry
end SGF
end
section
open scoped ContDiff
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `log q(x)`, the logarithm of the density of `q` -/
def logDensity (q : Measure V) (x : V) : ℝ := Real.log (q.rnDeriv volume x).toReal
/-- `H(q) = ∫ q(x) log q(x) dx`, the negative of the differential entropy (line 4344) -/
def negEntropy (q : Measure V) : ℝ := ∫ x, (q.rnDeriv volume x).toReal * logDensity q x
end SGF
end
section
open InformationTheory
open scoped ContDiff
namespace SGF
variable {d : ℕ} {β ρ : Fin d → ℝ} {γ p : PTwo (E d)} {U : E d → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N186, l. 9211
/-- `ψ = ∇ log (p/γ) = Σ⁻¹y - ∇U(y)`, l. 4970, in an eigenbasis of `Σ = diag(β)` -/
def relScore (β : Fin d → ℝ) (U : E d → ℝ) (y : E d) : E d := WithLp.toLp 2 fun i => (β i)⁻¹ * y i - gradient U y i
-- N186, l. 9211
/-- `J = ∑ J_i`, `J_i = ∫ ψ_i² dp`, l. 4971 -/
def relFisher (β : Fin d → ℝ) (U : E d → ℝ) (p : PTwo (E d)) : ℝ := ∑ i, ∫ y, relScore β U y i ^ 2 ∂p.meas
end SGF
end
section
open scoped ContDiff
namespace SGF
section
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the right side of the one-step estimate -/
def sourceMoment (ε : Coeff) (p : PTwo V) (b : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (Real.exp (4 * b * ‖y‖ ^ 2)) ∂p.meas +
    ENNReal.ofReal ((1 - 2 * (4 * b) * ε.1) ^ (-(Module.finrank ℝ V : ℝ) / 2))
-- N175, l. 8907
/-- l. 8898–8905: `E G(X + hV) ≤ (1-h) E G(X) + h M` with `M` from the target and `ε` alone -/
theorem lintegral_exp_sq_step_le (ε : Coeff) (p q : PTwo V) {b h : ℝ} (hb : 0 < b) (hb' : 4 * b < 1 / (2 * ε.1))
    (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (b * ‖x‖ ^ 2)) ∂(step ε p h q).meas ≤
      ENNReal.ofReal (1 - h) * ∫⁻ x, ENNReal.ofReal (Real.exp (b * ‖x‖ ^ 2)) ∂q.meas +
        ENNReal.ofReal h * sourceMoment ε p b := by sorry
end
variable {d : ℕ} {ε : Coeff} {p : PTwo (E d)} {U : E d → ℝ}
-- N175, l. 8907
theorem IsMatchedTarget.lintegral_exp_sq_le (h : IsMatchedTarget ε p U) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (1 / 8 * ‖y‖ ^ 2)) ∂p.meas ≤
      ∫⁻ v, ENNReal.ofReal (Real.exp (1 / 4 * ‖v‖ ^ 2)) ∂(stdGaussian (E d)) := by sorry
-- N175, l. 8907; N176, l. 8917
/-- **(ng:mom)**, l. 8907: the constants depend only on `d` and `ε` -/
theorem common_gaussian_moment (d : ℕ) (ε : Coeff) : ∃ (a : ℝ) (M : ℝ≥0), 0 < a ∧ ∀ (p : PTwo (E d)) (U : E d → ℝ),
    IsMatchedTarget ε p U → p ∈ gaussianSet (E d) a M ∧
      (∀ (γ : PTwo (E d)), γ.meas = stdGaussian (E d) → ∀ h : ℕ → ℝ, (∀ j, 0 ≤ h j ∧ h j ≤ 1) → ∀ j,
        iterate ε p h γ j ∈ gaussianSet (E d) a M) ∧
      ∀ s, IsStationary ε s p → s ∈ gaussianSet (E d) a M := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {a : ℝ} {M : ℝ≥0}
-- N175, l. 8907; N176, l. 8917
/-- **(ng:growth)**, l. 8917 -/
theorem velocity_growth (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (ε : Coeff) (ha : 0 < a) (M : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ gaussianSet V a M, ∀ p ∈ gaussianSet V a M, ∀ x,
      ‖velocity ε q p x‖ ≤ C * (1 + ‖x‖) ∧
      ‖fderiv ℝ (velocity ε q p) x‖ + ‖fderiv ℝ (condMean ε q q) x‖ ≤ C * (1 + ‖x‖ ^ 2) := by sorry
-- N176, l. 8917
/-- l. 8922: `q ↦ ∫ |V_{q,p}|² dq` is continuous -/
theorem continuous_integral_norm_velocity_sq (ε : Coeff) (p : PTwo V) :
    Continuous fun q : PTwo V => ∫ x, ‖velocity ε q p x‖ ^ 2 ∂q.meas := by sorry
-- N176, l. 8917
/-- l. 8925: the zero set is the set of stationary laws -/
theorem integral_norm_velocity_sq_eq_zero_iff (ε : Coeff) {p : PTwo V} (hp : HasGaussianMoment p.meas) (q : PTwo V) :
    ∫ x, ‖velocity ε q p x‖ ^ 2 ∂q.meas = 0 ↔ IsStationary ε q p := by sorry
-- N035, l. 2055; N175, l. 8907; N176, l. 8917
/-- l. 8926: compactness of `𝒲_ε(p)` -/
theorem isCompact_stationaryAbove {ε : Coeff} {p : PTwo V} (hp : HasGaussianMoment p.meas) (ha : 0 < a)
    (h : ∀ s, IsStationary ε s p → s ∈ gaussianSet V a M) : IsCompact (stationaryAbove ε p) := by sorry
end
end SGF
end
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the square of the Hilbert–Schmidt norm -/
def hsSq (A : V →L[ℝ] V) : ℝ := ∑ i, ‖A (stdOrthonormalBasis ℝ V i)‖ ^ 2
end SGF
section
open scoped ContDiff
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p q γ : PTwo V} {h R : ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `T = Id + h V_{q,p}` -/
def stepMap (ε : Coeff) (p : PTwo V) (h : ℝ) (q : PTwo V) (x : V) : V := x + h • velocity ε q p x
-- N177, l. 8958; N180, l. 9065
/-- **l. 8944–8951**: if `h ‖DV‖ ≤ 1/2` on the ball, then `(T(x)-T(y))·(x-y) ≥ ½|x-y|²` there and `det DT ≥ 2^{-d}` -/
theorem stepMap_monotone (hp : HasGaussianMoment p.meas) (h0 : 0 ≤ h) (q : PTwo V)
    (hb : ∀ x, ‖x‖ ≤ R → h * ‖fderiv ℝ (velocity ε q p) x‖ ≤ 1 / 2) :
    (∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
      1 / 2 * ‖x - y‖ ^ 2 ≤ ⟪stepMap ε p h q x - stepMap ε p h q y, x - y⟫) ∧
    InjOn (stepMap ε p h q) (Metric.closedBall 0 R) ∧
    ∀ x, ‖x‖ ≤ R → (1 / 2 : ℝ) ^ Module.finrank ℝ V ≤ (fderiv ℝ (stepMap ε p h q) x).det ∧
      h * divergence (velocity ε q p) x - h ^ 2 * hsSq (fderiv ℝ (velocity ε q p) x) ≤
        Real.log (fderiv ℝ (stepMap ε p h q) x).det ∧
      Real.log (fderiv ℝ (stepMap ε p h q) x).det ≤ h * divergence (velocity ε q p) x := by sorry
end
-- N177, l. 8958; N180, l. 9065
/-- l. 8936–8942 -/
theorem exists_small_derivative (d : ℕ) (ε : Coeff) : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ (γ p : PTwo (E d)) (U : E d → ℝ),
    γ.meas = stdGaussian (E d) → IsMatchedTarget ε p U → ∀ h δ : ℝ, 0 < h → h ≤ η → 0 < δ → δ ^ 2 ≤ η → ∀ (j : ℕ) (x : E d),
      ‖x‖ ≤ δ / √h → h * ‖fderiv ℝ (velocity ε (iterate ε p (fun _ => h) γ j) p) x‖ ≤ 1 / 2 := by sorry
end SGF
end
namespace SGF
section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- l. 8986–8998: `f` is strictly increasing on `[-r, r]`, exceeds `r/2` to the right and is below `-r/2` to the left -/
structure IsRankUpdate (r : ℝ) (f : ℝ → ℝ) : Prop where
  continuous : Continuous f
  strictMonoOn : StrictMonoOn f (Icc (-r) r)
  right : ∀ s, r ≤ s → r / 2 < f s
  left : ∀ s, s ≤ -r → f s < -(r / 2)
variable {r : ℝ} {f : ℝ → ℝ} {μ : Measure ℝ}
-- N178, l. 8996
/-- each `y` with `|y| < r/2` has a unique preimage, which is central, and `{f ≤ y} = {s ≤ z}` -/
theorem IsRankUpdate.exists_preimage (hf : IsRankUpdate r f) (hr : 0 < r) {y : ℝ} (hy : |y| < r / 2) :
    ∃ z ∈ Ioo (-r) r, f z = y ∧ (∀ s, f s = y → s = z) ∧ {s | f s ≤ y} = Iic z := by sorry
-- N178, l. 8996; N179, l. 9003
/-- **(ng:order)**, l. 8996 -/
theorem IsRankUpdate.cdf_map (hf : IsRankUpdate r f) (hr : 0 < r) {y : ℝ} (hy : |y| < r / 2) :
    ∃ z ∈ Ioo (-r) r, f z = y ∧ {s | f s ≤ y} = {s | s ≤ z} ∧
      ∀ μ : Measure ℝ, IsProbabilityMeasure μ → cdf (μ.map f) y = cdf μ z := by sorry
-- N178, l. 8996; N179, l. 9003
/-- **(ng:ranks)**, l. 9003: the update commutes with the quantile functions, even in the presence of atoms -/
theorem IsRankUpdate.apply_quantile (hf : IsRankUpdate r f) (hr : 0 < r) [IsProbabilityMeasure μ] {u : ℝ} (h0 : 0 < u)
    (h1 : u < 1) (hy : |(μ.map f).quantile u| < r / 2) : f (μ.quantile u) = (μ.map f).quantile u := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p q γ : PTwo V} {h : ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- invariance under all linear isometries -/
def IsRadialLaw (q : PTwo V) : Prop := ∀ R : V ≃ₗᵢ[ℝ] V, q.meas.map R = q.meas
-- N178a, l. 8967–8975
/-- l. 8975–8978: the update of a radial law is equivariant -/
theorem IsRadialLaw.stepMap (hq : IsRadialLaw q) (hp : IsRadialLaw p) (hG : HasGaussianMoment p.meas) (R : V ≃ₗᵢ[ℝ] V) (x : V) :
    stepMap ε p h q (R x) = R (stepMap ε p h q x) := by sorry
end
section
variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U] {T : U → U} {r κ : ℝ} {e : U}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the signed coordinate along a unit vector of a line, or the radius -/
def IsFactorCoord (φ : U → ℝ) : Prop :=
  (Module.finrank ℝ U = 1 ∧ ∃ e : U, ‖e‖ = 1 ∧ φ = fun x => ⟪x, e⟫) ∨ φ = fun x => ‖x‖
-- N178, l. 8996
/-- l. 8984–8995: the update along a unit vector -/
theorem isRankUpdate_inner (hr : 0 < r) (hT : Continuous T) (he : ‖e‖ = 1)
    (hm : ∀ u v, ‖u‖ ≤ r → ‖v‖ ≤ r → 1 / 2 * ‖u - v‖ ^ 2 ≤ ⟪T u - T v, u - v⟫)
    (hg : ∀ u, ‖T u - u‖ ≤ κ * (1 + ‖u‖)) (hκ : ∀ s, r ≤ s → κ * (1 + s) < s / 2) :
    IsRankUpdate r fun s => ⟪T (s • e), e⟫ := by sorry
-- N178, l. 8996
/-- l. 8985–8990: a map which commutes with the linear isometries acts on the radius -/
theorem norm_apply_of_equivariant (hr : 0 < r) (hT : ∀ (R : U ≃ₗᵢ[ℝ] U) x, T (R x) = R (T x)) (he : ‖e‖ = 1)
    (hf : IsRankUpdate r fun s => ⟪T (s • e), e⟫) :
    (∀ (s : ℝ) (e' : U), ‖e'‖ = 1 → T (s • e') = ⟪T (s • e), e⟫ • e') ∧ ∀ x, ‖T x‖ = ⟪T (‖x‖ • e), e⟫ := by sorry
-- N178, l. 8996
/-- l. 8980–8994 -/
theorem exists_factorCoord [Nontrivial U] (hr : 0 < r) {T : ℕ → U → U} (hT : ∀ j, Continuous (T j))
    (hm : ∀ j u v, ‖u‖ ≤ r → ‖v‖ ≤ r → 1 / 2 * ‖u - v‖ ^ 2 ≤ ⟪T j u - T j v, u - v⟫)
    (hg : ∀ j u, ‖T j u - u‖ ≤ κ * (1 + ‖u‖)) (hκ : ∀ s, r ≤ s → κ * (1 + s) < s / 2)
    (h : Module.finrank ℝ U = 1 ∨ ∀ j (R : U ≃ₗᵢ[ℝ] U) x, T j (R x) = R (T j x)) :
    ∃ (φ : U → ℝ) (f : ℕ → ℝ → ℝ), IsFactorCoord φ ∧ (∀ j, IsRankUpdate r (f j)) ∧ ∀ j x, φ (T j x) = f j (φ x) := by sorry
end
end SGF
section
open scoped ContDiff
namespace SGF
-- N037, l. 2090; N192, l. 9404
/-- l. 9421–9430: from the average to the last iterate -/
theorem last_le_of_average {S : ℕ → ℝ} {C C₁ b c₀ c₁ h J : ℝ} (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (h0 : 0 < h) (h1 : h ≤ 1)
    (hb0 : b ≤ c₀) (hb1 : 2 * b ≤ c₁) (hS : ∀ j, S (j + 1) - S j ≤ C₁ * h ^ 2 * Real.exp (-c₁ / h)) {n : ℕ} (hn : 1 ≤ n)
    (hnb : (n : ℝ) ≤ Real.exp (b / h))
    (hav : (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, S j ≤ C * (J + 1 / (n * h) + Real.exp (-c₀ / h))) (hJ : 0 ≤ J) :
    S n ≤ (2 * C + C₁) * (J + 1 / (n * h)) := by sorry
section
variable {d : ℕ} {ε : Coeff}
-- N035, l. 2055; N176, l. 8917; N184, l. 9154
/-- **l. 8863–8870 and 8925–8926**: the maximum that defines `m_φ(p)` exists and is nonnegative -/
theorem test_max {p : PTwo (E d)} {U : E d → ℝ} (h : IsMatchedTarget ε p U) {φ : E d → ℝ} (hφ : IsTest φ) :
    p ∈ stationaryAbove ε p ∧ IsCompact (stationaryAbove ε p) ∧
      ∃ μ : ℝ, IsGreatest ((fun s => gap φ s p) '' stationaryAbove ε p) μ ∧ 0 ≤ μ := by sorry
-- N184, l. 9154; N185, l. 9165
/-- **l. 9177–9188**: the speed is small at most indices -/
theorem most_indices {v : ℕ → ℝ} (hv : ∀ j, 0 ≤ v j) {n : ℕ} (hn : 1 ≤ n) (K : ℕ) {τ a : ℝ} (hτ : 0 < τ)
    (ha : a = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, v j) :
    1 - (((Finset.Ico K n).filter fun j => v j ≤ √a + τ).card : ℝ) / n ≤ K / n + a / (√a + τ) := by sorry
-- N184, l. 9154; N185, l. 9165
/-- **l. 9189–9196**: the average over the retained indices -/
theorem retained_average {g : ℕ → ℝ} {C : ℝ} (hg : ∀ j, |g j| ≤ C) {n : ℕ} {I : Finset ℕ} (hI : I ⊆ Finset.range n) (h0 : I.Nonempty) :
    (∃ j ∈ I, (∀ i ∈ I, g j ≤ g i) ∧ g j ≤ (I.card : ℝ)⁻¹ * ∑ i ∈ I, g i) ∧
      (I.card : ℝ)⁻¹ * ∑ i ∈ I, g i ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g i + 2 * C * (1 - (I.card : ℝ) / n) := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- N174, l. 8878
/-- the distance of the particle law from a fixed law is a random variable -/
theorem aemeasurable_edist_particleLaw (ε : Coeff) {q₀ p : PTwo V} (h : ℕ → ℝ) (j : ℕ) (Q : PTwo V) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ ζ : ℕ → Ω → V} (hs : IsSampling P q₀ p ξ ζ) (N M : ℕ) [NeZero N] [NeZero M] :
    AEMeasurable (fun w => edist (particleLaw ε h ξ ζ N M j w) Q) P := by sorry
-- N174, l. 8878
/-- (ng:oneindex), l. 8872–8888: one population iterate below `c` suffices -/
theorem small_of_index (ε : Coeff) {q₀ p : PTwo V} {φ : V → ℝ} (hφ : IsTest φ) {c : ℝ} (h : ℕ → ℝ) {K j : ℕ} (hj : K ≤ j)
    (hc : gap φ (iterate ε p h q₀ j) p < c) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ ζ : ℕ → Ω → V} (hs : IsSampling P q₀ p ξ ζ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
      P {w | ∀ k ≥ K, c ≤ gap φ (particleLaw ε h ξ ζ N M k w) p} ≤ ENNReal.ofReal δ := by sorry
-- Theorem 2.12, l. 2064–2071
theorem exclusion {d : ℕ} [NeZero d] (ε : Coeff) {γ p : PTwo (E d)} (hγ : γ.meas = stdGaussian (E d))
    {U : E d → ℝ} (hU : AnalyticOnNhd ℝ U univ) (hpU : HasPotential p U)
    (hUm : HessianGE (1 / 2) U) (hUL : HessianLE 2 U) (hp0 : ∫ x, x ∂p.meas = 0)
    (hcov : ∀ v : E d, 1 / 2 * ‖v‖ ^ 2 ≤ covarianceBilin p.meas v v ∧
      covarianceBilin p.meas v v ≤ 2 * ‖v‖ ^ 2)
    (hε : ε.1 ≤ 1 ∧ ∀ v : E d, ε.1 * ‖v‖ ^ 2 ≤ covarianceBilin p.meas v v)
    {φ : E d → ℝ} (hφ : IsTest φ) :
    ∃ μ, IsGreatest ((fun s => gap φ s p) '' stationaryAbove ε p) μ ∧ ∀ c > μ,
      let Small (h : ℝ) (K : ℕ) : Prop :=
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (ξ ζ : ℕ → Ω → E d), IsSampling P γ p ξ ζ → ∀ δ > 0, ∃ n₀ : ℕ,
          ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
          P {w | ∀ k ≥ K, c ≤ gap φ (particleLaw ε (fun _ => h) ξ ζ N M k w) p} ≤ ENNReal.ofReal δ
      ∃ b h₀ : ℝ, 0 < b ∧ 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ →
        (∀ K : ℕ, (K : ℝ) ≤ Real.exp (b / (2 * h)) → Small h K) ∧
        (IsProductOfLineOrRadial p → ∀ K, Small h K) := by sorry
end
-- N180, l. 9039–9058; N180, l. 9065
/-- **l. 9056**: `H(μ) = m KL(μ/m | γ_d) + m log m + ∫ log γ_d dμ`, with a finite divergence -/
theorem negEntropy_eq_klDiv {d : ℕ} {μ : Measure (E d)} [IsFiniteMeasure μ] (hμ : μ ≪ volume) (hi : Integrable (logDensity μ) μ)
    (h2 : Integrable (fun x => ‖x‖ ^ 2) μ) (hm : 0 < μ.real univ) :
    InformationTheory.klDiv ((μ univ)⁻¹ • μ) (stdGaussian (E d)) ≠ ⊤ ∧ Integrable (logDensity (stdGaussian (E d))) μ ∧
      negEntropy μ = μ.real univ * (InformationTheory.klDiv ((μ univ)⁻¹ • μ) (stdGaussian (E d))).toReal +
        μ.real univ * Real.log (μ.real univ) + ∫ x, logDensity (stdGaussian (E d)) x ∂μ := by sorry
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N172, l. 8769; N220, l. 10298; N260, l. 12138
/-- **l. 414–415, 8776 and 9464–9469**: multiplying all lengths by `l` and the coefficient by `l²` maps flows to flows and iterations to iterations with the same times
and steps, maps `C_{m,L}` to `C_{m/l², L/l²}` and multiplies `W₁` by `l`. The statements about plans, velocities, `S_ε` and `W₂` are F11 `dilation` -/
theorem flow_dilation {l : ℝ} (hl : 0 < l) {p p' : PTwo V} (hp : p'.meas = p.meas.map fun x => l • x) :
    (∀ e e' : ℝ → Coeff, (∀ t, (e' t).1 = l ^ 2 * (e t).1) → ∀ q q' : ℝ → PTwo V, (∀ t ≥ 0, (q' t).meas = (q t).meas.map fun x => l • x) →
      (IsFlow e p q ↔ IsFlow e' p' q')) ∧
    (∀ ε ε' : Coeff, ε'.1 = l ^ 2 * ε.1 → ∀ q q' : PTwo V, q'.meas = q.meas.map (fun x => l • x) → ∀ (h : ℕ → ℝ) (k : ℕ),
      (iterate ε' p' h q' k).meas = (iterate ε p h q k).meas.map fun x => l • x) ∧
    (∀ (k : ℕ∞) (m L : ℝ), 2 ≤ k → (p ∈ targetClass k m L ↔ p' ∈ targetClass k (m / l ^ 2) (L / l ^ 2))) ∧
    ∀ q q' : PTwo V, q'.meas = q.meas.map (fun x => l • x) → W1 q' p' = l * W1 q p := by sorry
end
end SGF
end
namespace SGF.StartText
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- N174, l. 8878
/-- **l. 8871–8879**: the two inequalities of (ng:oneindex), for `j ≥ K` and `η = c - ∫ φ d(Q_j - p) > 0` -/
theorem one_index_steps (ε : Coeff) {p q₀ : PTwo V} {φ : V → ℝ} (hφ : IsTest φ) {c : ℝ} (h : ℕ → ℝ) {K j : ℕ} (hj : K ≤ j)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ ζ : ℕ → Ω → V} (N M : ℕ) [NeZero N] [NeZero M] :
    let η := c - gap φ (iterate ε p h q₀ j) p
    P {w | ∀ k ≥ K, c ≤ gap φ (particleLaw ε h ξ ζ N M k w) p} ≤
        P {w | η ≤ gap φ (particleLaw ε h ξ ζ N M j w) (iterate ε p h q₀ j)} ∧
      P {w | η ≤ gap φ (particleLaw ε h ξ ζ N M j w) (iterate ε p h q₀ j)} ≤
        P {w | η ≤ dist (particleLaw ε h ξ ζ N M j w) (iterate ε p h q₀ j)} := by sorry
end SGF.StartText
namespace SGF.FastText
-- N368, l. 16783–16801, 16883–16889; N368, l. 16784
/-- **l. 16883–16889**, used again in l. 18380 for `p_t⁰`: the conditional mean at product laws -/
theorem condMean_prodLaw {ι κ : Type} [Fintype ι] [Fintype κ] (ε : Coeff) (q₁ ν₁ : PTwo (EuclideanSpace ℝ ι))
    (q₂ ν₂ : PTwo (EuclideanSpace ℝ κ)) (q ν : PTwo (EuclideanSpace ℝ (ι ⊕ κ))) (hq : q.meas = prodLaw q₁.meas q₂.meas)
    (hν : ν.meas = prodLaw ν₁.meas ν₂.meas) (h₁ : HasGaussianMoment ν₁.meas) (h₂ : HasGaussianMoment ν₂.meas)
    (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    condMean ε q ν (joinE x y) = joinE (condMean ε q₁ ν₁ x) (condMean ε q₂ ν₂ y) := by sorry
end SGF.FastText
namespace SGF
namespace EndText
-- N396, l. 18455
/-- **l. 18458–18467**: `W₂(p̃,p) ≤ C δ^{1/4}` if `|log(p̃/p)| ≤ δ ≤ 1`, with `C` depending on the fourth moments -/
theorem dist_le_of_log_ratio {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (M : ℝ) : ∃ C : ℝ, ∀ (p p' : PTwo V) (w : V → ℝ) (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 4) ∂p.meas ≤ ENNReal.ofReal M → Measurable w → (∀ y, |w y| ≤ δ) →
      p'.meas = p.meas.withDensity (fun y => ENNReal.ofReal (Real.exp (w y))) →
        dist p' p ≤ C * δ ^ (1 / 4 : ℝ) := by sorry
end EndText
end SGF
namespace SGF.StartText
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `M_ρ v(u) = ∫ v(ρu + √(1-ρ²) z) dγ(z)`, l. 17028 -/
def mehler {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (ρ : ℝ) (v : ℝ → F) (u : ℝ) : F :=
  ∫ z, v (ρ * u + √(1 - ρ ^ 2) * z) ∂gaussianReal 0 1
variable {ι : Type} [Fintype ι]
/-- an even, centred, analytic `m : ℝ → ℝ^D` with `‖m‖_{C_b²} ≤ κ`, l. 17006 -/
structure IsProfile (m : ℝ → EuclideanSpace ℝ ι) (κ : ℝ) : Prop where
  analytic : AnalyticOnNhd ℝ m univ
  even : ∀ x, m (-x) = m x
  centered : ∫ x, m x ∂gaussianReal 0 1 = 0
  bound : ∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k m x‖ ≤ κ
section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- the even, centred polynomial `Σ_{1 ≤ j ≤ N} H_{2j} w_j` -/
def hermSum (N : ℕ) (w : ℕ → F) (u : ℝ) : F :=
  ∑ j ∈ Finset.Icc 1 N, (Polynomial.aeval u (Polynomial.hermite (2 * j)) : ℝ) • w j
end
end SGF.StartText
namespace SGF
namespace EndText
-- N402, l. 18630
/-- **l. 18637–18641**: the conditional mean `U_k = E[Y' + X_k - X_k' | I]`, for which
`X_{k+1} = (1-h_k) X_k + h_k U_k`, has fourth moments at most `C t^{-1/2}` for every source law -/
theorem conditional_mean_four {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {a₀ : ℝ} (ha : 0 < a₀) (C₀ : ℝ) : ∃ C : ℝ, ∀ t, 0 < t → t ≤ 1 → ∀ ε : Coeff,
      ε.1 = t⁻¹ → ∀ p' : PTwo V, GaussianMomentLE a₀ C₀ p'.meas → ∀ q : PTwo V,
        eLpNorm (fun x => x + velocity ε q p' x) 4 q.meas ≤ ENNReal.ofReal (C * t ^ (-(1 / 2) : ℝ)) := by sorry
end EndText
end SGF
namespace SGF.EndText
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- N401, l. 18587; N402, l. 18630
/-- **l. 18628–18658, (ng:eq:ng-tail)**: the `L²` size of the positions on any event, uniformly over the iteration.
`X⁰ ∼ N(0,σ²I)` with `σ ≤ 1` and `‖X₀ - X⁰‖₂ ≤ δ₀`; the constant depends on the space, `a₀` and `C₀` only -/
theorem iterate_tail {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {a₀ : ℝ} (ha : 0 < a₀) (C₀ : ℝ) : ∃ C : ℝ, ∀ t, 0 < t → t ≤ 1 → ∀ ε : Coeff,
      ε.1 = t⁻¹ → ∀ p' : PTwo V, GaussianMomentLE a₀ C₀ p'.meas → ∀ h : ℕ → ℝ, (∀ j, 0 ≤ h j ∧ h j ≤ 1) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Lp V 2 P) (X₀ : Lp V 2 P)
        (σ δ₀ : ℝ), 0 ≤ σ → σ ≤ 1 → (lawOf X₀).meas = (stdGaussian V).map (fun z => σ • z) → ‖X 0 - X₀‖ ≤ δ₀ →
        (∀ k, X (k + 1) =ᵐ[P] fun w => X k w + h k • velocity ε (lawOf (X k)) p' (X k w)) →
        ∀ k, ‖X k‖ ≤ δ₀ + C * t ^ (-(1 / 2) : ℝ) ∧ ∀ F : Set Ω, MeasurableSet F →
          eLpNorm (F.indicator (X k)) 2 P ≤
            ENNReal.ofReal (δ₀ + C * t ^ (-(1 / 2) : ℝ) * P.real F ^ (1 / 4 : ℝ)) := by sorry
end SGF.EndText
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
namespace EndText
-- N401, l. 18587
/-- **l. 18594–18609 and 18619**: the iteration follows the flow up to `T₂`, uniformly over the steps; if `φ` is
nonnegative and 1-Lipschitz with `‖φ(X(u))‖₂ ≤ r/20` for `u ≤ T₂`, then `φ ≤ r` outside a set of mass `1/100` -/
theorem iterate_before {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (ε : Coeff) {m : ℝ} (hm : 0 < m) {p : PTwo V} (hp : IsStronglyLogConcave m p)
    {q : ℝ → PTwo V} (hq : IsFlow (fun _ => ε) p q) (T₂ : ℝ) (hT : 0 ≤ T₂) {η r : ℝ} (hη : 0 < η) (hηr : η ≤ r / 20) :
    ∃ δ₀ > 0, ∃ h₀ > 0, h₀ ≤ 1 ∧ ∀ q₀ p' : PTwo V, dist q₀ (q 0) + dist p' p < δ₀ →
      ∀ h : ℕ → ℝ, (∀ j, 0 < h j ∧ h j ≤ h₀) → ∀ k,
        (time h k ≤ T₂ + 1 → dist (iterate ε p' h q₀ k) (q (time h k)) ≤ η) ∧
        (T₂ ≤ time h k → time h k ≤ T₂ + h₀ →
          dist (iterate ε p' h q₀ k) (q T₂) ≤ 2 * η) ∧
        ∀ φ : V → ℝ, LipschitzWith 1 φ → (∀ x, 0 ≤ φ x) → (∀ u ∈ Icc 0 T₂, √(∫ x, φ x ^ 2 ∂(q u).meas) ≤ r / 20) →
          time h k < T₂ → (iterate ε p' h q₀ k).meas.real {x | r < φ x} ≤ 1 / 100 := by sorry
end EndText
end
namespace EndText
-- N398, l. 18514; N400, l. 18540
/-- **l. 18516–18519 with l. 18570**, in the form of Proposition 7.1: the closure `{x₀, x₁} ∪ z(ℝ)` of an
orbit of finite length is one curve on `[0,1]`, no longer than the orbit -/
theorem curve_of_orbit {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {z : ℝ → V} {x₀ x₁ : V} {K : ℝ} (hz : Differentiable ℝ z) (h₀ : Tendsto z atBot (𝓝 x₀))
    (h₁ : Tendsto z atTop (𝓝 x₁)) (hK : ∫⁻ τ, ENNReal.ofReal ‖deriv z τ‖ ≤ ENNReal.ofReal K) :
    ∃ Γ : ℝ → V, ContinuousOn Γ (Icc 0 1) ∧ Γ '' Icc 0 1 = {x₀, x₁} ∪ range z ∧
      eVariationOn Γ (Icc 0 1) ≤ ENNReal.ofReal K := by sorry
end EndText
end SGF
section
open scoped ContDiff
namespace SGF
variable {ι : Type} [Fintype ι]
namespace EndText
-- N394, l. 18375
/-- **l. 18408–18415**: at a fixed observation in a ball of radius `C₀ √log(1/t)` the scaled velocity is Lipschitz in
the law, with constant `t⁻¹ 𝒫` -/
theorem velocity_law_lipschitz (ι : Type) [Fintype ι] (C₀ a C₁ : ℝ) (ha : 0 < a) :
    ∃ K : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ε : Coeff, ε.1 = t⁻¹ → ∀ p : PTwo (EuclideanSpace ℝ ι),
      GaussianMomentLE a C₁ p.meas → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X R : Lp (EuclideanSpace ℝ ι) 2 P), (∀ᵐ w ∂P, ‖X w‖ ≤ C₀ * √(Real.log (1 / t))) →
        (∀ᵐ w ∂P, ‖R w‖ ≤ C₀ * √(Real.log (1 / t))) → ∀ x, ‖x‖ ≤ C₀ * √(Real.log (1 / t)) →
          ε.1 * ‖velocity ε (lawOf X) p x - velocity ε (lawOf R) p x‖ ≤
            t⁻¹ * (K * (1 + √(Real.log (1 / t))) ^ K) * ‖X - R‖ := by sorry
end EndText
end SGF
end
section
open scoped ContDiff Nat
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- Lemma C.1, l. 15378–15389
theorem transfer_rows (d : ℕ) (C₀ a C₁ : ℝ) (ha : 0 < a) : ∃ C : ℝ, ∀ (t L : ℝ) (ε : Coeff),
    0 < t → t ≤ 1 → √t * L ≤ 1 → ε.1 = t⁻¹ → ∀ p' pₛ : PTwo (E d),
    GaussianMomentLE a C₁ p'.meas → GaussianMomentLE a C₁ pₛ.meas →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X A : Lp (E d) 2 P),
      ‖X‖ + ‖A‖ ≤ C₀ * t ^ (-(1 / 2) : ℝ) → ∀ x : E d, ‖x‖ ≤ 2 * L →
        ‖velocity ε (lawOf X) p' x - velocity ε (lawOf A) pₛ x‖ ≤
          C * t ^ (-(1 / 4) : ℝ) * √(‖X - A‖ + dist p' pₛ) ∧
        ‖velocity ε (lawOf X) p' x‖ ≤ C * t ^ (-(1 / 2) : ℝ) ∧
        ‖velocity ε (lawOf A) pₛ x‖ ≤ C * t ^ (-(1 / 2) : ℝ) ∧
        DifferentiableAt ℝ (velocity ε (lawOf X) p') x ∧ DifferentiableAt ℝ (velocity ε (lawOf A) pₛ) x ∧
        ‖fderiv ℝ (velocity ε (lawOf X) p') x‖ ≤ C ∧ ‖fderiv ℝ (velocity ε (lawOf A) pₛ) x‖ ≤ C := by sorry
end SGF
end
section
open Polynomial
namespace SGF.StartText
-- N371, l. 16969–17003, 17157–17170; N371, l. 17157
/-- **l. 17157–17164**: `M_ρ` on the generating function and on the Hermite polynomials -/
theorem mehler_hermite {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    (∀ z u, mehler ρ (fun x => Real.exp (z * x - z ^ 2 / 2)) u = Real.exp (ρ * z * u - ρ ^ 2 * z ^ 2 / 2)) ∧
    ∀ (j : ℕ) (u : ℝ), mehler ρ (fun x => (Polynomial.aeval x (Polynomial.hermite j) : ℝ)) u =
      ρ ^ j * Polynomial.aeval u (Polynomial.hermite j) := by sorry
-- N371, l. 16969–17003, 17157–17170; N371, l. 17157
/-- **l. 17165–17170**: the kernel of `M_ρ` relative to `γ`, and its square norm on a row -/
theorem mehler_kernel {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    let k : ℝ → ℝ → ℝ := fun u x => (√(1 - ρ ^ 2))⁻¹ *
      Real.exp ((2 * ρ * u * x - ρ ^ 2 * (u ^ 2 + x ^ 2)) / (2 * (1 - ρ ^ 2)))
    (∀ (g : ℝ → F) (u : ℝ), mehler ρ g u = ∫ x, k u x • g x ∂gaussianReal 0 1) ∧
      ∀ u, ∫ x, k u x ^ 2 ∂gaussianReal 0 1 = (√(1 - ρ ^ 4))⁻¹ * Real.exp (ρ ^ 2 * u ^ 2 / (1 + ρ ^ 2)) := by sorry
end SGF.StartText
end
section
open scoped ContDiff
namespace SGF.StartText
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- N171, l. 8744
/-- **l. 8726–8733**: in the unit `W₂` ball about `p_*` the targets of the class have densities at most `C e^{-m₀|y|²/4}` and uniformly
bounded moments `∫ e^{2a₀|y|²}` for `a₀ < m₀/8`; the moment `∫ e^{a₀|y|²}` is continuous at `p_*` on the class -/
theorem near_target {m₀ M₀ : ℝ} (hm : 0 < m₀) (hmM : m₀ ≤ M₀) {ps : PTwo V} (hps : ps ∈ targetClass ⊤ m₀ M₀) :
    (∃ C : ℝ, ∀ p ∈ targetClass ⊤ m₀ M₀, dist p ps ≤ 1 → ∃ ρ : V → ℝ, Continuous ρ ∧ (∀ y, 0 < ρ y) ∧
        p.meas = volume.withDensity (fun y => ENNReal.ofReal (ρ y)) ∧ ∀ y, ρ y ≤ C * Real.exp (-(m₀ * ‖y‖ ^ 2) / 4)) ∧
      ∀ a₀ : ℝ, 0 < a₀ → a₀ < m₀ / 8 →
        (∃ K : ℝ, ∀ p ∈ targetClass ⊤ m₀ M₀, dist p ps ≤ 1 →
          ∫⁻ y, ENNReal.ofReal (Real.exp (2 * a₀ * ‖y‖ ^ 2)) ∂p.meas ≤ ENNReal.ofReal K) ∧
        ∀ η > 0, ∃ ρ > 0, ∀ p ∈ targetClass ⊤ m₀ M₀, dist p ps < ρ →
          |∫ y, Real.exp (a₀ * ‖y‖ ^ 2) ∂p.meas - ∫ y, Real.exp (a₀ * ‖y‖ ^ 2) ∂ps.meas| < η := by sorry
end SGF.StartText
end
namespace SGF.StartText
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- N171, l. 8744
/-- **l. 8753–8759**: comparison of `l` steps of size `u/l` with the flow at time `u` for a function with Lipschitz constant `K = 1/r`; `C`
depends on `u` and the flow only -/
theorem test_tracking {ε : Coeff} {m : ℝ} (hm : 0 < m) {p : PTwo V} (hp : IsStronglyLogConcave m p) {q : ℝ → PTwo V}
    (hq : IsFlow (fun _ => ε) p q) {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q₀ p' : PTwo V, dist q₀ (q 0) ≤ 1 → dist p' p ≤ 1 → ∀ l : ℕ, u ≤ l →
      ∀ (K : ℝ≥0) (φ : V → ℝ), LipschitzWith K φ → (∃ B, ∀ x, |φ x| ≤ B) →
        |gap φ (iterate ε p' (fun _ => u / l) q₀ l) (q u)| ≤ C * K * √(dist q₀ (q 0) ^ 2 + u / l + dist p' p) := by sorry
-- N171, l. 8744
/-- **l. 8748–8751**: for a fixed number of steps the positions depend continuously on the steps and the two samples; so a lower bound over
all rational steps is a lower bound over all steps -/
theorem positions_continuous (ε : Coeff) (N M : ℕ) [NeZero N] [NeZero M] :
    ∃ X : ℕ → (ℕ → ℝ) × (Fin N → V) × (Fin M → V) → Fin N → V, (∀ k, Continuous (X k)) ∧
      (∀ k h x y, iterate ε (empirical y) h (empirical x) k = empirical (X k (h, x, y))) ∧
      ∀ φ : V → ℝ, Continuous φ → ∀ (p : PTwo V) (x : Fin N → V) (y : Fin M → V) (h₀ c : ℝ),
        (∀ h : ℕ → ℚ, (∀ j, 0 < h j ∧ (h j : ℝ) ≤ h₀) → ∀ k,
          c ≤ gap φ (iterate ε (empirical y) (fun j => (h j : ℝ)) (empirical x) k) p) →
        ∀ h : ℕ → ℝ, (∀ j, 0 < h j ∧ h j ≤ h₀) → ∀ k, c ≤ gap φ (iterate ε (empirical y) h (empirical x) k) p := by sorry
end
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N170, l. 8707
/-- **l. 8701–8703**: a curve of length `l` is covered by at most `1 + ⌈l/r⌉` balls of radius `r` with centres on it, and the
concentric balls of radius `3r` cover its `2r`-neighbourhood -/
theorem curve_cover {X : Type} [MetricSpace X] {c : ℝ → X} (hc : ContinuousOn c (Icc 0 1)) {l : ℝ≥0}
    (hl : eVariationOn c (Icc 0 1) ≤ l) {r : ℝ} (hr : 0 < r) :
    ∃ S : Finset ℝ, (S : Set ℝ) ⊆ Icc 0 1 ∧ S.card ≤ 1 + ⌈(l : ℝ) / r⌉₊ ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∃ u ∈ S, dist (c s) (c u) ≤ r) ∧
      ∀ y, (∃ s ∈ Icc (0 : ℝ) 1, dist y (c s) ≤ 2 * r) → ∃ u ∈ S, dist y (c u) ≤ 3 * r := by sorry
end SGF.StartText
section
open scoped ContDiff
namespace SGF.StartText
variable {d : ℕ}
-- N170, l. 8707
/-- **l. 8694–8700**: the density of `(π₁)_# p_*` is at most `(M₀/2π)^{d/2} (2π/m₀)^{(d-d₁)/2}` -/
theorem block_density_le {m₀ M₀ : ℝ} (hm : 0 < m₀) (hmM : m₀ ≤ M₀) {p : PTwo (E d)} (hp : p ∈ targetClass ⊤ m₀ M₀)
    (I : Finset (Fin d)) :
    p.meas.map (fun x => (WithLp.toLp 2 fun i => x i.1 : EuclideanSpace ℝ I)) ≤
      ENNReal.ofReal ((M₀ / (2 * Real.pi)) ^ ((d : ℝ) / 2) * (2 * Real.pi / m₀) ^ (((d : ℝ) - I.card) / 2)) •
        (volume : Measure (EuclideanSpace ℝ I)) := by sorry
end SGF.StartText
end
namespace SGF.StartText
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- N174, l. 8878
/-- **l. 8870**: `p ∈ 𝒲_ε(p)`, so `m_φ(p) ≥ 0` -/
theorem max_gap_nonneg (ε : Coeff) (p : PTwo V) :
    p ∈ stationaryAbove ε p ∧ ∀ (φ : V → ℝ) (μ : ℝ), IsGreatest ((fun s => gap φ s p) '' stationaryAbove ε p) μ → 0 ≤ μ := by sorry
end SGF.StartText
section
open InformationTheory
namespace SGF.StartText
-- N370, l. 17032
/-- **l. 17097–17109**: rows of a plan against rows of a reference measure with Gaussian centred exponential moments -/
theorem row_means {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
    [BorelSpace V] {π ρ : Measure (ℝ × V)} [IsProbabilityMeasure π] [IsProbabilityMeasure ρ] {C : ℝ} (hC : 0 < C)
    (hπ : π ≪ ρ) (hfin : InformationTheory.klDiv π ρ ≠ ⊤) (hrow : ∀ᵐ u ∂ρ.fst, ∀ e : V, ‖e‖ = 1 → ∀ a : ℝ,
      Integrable (fun z => Real.exp (a * ⟪e, z - ∫ z', z' ∂ρ.condKernel u⟫)) (ρ.condKernel u) ∧
      ∫ z, Real.exp (a * ⟪e, z - ∫ z', z' ∂ρ.condKernel u⟫) ∂ρ.condKernel u ≤ Real.exp (C * a ^ 2)) :
    ∫⁻ u, ENNReal.ofReal (‖∫ z, z ∂π.condKernel u - ∫ z, z ∂ρ.condKernel u‖ ^ 2) ∂π.fst +
        ENNReal.ofReal (4 * C) * InformationTheory.klDiv π.fst ρ.fst ≤
      ENNReal.ofReal (4 * C) * InformationTheory.klDiv π ρ := by sorry
end SGF.StartText
end
section
open Polynomial
open scoped Nat
namespace SGF.StartText
section
variable {ι : Type} [Fintype ι]
-- N371, l. 17157
/-- **l. 17179–17187**: polynomials are dense in `L²(γ)` and `L^40(γ)`, and even centred ones in the even centred functions -/
theorem polynomial_dense (g : ℝ → EuclideanSpace ℝ ι) {q : ℝ≥0∞} (hq : q = 2 ∨ q = 40) (hg : MemLp g q (gaussianReal 0 1))
    {δ : ℝ} (hδ : 0 < δ) :
    (∃ (N : ℕ) (a : ℕ → EuclideanSpace ℝ ι),
      eLpNorm (fun u => g u - ∑ j ∈ Finset.range N, u ^ j • a j) q (gaussianReal 0 1) ≤ ENNReal.ofReal δ) ∧
    ((∀ u, g (-u) = g u) → ∫ u, g u ∂gaussianReal 0 1 = 0 → ∃ (N : ℕ) (a : ℕ → EuclideanSpace ℝ ι),
      eLpNorm (fun u => g u - hermSum N a u) q (gaussianReal 0 1) ≤ ENNReal.ofReal δ) := by sorry
end
-- N371, l. 17157
/-- **l. 17171–17178**: for `ρ ≤ ρ₀ < 1/√39` the operator `M_ρ` maps even centred `L²` functions into `L^40` with norm
`O(ρ²)` -/
theorem mehler_gain (ι : Type) [Fintype ι] {ρ₀ : ℝ} (h0 : 0 < ρ₀) (h1 : ρ₀ < 1 / √39) : ∃ C : ℝ, ∀ ρ ∈ Icc 0 ρ₀,
    ∀ g : ℝ → EuclideanSpace ℝ ι, MemLp g 2 (gaussianReal 0 1) → (∀ u, g (-u) = g u) → ∫ u, g u ∂gaussianReal 0 1 = 0 →
      eLpNorm (mehler ρ g) 40 (gaussianReal 0 1) ≤ ENNReal.ofReal (C * (ρ / ρ₀) ^ 2) * eLpNorm g 2 (gaussianReal 0 1) := by sorry
section
variable {ι : Type} [Fintype ι]
-- N371, l. 17157
/-- **l. 17230–17256**: the bounded analytic input `m̃_T`, for any even centred polynomials with coefficients
`O(α e^{-aT})` -/
theorem smooth_input (N : ℕ) (K : ℝ) : ∃ C T₀ : ℝ, ∀ T ≥ T₀, ∀ α ∈ Ioc (0 : ℝ) 1, ∀ mc : ℕ → EuclideanSpace ℝ ι,
    (∀ j ∈ Finset.Icc 1 N, ‖mc j‖ ≤ K * α * Real.exp (-0.99 * T)) → ∃ m : ℝ → EuclideanSpace ℝ ι,
      IsProfile m (C * (1 + T) ^ C * α * Real.exp (-0.99 * T)) ∧
      √(∫ u, ‖m u - hermSum N mc u‖ ^ 2 ∂gaussianReal 0 1) ≤ Real.exp (-4 * T) := by sorry
end
end SGF.StartText
end
namespace SGF.StartText
variable {ι : Type} [Fintype ι]
-- N373, l. 17515
/-- **l. 17515–17540**: a bounded even centred `W_*` such that `(W_*(U), U')` has the product law and `U'` is close to `U` -/
theorem product_realization (Wl : PTwo (EuclideanSpace ℝ ι)) (hf : Wl.meas.support.Finite) (hc : ∫ x, x ∂Wl.meas = 0) {K : ℝ}
    (hK : ∀ x ∈ Wl.meas.support, ‖x‖ ≤ K) {δ : ℝ} (hδ : 0 < δ) : ∃ Ws : ℝ → EuclideanSpace ℝ ι, Measurable Ws ∧
      (∀ u, Ws (-u) = Ws u) ∧ ∫ u, Ws u ∂gaussianReal 0 1 = 0 ∧ (∀ u, ‖Ws u‖ ≤ K) ∧ ∃ π : Measure (ℝ × ℝ),
        π.map Prod.fst = gaussianReal 0 1 ∧ π.map Prod.snd = gaussianReal 0 1 ∧
        π.map (fun z => (Ws z.1, z.2)) = Wl.meas.prod (gaussianReal 0 1) ∧ √(∫ z, (z.2 - z.1) ^ 2 ∂π) ≤ δ := by sorry
end SGF.StartText
namespace SGF.SlowText.Data
-- N388, l. 18002
/-- **l. 17993–18000**: the exponential kernel against a function with bounded square integral on short intervals -/
theorem decay_kernel {c : ℝ} (hc : 0 < c) (K : ℝ) : ∃ C : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ (T : ℝ) (v : ℝ → ℝ), (∀ u, 0 ≤ v u) →
    IntervalIntegrable (fun u => v u ^ 2) volume 0 T → Measurable v →
    (∀ a b, 0 ≤ a → a ≤ b → b ≤ T → b ≤ a + 1 → ∫ u in a..b, v u ^ 2 ≤ K) → ∀ r ∈ Icc 0 T,
      ∫ u in (0 : ℝ)..r, Real.exp (-c * (t ^ 17)⁻¹ * (r - u)) * (1 + v u) ≤ C * t ^ (17 / 2 : ℝ) := by sorry
end SGF.SlowText.Data
namespace SGF.StartText
-- N372, l. 17375
/-- **l. 17400–17433**: the scaled field of a centred source in a ball of radius `r ≤ 1` is `Σx + O(r²)`, for a centred target
with covariance `Σ` and a Gaussian moment -/
theorem field_near_origin (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
    [BorelSpace V] {a C₁ : ℝ} (ha : 0 < a) : ∃ C : ℝ, ∀ t, 0 < t → t ≤ 1 → ∀ ε : Coeff, ε.1 = t⁻¹ → ∀ (p : PTwo V) (Sg : V →L[ℝ] V),
      GaussianMomentLE a C₁ p.meas → ∫ y, y ∂p.meas = 0 → (∀ u w, covarianceBilin p.meas u w = ⟪Sg u, w⟫) →
      ∀ r, 0 < r → r ≤ 1 → ∀ q : PTwo V, q.meas (Metric.closedBall 0 r)ᶜ = 0 → ∫ x, x ∂q.meas = 0 → ∀ x, ‖x‖ ≤ r →
        ‖ε.1 • fderiv ℝ (velocity ε q p) x - Sg‖ ≤ C * (t * r + r ^ 2) ∧
        ‖ε.1 • velocity ε q p x - Sg x‖ ≤ C * (t * r ^ 2 + r ^ 3) := by sorry
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N372, l. 17375
/-- **l. 17382–17393**: the truncated Gaussian: a coupling of the standard Gaussian with its conditional law on the ball of
radius `R_σ = A₀ √log(1/σ)`, equal inside the ball, centred, and `O(σ^J)`-close after multiplication by `σ` -/
theorem gaussian_truncation (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
    [BorelSpace V] (Jx : ℝ) : ∃ A₁ : ℝ, ∀ A₀ ≥ A₁, ∃ C : ℝ, ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∃ π : Measure (V × V),
      π.map Prod.fst = stdGaussian V ∧
      π.map Prod.snd = ProbabilityTheory.cond (stdGaussian V) (Metric.closedBall 0 (A₀ * √(Real.log (1 / σ)))) ∧
      (∀ᵐ z ∂π, ‖z.1‖ ≤ A₀ * √(Real.log (1 / σ)) → z.2 = z.1) ∧ ∫ z, z.2 ∂π = 0 ∧
      √(∫ z, ‖σ • z.1 - σ • z.2‖ ^ 2 ∂π) ≤ C * σ ^ Jx := by sorry
end SGF.StartText
namespace SGF.SlowText.Data
-- N391, l. 18112; N392, l. 18128
/-- **l. 18146–18153**: differences of powers in the mean -/
theorem power_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A H Y : Ω → ℝ} {K : ℝ} {j : ℕ}
    (hj : 1 ≤ j) (hA : Measurable A) (hK : ∀ w, |A w| ≤ K) (hH : MemLp H (2 * j : ℕ) P) (hY : MemLp Y (2 * j : ℕ) P) :
    |∫ w, A w * (H w ^ j - Y w ^ j) ∂P| ≤ j * K * √(∫ w, (H w - Y w) ^ 2 ∂P) *
      (√(∫ w, |H w| ^ (2 * j - 2) ∂P) + √(∫ w, |Y w| ^ (2 * j - 2) ∂P)) := by sorry
end SGF.SlowText.Data
section
open scoped ContDiff
namespace SGF
-- Proposition 7.1, l. 8594–8621
/-- **Proposition 7.1** -/
theorem small_initial_variance : ∀ᶠ d : ℕ in atTop, ∀ δ > 0, ∃ (m₀ : ℝ) (C : ℕ) (I : Finset (Fin d)),
    0 < m₀ ∧ 2 ≤ I.card ∧ ∀ r : ℝ, 0 < r → r < 1 →
    ∃ (ε : Coeff) (p : PTwo (E d)) (Γ : Fin C → ℝ → E d),
      p ∈ targetClass ⊤ m₀ ((1 + δ) * m₀) ∧ HasAnalyticDensity p.meas ∧ ∫ x, x ∂p.meas = 0 ∧
      (∀ v : E d, 1 / 2 * ‖v‖ ^ 2 ≤ covarianceBilin p.meas v v ∧
        covarianceBilin p.meas v v ≤ 2 * ‖v‖ ^ 2) ∧
      (∀ i, ContinuousOn (Γ i) (Icc 0 1) ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ j ∉ I, Γ i s j = 0) ∧
      ∑ i, eVariationOn (Γ i) (Icc 0 1) ≤ C ∧
      ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∃ h₀ δ₀ a₀ C₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ 0 < δ₀ ∧ 0 < a₀ ∧ a₀ < m₀ / 8 ∧
        ∫ y, Real.exp (a₀ * ‖y‖ ^ 2) ∂p.meas < C₀ ∧
        ∀ (g : PTwo (E d)), g.meas = scaledGaussian d σ → ∀ (N M : ℕ) [NeZero N] [NeZero M]
          (x : Fin N → E d) (y : Fin M → E d), dist (empirical x) g + dist (empirical y) p < δ₀ →
          ∫ y, Real.exp (a₀ * ‖y‖ ^ 2) ∂(empirical y).meas ≤ C₀ →
          ∀ h : ℕ → ℝ, (∀ j, 0 < h j ∧ h j ≤ h₀) → ∀ k,
          0.98 ≤ (iterate ε (empirical y) h (empirical x) k).meas.real
            {x | ∃ i, ∃ s ∈ Icc (0 : ℝ) 1,
              dist (WithLp.toLp 2 fun j => if j ∈ I then x j else 0) (Γ i s) ≤ r} := by sorry
-- Theorem 2.11, l. 1954–1974
/-- **Theorem 2.11** -/
theorem gaussian_start_failure : ∀ᶠ d : ℕ in atTop, ∀ δ > 0, ∃ ε₀ : ℝ, ∀ ε : Coeff, ε₀ ≤ ε.1 →
    ∃ (p : PTwo (E d)) (U φ : E d → ℝ) (h₀ m : ℝ), HasPotential p U ∧ AnalyticOnNhd ℝ U univ ∧
      ∫ x, x ∂p.meas = 0 ∧ IsTest φ ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ 0 < m ∧ HessianGE m U ∧
      HessianLE ((1 + δ) * m) U ∧ ∀ γ : PTwo (E d), γ.meas = stdGaussian (E d) →
      ∃ 𝒱 𝒰 : Set (PTwo (E d)), IsOpen 𝒱 ∧ γ ∈ 𝒱 ∧ IsOpen 𝒰 ∧ p ∈ 𝒰 ∧
        ∀ q₀ ∈ 𝒱, ∀ p' ∈ 𝒰 ∩ targetClass ⊤ m ((1 + δ) * m),
          (∀ q, IsFlow (fun _ => ε) p' q → q 0 = q₀ → ∀ t ≥ 0, 4 / 5 ≤ gap φ (q t) p') ∧
          ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (ξ ζ : ℕ → Ω → E d), IsSampling P q₀ p' ξ ζ → ∀ᵐ w ∂P, ∃ n₀ : ℕ,
            ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M → ∀ h : ℕ → ℝ,
            (∀ j, 0 < h j ∧ h j ≤ h₀) → ∀ k, 4 / 5 ≤ gap φ (particleLaw ε h ξ ζ N M k w) p' := by sorry
end SGF
end
namespace SGF
section
variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U]
-- N179, l. 9003
/-- **l. 9015–9017**: the initial distribution function is continuous and strictly increasing on the domain of the variable, the initial rank is uniform on
`(0,1)`, and the initial value is `F₀⁻¹(u)` -/
theorem initial_rank {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U] [Nontrivial U]
    {φ : U → ℝ} (h : IsFactorCoord φ) : Continuous (cdf ((stdGaussian U).map φ)) ∧ StrictMonoOn (cdf ((stdGaussian U).map φ)) (range φ) ∧
      (stdGaussian U).map (fun x => cdf ((stdGaussian U).map φ) (φ x)) = (volume : Measure ℝ).restrict (Ioo 0 1) ∧
      ∀ x, 0 < cdf ((stdGaussian U).map φ) (φ x) → ((stdGaussian U).map φ).quantile (cdf ((stdGaussian U).map φ) (φ x)) = φ x := by sorry
end
end SGF
section
open scoped ContDiff
namespace SGF
-- N033, l. 2043
/-- **l. 2043–2045**: the second case of Proposition 2.4 satisfies (s2:matched) if `1/2 ≤ m < 1 < L ≤ 2` and `ε ≤ 1`. The hypothesis on `U` is the first
conclusion of that proposition -/
theorem delay_matched {d : ℕ} (ε : Coeff) (hε : ε.1 ≤ 1) {m L : ℝ} (hm : 1 / 2 ≤ m) (hL : L ≤ 2) {U : ℕ → ℝ → ℝ}
    (hU : ∀ i, AnalyticOnNhd ℝ (U i) univ ∧ (∀ x, U i (-x) = U i x) ∧ (∀ x, m ≤ iteratedDeriv 2 (U i) x ∧ iteratedDeriv 2 (U i) x ≤ L) ∧
      ∫ x, Real.exp (-U i x) = 1 ∧ ∫ x, x ^ 2 * Real.exp (-U i x) = 1) {p : PTwo (E d)} (hp : HasPotential p fun x => ∑ i : Fin d, U i (x i)) :
    IsMatchedTarget ε p (fun x => ∑ i : Fin d, U i (x i)) ∧ ∀ v w : E d, covarianceBilin p.meas v w = ⟪v, w⟫ := by sorry
-- N034, l. 2048
/-- **l. 2046–2049**: for `d = 1` the hypotheses (s2:matched) give those of Theorem 2.10, and (s2:open) is possible only for `c ≤ C √ε`, with an absolute constant -/
theorem line_matched : ∃ C : ℝ, ∀ (ε : Coeff) (p γ : PTwo (E 1)) (U : E 1 → ℝ), IsMatchedTarget ε p U → γ.meas = stdGaussian (E 1) →
    (∀ p₁ : PTwo ℝ, p₁.meas = p.meas.map (fun x => x 0) → p₁ ∈ targetClass 2 (1 / 2) 2 ∧ ∫ x, x ∂p₁.meas = 0 ∧ ε.1 ≤ min 1 (totalVar p₁)) ∧
    ∀ (φ : E 1 → ℝ) (h c : ℝ) (K : ℕ), IsTest φ → 0 < h → h ≤ 1 → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ξ ζ : ℕ → Ω → E 1),
      IsSampling P γ p ξ ζ →
      (∀ δ > 0, ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
        P {w | ¬ ∀ k ≥ K, c ≤ gap φ (particleLaw ε (fun _ => h) ξ ζ N M k w) p} ≤ ENNReal.ofReal δ) → c ≤ C * √ε.1 := by sorry
end SGF
end
section
open scoped Nat
namespace SGF.SlowText
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N374, l. 17611
/-- the velocity is Lipschitz on a ball, uniformly over the laws carried by that ball -/
theorem lipschitz_field (ε : Coeff) {p : PTwo V} (hp : HasGaussianMoment p.meas) (R : ℝ) : ∃ K : ℝ≥0, ∀ q : PTwo V, (∀ᵐ x ∂q.meas, ‖x‖ ≤ R) →
    LipschitzOnWith K (velocity ε q p) (Metric.closedBall 0 R) := by sorry
end
end SGF.SlowText
end

end

end
