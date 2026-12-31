module

public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Stability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry
public import Mathlib
public import TauCeti.Statistics.ExponentialFamily.Basic

/-!
# Dependence of the Sinkhorn gradient flow on the regularization parameter, part 1 of 5

Statements from M. Rosenzweig, *Convergence and nonconvergence of the Wasserstein gradient flow of the Sinkhorn
divergence*, manuscript dated December 26, 2026. Theorem 2.13: For small m eps the long-time error of the flow in W_2
is at most C sqrt(eps/(1+log(1/(m eps)))) for every absolutely continuous initial law; in dimension d >= 3 this order
is attained on open balls of initial laws, even for W_1. Theorem 2.14: For d >= 3, every sequence of regularization
parameters tending to zero and every k there is a single target with C^k potential for which the lower bound on the
long-time error holds along a subsequence, with a constant depending on k; for a single smooth target it holds with
an additional factor that tends to zero arbitrarily slowly. Theorem 2.15: If the regularization parameter eps(t) > 0
is nonincreasing and tends to zero, at any rate and possibly with jumps, and the target has a Gaussian moment, then
from every absolutely continuous initial law of finite second moment the unique characteristic solution converges to
the target in W_2; no convexity or density assumption on the target is made. Lemma 8.1: A bound for W_2 by
cancellation of a common part of two couplings. Lemma 8.2: A quantitative inversion of the heat semigroup in W_2.

It also states 59 further claims of the text, the proofs and the appendices (l. 671 to 10494 of the manuscript), for
example: envelope bound and corrected energy in the cooling argument (statement of sh:envelope, sh:action); self
factor and midpoint law; W_2^2(f, H_{2h} f) <= h^2 I(f); signed inverse kernel with bounded Fourier support;
truncation error of the array.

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
/-- `W₁` -/
def W1 (q p : PTwo V) : ℝ := (wassersteinEDist 1 q.meas p.meas).toReal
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
end
end SGF
end
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- Lemma 8.1, l. 9847–9857
theorem coupling_cancellation {μ ν : PTwo V} {α β : Measure V}
    (hmass : α univ = β univ) {K : ℝ≥0} (hK : 0 < K) (hα : α ≤ K • μ.meas)
    {Γp Γm : Measure (V × V)} (hp : IsCoupling Γp (μ.meas + α) (ν.meas + β)) (hm : IsCoupling Γm α β) :
    edist μ ν ≤ ((∫⁻ z, ‖z.1 - z.2‖ₑ ^ 2 ∂Γp) ^ (1 / 2 : ℝ) + (∫⁻ z, ‖z.1 - z.2‖ₑ ^ 2 ∂Γm) ^ (1 / 2 : ℝ)) /
      ENNReal.ofReal (1 - √(K / (1 + K))) := by sorry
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
end SGF
end
section
open Real
namespace SGF
-- Lemma 8.2, l. 9890–9895; N038, l. 2234
theorem smoothing_inverse (d : ℕ) : ∃ C : ℝ, ∀ (q p q' p' : PTwo (E d)) (a : ℝ) (ε : ℝ≥0), 0 < a → 0 < ε →
    q'.meas = q.meas ∗ multivariateGaussian 0 ((ε : ℝ) • 1) →
    p'.meas = p.meas ∗ multivariateGaussian 0 ((ε : ℝ) • 1) →
    dist q p ≤ C * a + C * Real.exp (C * ε / a ^ 2) * dist q' p' := by sorry
end SGF
end
section
open InformationTheory
open scoped Gradient MatrixOrder
namespace SGF
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
-- N201, l. 9579
/-- Gaussian transport inequality for `N(m, h I)`. -/
theorem wassersteinEDist_sq_le_multivariateGaussian (m : EuclideanSpace ℝ ι) {h : ℝ} (hh : 0 < h)
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν] :
    wassersteinEDist 2 ν (multivariateGaussian m (h • 1)) ^ 2 ≤
      ENNReal.ofReal (2 * h) * klDiv ν (multivariateGaussian m (h • 1)) := by sorry
-- N201, l. 9579
attribute [-instance] SGF.fact12 in
/-- Gaussian logarithmic Sobolev inequality for `N(m, h I)`. -/
theorem klDiv_withDensity_multivariateGaussian_smul_one_le (m : EuclideanSpace ℝ ι) {h : ℝ}
    (hh : 0 < h) {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 1 f) (hpos : ∀ x, 0 < f x)
    (hint : ∫ x, f x ∂multivariateGaussian m (h • 1) = 1) :
    klDiv ((multivariateGaussian m (h • 1)).withDensity fun x => ENNReal.ofReal (f x))
        (multivariateGaussian m (h • 1)) ≤
      ENNReal.ofReal (h / 2) * ∫⁻ x, ENNReal.ofReal (‖∇ (fun y => Real.log (f y)) x‖ ^ 2)
        ∂(multivariateGaussian m (h • 1)).withDensity fun x => ENNReal.ofReal (f x) := by sorry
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
end
end
end SGF
section
open scoped ContDiff
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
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
/-- `√(ε / (1 + log (1/(mε))))` -/
def sharpRate (m ε : ℝ) : ℝ := √(ε / (1 + Real.log (1 / (m * ε))))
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
-- N215, l. 9994
/-- the density (sh:background) with precision `lam`, `1 - α² = ε lam α` -/
def IsScaledBackground {d : ℕ} (ε : Coeff) (lam α : ℝ) (v : E d → ℝ) (b : PTwo (E d)) : Prop :=
  b.meas = (multivariateGaussian 0 (lam⁻¹ • 1)).tilted fun y => Real.log (v y * heat (α * ε.1) v (α • y))
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q p : PTwo V} {f g : V → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `ζ(y) = ε log L(y)`, `L(y) = ∫ e^{(x·y - θ(x))/ε} dq(x)` -/
def rightPot (ε : Coeff) (q : PTwo V) (f : V → ℝ) (y : V) : ℝ :=
  ε.1 * Real.log (∫ x, Real.exp ((⟪y, x⟫ - f x) / ε.1) ∂q.meas)
end
end SGF
end
section
open scoped ContDiff BoundedContinuousFunction
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the cutoff function around the points `z_i` -/
def siteCutoff (z : Fin n → V) (r : ℝ) (x : V) : ℝ := max 0 (min 1 (2 - Metric.infDist x (range z) / (2 * r)))
end SGF
end
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q ν p s : PTwo V} {f g : V → ℝ} {Ω : Type*} [MeasurableSpace Ω]
-- N197, l. 9508
/-- the factor of a law with a Gaussian moment is finite; averages over balls replace the lattice cubes of the text -/
theorem IsDualPair.isFiniteMeasure_selfFactor (h : IsDualPair ε q q f f) (hq : HasGaussianMoment q.meas) :
    IsFiniteMeasure (selfFactor ε q f) := by sorry
end SGF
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
section
open scoped ContDiff
namespace SGF.Scaling
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {R : ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N149, l. 7536
/-- `χ_R` -/
def logCutoff (R : ℝ) (x : V) : ℝ := Real.smoothTransition (2 - Real.log ‖x‖ / Real.log R)
end SGF.Scaling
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
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ν : Measure V} {θ : V → ℂ} {K : ℝ} {u : V → ℝ}
-- N217, l. 10100
theorem FactorRep.scale (h : FactorRep ν θ K u) {c : ℝ} (hc : 0 < c) :
    FactorRep (ν.map fun x => c • x) (fun x => θ (c⁻¹ • x)) (c * K) (fun w => u (c • w)) := by sorry
-- N217, l. 10100
omit [FiniteDimensional ℝ V] in
theorem real_map_smul {c : ℝ} : (ν.map fun x => c • x).real univ = ν.real univ := by sorry
end
end SGF
end
section
open scoped ContDiff Nat Real
namespace SGF
variable {d N : ℕ}
-- N215, l. 9994
/-- the scaled background is the background of Proposition 5.5 for the factor `v (√(α ε) ·)` -/
theorem IsScaledBackground.isBackground {ε : Coeff} {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) {v : E d → ℝ} {b : PTwo (E d)}
    (h : IsScaledBackground ε lam α v b) :
    IsBackground ε (fun _ => lam) (fun _ => α) (fun w => v (√(α * ε.1) • w)) b := by sorry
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
section
variable {q : Measure (E d)} [IsProbabilityMeasure q] {μ : Measure (E d × E d)} [IsProbabilityMeasure μ] {η : Kernel (E d) (E d)} [IsMarkovKernel η]
-- N201, l. 9579; N202, l. 9585
/-- the relative entropy with respect to `q(dx) η(x,dy)` is the average of the relative entropies of the rows -/
theorem klDiv_compProd_eq_lintegral (hμ : μ.fst = q) : klDiv μ (q ⊗ₘ η) = ∫⁻ x, klDiv (μ.condKernel x) (η x) ∂q := by sorry
-- N201, l. 9579; N202, l. 9585
/-- **a transport inequality for the rows passes to the mixtures**, (sh:gauss) and (sh:mix) -/
theorem wassersteinEDist_sq_le_klDiv_compProd (hμ : μ.fst = q) {K : ℝ≥0∞} (h1 : HasFiniteMoment 2 μ.snd) (h2 : HasFiniteMoment 2 (η ∘ₘ q))
    (hT : ∀ᵐ x ∂q, ∀ ν : Measure (E d), IsProbabilityMeasure ν → wassersteinEDist 2 ν (η x) ^ 2 ≤ K * klDiv ν (η x)) :
    wassersteinEDist 2 μ.snd (η ∘ₘ q) ^ 2 ≤ K * klDiv μ (q ⊗ₘ η) := by sorry
end
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
theorem hasFiniteMoment_conv_gaussian (h : ℝ) (q : PTwo (E d)) : HasFiniteMoment 2 (q.meas ∗ multivariateGaussian 0 (h • 1)) := by sorry
/-- `H_h q`, the convolution with `N(0, hI)` -/
def PTwo.heat (h : ℝ) (q : PTwo (E d)) : PTwo (E d) := WassersteinSpace.mk ⟨q.meas ∗ multivariateGaussian 0 (h • 1), inferInstance⟩ (hasFiniteMoment_conv_gaussian h q)
section
variable {q : Measure (E d)} [IsProbabilityMeasure q] {μ : Measure (E d × E d)} [IsProbabilityMeasure μ]
-- N201, l. 9579; N202, l. 9585
/-- **the transport and logarithmic Sobolev inequalities along a joint law**: if `μ` has the marginals `q`, `P` and the density
`e^{φ(y) - c(x)}` with respect to `q(dx) N(x,hI)(dy)`, then `W₂²(P, H_h q) ≤ 2h KL ≤ h² ∫ |∇φ|² dP` -/
theorem heat_transport {q P : PTwo (E d)} {μ : Measure (E d × E d)} [IsProbabilityMeasure μ] (hμ : μ.fst = q.meas) (hP : P.meas = μ.snd) {h : ℝ} (hh : 0 < h)
    {φ c : E d → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : Measurable c)
    (hd : μ = (q.meas ⊗ₘ heatRow d h).withDensity fun z => ENNReal.ofReal (Real.exp (φ z.2 - c z.1)))
    (hi : Integrable (fun y => ‖∇ φ y‖ ^ 2) P.meas) :
    klDiv μ (q.meas ⊗ₘ heatRow d h) ≠ ⊤ ∧
    dist P (PTwo.heat h q) ^ 2 ≤ 2 * h * (klDiv μ (q.meas ⊗ₘ heatRow d h)).toReal ∧
    2 * h * (klDiv μ (q.meas ⊗ₘ heatRow d h)).toReal ≤ h ^ 2 * ∫ y, ‖∇ φ y‖ ^ 2 ∂P.meas := by sorry
end
end SGF
end
section
open scoped ContDiff Gradient
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q : PTwo V} {f : V → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `e^{-|x|²/ε} dσ_q(x)` -/
def midBase (ε : Coeff) (q : PTwo V) (f : V → ℝ) : Measure V :=
  (selfFactor ε q f).withDensity fun x => ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / ε.1))
/-- the logarithm of the density of the midpoint -/
def midLog (ε : Coeff) (q : PTwo V) (f : V → ℝ) (z : V) : ℝ :=
  (Module.finrank ℝ V : ℝ) / 2 * Real.log (2 / (Real.pi * ε.1)) +
    2 * (-‖z‖ ^ 2 / ε.1 + logPartition (midBase ε q f) (fun x => (2 / ε.1) • x) z)
end
section
variable {d : ℕ} {ε : Coeff} {q p s : PTwo (E d)} {U f : E d → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `b(y) = (E[X | Y = y] - y)/ε` -/
def crossDrift (ε : Coeff) (q p : PTwo (E d)) (y : E d) : E d := ε.1⁻¹ • (condMean ε p q y - y)
/-- the Fisher information `∫ |∇U|² dp` of `p ∝ e^{-U}` -/
def fisherInfo (U : E d → ℝ) (p : PTwo (E d)) : ℝ := ∫ y, ‖∇ U y‖ ^ 2 ∂p.meas
-- N199, l. 9548
theorem memLp_crossDrift (ε : Coeff) (q p : PTwo (E d)) : MemLp (crossDrift ε q p) 2 p.meas := by sorry
-- N196, l. 9501
theorem mem_stationaryAbove_self (ε : Coeff) (p : PTwo (E d)) : p ∈ stationaryAbove ε p := by sorry
end
end SGF
end
section
open InformationTheory
open scoped ContDiff Gradient
namespace SGF
section
variable {d : ℕ}
section
variable {P : PTwo (E d)} {ψ : E d → ℝ} {h : ℝ}
-- N205, l. 9629
/-- **(sh:heat)**: `W₂(P, H_{2h} P) ≤ h √I(P)` -/
theorem dist_heat_self_le (hh : 0 < h) (hψ : ContDiff ℝ 1 ψ) (hP : P.meas = volume.withDensity fun x => ENNReal.ofReal (Real.exp (ψ x)))
    (hi : Integrable (fun y => ‖∇ ψ y‖ ^ 2) P.meas) : dist P (PTwo.heat (2 * h) P) ^ 2 ≤ h ^ 2 * ∫ y, ‖∇ ψ y‖ ^ 2 ∂P.meas := by sorry
end
end
section
variable {d : ℕ} {ε : Coeff} {q p : PTwo (E d)} {U f g : E d → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the logarithm of the density of `p ∝ e^{-U}` -/
def potLog (U : E d → ℝ) (y : E d) : ℝ := -U y - Real.log (∫ x, Real.exp (-U x))
/-- `log a`: the logarithm of the density of the rows of the plan with respect to `N(x, εI)`, up to a function of `x` -/
def crossLog (ε : Coeff) (q : PTwo (E d)) (f U : E d → ℝ) (y : E d) : ℝ := (‖y‖ ^ 2 / 2 - rightPot ε q f y) / ε.1 + potLog U y
end
section
variable {d : ℕ} {ε : Coeff} {q : PTwo (E d)} {f : E d → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `log A_q(x)`; the normalised potential of the self plan -/
def logA (ε : Coeff) (f : E d → ℝ) (x : E d) : ℝ := (f x - ‖x‖ ^ 2 / 2) / ε.1 - d / 4 * Real.log (2 * Real.pi * ε.1)
-- N204, l. 9615
theorem IsDualPair.integrable_logA (h : IsDualPair ε q q f f) : Integrable (logA ε f) q.meas := by sorry
end
section
variable {d : ℕ} {q p s : PTwo (E d)} {U f g : E d → ℝ} {m L : ℝ}
-- N206, l. 9638; N207, l. 9641
/-- **HWI for two laws with positive densities** -/
theorem integral_log_sub_le {P Q : PTwo (E d)} {ψ χ : E d → ℝ} (hψ : ContDiff ℝ 1 ψ) (hχ : Measurable χ)
    (hP : P.meas = volume.withDensity fun x => ENNReal.ofReal (Real.exp (ψ x))) (hQ : Q.meas = volume.withDensity fun x => ENNReal.ofReal (Real.exp (χ x)))
    (hi : Integrable (fun y => ‖∇ ψ y‖ ^ 2) P.meas) (hj : Integrable χ Q.meas) :
    ∫ x, ψ x ∂P.meas - ∫ x, χ x ∂Q.meas ≤ dist P Q * √(∫ y, ‖∇ ψ y‖ ^ 2 ∂P.meas) := by sorry
-- N195, l. 9485
/-- `I(p) = ∫ ΔU dp ≤ d L` -/
theorem fisherInfo_le (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U) (hp : HasPotential p U) :
    fisherInfo U p ≤ d * L := by sorry
end
end SGF
end
section
open scoped ContDiff Gradient
namespace SGF
variable {d : ℕ} {ε : Coeff} {p : PTwo (E d)} {U g : E d → ℝ} {m L k Λ : ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `W_x(y) = U(y) + (G(y) - ⟨x,y⟩)/ε` -/
def rowPot (ε : Coeff) (p : PTwo (E d)) (g U : E d → ℝ) (x y : E d) : ℝ := U y + (rightPot ε p g y - ⟪x, y⟫) / ε.1
section
variable (hm : 0 < m) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (hp : HasPotential p U) (h : IsDualPair ε p p g g)
include hm hU h1 hp h
-- N212, l. 9771
/-- **the curvature of the rows** -/
theorem exists_row_curvature [NeZero d] (h2 : HessianLE L U) : ∃ k Λ : ℝ, m ≤ k ∧ 0 < Λ ∧ m + (ε.1 ^ 2 * Λ)⁻¹ ≤ k ∧ Λ ≤ L + (ε.1 ^ 2 * k)⁻¹ ∧
    ∀ x, HessianGE k (rowPot ε p g U x) ∧ HessianLE Λ (rowPot ε p g U x) := by sorry
end
-- N212, l. 9771
/-- the two inequalities for `k` and `Λ` give the bounds of order `1/ε` in (sh:curv), with `κ = L/m` -/
theorem curvature_bounds {e : ℝ} (he : 0 < e) (hm : 0 < m) (hmL : m ≤ L) (hme : m * e ≤ 1) (hk : m ≤ k) (hΛ : 0 < Λ)
    (h1 : m + (e ^ 2 * Λ)⁻¹ ≤ k) (h2 : Λ ≤ L + (e ^ 2 * k)⁻¹) : Λ ≤ 2 * (L / m) / e ∧ (2 * (L / m) * e)⁻¹ ≤ k := by sorry
end SGF
end
section
open InformationTheory
open scoped ContDiff Gradient
namespace SGF
variable {d : ℕ} {ε : Coeff} {q p : PTwo (E d)} {U g : E d → ℝ} {m L k Λ : ℝ}
section
variable (hm : 0 < m) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (hp : HasPotential p U) (h : IsDualPair ε p p g g)
include hm hU h1 hp h
-- N212, l. 9771
/-- **the third part of (sh:curv)**: `∇ log a_p` is Lipschitz with constant `Λ + 1/ε` -/
theorem lipschitz_gradient_crossLog (hk : 0 ≤ k) (hΛ : 0 ≤ Λ) (hc : HessianGE k (rowPot ε p g U 0) ∧ HessianLE Λ (rowPot ε p g U 0)) :
    LipschitzWith (Λ + ε.1⁻¹).toNNReal (∇ (crossLog ε p g U)) := by sorry
end
end SGF
end
section
open Real
namespace SGF
-- N214, l. 9976
/-- **N214**, l. 9962–9971: the choice of the smoothing scale and the size of the error -/
theorem smoothing_scale {Cd B : ℝ} (hC : 0 ≤ Cd) (hB : 0 < B) (h : 4 * Cd ≤ B ^ 2) : ∃ C : ℝ, 0 < C ∧ ∀ e a : ℝ, 0 < e → e ≤ 1 →
    a = B * √(e / (1 + Real.log (1 / e))) → Real.exp (Cd * e / a ^ 2) = Real.exp (Cd / B ^ 2 * (1 + Real.log (1 / e))) ∧
      e * Real.exp (Cd * e / a ^ 2) ≤ C * e ^ (3 / 4 : ℝ) ∧ e ^ (3 / 4 : ℝ) ≤ C * a := by sorry
end SGF
end
section
open InformationTheory
open scoped ContDiff Gradient Laplacian
namespace SGF
variable {d : ℕ} {ε : Coeff} {q p : PTwo (E d)} {U f g : E d → ℝ} {m L : ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N195, l. 9485
/-- `I(p) = ∫ |∇ log p|² dp = ∫ ΔU dp` -/
theorem fisherInfo_eq_integral_laplacian (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hp : HasPotential p U) : Integrable (Δ U) p.meas ∧ fisherInfo U p = ∫ y, Δ U y ∂p.meas := by sorry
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
/-- `dq = (H_ε a_q) da_q` -/
theorem IsDualPair.eq_withDensity_heatFactor : q.meas = (heatFactor ε q f).withDensity (heatConv ε.1 (heatFactor ε q f)) := by sorry
-- N197, l. 9508
/-- `log A_q = (f - |x|²/2)/ε - (d/4) log(2πε)` for `A_q = H_ε a_q` -/
theorem IsDualPair.heatConv_heatFactor : heatConv ε.1 (heatFactor ε q f) =ᵐ[q.meas] fun x => ENNReal.ofReal (Real.exp (logA ε f x)) := by sorry
-- N197, l. 9508
/-- **the density of the midpoint is `(H_{ε/2} a_q)²`** -/
theorem IsDualPair.exp_midLog_eq (z : E d) : ENNReal.ofReal (Real.exp (midLog ε q f z)) = heatConv (ε.1 / 2) (heatFactor ε q f) z ^ 2 := by sorry
end
end SGF
end
section
open scoped ContDiff
namespace SGF
-- N220, l. 10298
/-- **l. 10268–10277**: the mass of the `4r`-neighbourhoods of the sites, `r = ιℓ` -/
theorem mass_near_sites (d : ℕ) [NeZero d] (L : ℝ) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ ∀ p ∈ targetClass (V := E d) 2 1 L,
    ∀ (n : ℕ) (x : Fin n → E d) (l ι : ℝ), 0 < l → l ≤ 1 → 0 < ι → ι < c / 16 → 4 * (ι * l) < 1 → (∀ i j, i ≠ j → c * l ≤ dist (x i) (x j)) →
      p.meas.real (⋃ i, Metric.closedBall (x i) (4 * (ι * l))) ≤ C * ι ^ d := by sorry
-- N220, l. 10298
/-- **l. 10278–10296**: the radius `r` can be prescribed in Theorem 5.2 with `η = 1/4`, as soon as the balls of radius `4r` are disjoint and have mass
below `1/16`; the class of targets is that of `C²` potentials -/
theorem transfer_at_radius {d : ℕ} {m L : ℝ} (hm : 0 < m) (ε : Coeff) {p s : PTwo (E d)} (hp : p ∈ targetClass 2 m L) {n : ℕ} {x : Fin n → E d}
    {a : Fin n → ℝ} {κ : ℝ} (hs : IsStrictEquilibrium ε p x a s κ) {r : ℝ} (hr : 0 < r) (hd : ∀ i j, i ≠ j → 8 * r < dist (x i) (x j))
    (hmass : p.meas.real (⋃ i, Metric.closedBall (x i) (4 * r)) < 1 / 16) :
    ∃ 𝒰 B : Set (PTwo (E d)), IsOpen 𝒰 ∧ p ∈ 𝒰 ∧ IsGoodBall B ∧ (∃ ρ : ℝ, 0 < ρ ∧ B = Metric.ball s ρ) ∧ ∀ p' ∈ 𝒰 ∩ targetClass 2 m L, ∀ q,
      IsFlow (fun _ => ε) p' q → q 0 ∈ B → ∀ t : ℝ, 0 ≤ t → 1 / 2 ≤ gap (siteCutoff x r) (q t) p' := by sorry
-- N220, l. 10298
/-- **(sh:gap), first inequality, l. 10297–10300**: `2rφ` is bounded and 1-Lipschitz, so its gap is at most `W₁` -/
theorem gap_le_W1 {d n : ℕ} [NeZero n] (x : Fin n → E d) {r : ℝ} (hr : 0 < r) (q p : PTwo (E d)) :
    LipschitzWith 1 (fun y => 2 * r * siteCutoff x r y) ∧ (∀ y, |2 * r * siteCutoff x r y| ≤ 2 * r) ∧
      gap (fun y => 2 * r * siteCutoff x r y) q p = 2 * r * gap (siteCutoff x r) q p ∧ gap (fun y => 2 * r * siteCutoff x r y) q p ≤ W1 q p := by sorry
-- N220, l. 10298
/-- **N220, (sh:gap)**, l. 10264–10311: `ι` depends on `d`, `L` and the constant `c` of the separation only, so it is the same for all factors `v` and
all orders `k` -/
theorem separating_test (d : ℕ) [NeZero d] (L : ℝ) {c : ℝ} (hc : 0 < c) : ∃ ι : ℝ, 0 < ι ∧ ∀ (ε : Coeff) (p s : PTwo (E d)) (n : ℕ) (x : Fin n → E d)
    (a : Fin n → ℝ) (κ l : ℝ), 0 < l → l ≤ 1 → 4 * (ι * l) < 1 → p ∈ targetClass 2 1 L → IsStrictEquilibrium ε p x a s κ →
    (∀ i j, i ≠ j → c * l ≤ dist (x i) (x j)) → ∃ 𝒰 B : Set (PTwo (E d)), IsOpen 𝒰 ∧ p ∈ 𝒰 ∧ IsGoodBall B ∧ ∀ p' ∈ 𝒰 ∩ targetClass 2 1 L, ∀ q,
      IsFlow (fun _ => ε) p' q → q 0 ∈ B → ∀ t : ℝ, 0 ≤ t →
        ι * l ≤ gap (fun y => 2 * (ι * l) * siteCutoff x (ι * l) y) (q t) p' ∧ gap (fun y => 2 * (ι * l) * siteCutoff x (ι * l) y) (q t) p' ≤ W1 (q t) p' := by sorry
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- Theorem 2.13, l. 2147–2166
theorem sharp_regularization (d : ℕ) [NeZero d] (Λ : ℝ) : ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧
    ∀ (m L : ℝ) (ε : Coeff), 0 < m → m < L → L / m = Λ → m * ε.1 < δ →
    (∀ p ∈ targetClass (V := E d) 2 m L, ∀ q, IsFlow (fun _ => ε) p q → (q 0).meas ≪ volume →
      limsup (fun t => dist (q t) p) atTop ≤ C * sharpRate m ε.1) ∧
    (3 ≤ d → ∃ p ∈ targetClass (V := E d) ⊤ m L, HasAnalyticDensity p.meas ∧
      ∃ (B 𝒰 : Set (PTwo (E d))) (φ : E d → ℝ), IsGoodBall B ∧ IsOpen 𝒰 ∧ p ∈ 𝒰 ∧
        (∃ K, ∀ x, |φ x| ≤ K) ∧ LipschitzWith 1 φ ∧
        ∀ p' ∈ 𝒰 ∩ targetClass ⊤ m L, ∀ q, IsFlow (fun _ => ε) p' q → q 0 ∈ B → ∀ t ≥ 0,
          c * sharpRate m ε.1 ≤ gap φ (q t) p' ∧ gap φ (q t) p' ≤ W1 (q t) p') := by sorry
end
end SGF
end
section
open InformationTheory
namespace SGF
variable {d : ℕ}
-- N202, l. 9585
/-- **(sh:mix)**, l. 9585–9590: the squared Wasserstein distance of two mixtures is at most the mixture of the squared distances -/
theorem mixture_convexity {X : Type} [MeasurableSpace X] (q : Measure X) [IsProbabilityMeasure q] (κ η : Kernel X (E d)) [IsMarkovKernel κ] [IsMarkovKernel η] :
    wassersteinEDist 2 (κ ∘ₘ q) (η ∘ₘ q) ^ 2 ≤ ∫⁻ x, wassersteinEDist 2 (κ x) (η x) ^ 2 ∂q := by sorry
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
end SGF.EnergyText
namespace SGF.SmoothText
-- N209, l. 9687
/-- **l. 9688–9691 and 9962–9973**: (sh:smooth) and the logarithmic improvement at every limit of the flow -/
theorem every_limit (d : ℕ) [NeZero d] {κ : ℝ} (hκ : 0 ≤ κ) : ∃ C : ℝ, 0 < C ∧ ∀ (m L : ℝ) (ε : Coeff), 0 < m → m ≤ L → L / m = κ → m * ε.1 ≤ 1 →
    ∀ (U : E d → ℝ) (p : PTwo (E d)), ContDiff ℝ 2 U → HessianGE m U → HessianLE L U → HasPotential p U → ∀ q, IsFlow (fun _ => ε) p q → (q 0).meas ≪ volume →
      ∀ (τ : ℕ → ℝ) (s : PTwo (E d)), Tendsto τ atTop atTop → Tendsto (fun j => q (τ j)) atTop (𝓝 s) →
        dist (PTwo.heat ε.1 s) (PTwo.heat ε.1 p) ≤ C * ε.1 * √(fisherInfo U p) ∧ dist s p ≤ C * sharpRate m ε.1 := by sorry
end SGF.SmoothText
end
section
open scoped ContDiff Convolution
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m L : ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- potentials of class `C^k` with curvature between `m` and `L` -/
def IsClassOf (k : ℕ∞) (m L : ℝ) (U : V → ℝ) : Prop := ContDiff ℝ k U ∧ HessianGE m U ∧ HessianLE L U
end SGF
end
section
open SGF.Scaling
open scoped ContDiff SchwartzMap
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {v : V → ℝ}
-- N221, l. 10307
/-- the derivatives of a Gaussian average of a function with bounded derivatives -/
theorem jets_heat (hv : ContDiff ℝ ∞ v) {C : ℕ → ℝ} (hC : ∀ j x, ‖iteratedFDeriv ℝ j v x‖ ≤ C j) (a s : ℝ) (ha : |a| ≤ 1) :
    ContDiff ℝ ∞ (fun x => heat s v (a • x)) ∧ ∀ j x, ‖iteratedFDeriv ℝ j (fun x => heat s v (a • x)) x‖ ≤ C j := by sorry
end SGF
end
section
open scoped ContDiff
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m L : ℝ} {K : ℕ∞}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N221, l. 10307
/-- **the normalized potentials of class `C^K`**, l. 10313–10318 -/
def NormPot (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (K : ℕ∞) (m L : ℝ) : Type := {U : V → ℝ // IsClassOf K m L U ∧ U 0 = 0}
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- Theorem 2.14, l. 2265–2281
theorem single_target {d : ℕ} (hd : 3 ≤ d) (Λ : ℝ) :
    (∀ k : ℕ, 2 ≤ k → ∃ c > 0, ∀ m L : ℝ, 0 < m → m < L → L / m = Λ → ∀ ε : ℕ → Coeff,
      Tendsto (fun j => (ε j).1) atTop (𝓝 0) →
      ∃ p ∈ targetClass (V := E d) k m L, ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j,
      ∃ B : Set (PTwo (E d)), IsGoodBall B ∧ ∀ q, IsFlow (fun _ => ε (σ j)) p q → q 0 ∈ B →
        ∀ t ≥ 0, c * sharpRate m (ε (σ j)).1 ≤ W1 (q t) p) ∧
    ∀ m L : ℝ, 0 < m → m < L → ∀ ε : ℕ → Coeff, Tendsto (fun j => (ε j).1) atTop (𝓝 0) →
      ∀ om : ℝ → ℝ, (∀ e > 0, 0 < om e) → Tendsto om (𝓝[>] 0) (𝓝 0) →
      ∃ p ∈ targetClass (V := E d) ⊤ m L, ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j,
      ∃ B : Set (PTwo (E d)), IsGoodBall B ∧ ∀ q, IsFlow (fun _ => ε (σ j)) p q → q 0 ∈ B →
        ∀ t ≥ 0, om (ε (σ j)).1 * sharpRate m (ε (σ j)).1 ≤ W1 (q t) p := by sorry
end
end SGF
end
namespace SGF.CoolStart
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
-- N225, l. 10429
/-- **l. 10429–10433, 10469–10470 and 10505–10526**: for a continuous curve of laws the characteristics exist and are unique, and every characteristic curve with
these laws, on any label space, follows them. The coefficient may jump, so the equation is the integral equation -/
theorem prescribed_characteristics.{u} {p : PTwo V} (hp : HasGaussianMoment p.meas) (e : ℝ → Coeff) (he : AntitoneOn (fun t => (e t).1) (Ici 0)) {q : ℝ → PTwo V}
    (hq : ContinuousOn q (Ici 0)) :
    (∀ T R : ℝ, ∃ C : ℝ, ∀ t ∈ Icc 0 T, (∀ x, ‖velocity (e t) (q t) p x‖ ≤ C * (1 + ‖x‖)) ∧
      ∀ x ∈ Metric.closedBall (0 : V) R, ‖fderiv ℝ (velocity (e t) (q t) p) x‖ ≤ C) ∧
    ∃ Φ : ℝ → V → V, (∀ x, Φ 0 x = x) ∧ ContinuousOn (Function.uncurry Φ) (Ici 0 ×ˢ univ) ∧
      (∀ x, ∀ t ≥ 0, IntervalIntegrable (fun s => velocity (e s) (q s) p (Φ s x)) volume 0 t ∧ Φ t x = x + ∫ s in (0 : ℝ)..t, velocity (e s) (q s) p (Φ s x)) ∧
      (∀ T ≥ 0, ∀ y : ℝ → V, ContinuousOn y (Icc 0 T) → (∀ t ∈ Icc 0 T, y t = y 0 + ∫ s in (0 : ℝ)..t, velocity (e s) (q s) p (y s)) →
        ∀ t ∈ Icc 0 T, y t = Φ t (y 0)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ → Lp V 2 P), IsCharacteristicCurve e p X →
        (∀ t ≥ 0, q t = lawOf (X t)) → ∀ t ≥ 0, X t =ᵐ[P] (fun w => Φ t (X 0 w)) ∧ (q t).meas = (q 0).meas.map (Φ t) := by sorry
-- N226, l. 10486; N227, l. 10494
/-- **l. 10485–10498, (sh:tail) and (sh:uniform)**: the Duhamel formula for a coefficient with jumps, the Gaussian moment uniform in time, and the bound of the second moments -/
theorem cooling_moment {p : PTwo V} (hp : HasGaussianMoment p.meas) (e : ℝ → Coeff) (he : AntitoneOn (fun t => (e t).1) (Ici 0)) {X : ℝ → Lp V 2 P}
    (hX : IsCharacteristicCurve e p X) :
    (∀ t ≥ 0, IntervalIntegrable (fun s => Real.exp (s - t) • (condMeanLp (e s) p (X s) + X s - condMeanLp (e s) (lawOf (X s)) (X s))) volume 0 t ∧
      X t = Real.exp (-t) • X 0 + ∫ s in (0 : ℝ)..t, Real.exp (s - t) • (condMeanLp (e s) p (X s) + X s - condMeanLp (e s) (lawOf (X s)) (X s))) ∧
    (∀ b : ℝ, 0 < b → 8 * b * (e 0).1 < 1 → Integrable (fun y => Real.exp (4 * b * ‖y‖ ^ 2)) p.meas → ∀ t ≥ 0,
      Integrable (fun w => Real.exp (b * ‖(X t - Real.exp (-t) • X 0 : Lp V 2 P) w‖ ^ 2)) P ∧
      ∫ w, Real.exp (b * ‖(X t - Real.exp (-t) • X 0 : Lp V 2 P) w‖ ^ 2) ∂P ≤
        1 + 1 / 2 * (∫ y, Real.exp (4 * b * ‖y‖ ^ 2) ∂p.meas + (1 - 8 * b * (e 0).1) ^ (-(Module.finrank ℝ V : ℝ) / 2))) ∧
    ∃ M : ℝ, ∀ t ≥ 0, ‖X t‖ ≤ M := by sorry
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N227, l. 10494
/-- **l. 10536–10550**: the monotonicity of the cross conditional means with the bound by fourth moments. The two plans on labels have the position `y` as second label -/
theorem cross_monotone_bound (ε : Coeff) {p : PTwo V} (hp : HasGaussianMoment p.meas) (X Z : Lp V 2 P) (hH : MemLp (X - Z : Lp V 2 P) 4 P) {f g f' g' : V → ℝ}
    (h : IsDualPair ε (lawOf X) p f g) (h' : IsDualPair ε (lawOf Z) p f' g') :
    let D : ℝ := ⟪X - Z, condMeanLp ε p X - condMeanLp ε p Z⟫
    let PX : Measure (Ω × V) := expPlan P p.meas (labelExp ε f g X id)
    let PZ : Measure (Ω × V) := expPlan P p.meas (labelExp ε f' g' Z id)
    let F : Ω × V → ℝ := fun z => ‖(X - Z : Lp V 2 P) z.1‖ ^ 2 * ‖z.2‖ ^ 2
    D = ε.1 * ((InformationTheory.klDiv PX PZ).toReal + (InformationTheory.klDiv PZ PX).toReal) ∧ 0 ≤ D ∧ Integrable F PX ∧ Integrable F PZ ∧
      D ^ 2 ≤ D / (2 * ε.1) * (∫ z, F z ∂PX + ∫ z, F z ∂PZ) := by sorry
-- N227, l. 10494
/-- **l. 10527–10559**: two characteristic curves with the same initial variable: the fourth moment of the difference and the inequality with a logarithmic loss -/
theorem difference_inequality {p : PTwo V} (hp : HasGaussianMoment p.meas) (e : ℝ → Coeff) (he : AntitoneOn (fun t => (e t).1) (Ici 0)) {X Z : ℝ → Lp V 2 P}
    (hX : IsCharacteristicCurve e p X) (hZ : IsCharacteristicCurve e p Z) (h0 : X 0 = Z 0) {T : ℝ} (hT : 0 ≤ T) :
    let u : ℝ → ℝ := fun t => ‖X t - Z t‖ ^ 2
    (∃ C₄ : ℝ, ∀ t ∈ Icc 0 T, MemLp (X t - Z t : Lp V 2 P) 4 P ∧ ∫ w, ‖(X t - Z t : Lp V 2 P) w‖ ^ 4 ∂P ≤ C₄) ∧
    (∃ K : ℝ≥0, LipschitzOnWith K u (Icc 0 T)) ∧
    ∃ c C : ℝ, 0 < c ∧ ∀ᵐ t ∂volume.restrict (Icc 0 T), DifferentiableAt ℝ u t ∧ ∀ R : ℝ, 0 ≤ R → deriv u t / 2 ≤ C * (R ^ 2 * u t + Real.exp (-c * R ^ 2)) := by sorry
end
-- N227, l. 10494
/-- **l. 10560–10566**: the integral diverges at zero, and a function with this inequality that starts at zero stays zero -/
theorem logarithmic_uniqueness :
    (∀ α : ℝ, 0 < α → α < 1 → Tendsto (fun η : ℝ => ∫ r in η..α, 1 / (r * (1 + |Real.log r|))) (𝓝[>] 0) atTop) ∧
    ∀ (T c C : ℝ) (K : ℝ≥0) (u : ℝ → ℝ), 0 < c → (∀ t, 0 ≤ u t) → u 0 = 0 → LipschitzOnWith K u (Icc 0 T) →
      (∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ R : ℝ, 0 ≤ R → deriv u t / 2 ≤ C * (R ^ 2 * u t + Real.exp (-c * R ^ 2))) → ∀ t ∈ Icc 0 T, u t = 0 := by sorry
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
-- N225, l. 10429; N227, l. 10494
/-- **l. 10421 and 10567–10569**: existence and uniqueness for every initial variable in `L²`, without a density -/
theorem cooling_wellposed {p : PTwo V} (hp : HasGaussianMoment p.meas) (e : ℝ → Coeff) (he : AntitoneOn (fun t => (e t).1) (Ici 0)) :
    (∀ X₀ : Lp V 2 P, ∃ X : ℝ → Lp V 2 P, X 0 = X₀ ∧ IsCharacteristicCurve e p X) ∧
    (∀ X Z : ℝ → Lp V 2 P, X 0 = Z 0 → IsCharacteristicCurve e p X → IsCharacteristicCurve e p Z → EqOn X Z (Ici 0)) ∧
    ∀ q q' : ℝ → PTwo V, IsFlow e p q → IsFlow e p q' → q 0 = q' 0 → EqOn q q' (Ici 0) := by sorry
end
end SGF.CoolStart
section
open InformationTheory
open scoped Gradient
namespace SGF
namespace EnergyText
variable {d : ℕ}
-- N204, l. 9615
/-- **l. 9617–9620**: `r_q` is bounded, and `-C(1 + |x|²) ≤ log A_q(x) ≤ C` -/
theorem mid_and_factor_bounded {ε : Coeff} {q : PTwo (E d)} {f : E d → ℝ} (h : IsDualPair ε q q f f) :
    ∃ C : ℝ, (∀ z, midLog ε q f z ≤ C) ∧ ∀ x, 0 < heatOf ε.1 (aOf ε q f) x ∧ Real.log (heatOf ε.1 (aOf ε q f) x) ≤ C ∧
      -(C * (1 + ‖x‖ ^ 2)) ≤ Real.log (heatOf ε.1 (aOf ε q f) x) := by sorry
end EnergyText
end SGF
end
section
open SGF.Scaling
open scoped ContDiff
namespace SGF.SingleText
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- N221, l. 10307
/-- **l. 10331–10337**: the error of the logarithmic cutoff for a function of class `C²`, with `g = Q - U_τ` -/
theorem cutoff_error_two {g : V → ℝ} (hg : ContDiff ℝ 2 g) {K : ℝ} (hK : 0 ≤ K) (h : ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ K) :
    ∃ C ≥ 0, ∀ R, Real.exp 1 ≤ R → ∀ x v : V,
      |iteratedFDeriv ℝ 2 (fun y => logCutoff R y * g y) x ![v, v] - logCutoff R x * iteratedFDeriv ℝ 2 g x ![v, v]| ≤
        C / Real.log R * ‖v‖ ^ 2 := by sorry
-- N221, l. 10307
/-- **l. 10345–10354**: `(H_{αε} v)(α·) → v` in every `C_b^l` as `α → 1` and `ε → 0` -/
theorem average_tendsto {ι : Type} {l : Filter ι} {v : V → ℝ} (hv : ContDiff ℝ ∞ v) {C : ℕ → ℝ}
    (hC : ∀ j x, ‖iteratedFDeriv ℝ j v x‖ ≤ C j) {K : ℝ} (hK : ∀ x, ‖x‖ * ‖fderiv ℝ v x‖ ≤ K) {a s : ι → ℝ}
    (ha : Tendsto a l (𝓝 1)) (hs : Tendsto s l (𝓝 0)) (ha1 : ∀ᶠ i in l, 0 < a i ∧ a i ≤ 1) :
    SmallJets l fun i x => heat (s i) v (a i • x) - v x := by sorry
end
end SGF.SingleText
end
namespace SGF.CoolText
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- N040, l. 2325; N228, l. 10576
/-- **l. 10587–10606**: the plan which resamples the first variable in its cube of side `e`, and the entropy of the cube index. `J ⁻¹' {j}` is the cube of index `j` -/
theorem block_plan (d : ℕ) (M : ℝ) : ∃ C : ℝ, ∀ q p : PTwo (E d), ∫ x, ‖x‖ ^ 2 ∂q.meas ≤ M → ∀ e : ℝ, 0 < e →
    let J : E d → Fin d → ℤ := fun x i => ⌊x i / e⌋
    ∃ π : Measure (E d × E d), IsCoupling π q.meas p.meas ∧
      ∫ z, ‖z.1 - z.2‖ ^ 2 / 2 ∂π - dist q p ^ 2 / 2 ≤ e * √(d * ∫ y, ‖y‖ ^ 2 ∂p.meas) ∧
      InformationTheory.klDiv π (q.meas.prod p.meas) ≠ ⊤ ∧ Summable (fun j => Real.negMulLog (q.meas.real (J ⁻¹' {j}))) ∧
      (InformationTheory.klDiv π (q.meas.prod p.meas)).toReal ≤ ∑' j, Real.negMulLog (q.meas.real (J ⁻¹' {j})) ∧
      ∑' j, Real.negMulLog (q.meas.real (J ⁻¹' {j})) ≤ C * (1 + Real.log (1 + 1 / e)) := by sorry
-- N040, l. 2325; N233, l. 10674
/-- **l. 2351–2356 and 10661–10675, (sh:average)**: the squared distance through the speed and the mean divergence, at one coefficient -/
theorem distance_split (e : Coeff) (q : PTwo V) {p : PTwo V} (hp : HasGaussianMoment p.meas) :
    dist q p ^ 2 ≤ 2 * ∫ x, ‖velocity e q p x‖ ^ 2 ∂q.meas + 2 * Module.finrank ℝ V * e.1 + e.1 * ∫ x, divergence (velocity e q p) x ∂q.meas := by sorry
end
section
open CoolStart
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- N040, l. 2325; N233, l. 10674
/-- **l. 2357–2365 and 10677–10719**: the truncation. `A` is the set of initial positions with `‖x‖ ≤ R` and density between `1/R` and `R`, `u = q₀(A)`, `μ t` is the normalized image of
`q₀` restricted to `A`, `ent t` its differential entropy and `D t` the mean of the divergence -/
theorem truncated_entropy {p : PTwo V} (hp : HasGaussianMoment p.meas) (e : ℝ → Coeff) (he : AntitoneOn (fun t => (e t).1) (Ici 0)) {q : ℝ → PTwo V} (hq : IsFlow e p q)
    {f : V → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hd : (q 0).meas = volume.withDensity fun x => ENNReal.ofReal (f x)) :
    ∃ Φ : ℝ → V → V, (∀ x, Φ 0 x = x) ∧ (∀ t ≥ 0, Measurable (Φ t) ∧ (q t).meas = (q 0).meas.map (Φ t)) ∧
      (∀ x, ∀ t ≥ 0, IntervalIntegrable (fun s => velocity (e s) (q s) p (Φ s x)) volume 0 t ∧ Φ t x = x + ∫ s in (0 : ℝ)..t, velocity (e s) (q s) p (Φ s x)) ∧
      ∀ R : ℝ, let A : Set V := {x | ‖x‖ ≤ R ∧ R⁻¹ ≤ f x ∧ f x ≤ R}
        1 / 2 ≤ (q 0).meas.real A →
        let u : ℝ := (q 0).meas.real A
        let μ : ℝ → Measure V := fun t => ((ENNReal.ofReal u)⁻¹ • (q 0).meas.restrict A).map (Φ t)
        let ent : ℝ → ℝ := fun t => -∫ x, Real.log ((μ t).rnDeriv volume x).toReal ∂μ t
        let D : ℝ → ℝ := fun t => ∫ x, divergence (velocity (e t) (q t) p) x ∂μ t
        (∀ t ≥ 0, μ t ≪ volume ∧ Integrable (fun x => Real.log ((μ t).rnDeriv volume x).toReal) (μ t) ∧ IntervalIntegrable D volume 0 t ∧
          ent t - ent 0 = ∫ s in (0 : ℝ)..t, D s) ∧
        (∀ t ≥ 0, (e t).1 * ∫ x, divergence (velocity (e t) (q t) p) x ∂(q t).meas - u * (e t).1 * D t ≤ √(1 - u) * √(∫ y, ‖y‖ ^ 4 ∂p.meas)) ∧
        ∃ B : ℝ, (∀ t ≥ 0, ent t ≤ B) ∧ ∀ T ≥ 0, IntervalIntegrable (fun t => (e t).1 * D t) volume 0 T ∧
          (∫ t in (0 : ℝ)..T, (e t).1 * D t) ≤ (e 0).1 * (B - ent 0) := by sorry
-- N040, l. 2325; N233, l. 10674
/-- **l. 2366 and 10720–10733**: the time average of the squared distance vanishes for an initial density -/
theorem average_distance {p : PTwo V} (hp : HasGaussianMoment p.meas) (e : ℝ → Coeff) (he : AntitoneOn (fun t => (e t).1) (Ici 0))
    (hlim : Tendsto (fun t => (e t).1) atTop (𝓝 0)) {q : ℝ → PTwo V} (hq : IsFlow e p q) (hd : (q 0).meas ≪ volume) :
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, dist (q t) p ^ 2) atTop (𝓝 0) := by sorry
end
end SGF.CoolText
section
open scoped ContDiff
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- Theorem 2.15, l. 2302–2311
theorem cooling {p q₀ : PTwo V} (hp : HasGaussianMoment p.meas) (hq₀ : q₀.meas ≪ volume)
    (ε : ℝ → Coeff) (hanti : AntitoneOn (fun t => (ε t).1) (Ici 0))
    (hlim : Tendsto (fun t => (ε t).1) atTop (𝓝 0)) :
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X₀ : Lp V 2 P),
      lawOf X₀ = q₀ → (∃ X : ℝ → Lp V 2 P, X 0 = X₀ ∧ IsCharacteristicCurve ε p X) ∧
      ∀ X Y : ℝ → Lp V 2 P, X 0 = X₀ → Y 0 = X₀ → IsCharacteristicCurve ε p X →
        IsCharacteristicCurve ε p Y → EqOn X Y (Ici 0)) ∧
    ∀ q, IsFlow ε p q → q 0 = q₀ → Tendsto q atTop (𝓝 p) := by sorry
-- companion of Theorem 2.13, l. 2147–2166: the distance is bounded
/-- the hypotheses of Theorem 2.13; neither `m < L` nor the density of the initial law is needed -/
theorem isBoundedUnder_dist_flow {m L : ℝ} (hm : 0 < m) (ε : Coeff) {p : PTwo V} (hp : p ∈ targetClass 2 m L) {q : ℝ → PTwo V}
    (hq : IsFlow (fun _ => ε) p q) : IsBoundedUnder (· ≤ ·) atTop fun t => dist (q t) p := by sorry
-- l. 698–701
/-- **l. 698–701**: a counterexample at the coefficient `ε` stays at distance `c` from the target as long as the coefficient is kept at `ε`, and converges to the target if the
coefficient then decreases to zero; `T` is arbitrary and `c` does not depend on it -/
theorem fixed_then_decreasing (ε : Coeff) {p q₀ : PTwo V} (hp : HasGaussianMoment p.meas) (hq : q₀.meas ≪ volume) {c : ℝ}
    (H : ∀ q, IsFlow (fun _ => ε) p q → q 0 = q₀ → ∀ t ≥ 0, c ≤ dist (q t) p) {T : ℝ} (hT : 0 ≤ T) (e : ℝ → Coeff) (he : ∀ t ∈ Icc 0 T, e t = ε)
    (hanti : AntitoneOn (fun t => (e t).1) (Ici 0)) (hlim : Tendsto (fun t => (e t).1) atTop (𝓝 0)) :
    ∀ q, IsFlow e p q → q 0 = q₀ → (∀ t ∈ Icc 0 T, c ≤ dist (q t) p) ∧ Tendsto q atTop (𝓝 p) := by sorry
end
-- l. 671–680
/-- **l. 671–680**: for fixed `m, L` the largest value of `limsup W₂(q_t, p)` over all initial densities and all targets of the class is of order `√(ε / log(1/ε))`;
the upper bound in every dimension, the lower bound for `d ≥ 3`. The distance is stated to be bounded for large times, since a real `limsup` is `0` in Lean when the
function is unbounded above; in the lower bound the `limsup` is positive, so the function is bounded there -/
theorem sup_limsup_order (d : ℕ) [NeZero d] {m L : ℝ} (hm : 0 < m) (hmL : m < L) : ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ δ < 1 ∧ ∀ ε : Coeff, ε.1 < δ →
    (∀ p ∈ targetClass (V := E d) ⊤ m L, ∀ q, IsFlow (fun _ => ε) p q → (q 0).meas ≪ volume →
      IsBoundedUnder (· ≤ ·) atTop (fun t => dist (q t) p) ∧ limsup (fun t => dist (q t) p) atTop ≤ C * √(ε.1 / Real.log (1 / ε.1))) ∧
    (3 ≤ d → ∃ p ∈ targetClass (V := E d) ⊤ m L, ∃ q, IsFlow (fun _ => ε) p q ∧ (q 0).meas ≪ volume ∧
      c * √(ε.1 / Real.log (1 / ε.1)) ≤ limsup (fun t => dist (q t) p) atTop) := by sorry
end SGF
end
namespace SGF.CancelText
section
variable {d : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the unnormalized function of l. 9900 -/
def j₀ (x : ℝ) : ℝ := Real.sinc x ^ 4 + Real.sinc (x + Real.pi / 2) ^ 4 + Real.sinc (x - Real.pi / 2) ^ 4
/-- `j`, l. 9899 -/
def j (x : ℝ) : ℝ := j₀ x / ∫ y, j₀ y
/-- the Fourier transform with the sign of l. 9907 -/
def ft (f : ℝ → ℝ) (ξ : ℝ) : ℂ := ∫ x : ℝ, Complex.exp (-(Complex.I * x * ξ)) * f x
/-- `J_a`, l. 9905 -/
def Ja (a : ℝ) (x : E d) : ℝ := (a ^ d)⁻¹ * ∏ i, j (x i / a)
end
-- N213, l. 9913
/-- **l. 9896–9905 and 9916–9928**: the kernel in one variable -/
theorem sinc_kernel : Integrable j₀ ∧ 0 < ∫ x, j₀ x ∧ ∫ x, j x = 1 ∧ (∃ c C : ℝ, 0 < c ∧ ∀ x, c * (1 + |x|) ^ (-4 : ℤ) ≤ j x ∧ j x ≤ C * (1 + |x|) ^ (-4 : ℤ)) ∧
    (∀ ξ, 4 < |ξ| → ft j ξ = 0) ∧ ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ≥0, ∃ k : ℝ → ℝ, Continuous k ∧ Integrable k ∧ (∀ ξ : ℝ, ft k ξ = ft j ξ * Real.exp (b * ξ ^ 2 / 2)) ∧
      (∀ x, ∫ z, k (x - z) ∂gaussianReal 0 b = j x) ∧ ∀ x, (1 + |x| ^ 4) * |k x| ≤ C * (1 + b) ^ 4 * Real.exp (8 * b) := by sorry
-- N213, l. 9913
/-- **l. 9905–9936, (sh:kernel)**: the product kernel -/
theorem sinc_product (d : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (a ε : ℝ), 0 < a → 0 < ε →
    (∀ x : E d, 0 < Ja a x) ∧ ∫ x : E d, Ja a x = 1 ∧ (Integrable fun x : E d => ‖x‖ ^ 2 * Ja a x) ∧ ∫ x : E d, ‖x‖ ^ 2 * Ja a x = a ^ 2 * ∫ x : E d, ‖x‖ ^ 2 * Ja 1 x ∧
      (∀ x : E d, ∫ z, Ja a (x - z) ∂multivariateGaussian 0 (ε • 1) ≤ C * (1 + ε / a ^ 2) ^ (2 * d) * Ja a x) ∧
      ∃ K : E d → ℝ, Continuous K ∧ (∀ x, ∫ z, K (x - z) ∂multivariateGaussian 0 (ε • 1) = Ja a x) ∧
        ∀ x, |K x| + ∫ z, |K (x - z)| ∂multivariateGaussian 0 (ε • 1) ≤ C * Real.exp (C * ε / a ^ 2) * Ja a x := by sorry
end SGF.CancelText
section
open scoped ContDiff
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the flow from `q₀` stays at a distance `c > 0` from `p` while the coefficient is kept at `ε`, for as long as we please, and converges to `p` if the
coefficient then decreases to zero; `c` depends neither on the time `T` nor on the later coefficients -/
def KeptThenConverges (ε : Coeff) (p q₀ : PTwo V) : Prop :=
  ∃ c : ℝ, 0 < c ∧ (∀ q, IsFlow (fun _ => ε) p q → q 0 = q₀ → ∀ t ≥ 0, c ≤ dist (q t) p) ∧
    ∀ T ≥ 0, ∀ e : ℝ → Coeff, (∀ t ∈ Icc 0 T, e t = ε) → AntitoneOn (fun t => (e t).1) (Ici 0) → Tendsto (fun t => (e t).1) atTop (𝓝 0) →
      (∃ q, IsFlow e p q ∧ q 0 = q₀) ∧
        ∀ q, IsFlow e p q → q 0 = q₀ → (∀ t ∈ Icc 0 T, c ≤ dist (q t) p) ∧ Tendsto q atTop (𝓝 p)
-- l. 698–701
/-- **l. 698–701**: every solution which stays at a distance `c > 0` at the fixed coefficient `ε` and starts from an absolutely continuous measure -/
theorem kept_of_dist (ε : Coeff) {p q₀ : PTwo V} (hp : HasGaussianMoment p.meas) (hq : q₀.meas ≪ volume) {c : ℝ} (hc : 0 < c)
    (H : ∀ q, IsFlow (fun _ => ε) p q → q 0 = q₀ → ∀ t ≥ 0, c ≤ dist (q t) p) : KeptThenConverges ε p q₀ := by sorry
-- l. 698–701
/-- **l. 698–701** for the counterexamples of Theorem 2.14: one target, a subsequence of the prescribed coefficients, and all absolutely continuous initial measures
in a ball which may depend on `j` -/
theorem single_kept {d : ℕ} (hd : 3 ≤ d) (Λ : ℝ) :
    (∀ k : ℕ, 2 ≤ k → ∃ c > 0, ∀ m L : ℝ, 0 < m → m < L → L / m = Λ → ∀ ε : ℕ → Coeff, Tendsto (fun j => (ε j).1) atTop (𝓝 0) →
      ∃ p ∈ targetClass (V := E d) k m L, ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j, 0 < c * sharpRate m (ε (σ j)).1 ∧ ∃ B : Set (PTwo (E d)), IsGoodBall B ∧
        (∀ q, IsFlow (fun _ => ε (σ j)) p q → q 0 ∈ B → ∀ t ≥ 0, c * sharpRate m (ε (σ j)).1 ≤ W1 (q t) p) ∧
        ∀ q₀ ∈ B, q₀.meas ≪ volume → KeptThenConverges (ε (σ j)) p q₀) ∧
    ∀ m L : ℝ, 0 < m → m < L → ∀ ε : ℕ → Coeff, Tendsto (fun j => (ε j).1) atTop (𝓝 0) →
      ∀ om : ℝ → ℝ, (∀ e > 0, 0 < om e) → Tendsto om (𝓝[>] 0) (𝓝 0) →
      ∃ p ∈ targetClass (V := E d) ⊤ m L, ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j, 0 < om (ε (σ j)).1 * sharpRate m (ε (σ j)).1 ∧
        ∃ B : Set (PTwo (E d)), IsGoodBall B ∧
        (∀ q, IsFlow (fun _ => ε (σ j)) p q → q 0 ∈ B → ∀ t ≥ 0, om (ε (σ j)).1 * sharpRate m (ε (σ j)).1 ≤ W1 (q t) p) ∧
        ∀ q₀ ∈ B, q₀.meas ≪ volume → KeptThenConverges (ε (σ j)) p q₀ := by sorry
end SGF
namespace SGF.MeshText
-- N216, l. 10044
/-- **l. 9985–9987 and 10031–10032**: `1 - α² = ελα` has one solution in `(0,1)`, and it is at least `α₀` for small `ε` -/
theorem alpha_near_one {lam α₀ : ℝ} (hlam : 0 < lam) (h0 : α₀ < 1) : (∀ e : ℝ, 0 < e → ∃! α : ℝ, 0 < α ∧ α < 1 ∧ 1 - α ^ 2 = e * lam * α) ∧
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e α : ℝ, 0 < e → e < e₀ → 0 < α → α < 1 → 1 - α ^ 2 = e * lam * α → α₀ ≤ α := by sorry
section
variable {d N : ℕ}
-- N216, l. 10044
/-- **l. 10025–10042**: the constants can be chosen before `ε` and `v`, and for `α ≥ α₀` the frequencies of the bracket have length at most `u_*/a` -/
theorem exists_constants {n₀ Mg : ℝ} {J : ℕ} (hn : 0 ≤ n₀) (hM : n₀ < Mg) : ∃ α₀ δ θ₀ θ₁ θ₂ B L₁ b : ℝ, √(n₀ / Mg) < α₀ ∧ α₀ < 1 ∧ 0 < δ ∧
    √n₀ / α₀ + δ < θ₀ ∧ θ₀ < θ₁ ∧ θ₁ < θ₂ ∧ θ₂ < √Mg ∧ J + 2 < B ∧ J + 2 < L₁ ∧ 0 < b ∧ (B + 2 * L₁) * b < (θ₀ ^ 2 - (√n₀ / α₀ + δ) ^ 2) / 2 ∧
    (J + 2 * L₁ + 1) * b < δ ^ 2 / 16 ∧ ∀ a α : ℝ, 0 < a → α₀ ≤ α → ∀ ξ l : E d, ‖ξ‖ ≤ δ / a → ‖l‖ ^ 2 ≤ n₀ →
      ‖ξ + (α * a)⁻¹ • l‖ ≤ (√n₀ / α₀ + δ) / a := by sorry
end
-- N218, l. 10116
/-- **l. 10177–10185**: the elementary inequalities for `|h| ≥ τ/2`; `x` is the distance to the box -/
theorem exterior_inequalities {τ h x s r : ℝ} (hτ : 0 < τ) (hh : τ / 2 ≤ h) (hs : 0 ≤ s) (hr : 0 ≤ r) (h1 : 2 * r + s ≤ τ / 4) (hx0 : 0 ≤ x)
    (hx : x ≤ max (h - τ + 2 * r) 0) : x + s ≤ h - τ / 4 ∧ -h ^ 2 + (x + s) ^ 2 ≤ -(τ * h / 2) + τ ^ 2 / 16 ∧
      -(τ * h / 2) + τ ^ 2 / 16 ≤ -(3 / 8 * τ * h) ∧ (1 ≤ τ → τ ^ 2 / 4 + h / 2 ≤ τ * h) := by sorry
end SGF.MeshText
end

end

end
