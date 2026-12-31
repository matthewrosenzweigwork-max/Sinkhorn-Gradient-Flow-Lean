module

public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Stability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry
public import Mathlib

/-!
# Convergence of the Sinkhorn gradient flow to Gaussian targets, part 1 of 2

Statements from M. Rosenzweig, *Convergence and nonconvergence of the Wasserstein gradient flow of the Sinkhorn
divergence*, manuscript dated December 26, 2026. Theorem 2.3: For a nondegenerate Gaussian target the flow converges
in W_2 from every absolutely continuous initial law of finite second moment; for finite relative entropy the time
integral of the divergence is bounded, and the uniform rate in W_2 is of order (1+log t)^(-1/2), which is sharp for
the standard Gaussian. Proposition 2.4: For suitable product densities with factors of variance one and curvature
between m < 1 and L > 1, paired with the standard Gaussian in high dimension d as initial law or as target, the total
variation distance between the flow and its target stays exponentially close to one up to time exp(c d^(1/3)).
Proposition 4.1: For a Gaussian target the Sinkhorn divergence is bounded by an explicit combination of the
conditional variance defects. Remark 4.2: The W_2 distance of the flow to a Gaussian target may increase initially.
Lemma 4.3: A quantitative stability estimate: W_2^2(q,p) is bounded by C/R^2 + C exp(C R^2) sqrt(S_eps(q,p)) for laws
with a common Gaussian moment.

It also states 60 further claims of the text, the proofs and the appendices (l. 634 to 5070 of the manuscript), for
example: a stationary measure s and p have the same mean; W_2^2(q_t,q_0) <= t S_eps(q_0,p) by dissipation; relative
entropy of the cross rows; integrated identity for eps(H(q_T)-H(q_0)); oscillatory perturbation v P v of the self
plan.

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
/-- divergence of a vector field -/
def divergence (F : V → V) (x : V) : ℝ := LinearMap.trace ℝ V (fderiv ℝ F x).toLinearMap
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
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `K(x,y) = e^{-|x-y|²/(2ε)}` as an extended nonnegative number -/
def gaussK (ε : Coeff) (x y : V) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (2 * ε.1)))
end SGF
end
section
open InformationTheory
open scoped Gradient MatrixOrder
namespace SGF
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
-- N086, l. 4061
attribute [-instance] SGF.fact12 in
/-- The inequality at l. 4061: diagonal covariance `diag b`. -/
theorem klDiv_withDensity_multivariateGaussian_diagonal_le (m : EuclideanSpace ℝ ι) {b : ι → ℝ}
    (hb : ∀ i, 0 < b i) {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 1 f) (hpos : ∀ x, 0 < f x)
    (hint : ∫ x, f x ∂multivariateGaussian m (Matrix.diagonal b) = 1) :
    klDiv ((multivariateGaussian m (Matrix.diagonal b)).withDensity fun x => ENNReal.ofReal (f x))
        (multivariateGaussian m (Matrix.diagonal b)) ≤
      ENNReal.ofReal (1 / 2) * ∑ i, ENNReal.ofReal (b i) * ∫⁻ x, ENNReal.ofReal
          (fderiv ℝ (fun y => Real.log (f y)) x (EuclideanSpace.single i 1) ^ 2)
        ∂(multivariateGaussian m (Matrix.diagonal b)).withDensity
          fun x => ENNReal.ofReal (f x) := by sorry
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
-- Lemma 4.3, l. 4483–4490
theorem fourier_inverse (d : ℕ) (ε : Coeff) (b B : ℝ) (hb : 0 < b) : ∃ C : ℝ, ∀ q p : PTwo (E d),
    ∫⁻ x, ENNReal.ofReal (Real.exp (b * ‖x‖ ^ 2)) ∂(q.meas + p.meas) ≤ ENNReal.ofReal B → ∀ R ≥ 1,
    dist q p ^ 2 ≤ C / R ^ 2 + C * Real.exp (C * R ^ 2) * √(sinkhornDiv ε q p) := by sorry
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N079, l. 3900
/-- the smoothed midpoint `Z = (X + X' + √ε G)/2` on self plan times standard Gaussian -/
def smoothMidpoint (ε : Coeff) (z : (V × V) × V) : V := (2⁻¹ : ℝ) • (z.1.1 + z.1.2 + √ε.1 • z.2)
-- N080, l. 3909
/-- `D_{s,i}` in direction `e` with correlation `ρ` -/
def selfDefect (ε : Coeff) (q : PTwo V) (e : V) (ρ : ℝ) : ℝ :=
  let P := (optimalPlan ε q q).prod (stdGaussian V)
  ρ⁻¹ * ∫ z, ((1 + ρ) * (P[fun z => ⟪z.1.1, e⟫ | MeasurableSpace.comap (smoothMidpoint ε) inferInstance]) z
    - 2 * ρ * ⟪smoothMidpoint ε z, e⟫) ^ 2 ∂P
-- N080, l. 3909
/-- `D_{c,i}` in direction `e`, with the correction `ε ψ / 2` for a non-Gaussian target -/
def crossDefect (ε : Coeff) (q p : PTwo V) (e : V) (ρ : ℝ) (ψ : V → V) : ℝ :=
  let P := optimalPlan ε q p
  ∫ z, (ρ * ⟪z.2, e⟫ - (P[fun z => ⟪z.1, e⟫ | MeasurableSpace.comap Prod.snd inferInstance]) z
    + ε.1 / 2 * ⟪ψ z.2, e⟫) ^ 2 ∂P
-- N080, l. 3909
/-- `𝒟(q)`: the sum of both squares over an orthonormal basis of axes -/
def defect {ι : Type} [Fintype ι] (ε : Coeff) (q p : PTwo V) (e : OrthonormalBasis ι ℝ V) (ρ : ι → ℝ)
    (ψ : V → V) : ℝ := ∑ i, (selfDefect ε q (e i) (ρ i) + crossDefect ε q p (e i) (ρ i) ψ)
-- N076, l. 3834
/-- `β_i (1-ρ_i²) = ε ρ_i`, `0 < ρ_i < 1` -/
def IsCorrelation (ε : Coeff) (β ρ : ℝ) : Prop := 0 < ρ ∧ ρ < 1 ∧ β * (1 - ρ ^ 2) = ε.1 * ρ
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q ν p s : PTwo V}
-- N019, l. 1094
/-- **(trace)**: at a stationary measure the mean divergence is the difference of the total variances -/
theorem IsStationary.integral_divergence_eq (hp : HasGaussianMoment p.meas) (hs : IsStationary ε s p) :
    ε.1 * ∫ x, divergence (velocity ε s p) x ∂s.meas = totalVar p - totalVar s := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p s : PTwo V} {q : ℝ → PTwo V} {m : ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N068, l. 3346; N157, l. 8144
/-- the set `Ω` of `W₂` limits of `q_t` as `t → ∞` (line 3346) -/
def limitSet (q : ℝ → PTwo V) : Set (PTwo V) :=
  {s | ∃ τ : ℕ → ℝ, Tendsto τ atTop atTop ∧ Tendsto (fun j => q (τ j)) atTop (𝓝 s)}
-- N021, l. 1132; N068, l. 3346
/-- **limits of maximal total variance belong to `𝒲_ε(p)`** for initial data having a density (lines 1136, 3354) -/
theorem IsFlow.mem_stationaryAbove_of_maximal (hm : 0 < m) (hp : IsStronglyLogConcave m p)
    (hq : IsFlow (fun _ => ε) p q) (hac : (q 0).meas ≪ volume) (hs : s ∈ limitSet q)
    (hmax : ∀ s' ∈ limitSet q, totalVar s' ≤ totalVar s) : s ∈ stationaryAbove ε p := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m : ℝ} {p s : PTwo V} {ε : Coeff} {Ω : Type*} [MeasurableSpace Ω]
-- N018, l. 1091
/-- **a stationary measure has the mean of the target** (lines 1091, 3186) -/
theorem IsStationary.integral_id_eq (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hs : IsStationary ε s p) :
    ∫ x, x ∂s.meas = ∫ y, y ∂p.meas := by sorry
end
end SGF
end
section
open InformationTheory
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q p : PTwo V} {θ ζ : V → ℝ}
-- N077, l. 3847
/-- **(optimality)** and its consequence `π_* = π_{q,p}`, with the hypotheses of the text: `π_*` is a
coupling with density `e^{(x·y - θ(x) - ζ(y))/ε}` and `θ ∈ L¹(q)`, `ζ ∈ L¹(p)`. The two relative entropies
are infinite together; the identity is between real numbers when they are finite. -/
theorem optimality {πs : Measure (V × V)} (hπs : IsCoupling πs q.meas p.meas)
    (hd : πs = (q.meas.prod p.meas).withDensity fun z =>
      ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - θ z.1 - ζ z.2) / ε.1)))
    (hθ : Integrable θ q.meas) (hζ : Integrable ζ p.meas) :
    (∀ π, IsCoupling π q.meas p.meas →
      (klDiv π (q.meas.prod p.meas) = ⊤ ↔ klDiv π πs = ⊤) ∧
      (klDiv π (q.meas.prod p.meas) ≠ ⊤ →
        ∫ z, ⟪z.1, z.2⟫ ∂π - ε.1 * (klDiv π (q.meas.prod p.meas)).toReal =
          ∫ x, θ x ∂q.meas + ∫ y, ζ y ∂p.meas - ε.1 * (klDiv π πs).toReal)) ∧
    πs = optimalPlan ε q p := by sorry
end SGF
end
namespace SGF
section
variable {d : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the exponent of the density on one axis -/
def lineExponent (b s x y : ℝ) : ℝ :=
  (2 * s * x * y - s ^ 2 * x ^ 2 - s ^ 2 * y ^ 2) / (2 * b * (1 - s ^ 2)) - Real.log (1 - s ^ 2) / 2
/-- the point with coordinates `s_i x_i` -/
def scalePoint (s : Fin d → ℝ) (x : E d) : E d := WithLp.toLp 2 fun i => s i * x i
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `a = ρ + ρ⁻¹` -/
def aCoeff (ρ : ℝ) : ℝ := ρ + ρ⁻¹
/-- `P(x,·) = N(Γx, εΓ)` with `Γ = diag ρ` -/
def gaussRow (ε : Coeff) (ρ : Fin d → ℝ) (x : E d) : Measure (E d) :=
  multivariateGaussian (scalePoint ρ x) (Matrix.diagonal fun i => ε.1 * ρ i)
/-- `f_γ(x) = x·Γx/2 + (ε/4) ∑ log(1 - ρ_i²)` -/
def gaussPot (ε : Coeff) (ρ : Fin d → ℝ) (x : E d) : ℝ :=
  (∑ i, ρ i * x i ^ 2) / 2 + ε.1 / 4 * ∑ i, Real.log (1 - ρ i ^ 2)
-- N076, l. 3834
/-- (rho) determines `ρ` -/
theorem existsUnique_isCorrelation (ε : Coeff) {b : ℝ} (hb : 0 < b) : ∃! r, IsCorrelation ε b r := by sorry
variable {ε : Coeff} {β ρ : Fin d → ℝ}
-- N078, l. 3869
/-- **(gausskernel)**: the density of `P(x,·)` with respect to `γ` -/
theorem gausskernel (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) (x : E d) :
    gaussRow ε ρ x = (multivariateGaussian 0 (Matrix.diagonal β)).withDensity fun y =>
      ENNReal.ofReal (Real.exp ((⟪x, y⟫ - gaussPot ε ρ x - gaussPot ε ρ y) / ε.1)) := by sorry
/-- `P` as a Markov kernel -/
def gaussRowKernel (ε : Coeff) (ρ : Fin d → ℝ) : Kernel (E d) (E d) :=
  ⟨gaussRow ε ρ, by
    have h : Measurable fun x : E d => (scalePoint ρ x, Matrix.diagonal fun i => ε.1 * ρ i) := by
      unfold scalePoint; fun_prop
    exact measurable_multivariateGaussian.comp h⟩
section
variable {γ : PTwo (E d)}
-- N078, l. 3869
/-- `π_{γ,γ} = γ(dx) P(x,dy)` -/
theorem optimalPlan_gaussian (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) : optimalPlan ε γ γ = γ.meas ⊗ₘ gaussRowKernel ε ρ := by sorry
end
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q : PTwo V}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the law of `((X, X'), G)`: the self plan times an independent standard Gaussian -/
def midSpace (ε : Coeff) (q : PTwo V) : Measure ((V × V) × V) := (optimalPlan ε q q).prod (stdGaussian V)
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {q : PTwo V}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N079, l. 3900
/-- `w_e(Z) = E[⟨X,e⟩ | Z]` -/
def midMean (ε : Coeff) (q : PTwo V) (e : V) : (V × V) × V → ℝ :=
  (midSpace ε q)[fun w => ⟪w.1.1, e⟫ | MeasurableSpace.comap (smoothMidpoint ε) inferInstance]
end
end SGF
section
open scoped ContDiff
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q p : PTwo V} {f g : V → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `ζ(y) = ε log L(y)`, `L(y) = ∫ e^{(x·y - θ(x))/ε} dq(x)` -/
def rightPot (ε : Coeff) (q : PTwo V) (f : V → ℝ) (y : V) : ℝ :=
  ε.1 * Real.log (∫ x, Real.exp ((⟪y, x⟫ - f x) / ε.1) ∂q.meas)
end
section
variable {d : ℕ} {ε : Coeff} {β : Fin d → ℝ} {γ : PTwo (E d)}
-- N083, l. 4005
/-- **(gibp)**: `E X_i² - E g_i(Y)² = ε ∫ ∂_i g_i dγ = (ε/β_i) ∫ y_i g_i(y) dγ(y) = (ε/β_i) E[X_i Y_i]` -/
theorem gibp (hβ : ∀ i, 0 < β i) (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β)) (q : PTwo (E d))
    (i : Fin d) :
    ∫ x, x i ^ 2 ∂q.meas - ∫ y, condMean ε γ q y i ^ 2 ∂γ.meas =
      ε.1 * ∫ y, fderiv ℝ (condMean ε γ q) y (EuclideanSpace.basisFun (Fin d) ℝ i) i ∂γ.meas ∧
    ε.1 * ∫ y, fderiv ℝ (condMean ε γ q) y (EuclideanSpace.basisFun (Fin d) ℝ i) i ∂γ.meas =
      ε.1 / β i * ∫ y, y i * condMean ε γ q y i ∂γ.meas ∧
    ε.1 / β i * ∫ y, y i * condMean ε γ q y i ∂γ.meas =
      ε.1 / β i * ∫ z, z.1 i * z.2 i ∂optimalPlan ε q γ := by sorry
-- N023, l. 1190
/-- **the first identity of Proposition 4.1** -/
theorem selfDefect_add_crossDefect (hβ : ∀ i, 0 < β i) (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (q : PTwo (E d)) (i : Fin d) {r : ℝ} (hr : IsCorrelation ε (β i) r) :
    selfDefect ε q (EuclideanSpace.basisFun (Fin d) ℝ i) r +
      crossDefect ε q γ (EuclideanSpace.basisFun (Fin d) ℝ i) r 0 =
      β i - ∫ x, x i ^ 2 ∂q.meas - (r + r⁻¹) * ∫ x, x i * velocity ε q γ x i ∂q.meas := by sorry
end
end SGF
end
section
open InformationTheory
namespace SGF
variable {d : ℕ} {ε : Coeff} {β ρ : Fin d → ℝ} {γ : PTwo (E d)}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N084, l. 4047
/-- the identity for every coupling (lines 4036-4043); the two relative entropies are infinite together -/
theorem klDiv_coupling_eq (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) {q r : PTwo (E d)} (hr : klDiv r.meas γ.meas ≠ ⊤)
    {π : Measure (E d × E d)} (hπ : IsCoupling π q.meas r.meas) :
    (klDiv π (q.meas ⊗ₘ gaussRowKernel ε ρ) = ⊤ ↔ klDiv π (q.meas.prod r.meas) = ⊤) ∧
    (klDiv π (q.meas.prod r.meas) ≠ ⊤ → ε.1 * (klDiv π (q.meas ⊗ₘ gaussRowKernel ε ρ)).toReal =
      ε.1 * (klDiv π (q.meas.prod r.meas)).toReal + ε.1 * (klDiv r.meas γ.meas).toReal -
        ∫ z, ⟪z.1, z.2⟫ ∂π + (∫ x, gaussPot ε ρ x ∂q.meas + ∫ y, gaussPot ε ρ y ∂r.meas)) := by sorry
/-- `ℓ_q = (1/ε) ∫ (f_q - f_γ) dq`, written with `A(q,q) = 2 ∫ f_q dq` -/
def selfExcess (ε : Coeff) (ρ : Fin d → ℝ) (q : PTwo (E d)) : ℝ :=
  ε.1⁻¹ * (payoff ε q q / 2 - ∫ x, gaussPot ε ρ x ∂q.meas)
-- N085, l. 4053
theorem selfExcess_eq {q : PTwo (E d)} {f : E d → ℝ} (h : IsDualPair ε q q f f) :
    selfExcess ε ρ q = 1 / ε.1 * ∫ x, (f x - gaussPot ε ρ x) ∂q.meas := by sorry
end SGF
end
section
open InformationTheory
open scoped ContDiff
namespace SGF
variable {d : ℕ} {ε : Coeff} {β ρ : Fin d → ℝ} {γ : PTwo (E d)}
section
variable {q : PTwo (E d)} {f g : E d → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the density of the row at `x` with respect to `P(x,·)` -/
def rowRatio (ε : Coeff) (ρ : Fin d → ℝ) (q : PTwo (E d)) (f : E d → ℝ) (x y : E d) : ℝ :=
  Real.exp ((gaussPot ε ρ x + gaussPot ε ρ y - f x - rightPot ε q f y) / ε.1)
-- N087, l. 4078
/-- for almost every `x`, `π_{q,γ}(·|x) = h_x P(x,·)` -/
theorem rowLaw_eq_rowRatio (h : IsDualPair ε q γ f g) (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) (hm : Measurable (rightPot ε q f)) :
    ∀ᵐ x ∂q.meas, rowLaw ε γ g x = (gaussRow ε ρ x).withDensity fun y => ENNReal.ofReal (rowRatio ε ρ q f x y) := by sorry
-- N087, l. 4078
/-- **(cross-score)**: `ε ∂_{y_i} log (dπ_{q,γ}(·|x)/dP(x,·))(y) = ρ_i y_i - g_i(y)` -/
theorem cross_score (h : IsDualPair ε q γ f g) (hp : (volume : Measure (E d)) ≪ γ.meas) (x y : E d) (i : Fin d) :
    ε.1 * fderiv ℝ (fun y => Real.log (rowRatio ε ρ q f x y)) y (EuclideanSpace.single i 1) =
      ρ i * y i - condMean ε γ q y i := by sorry
end
end SGF
end
namespace SGF
variable {d : ℕ} {ε : Coeff} {β ρ : Fin d → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- (midscale): `M_i = 2 √ρ_i Z_i / (1 + ρ_i)` -/
def midScale (ρ : Fin d → ℝ) (z : E d) : E d := scalePoint (fun i => 2 * √(ρ i) / (1 + ρ i)) z
-- N079, l. 3900
/-- `M` as a function on the space of `((X, X'), G)` -/
def midM (ε : Coeff) (ρ : Fin d → ℝ) (w : (E d × E d) × E d) : E d := midScale ρ (smoothMidpoint ε w)
end SGF
section
open scoped ContDiff
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- Proposition 4.1, l. 3922–3935; N023, l. 1190
theorem gaussian_comparison {d : ℕ} [NeZero d] (ε : Coeff) {β ρ : Fin d → ℝ} (hβ : ∀ i, 0 < β i)
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) {γ : PTwo (E d)}
    (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β)) (q : PTwo (E d)) :
    let e := EuclideanSpace.basisFun (Fin d) ℝ
    let Ds i := selfDefect ε q (e i) (ρ i)
    let Dc i := crossDefect ε q γ (e i) (ρ i) 0
    (∀ i, Ds i + Dc i = β i - ∫ x, x i ^ 2 ∂q.meas -
      (ρ i + (ρ i)⁻¹) * ∫ x, x i * velocity ε q γ x i ∂q.meas) ∧
    0 ≤ sinkhornDiv ε q γ ∧
    sinkhornDiv ε q γ ≤ ∑ i, (β i / ε.1 * Ds i + ρ i / 2 * Dc i) ∧
    ∀ βs, IsGreatest (range β) βs →
      ∑ i, (β i / ε.1 * Ds i + ρ i / 2 * Dc i) ≤ βs / ε.1 * defect ε q γ e ρ 0 := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {p : PTwo V}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `log q(x)`, the logarithm of the density of `q` -/
def logDensity (q : Measure V) (x : V) : ℝ := Real.log (q.rnDeriv volume x).toReal
/-- `H(q) = ∫ q(x) log q(x) dx`, the negative of the differential entropy (line 4344) -/
def negEntropy (q : Measure V) : ℝ := ∫ x, (q.rnDeriv volume x).toReal * logDensity q x
-- N094, l. 4362
/-- **(ent-flow)** for an initial law with integrable logarithm of the density. Here `Φ_t` is the characteristic map -/
theorem IsFlow.entropy {ε : ℝ → Coeff} (hε : Continuous ε) (hp : HasGaussianMoment p.meas) {q : ℝ → PTwo V}
    (hq : IsFlow ε p q) (h0 : (q 0).meas ≪ volume) (hL : Integrable (logDensity (q 0).meas) (q 0).meas)
    {Φ : ℝ → V → V} (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ t ≥ 0, ∀ x, HasDerivWithinAt (fun s => Φ s x) (velocity (ε t) (q t) p (Φ t x)) (Ici 0) t)
    {T : ℝ} (hT : 0 ≤ T) :
    (∀ᵐ x ∂(q 0).meas, logDensity (q T).meas (Φ T x) = logDensity (q 0).meas x -
      ∫ t in (0 : ℝ)..T, divergence (velocity (ε t) (q t) p) (Φ t x)) ∧
    Integrable (logDensity (q T).meas) (q T).meas ∧
    IntervalIntegrable (fun t => ∫ x, divergence (velocity (ε t) (q t) p) x ∂(q t).meas) volume 0 T ∧
    negEntropy (q T).meas - negEntropy (q 0).meas =
      -∫ t in (0 : ℝ)..T, ∫ x, divergence (velocity (ε t) (q t) p) x ∂(q t).meas := by sorry
end
section
variable {d : ℕ} {b : E d} {S : Matrix (Fin d) (Fin d) ℝ} {γ q : PTwo (E d)}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the logarithm of the density of `N(b,S)` -/
def gaussLog (b : E d) (S : Matrix (Fin d) (Fin d) ℝ) (x : E d) : ℝ :=
  Real.log ((2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) -
    ⟪x - b, S⁻¹.toEuclideanLin (x - b)⟫ / 2
-- N094, l. 4362
/-- **(ent-flow)** (line 4362): along a flow whose initial law has finite relative entropy to a nondegenerate Gaussian
law, the logarithm of the density changes along the characteristics `Φ_t` by the integrated divergence, the entropy
stays finite, and `H(q_T) - H(q_0) = -∫₀ᵀ ∫ div V_t dq_t dt`. -/
theorem entropy_flow {ε : ℝ → Coeff} (hε : Continuous ε) {p : PTwo (E d)} (hp : HasGaussianMoment p.meas)
    {q : ℝ → PTwo (E d)} (hq : IsFlow ε p q) (hS : S.PosDef) (hγ : γ.meas = multivariateGaussian b S)
    (hKL : InformationTheory.klDiv (q 0).meas γ.meas ≠ ⊤) {Φ : ℝ → E d → E d} (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ t ≥ 0, ∀ x, HasDerivWithinAt (fun s => Φ s x) (velocity (ε t) (q t) p (Φ t x)) (Ici 0) t)
    {T : ℝ} (hT : 0 ≤ T) :
    (∀ᵐ x ∂(q 0).meas, logDensity (q T).meas (Φ T x) = logDensity (q 0).meas x -
      ∫ t in (0 : ℝ)..T, divergence (velocity (ε t) (q t) p) (Φ t x)) ∧
    (Integrable (logDensity (q 0).meas) (q 0).meas ∧ Integrable (logDensity (q T).meas) (q T).meas) ∧
    InformationTheory.klDiv (q T).meas γ.meas ≠ ⊤ ∧
    IntervalIntegrable (fun t => ∫ x, divergence (velocity (ε t) (q t) p) x ∂(q t).meas) volume 0 T ∧
    negEntropy (q T).meas - negEntropy (q 0).meas =
      -∫ t in (0 : ℝ)..T, ∫ x, divergence (velocity (ε t) (q t) p) x ∂(q t).meas := by sorry
end
end SGF
end
section
open InformationTheory
open scoped ContDiff
namespace SGF
variable {d : ℕ} {ε : Coeff} {β ρ : Fin d → ℝ} {γ : PTwo (E d)}
-- N079, l. 3900
theorem isGaussian_optimalPlan (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) : IsGaussian (optimalPlan ε γ γ) ∧
      IsGaussian ((midSpace ε γ).map fun w => (w.1.1, smoothMidpoint ε w)) := by sorry
end SGF
end
section
open scoped ContDiff
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- Remark 4.2, l. 4218–4324
theorem distance_may_increase (ε : Coeff) {γ : PTwo ℝ} (hγ : γ.meas = gaussianReal 0 1) :
    ∃ q₀ : PTwo ℝ, HasAnalyticDensity q₀.meas ∧ ∀ q, IsFlow (fun _ => ε) γ q → q 0 = q₀ →
      ∃ c > 0, HasDerivWithinAt (fun t => dist (q t) γ ^ 2 / 2) c (Ici 0) 0 := by sorry
end SGF
end
namespace SGF
section
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {q : ℝ → PTwo V}
-- N095, l. 4375
theorem IsFlow.divergence_eq_deriv_payoff (hp : HasGaussianMoment p.meas) (hq : IsFlow (fun _ => ε) p q) {t : ℝ}
    (ht : 0 ≤ t) :
    ε.1 * ∫ x, divergence (velocity ε (q t) p) x ∂(q t).meas = ∫ y, ‖y‖ ^ 2 ∂p.meas - ∫ x, ‖x‖ ^ 2 ∂(q t).meas -
      ∫ x, ⟪condMean ε (q t) p x + condMean ε (q t) (q t) x, velocity ε (q t) p x⟫ ∂(q t).meas ∧
    HasDerivWithinAt (fun s => payoff ε (q s) p + payoff ε (q s) (q s) / 2)
      (∫ x, ⟪condMean ε (q t) p x + condMean ε (q t) (q t) x, velocity ε (q t) p x⟫ ∂(q t).meas) (Ici 0) t := by sorry
end
variable {d : ℕ} {ε : Coeff} {β ρ : Fin d → ℝ} {γ : PTwo (E d)}
-- N093, l. 4330
theorem IsFlow.hasDerivWithinAt_weighted_moment (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) {q : ℝ → PTwo (E d)} (hq : IsFlow (fun _ => ε) γ q) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => 2⁻¹ * ∑ i, aCoeff (ρ i) * ∫ x, x i ^ 2 ∂(q s).meas)
      (∑ i, β i - ∫ x, ‖x‖ ^ 2 ∂(q t).meas - defect ε (q t) γ (EuclideanSpace.basisFun (Fin d) ℝ) ρ 0) (Ici 0) t := by sorry
-- N096, l. 4380
theorem IsFlow.entropy_second_moments {b : E d} {S : Matrix (Fin d) (Fin d) ℝ} {p : PTwo (E d)}
    (hp : HasGaussianMoment p.meas) {q : ℝ → PTwo (E d)} (hq : IsFlow (fun _ => ε) p q) (hS : S.PosDef)
    (hγ : γ.meas = multivariateGaussian b S) (hKL : InformationTheory.klDiv (q 0).meas γ.meas ≠ ⊤) {T : ℝ} (hT : 0 ≤ T) :
    ε.1 * (negEntropy (q T).meas - negEntropy (q 0).meas) =
      (∫ t in (0 : ℝ)..T, (∫ x, ‖x‖ ^ 2 ∂(q t).meas - ∫ y, ‖y‖ ^ 2 ∂p.meas)) +
        ((payoff ε (q T) p + payoff ε (q T) (q T) / 2) - (payoff ε (q 0) p + payoff ε (q 0) (q 0) / 2)) := by sorry
end
section
variable {d : ℕ} {ε : Coeff} {β ρ : Fin d → ℝ} {γ : PTwo (E d)}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N097, l. 4390
/-- the entropy functional of N097, l. 4389–4393: `ε ∫ q log q + ½ ∑ a(ρ_i) ∫ x_i² dq - A(q,γ) - ½ A(q,q)`, where `A` is the payoff -/
def entFunctional (ε : Coeff) (ρ : Fin d → ℝ) (γ q : PTwo (E d)) : ℝ :=
  ε.1 * negEntropy q.meas + 2⁻¹ * ∑ i, aCoeff (ρ i) * ∫ x, x i ^ 2 ∂q.meas - payoff ε q γ - payoff ε q q / 2
-- N098, l. 4399
theorem IsFlow.integral_defect (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) {q : ℝ → PTwo (E d)} (hq : IsFlow (fun _ => ε) γ q)
    (hKL : InformationTheory.klDiv (q 0).meas γ.meas ≠ ⊤) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t => defect ε (q t) γ (EuclideanSpace.basisFun (Fin d) ℝ) ρ 0) volume 0 T ∧
    ∫ t in (0 : ℝ)..T, defect ε (q t) γ (EuclideanSpace.basisFun (Fin d) ℝ) ρ 0 =
      (∫ t in (0 : ℝ)..T, (∑ i, β i - ∫ x, ‖x‖ ^ 2 ∂(q t).meas)) -
        2⁻¹ * ∑ i, aCoeff (ρ i) * (∫ x, x i ^ 2 ∂(q T).meas - ∫ x, x i ^ 2 ∂(q 0).meas) ∧
    ∫ t in (0 : ℝ)..T, defect ε (q t) γ (EuclideanSpace.basisFun (Fin d) ℝ) ρ 0 =
      entFunctional ε ρ γ (q 0) - entFunctional ε ρ γ (q T) := by sorry
-- N099, l. 4404
theorem entFunctional_coercive (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) {βs ρs : ℝ} (hβs : IsGreatest (range β) βs) (hρs : IsGreatest (range ρ) ρs)
    {q : PTwo (E d)} (hKL : InformationTheory.klDiv q.meas γ.meas ≠ ⊤) :
    ε.1 / 2 * (InformationTheory.klDiv q.meas γ.meas).toReal ≤ entFunctional ε ρ γ q - entFunctional ε ρ γ γ ∧
    entFunctional ε ρ γ q - entFunctional ε ρ γ γ ≤
      (ε.1 + ρs * βs) * (InformationTheory.klDiv q.meas γ.meas).toReal := by sorry
end
end SGF
section
open scoped ContDiff
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Ω : Type*} [MeasurableSpace Ω] {p : PTwo V} {ε : Coeff}
-- N024, l. 1297; N104, l. 4610
/-- **(travel)** -/
theorem IsFlow.dist_sq_le {q : ℝ → PTwo V} (hq : IsFlow (fun _ => ε) p q) {t : ℝ} (ht : 0 ≤ t) :
    dist (q t) (q 0) ^ 2 ≤ t * (sinkhornDiv ε (q 0) p - sinkhornDiv ε (q t) p) ∧
      t * (sinkhornDiv ε (q 0) p - sinkhornDiv ε (q t) p) ≤ t * sinkhornDiv ε (q 0) p := by sorry
end
section
variable {d : ℕ} {ε : Coeff} {γ : PTwo (E d)}
-- N022, l. 1142
/-- **(s2:compare)**: the energy of a stationary measure is at most the missing variance -/
theorem IsStationary.sinkhornDiv_gaussian_le [NeZero d] {b : E d} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (hγ : γ.meas = multivariateGaussian b S) {s : PTwo (E d)} (hs : IsStationary ε s γ) {β : ℝ}
    (hβ : IsGreatest (spectrum ℝ S) β) :
    0 ≤ sinkhornDiv ε s γ ∧ sinkhornDiv ε s γ ≤ β / ε.1 * (totalVar γ - totalVar s) := by sorry
-- N022, l. 1142
/-- the class `𝒲_ε(γ)` of a Gaussian target contains only the target -/
theorem stationaryAbove_gaussian [NeZero d] {b : E d} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (hγ : γ.meas = multivariateGaussian b S) : stationaryAbove ε γ = {γ} := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {d : ℕ} [NeZero d] {γ : PTwo (E d)}
-- N103, l. 4571
/-- **the third part of Theorem 2.3** -/
theorem gaussian_rate_upper {b : E d} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (hγ : γ.meas = multivariateGaussian b S) (ε : Coeff) (M : ℝ) :
    ∃ C : ℝ, ∀ q, IsFlow (fun _ => ε) γ q → InformationTheory.klDiv (q 0).meas γ.meas ≤ ENNReal.ofReal M →
      ∀ t ≥ 2, dist (q t) γ ≤ C / √(1 + Real.log t) := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- Theorem 2.3, l. 1051–1078; N103, l. 4571
theorem gaussian_convergence {d : ℕ} [NeZero d] (ε : Coeff) (b : E d) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) {γ : PTwo (E d)} (hγ : γ.meas = multivariateGaussian b S) :
    (∀ q, IsFlow (fun _ => ε) γ q → (q 0).meas ≪ volume → Tendsto q atTop (𝓝 γ)) ∧
    (∀ β ρ : ℝ, IsGreatest (spectrum ℝ S) β → 0 < ρ → ρ < 1 → β * (1 - ρ ^ 2) = ε.1 * ρ →
      ∀ q, IsFlow (fun _ => ε) γ q → (q 0).meas ≪ volume →
        InformationTheory.klDiv (q 0).meas γ.meas ≠ ⊤ →
        IntegrableOn (fun t => sinkhornDiv ε (q t) γ) (Ici 0) ∧
        ∫ t in Ici (0 : ℝ), sinkhornDiv ε (q t) γ ≤
          β / ε.1 * (ε.1 + ρ * β) * (InformationTheory.klDiv (q 0).meas γ.meas).toReal ∧
        (∀ t > 0, t * sinkhornDiv ε (q t) γ ≤
          β / ε.1 * (ε.1 + ρ * β) * (InformationTheory.klDiv (q 0).meas γ.meas).toReal) ∧
        (fun t => sinkhornDiv ε (q t) γ) =o[atTop] fun t : ℝ => t⁻¹) ∧
    (∀ M > 0, ∃ C : ℝ, ∀ q, IsFlow (fun _ => ε) γ q →
      InformationTheory.klDiv (q 0).meas γ.meas ≤ ENNReal.ofReal M →
      ∀ t ≥ 2, dist (q t) γ ≤ C / √(1 + Real.log t)) ∧
    (b = 0 → S = 1 → ∀ M > 0, ∃ c > 0, ∀ T ≥ 2, ∃ q, IsFlow (fun _ => ε) γ q ∧
      InformationTheory.klDiv (q 0).meas γ.meas ≤ ENNReal.ofReal M ∧
      (∃ u : E d → ℝ, AnalyticOnNhd ℝ u univ ∧ (∀ x, 1 / 2 ≤ u x ∧ u x ≤ 2) ∧
        (q 0).meas = γ.meas.withDensity fun x => ENNReal.ofReal (u x)) ∧
      ∀ t, 0 ≤ t → t ≤ T → c / √(1 + Real.log T) ≤ dist (q t) γ) := by sorry
end
-- N110, l. 4815
/-- **the scalar delay** -/
theorem scalar_delay (ε : Coeff) {m L ρ : ℝ} (hm : m < 1) (hL : 1 < L) (hρ : IsCorrelation ε 1 ρ) :
    ∃ a₀ > 0, ∃ C > 0, ∃ ν₀ ≥ 1, ∀ ν ≥ ν₀, ∃ U : ℝ → ℝ,
      (AnalyticOnNhd ℝ U univ ∧ (∀ x, U (-x) = U x) ∧ (∀ x, m ≤ iteratedDeriv 2 U x ∧ iteratedDeriv 2 U x ≤ L) ∧
        ∫ x, Real.exp (-U x) = 1 ∧ ∫ x, x ^ 2 * Real.exp (-U x) = 1) ∧
      ∀ p γ : PTwo ℝ, HasPotential p U → γ.meas = gaussianReal 0 1 →
        a₀ / (3 * ν ^ 2) ≤ ∫ x, Real.cos (ν * x) ∂p.meas - ∫ x, Real.cos (ν * x) ∂γ.meas ∧
        sinkhornDiv ε p γ ≤ C * a₀ * (ν ^ 2)⁻¹ * Real.exp (-((1 - ρ ^ 2) / 2 * ν ^ 2)) := by sorry
-- N112, l. 4855
/-- **the scalar delay with the displacement of the flow** -/
theorem scalar_delay_travel (ε : Coeff) {m L ρ : ℝ} (hm : m < 1) (hL : 1 < L) (hρ : IsCorrelation ε 1 ρ) :
    ∃ a₀ > 0, ∃ C > 0, ∃ ν₀ ≥ 1, ∀ ν ≥ ν₀, ∃ U : ℝ → ℝ,
      (AnalyticOnNhd ℝ U univ ∧ (∀ x, U (-x) = U x) ∧ (∀ x, m ≤ iteratedDeriv 2 U x ∧ iteratedDeriv 2 U x ≤ L) ∧
        ∫ x, Real.exp (-U x) = 1 ∧ ∫ x, x ^ 2 * Real.exp (-U x) = 1) ∧
      ∀ p γ : PTwo ℝ, HasPotential p U → γ.meas = gaussianReal 0 1 →
        a₀ / (3 * ν ^ 2) ≤ ∫ x, Real.cos (ν * x) ∂p.meas - ∫ x, Real.cos (ν * x) ∂γ.meas ∧
        sinkhornDiv ε p γ ≤ C * a₀ * (ν ^ 2)⁻¹ * Real.exp (-((1 - ρ ^ 2) / 2 * ν ^ 2)) ∧
        ∀ q₀ s, (q₀, s) = (p, γ) ∨ (q₀, s) = (γ, p) → ∀ q, IsFlow (fun _ => ε) s q → q 0 = q₀ → ∀ t, 0 ≤ t →
          dist (q t) (q 0) ^ 2 ≤ C * a₀ * t * (ν ^ 2)⁻¹ * Real.exp (-((1 - ρ ^ 2) / 2 * ν ^ 2)) := by sorry
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- Proposition 2.4, l. 1307–1321
theorem delay (ε : Coeff) {m L : ℝ} (hm : 0 < m) (hm1 : m < 1) (hL : 1 < L) :
    ∃ U : ℕ → ℝ → ℝ, (∀ i, AnalyticOnNhd ℝ (U i) univ ∧ (∀ x, U i (-x) = U i x) ∧
        (∀ x, m ≤ iteratedDeriv 2 (U i) x ∧ iteratedDeriv 2 (U i) x ≤ L) ∧
        ∫ x, Real.exp (-U i x) = 1 ∧ ∫ x, x ^ 2 * Real.exp (-U i x) = 1) ∧
      ∃ c C η : ℝ, 0 < c ∧ 0 < C ∧ 0 < η ∧ ∀ᶠ d : ℕ in atTop, ∃ φ : E d → ℝ, IsTest φ ∧
        ∀ P γ : PTwo (E d), HasPotential P (fun x => ∑ i : Fin d, U i (x i)) →
          γ.meas = stdGaussian (E d) → ∀ q₀ p, (q₀, p) = (P, γ) ∨ (q₀, p) = (γ, P) →
          ∀ q, IsFlow (fun _ => ε) p q → q 0 = q₀ →
          ∀ t, 0 ≤ t → t ≤ Real.exp (c * (d : ℝ) ^ (1 / 3 : ℝ)) →
            η ≤ |gap φ (q t) p| ∧
            1 - C * Real.exp (-c * (d : ℝ) ^ (1 / 3 : ℝ)) ≤
              ⨆ A : {A : Set (E d) // MeasurableSet A}, |(q t).meas.real A.1 - p.meas.real A.1| := by sorry
end
end SGF
end
section
open InformationTheory
open scoped ContDiff
namespace SGF
section
variable {d : ℕ} {q p : PTwo (E d)} {f g : E d → ℝ}
-- N101, l. 4510
/-- l. 4494: the self factors have uniformly bounded mass -/
theorem exists_selfFactor_univ_le (d : ℕ) (ε : Coeff) {b : ℝ} (hb : 0 < b) (B : ℝ) : ∃ C : ℝ, ∀ (q : PTwo (E d)) (f : E d → ℝ),
    IsDualPair ε q q f f → ∫⁻ x, ENNReal.ofReal (Real.exp (b * ‖x‖ ^ 2)) ∂q.meas ≤ ENNReal.ofReal B →
    selfFactor ε q f univ ≤ ENNReal.ofReal C := by sorry
end
section
variable {d : ℕ} {ε : Coeff} {q p : PTwo (E d)} {f g : E d → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `σ̂_q(ξ) - σ̂_p(ξ)` with the convention `σ̂(ξ) = ∫ e^{-i x·ξ} dσ(x)` -/
def factorFourier (ε : Coeff) (q p : PTwo (E d)) (f g : E d → ℝ) (ξ : E d) : ℂ :=
  charFun (selfFactor ε q f) (-ξ) - charFun (selfFactor ε p g) (-ξ)
/-- `K̂(ξ) = (2πε)^{d/2} e^{-ε|ξ|²/2}` -/
def kernelFourier (d : ℕ) (ε : Coeff) (ξ : E d) : ℝ := (2 * Real.pi * ε.1) ^ ((d : ℝ) / 2) * Real.exp (-(ε.1 * ‖ξ‖ ^ 2 / 2))
-- N101, l. 4510
/-- l. 4506–4508: the Fourier transform of `K` -/
theorem kernelFourier_eq (ξ : E d) :
    ∫ x : E d, Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℝ))) * (Real.exp (-‖x‖ ^ 2 / (2 * ε.1)) : ℝ) = kernelFourier d ε ξ := by sorry
-- N101, l. 4510; N102, l. 4534
/-- (fourier-energy), l. 4510 -/
theorem fourier_energy (hf : IsDualPair ε q q f f) (hg : IsDualPair ε p p g g) [IsFiniteMeasure (selfFactor ε q f)]
    [IsFiniteMeasure (selfFactor ε p g)] :
    Integrable (fun ξ => kernelFourier d ε ξ * ‖factorFourier ε q p f g ξ‖ ^ 2) ∧
    ((2 * Real.pi) ^ d)⁻¹ * ∫ ξ, kernelFourier d ε ξ * ‖factorFourier ε q p f g ξ‖ ^ 2 =
      2 * (1 - (∫⁻ x, ∫⁻ y, gaussK ε x y ∂selfFactor ε p g ∂selfFactor ε q f).toReal) ∧
    ((2 * Real.pi) ^ d)⁻¹ * ∫ ξ, kernelFourier d ε ξ * ‖factorFourier ε q p f g ξ‖ ^ 2 ≤ 2 / ε.1 * sinkhornDiv ε q p := by sorry
-- N101, l. 4510; N102, l. 4534
/-- (fourier-cut), l. 4534 -/
theorem fourier_cutoff (d : ℕ) (ε : Coeff) {b : ℝ} (hb : 0 < b) (B : ℝ) : ∃ C : ℝ, ∀ q p : PTwo (E d),
    ∫⁻ x, ENNReal.ofReal (Real.exp (b * ‖x‖ ^ 2)) ∂(q.meas + p.meas) ≤ ENNReal.ofReal B → ∀ (R : ℝ) (ξ : E d), ‖ξ‖ ≤ R →
    ‖charFun q.meas (-ξ) - charFun p.meas (-ξ)‖ ≤ C * Real.exp (ε.1 * R ^ 2 / 2) * √(sinkhornDiv ε q p) := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ε : Coeff} {p : PTwo V}
-- N104, l. 4610
/-- (travel) with its middle terms, l. 4610 -/
theorem IsCharacteristicCurve.travel {X : ℝ → Lp V 2 P} (hX : IsCharacteristicCurve (fun _ => ε) p X) {t : ℝ} (ht : 0 ≤ t) :
    dist (lawOf (X t)) (lawOf (X 0)) ^ 2 ≤ ‖X t - X 0‖ ^ 2 ∧
    ‖X t - X 0‖ ^ 2 ≤ t * ∫ s in (0 : ℝ)..t, ‖drift ε p (X s)‖ ^ 2 ∧
    ∫ s in (0 : ℝ)..t, ‖drift ε p (X s)‖ ^ 2 = sinkhornDiv ε (lawOf (X 0)) p - sinkhornDiv ε (lawOf (X t)) p := by sorry
end
section
variable {d : ℕ} {ε : Coeff} {β ρ : Fin d → ℝ} {γ : PTwo (E d)}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `Pu(x) = ∫ u(y) P(x,dy)` -/
def gaussAverage (ε : Coeff) (ρ : Fin d → ℝ) (u : E d → ℝ) (x : E d) : ℝ := ∫ y, u y ∂gaussRow ε ρ x
/-- `v = u / ⟨u, Pu⟩^{1/2}` of (osc-density) -/
def oscFactor (ε : Coeff) (ρ : Fin d → ℝ) (γ : PTwo (E d)) (u : E d → ℝ) (x : E d) : ℝ :=
  u x / √(∫ y, u y * gaussAverage ε ρ u y ∂γ.meas)
/-- `F = v Pv` of (osc-density) -/
def oscProduct (ε : Coeff) (ρ : Fin d → ℝ) (γ : PTwo (E d)) (u : E d → ℝ) (x : E d) : ℝ :=
  oscFactor ε ρ γ u x * gaussAverage ε ρ (oscFactor ε ρ γ u) x
section
variable {u : E d → ℝ}
-- N105, l. 4624
/-- (osc-density), l. 4624, and `∫ F dγ = 1`, `1/2 ≤ F ≤ 2` -/
theorem osc_density (hu : Measurable u) (hb : ∀ x, 9 / 10 ≤ u x ∧ u x ≤ 11 / 10) :
    Measurable (oscProduct ε ρ γ u) ∧ (∀ x, 1 / 2 ≤ oscProduct ε ρ γ u x ∧ oscProduct ε ρ γ u x ≤ 2) ∧
    ∫ x, oscProduct ε ρ γ u x ∂γ.meas = 1 ∧
    ∃ q : PTwo (E d), q.meas = γ.meas.withDensity fun x => ENNReal.ofReal (oscProduct ε ρ γ u x) := by sorry
variable (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β)) (hρ : ∀ i, IsCorrelation ε (β i) (ρ i))
include hγ hρ
-- N107, l. 4648
/-- (osccross), l. 4648 -/
theorem osc_cross (hu : Measurable u) (hb : ∀ x, 9 / 10 ≤ u x ∧ u x ≤ 11 / 10) {q : PTwo (E d)}
    (hq : q.meas = γ.meas.withDensity fun x => ENNReal.ofReal (oscProduct ε ρ γ u x)) :
    ∃ a : ℝ≥0∞, IsLeast {a | ∃ π, IsCoupling π γ.meas q.meas ∧ a = klDiv π ((γ.meas ⊗ₘ gaussRowKernel ε ρ).withDensity
        fun z => ENNReal.ofReal (oscProduct ε ρ γ u z.2))} a ∧ a ≠ ⊤ ∧
      sinkhornDiv ε q γ / ε.1 = a.toReal + ∫ x, Real.log (gaussAverage ε ρ (oscFactor ε ρ γ u) x) ∂q.meas := by sorry
-- N106, l. 4629
/-- (osc-energy), l. 4629 -/
theorem osc_energy : ∃ C : ℝ, ∀ u : E d → ℝ, Measurable u → (∀ x, 9 / 10 ≤ u x ∧ u x ≤ 11 / 10) → ∀ q : PTwo (E d),
      (q.meas = γ.meas.withDensity fun x => ENNReal.ofReal (oscProduct ε ρ γ u x)) → ∀ D₁ D₂ : ℝ,
      (∀ x, |gaussAverage ε ρ (oscFactor ε ρ γ u) x - 1| ≤ D₁) → (∀ x, |gaussAverage ε ρ (oscProduct ε ρ γ u) x - 1| ≤ D₂) →
      sinkhornDiv ε q γ ≤ C * (D₁ + D₂) := by sorry
end
end
section
variable {d : ℕ} {ε : Coeff} {γ : PTwo (E d)} [NeZero d] {r : ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `u(x) = 1 + a cos(ν x_1)` -/
def cosPerturbation (d : ℕ) [NeZero d] (a ν : ℝ) (x : E d) : ℝ := 1 + a * Real.cos (ν * x 0)
variable (hγ : γ.meas = multivariateGaussian 0 1) (hr : IsCorrelation ε 1 r)
include hγ hr
-- N108, l. 4686
/-- (osc-est), l. 4686 -/
theorem osc_estimates : ∃ C : ℝ, ∀ a ν : ℝ, 0 < a → a ≤ 1 / 10 → 1 ≤ ν →
    ∀ x y z : E d, |gaussAverage ε (fun _ => r) (oscFactor ε (fun _ => r) γ (cosPerturbation d a ν)) x - 1| +
      |oscProduct ε (fun _ => r) γ (cosPerturbation d a ν) y - cosPerturbation d a ν y| +
      |gaussAverage ε (fun _ => r) (oscProduct ε (fun _ => r) γ (cosPerturbation d a ν)) z - 1| ≤
        C * a * Real.exp (-((1 - r ^ 2) / 2) * ν ^ 2) := by sorry
-- N109, l. 4706
/-- l. 4690–4709, (osc-test) l. 4706, and l. 4728–4734 -/
theorem osc_initial : ∃ C ν₀ : ℝ, ∀ a ν : ℝ, 0 < a → a ≤ 1 / 10 → 1 ≤ ν →
    ∀ q : PTwo (E d), (q.meas = γ.meas.withDensity fun x =>
        ENNReal.ofReal (oscProduct ε (fun _ => r) γ (cosPerturbation d a ν) x)) →
      AnalyticOnNhd ℝ (oscProduct ε (fun _ => r) γ (cosPerturbation d a ν)) univ ∧
      klDiv q.meas γ.meas ≤ ENNReal.ofReal (C * a ^ 2) ∧
      sinkhornDiv ε q γ ≤ C * a * Real.exp (-((1 - r ^ 2) / 2) * ν ^ 2) ∧
      (ν₀ ≤ ν → a / (3 * ν) ≤ dist q γ ∧ dist q γ ^ 2 ≤ C / ν ^ 2) := by sorry
end
section
variable {d : ℕ} {ε : Coeff} {β ρ : Fin d → ℝ} {γ p : PTwo (E d)} {U : E d → ℝ} {m L : ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N186, l. 9211
/-- `ψ = ∇ log (p/γ) = Σ⁻¹y - ∇U(y)`, l. 4970, in an eigenbasis of `Σ = diag(β)` -/
def relScore (β : Fin d → ℝ) (U : E d → ℝ) (y : E d) : E d := WithLp.toLp 2 fun i => (β i)⁻¹ * y i - gradient U y i
-- N114, l. 4989
/-- `p = e^v γ` with `∇v = ψ`, and `KL(p|γ) < ∞`, l. 4970–4975 -/
theorem exists_relative_potential (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hp : HasPotential p U) (hβ : ∀ i, 0 < β i) (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β)) :
    (∃ v : E d → ℝ, ContDiff ℝ 2 v ∧ (∀ y, HasGradientAt v (relScore β U y) y) ∧
      p.meas = γ.meas.withDensity fun y => ENNReal.ofReal (Real.exp (v y))) ∧
    MemLp (relScore β U) 2 p.meas ∧ klDiv p.meas γ.meas ≠ ⊤ := by sorry
-- N114, l. 4989
/-- (gibp) for the target `p`, l. 5004–5009: `E X_i² - E g_i(Y)² = ε E[g_i(Y) ∂_iU(Y)] = (ε/β_i) E[X_iY_i] - ε E[g_i(Y)ψ_i(Y)]`,
`E[Y_iψ_i(Y)] = β_i⁻¹ E Y_i² - E[Y_i ∂_iU(Y)]` and `E[Y_i ∂_iU(Y)] = 1`; `g = B_{p,q}` -/
theorem gibp_target (ε : Coeff) (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hp : HasPotential p U) (q : PTwo (E d)) (i : Fin d) :
    ∫ x, x i ^ 2 ∂q.meas - ∫ y, condMean ε p q y i ^ 2 ∂p.meas = ε.1 * ∫ y, condMean ε p q y i * gradient U y i ∂p.meas ∧
    ε.1 * ∫ y, condMean ε p q y i * gradient U y i ∂p.meas =
      ε.1 / β i * ∫ z, z.1 i * z.2 i ∂optimalPlan ε q p - ε.1 * ∫ y, condMean ε p q y i * relScore β U y i ∂p.meas ∧
    ∫ y, y i * relScore β U y i ∂p.meas = (β i)⁻¹ * ∫ y, y i ^ 2 ∂p.meas - ∫ y, y i * gradient U y i ∂p.meas ∧
    ∫ y, y i * gradient U y i ∂p.meas = 1 := by sorry
-- N114, l. 4989
/-- `D_{c,i} = E|L_i(Y)|²` with `L_i = ρ_iy_i - g_i + (ε/2)ψ_i`, l. 4980–4983, and its value, l. 5012–5017 -/
theorem crossDefect_target (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hp : HasPotential p U) (hβ : ∀ i, ∫ y, y i ^ 2 ∂p.meas = β i) (q : PTwo (E d)) (i : Fin d) {r : ℝ}
    (hr : IsCorrelation ε (β i) r) :
    crossDefect ε q p (EuclideanSpace.basisFun (Fin d) ℝ i) r (relScore β U) =
      ∫ y, (r * y i - condMean ε p q y i + ε.1 / 2 * relScore β U y i) ^ 2 ∂p.meas ∧
    crossDefect ε q p (EuclideanSpace.basisFun (Fin d) ℝ i) r (relScore β U) =
      r ^ 2 * β i - 2 * r * ∫ z, z.1 i * z.2 i ∂optimalPlan ε q p + ∫ y, condMean ε p q y i ^ 2 ∂p.meas -
        ε.1 * ∫ y, condMean ε p q y i * relScore β U y i ∂p.meas + ε.1 ^ 2 / 4 * ∫ y, relScore β U y i ^ 2 ∂p.meas ∧
    crossDefect ε q p (EuclideanSpace.basisFun (Fin d) ℝ i) r (relScore β U) =
      r ^ 2 * β i + ∫ x, x i ^ 2 ∂q.meas - aCoeff r * ∫ z, z.1 i * z.2 i ∂optimalPlan ε q p +
        ε.1 ^ 2 / 4 * ∫ y, relScore β U y i ^ 2 ∂p.meas := by sorry
-- N114, l. 4989
/-- **(static)**, l. 4989, for one coordinate -/
theorem defect_target (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hp : HasPotential p U) (hβ : ∀ i, ∫ y, y i ^ 2 ∂p.meas = β i) (q : PTwo (E d)) (i : Fin d) {r : ℝ}
    (hr : IsCorrelation ε (β i) r) :
    selfDefect ε q (EuclideanSpace.basisFun (Fin d) ℝ i) r +
      crossDefect ε q p (EuclideanSpace.basisFun (Fin d) ℝ i) r (relScore β U) =
      β i - ∫ x, x i ^ 2 ∂q.meas - aCoeff r * ∫ x, x i * velocity ε q p x i ∂q.meas +
        ε.1 ^ 2 / 4 * ∫ y, relScore β U y i ^ 2 ∂p.meas := by sorry
end
section
variable {d : ℕ} {ε : Coeff} {β ρ : Fin d → ℝ} {γ p : PTwo (E d)} {U : E d → ℝ}
-- N115, l. 4993
/-- (cross-score) for the target `p = e^v γ`, l. 5030–5034: the density of the row at `x` with respect to `P(x,·)` and its score
`ε ∂_i log = ρ_iy_i - g_i(y) + εψ_i(y)` -/
theorem cross_score_target {v : E d → ℝ} (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) (hv : ContDiff ℝ 2 v) (hv' : ∀ y, HasGradientAt v (relScore β U y) y)
    (hpv : p.meas = γ.meas.withDensity fun y => ENNReal.ofReal (Real.exp (v y))) {q : PTwo (E d)} {f g : E d → ℝ}
    (h : IsDualPair ε q p f g) :
    ∃ r : E d → E d → ℝ, (∀ x, ContDiff ℝ 1 (r x)) ∧ (∀ x y, 0 < r x y) ∧
      (∀ᵐ x ∂q.meas, rowLaw ε p g x = (gaussRow ε ρ x).withDensity fun y => ENNReal.ofReal (r x y)) ∧
      ∀ x y i, ε.1 * fderiv ℝ (fun y => Real.log (r x y)) y (EuclideanSpace.single i 1) =
        ρ i * y i - condMean ε p q y i + ε.1 * relScore β U y i := by sorry
end
section
variable {d : ℕ} {ε : Coeff} {γ p : PTwo (E d)} {q : ℝ → PTwo (E d)} {m : ℝ} {b : E d} {S : Matrix (Fin d) (Fin d) ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N113, l. 4943
/-- l. 4941–4958: if `KL(q_0|γ) < ∞` and `W_2(q_t,p)` does not tend to zero, then `KL(q_T|γ) → ∞` -/
theorem IsFlow.tendsto_klDiv_atTop (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hS : S.PosDef)
    (hγ : γ.meas = multivariateGaussian b S) (hq : IsFlow (fun _ => ε) p q) (hKL : klDiv (q 0).meas γ.meas ≠ ⊤)
    (hne : ¬ Tendsto q atTop (𝓝 p)) :
    (∀ T ≥ 0, klDiv (q T).meas γ.meas ≠ ⊤) ∧ Tendsto (fun T => (klDiv (q T).meas γ.meas).toReal) atTop atTop := by sorry
-- N113, l. 4943
/-- the payoff is continuous in `W₂` ((Acont)) -/
theorem continuous_payoff_left {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (ε : Coeff) (p : PTwo V) :
    (Continuous fun q => payoff ε q p) ∧ Continuous fun q : PTwo V => payoff ε q q := by sorry
-- N113, l. 4943
/-- `∫ log γ dq` is bounded by the second moment of `q`; hence `H(q_T) → ∞` if and only if `KL(q_T|γ) → ∞`, l. 4947 -/
theorem abs_integral_gaussLog_le (b : E d) (S : Matrix (Fin d) (Fin d) ℝ) :
    ∃ C ≥ 0, ∀ q : PTwo (E d), |∫ x, gaussLog b S x ∂q.meas| ≤ C * (1 + ∫ x, ‖x‖ ^ 2 ∂q.meas) := by sorry
-- N113, l. 4943
/-- l. 4959–4963: the mean of a flow with a centred target, and the difference between the second moment and the variance -/
theorem IsFlow.integral_sq_sub_totalVar {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {p : PTwo V} {q : ℝ → PTwo V} (hq : IsFlow (fun _ => ε) p q) (hc : ∫ y, y ∂p.meas = 0) :
    (∀ t ≥ 0, HasDerivWithinAt (fun t => ∫ x, x ∂(q t).meas) (-∫ x, x ∂(q t).meas) (Ici 0) t) ∧
    ∀ T ≥ 0, IntervalIntegrable (fun t => ∫ x, ‖x‖ ^ 2 ∂(q t).meas) volume 0 T ∧ IntervalIntegrable (fun t => totalVar (q t)) volume 0 T ∧
      ∫ t in (0 : ℝ)..T, (∫ x, ‖x‖ ^ 2 ∂(q t).meas - totalVar (q t)) = 2⁻¹ * (1 - Real.exp (-(2 * T))) * ‖∫ x, x ∂(q 0).meas‖ ^ 2 := by sorry
-- N113, l. 4943
/-- **(entropy-escape), l. 4943**, with `KL(q_T|γ) → ∞` (l. 4948) -/
theorem IsFlow.entropy_escape (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hc : ∫ y, y ∂p.meas = 0) (hS : S.PosDef)
    (hγ : γ.meas = multivariateGaussian b S) (hq : IsFlow (fun _ => ε) p q) (hKL : klDiv (q 0).meas γ.meas ≠ ⊤)
    (hne : ¬ Tendsto q atTop (𝓝 p)) :
    (∀ T ≥ 0, (q T).meas ≪ volume ∧ Integrable (logDensity (q T).meas) (q T).meas) ∧
    Tendsto (fun T => (klDiv (q T).meas γ.meas).toReal) atTop atTop ∧
    Tendsto (fun T => negEntropy (q T).meas) atTop atTop ∧
    Tendsto (fun T => ∫ t in (0 : ℝ)..T, (totalVar (q t) - totalVar p)) atTop atTop := by sorry
end
end SGF
end
section
open scoped ContDiff
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {p : PTwo V}
-- N117, l. 5070
omit [FiniteDimensional ℝ V] in
/-- N117, l. 5071–5074: laws supported on at most `N` points do not converge weakly to a law which charges every nonempty
open set. The argument is that of the text, with `N + 1` disjoint open balls -/
theorem not_tendsto_of_finset_support [Nontrivial V] (hp : ∀ G : Set V, IsOpen G → G.Nonempty → 0 < p.meas G) {N : ℕ}
    {ι : Type*} {l : Filter ι} [l.NeBot] {ν : ι → PTwo V} (hν : ∀ᶠ i in l, ∃ F : Finset V, F.card ≤ N ∧ (ν i).meas (F : Set V)ᶜ = 0) :
    ¬ Tendsto (fun i => (ν i : ProbabilityMeasure V)) l (𝓝 (p : ProbabilityMeasure V)) := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- N019, l. 1094
/-- **l. 1092–1098, (s2:trace)**: the covariance identity at a stationary measure as an identity of bilinear forms. The trace of it is `IsStationary.integral_divergence_eq` -/
theorem stationary_covariance (ε : Coeff) {s p : PTwo V} (hp : HasGaussianMoment p.meas) (hs : IsStationary ε s p) {f g f' g' : V → ℝ}
    (h : IsDualPair ε s p f g) (h' : IsDualPair ε s s f' g') (v w : V) :
    let K : V → ℝ := fun x => cov[fun y => ⟪y, v⟫, fun y => ⟪y, w⟫; rowLaw ε p g x] - cov[fun y => ⟪y, v⟫, fun y => ⟪y, w⟫; rowLaw ε s g' x]
    Integrable K s.meas ∧ covarianceBilin p.meas v w - covarianceBilin s.meas v w = ∫ x, K x ∂s.meas ∧
      ∫ x, K x ∂s.meas = ε.1 * ∫ x, ⟪fderiv ℝ (velocity ε s p) x v, w⟫ ∂s.meas := by sorry
end
-- l. 634–643
/-- **l. 634–643**: initial densities at distance of order `l` from the standard Gaussian whose divergence is exponentially small in `1/l²`, so that the time needed to halve
the initial error is exponentially large in `1/l²` -/
theorem halving_time (d : ℕ) [NeZero d] (ε : Coeff) {γ : PTwo (E d)} (hγ : γ.meas = stdGaussian (E d)) : ∃ c C κ : ℝ, 0 < c ∧ 0 < C ∧ 0 < κ ∧
    ∀ l : ℝ, 0 < l → l ≤ 1 → ∃ q₀ : PTwo (E d), q₀.meas ≪ volume ∧ c * l ≤ dist q₀ γ ∧ dist q₀ γ ≤ C * l ∧
      sinkhornDiv ε q₀ γ ≤ C * Real.exp (-κ / l ^ 2) ∧
      ∀ q, IsFlow (fun _ => ε) γ q → q 0 = q₀ → ∀ t, 0 ≤ t → t ≤ c * Real.exp (c / l ^ 2) → dist q₀ γ / 2 ≤ dist (q t) γ := by sorry
end SGF
end

end

end
