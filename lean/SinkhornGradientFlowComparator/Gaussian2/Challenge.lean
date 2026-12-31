module

public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Stability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry
public import Mathlib

/-!
# Convergence of the Sinkhorn gradient flow to Gaussian targets, part 2 of 2

Statements from M. Rosenzweig, *Convergence and nonconvergence of the Wasserstein gradient flow of the Sinkhorn
divergence*, manuscript dated December 26, 2026. Theorem 2.3 is stated again as the result to which this part of the
paper leads: For a nondegenerate Gaussian target the flow converges in W_2 from every absolutely continuous initial
law of finite second moment; for finite relative entropy the time integral of the divergence is bounded, and the
uniform rate in W_2 is of order (1+log t)^(-1/2), which is sharp for the standard Gaussian.

The configuration states 27 steps of the text, the proofs and the appendices (l. 3900 to 5055 of the manuscript), for
example: the midpoint variables Z and M; self square expanded; cross entropy <= half sum rho_i D_{c,i}; averaged
entropy of the midpoint rows; scalar delay with variance and curvature normalisation.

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
/-- `p ∝ e^{-U}` -/
def HasPotential (p : PTwo V) (U : V → ℝ) : Prop := p.meas = volume.tilted fun x => -U x
/-- `m I ⪯ D²U` -/
def HessianGE (m : ℝ) (U : V → ℝ) : Prop := ∀ x v, m * ‖v‖ ^ 2 ≤ iteratedFDeriv ℝ 2 U x ![v, v]
/-- `D²U ≤ L · Id` as quadratic forms at every point -/
def HessianLE (L : ℝ) (U : V → ℝ) : Prop := ∀ x v, iteratedFDeriv ℝ 2 U x ![v, v] ≤ L * ‖v‖ ^ 2
-- existence statement behind a definition
/-- law of a square-integrable variable -/
theorem hasFiniteMoment_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Lp V 2 P) : HasFiniteMoment 2 (P.map X) := by sorry
/-- the law of a square integrable random variable as a point of the Wasserstein space -/
def lawOf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Lp V 2 P) : PTwo V :=
  .mk ⟨P.map X, (Measure.isProbabilityMeasure_map_iff (Lp.aestronglyMeasurable X).aemeasurable).2 inferInstance⟩
    (hasFiniteMoment_map X)
/-- the variance `∫ |x - mean|² dq` -/
def totalVar (q : PTwo V) : ℝ := ∫ x, ‖x - ∫ y, y ∂q.meas‖ ^ 2 ∂q.meas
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
theorem PTwo.memLp_id (q : PTwo V) : MemLp (fun x => x) 2 q.meas := by sorry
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
section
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
theorem isCoupling_optimalPlan (ε : Coeff) (q ν : PTwo V) : IsCoupling (optimalPlan ε q ν) q.meas ν.meas := by sorry
instance (ε : Coeff) (q ν : PTwo V) : IsProbabilityMeasure (optimalPlan ε q ν) :=
  (isCoupling_optimalPlan ε q ν).isProbabilityMeasure
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the identity as an element of `L²(q)` -/
def idLp (q : PTwo V) : Lp V 2 q.meas := (show MemLp (fun x : V => x) 2 q.meas from q.memLp_id).toLp _
end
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
end SGF
end
namespace SGF
section
variable {d : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the exponent of the density on one axis -/
def lineExponent (b s x y : ℝ) : ℝ :=
  (2 * s * x * y - s ^ 2 * x ^ 2 - s ^ 2 * y ^ 2) / (2 * b * (1 - s ^ 2)) - Real.log (1 - s ^ 2) / 2
/-- the density of `N(s x, diag(β_i (1 - s_i²)))` with respect to `N(0, diag β)` -/
def gaussRowDensity (β s : Fin d → ℝ) (x y : E d) : ℝ := Real.exp (∑ i, lineExponent (β i) (s i) (x i) (y i))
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
variable {ε : Coeff} {β ρ : Fin d → ℝ}
/-- `P` as a Markov kernel -/
def gaussRowKernel (ε : Coeff) (ρ : Fin d → ℝ) : Kernel (E d) (E d) :=
  ⟨gaussRow ε ρ, by
    have h : Measurable fun x : E d => (scalePoint ρ x, Matrix.diagonal fun i => ε.1 * ρ i) := by
      unfold scalePoint; fun_prop
    exact measurable_multivariateGaussian.comp h⟩
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q p : PTwo V}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
instance (ε : Coeff) (q ν : PTwo V) : IsProbabilityMeasure (optimalPlan ε q ν) :=
  (isCoupling_optimalPlan ε q ν).isProbabilityMeasure
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q : PTwo V} {f : V → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the law of `((X, X'), G)`: the self plan times an independent standard Gaussian -/
def midSpace (ε : Coeff) (q : PTwo V) : Measure ((V × V) × V) := (optimalPlan ε q q).prod (stdGaussian V)
@[fun_prop]
theorem measurable_smoothMidpoint (ε : Coeff) : Measurable (smoothMidpoint ε : (V × V) × V → V) := by sorry
attribute [-instance] SGF.instIsProbabilityMeasureProdOptimalPlan_1 in
instance (ε : Coeff) (q : PTwo V) : IsProbabilityMeasure (midSpace ε q) := by unfold midSpace; infer_instance
section
variable (h : IsDualPair ε q q f f)
include h
-- N081, l. 3951; N197, l. 9508
/-- **(midjoint)**: the joint law of `(X, Z, X')` -/
theorem IsDualPair.midjoint : (midSpace ε q).map (fun w => (w.1.1, smoothMidpoint ε w, w.1.2)) =
    ((selfFactor ε q f).prod (volume.prod (selfFactor ε q f))).withDensity fun p => ENNReal.ofReal
      ((2 / (Real.pi * ε.1)) ^ ((Module.finrank ℝ V : ℝ) / 2) *
        Real.exp (-‖p.1 - p.2.1‖ ^ 2 / ε.1) * Real.exp (-‖p.2.2 - p.2.1‖ ^ 2 / ε.1)) := by sorry
end
-- N081, l. 3951
/-- **`X` and `X'` are conditionally independent given `Z`, with the same conditional law** -/
theorem condIndep_midpoint (ε : Coeff) (q : PTwo V) :
    CondIndepFun (MeasurableSpace.comap (smoothMidpoint ε) inferInstance) (measurable_smoothMidpoint ε).comap_le
      (fun w : (V × V) × V => w.1.1) (fun w => w.1.2) (midSpace ε q) ∧
    condDistrib (fun w : (V × V) × V => w.1.1) (smoothMidpoint ε) (midSpace ε q) =ᵐ[(midSpace ε q).map (smoothMidpoint ε)]
      condDistrib (fun w : (V × V) × V => w.1.2) (smoothMidpoint ε) (midSpace ε q) := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {q : PTwo V}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N079, l. 3900
/-- `w_e(Z) = E[⟨X,e⟩ | Z]` -/
def midMean (ε : Coeff) (q : PTwo V) (e : V) : (V × V) × V → ℝ :=
  (midSpace ε q)[fun w => ⟪w.1.1, e⟫ | MeasurableSpace.comap (smoothMidpoint ε) inferInstance]
section
variable (ε : Coeff) (q) (e : V)
-- N082, l. 3971
/-- **(self-square)**: for a unit vector `e` and `ρ ≠ 0`,
`ρ⁻¹ E|(1+ρ) w_e(Z) - 2ρ Z_e|² = (ρ + ρ⁻¹) E[X_e X'_e] - 2 E X_e² + ερ` -/
theorem self_square (he : ‖e‖ = 1) {ρ : ℝ} (hρ : ρ ≠ 0) :
    ρ⁻¹ * ∫ w, ((1 + ρ) * midMean ε q e w - 2 * ρ * ⟪smoothMidpoint ε w, e⟫) ^ 2 ∂midSpace ε q =
      (ρ + ρ⁻¹) * ∫ z, ⟪z.1, e⟫ * ⟪z.2, e⟫ ∂optimalPlan ε q q - 2 * ∫ x, ⟪x, e⟫ ^ 2 ∂q.meas + ε.1 * ρ := by sorry
end
end
end SGF
section
open InformationTheory
namespace SGF
variable {d : ℕ} {ε : Coeff} {β ρ : Fin d → ℝ} {γ : PTwo (E d)}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `ℋ(q,r) = ∫ KL(π_{q,r}(·|x) | P(x,·)) dq(x)` -/
def crossEntropy (ε : Coeff) (ρ : Fin d → ℝ) (q r : PTwo (E d)) : ℝ≥0∞ :=
  ∫⁻ x, klDiv ((optimalPlan ε q r).condKernel x) (gaussRow ε ρ x) ∂q.meas
-- N084, l. 4047
/-- **(HR)**: the plan `π_{q,r}` minimises the relative entropy with respect to `q(dx) P(x,dy)`, and the value -/
theorem crossEntropy_spec (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β)) (hρ : ∀ i, IsCorrelation ε (β i) (ρ i))
    {q r : PTwo (E d)} (hr : klDiv r.meas γ.meas ≠ ⊤) :
    IsLeast {a | ∃ π, IsCoupling π q.meas r.meas ∧ a = klDiv π (q.meas ⊗ₘ gaussRowKernel ε ρ)}
      (crossEntropy ε ρ q r) ∧
    crossEntropy ε ρ q r ≠ ⊤ ∧
    ε.1 * (crossEntropy ε ρ q r).toReal = ε.1 * (klDiv r.meas γ.meas).toReal +
      (∫ x, gaussPot ε ρ x ∂q.meas + ∫ y, gaussPot ε ρ y ∂r.meas) - payoff ε q r := by sorry
/-- `ℓ_q = (1/ε) ∫ (f_q - f_γ) dq`, written with `A(q,q) = 2 ∫ f_q dq` -/
def selfExcess (ε : Coeff) (ρ : Fin d → ℝ) (q : PTwo (E d)) : ℝ :=
  ε.1⁻¹ * (payoff ε q q / 2 - ∫ x, gaussPot ε ρ x ∂q.meas)
-- N085, l. 4053
/-- **(split)**: `S_ε(q,γ) = ε ℋ(q,γ) + ε ℓ_q` -/
theorem sinkhornDiv_split (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β)) (hρ : ∀ i, IsCorrelation ε (β i) (ρ i))
    (q : PTwo (E d)) :
    sinkhornDiv ε q γ = ε.1 * (crossEntropy ε ρ q γ).toReal + ε.1 * selfExcess ε ρ q := by sorry
end SGF
end
section
open InformationTheory
open scoped ContDiff
namespace SGF
variable {d : ℕ} {ε : Coeff} {β ρ : Fin d → ℝ} {γ : PTwo (E d)}
-- N088, l. 4083
/-- **(cross-entropy)**: `ε ℋ(q,γ) ≤ (1/2) ∑ ρ_i D_{c,i}`, in `[0,∞]` -/
theorem crossEntropy_le (hβ : ∀ i, 0 < β i) (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) (q : PTwo (E d)) :
    ENNReal.ofReal ε.1 * crossEntropy ε ρ q γ ≤
      ENNReal.ofReal (∑ i, ρ i / 2 * crossDefect ε q γ (EuclideanSpace.basisFun (Fin d) ℝ i) (ρ i) 0) := by sorry
end SGF
end
namespace SGF
variable {d : ℕ} {ε : Coeff} {β ρ : Fin d → ℝ} {γ : PTwo (E d)} {q : PTwo (E d)} {f : E d → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- (midscale): `M_i = 2 √ρ_i Z_i / (1 + ρ_i)` -/
def midScale (ρ : Fin d → ℝ) (z : E d) : E d := scalePoint (fun i => 2 * √(ρ i) / (1 + ρ i)) z
-- N079, l. 3900
/-- `M` as a function on the space of `((X, X'), G)` -/
def midM (ε : Coeff) (ρ : Fin d → ℝ) (w : (E d × E d) × E d) : E d := midScale ρ (smoothMidpoint ε w)
/-- the density `r(x,z)` of `R(x,·) = N(Γ^{1/2} x, Σ(I - Γ))` with respect to `γ` -/
def halfDensity (β ρ : Fin d → ℝ) (x z : E d) : ℝ≥0∞ :=
  ENNReal.ofReal (gaussRowDensity β (fun i => √(ρ i)) x z)
/-- `b_q(dx) = e^{(f_γ(x) - f_q(x))/ε} q(dx)` -/
def bridgeWeight (ε : Coeff) (ρ : Fin d → ℝ) (q : PTwo (E d)) (f : E d → ℝ) : Measure (E d) :=
  q.meas.withDensity fun x => ENNReal.ofReal (Real.exp ((gaussPot ε ρ x - f x) / ε.1))
instance : SigmaFinite (bridgeWeight ε ρ q f) := by unfold bridgeWeight; infer_instance
/-- `h(z) = ∫ r(z,x) db_q(x)`, which may be infinite at this stage -/
def bridgeMass (ε : Coeff) (β ρ : Fin d → ℝ) (q : PTwo (E d)) (f : E d → ℝ) (z : E d) : ℝ≥0∞ :=
  ∫⁻ x, halfDensity β ρ z x ∂bridgeWeight ε ρ q f
-- N089, l. 4118
/-- **(bridge)** as an equality of measures -/
theorem IsDualPair.map_bridge (h : IsDualPair ε q q f f) (hρ : ∀ i, IsCorrelation ε (β i) (ρ i))
    (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β)) :
    (midSpace ε q).map (fun w => (w.1.1, midM ε ρ w, w.1.2)) =
      ((bridgeWeight ε ρ q f).prod (γ.meas.prod (bridgeWeight ε ρ q f))).withDensity fun p =>
        halfDensity β ρ p.1 p.2.1 * halfDensity β ρ p.2.1 p.2.2 := by sorry
-- N090, l. 4124
/-- **(mass-b)**: `b_q(ℝ^d) = ∫ h dγ ≤ 1` -/
theorem IsDualPair.bridgeWeight_univ_le (h : IsDualPair ε q q f f) (hρ : ∀ i, IsCorrelation ε (β i) (ρ i))
    (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β)) :
    bridgeWeight ε ρ q f univ = ∫⁻ z, bridgeMass ε β ρ q f z ∂γ.meas ∧ bridgeWeight ε ρ q f univ ≤ 1 := by sorry
end SGF
section
open scoped ContDiff
namespace SGF
variable {d : ℕ} {ε : Coeff} {β ρ : Fin d → ℝ} {q : PTwo (E d)} {f : E d → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the law of `X` given `M = z`: `r(z,x)/h(z) b_q(dx)` -/
def bridgeRow (ε : Coeff) (β ρ : Fin d → ℝ) (q : PTwo (E d)) (f : E d → ℝ) : Kernel (E d) (E d) :=
  Kernel.withDensity (Kernel.const (E d) (bridgeWeight ε ρ q f)) fun z x =>
    (bridgeMass ε β ρ q f z)⁻¹ * halfDensity β ρ z x
end SGF
end
section
open InformationTheory
open scoped ContDiff
namespace SGF
variable {d : ℕ} {ε : Coeff} {β ρ : Fin d → ℝ} {γ : PTwo (E d)} {q : PTwo (E d)} {f : E d → ℝ}
section
variable (h : IsDualPair ε q q f f) (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
include h hρ hγ
-- N091, l. 4145; N092, l. 4184
/-- **the first identity of (middle-rows)** -/
theorem IsDualPair.condDistrib_midM :
    condDistrib (fun w : (E d × E d) × E d => w.1.1) (midM ε ρ) (midSpace ε q)
      =ᵐ[(midSpace ε q).map (midM ε ρ)] bridgeRow ε β ρ q f := by sorry
-- N091, l. 4145; N092, l. 4184
/-- **(self-entropy)**: `ε ℓ_q ≤ (ε/2) KL(μ | γ) ≤ (1/ε) ∑ β_i D_{s,i}` -/
theorem IsDualPair.self_entropy (hβ : ∀ i, 0 < β i) :
    ε.1 * selfExcess ε ρ q ≤ ε.1 / 2 * (klDiv ((midSpace ε q).map (midM ε ρ)) γ.meas).toReal ∧
    ε.1 / 2 * (klDiv ((midSpace ε q).map (midM ε ρ)) γ.meas).toReal ≤
      1 / ε.1 * ∑ i, β i * selfDefect ε q (EuclideanSpace.basisFun (Fin d) ℝ i) (ρ i) := by sorry
end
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
section
variable {d : ℕ} {ε : Coeff} {β ρ : Fin d → ℝ} {γ : PTwo (E d)}
-- N079, l. 3900
theorem gaussian_midpoint (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) :
    (∀ i, ∫ z, z.1 i * z.2 i ∂optimalPlan ε γ γ = ρ i * β i ∧
      ∫ w, w.1.1 i * smoothMidpoint ε w i ∂midSpace ε γ = (1 + ρ i) / 2 * β i ∧
      ∫ w, smoothMidpoint ε w i ^ 2 ∂midSpace ε γ = (1 + ρ i) ^ 2 / (4 * ρ i) * β i) ∧
    (midSpace ε γ).map (midM ε ρ) = γ.meas ∧
    (∀ i, midMean ε γ (EuclideanSpace.basisFun (Fin d) ℝ i) =ᵐ[midSpace ε γ] fun w => √(ρ i) * midM ε ρ w i) ∧
    (∀ i w, √(ρ i) * midM ε ρ w i = 2 * ρ i / (1 + ρ i) * smoothMidpoint ε w i) ∧
    ∀ i y, condMean ε γ γ y i = ρ i * y i := by sorry
end
section
variable {d : ℕ} {ε : Coeff} {β ρ : Fin d → ℝ} {γ : PTwo (E d)} {q : PTwo (E d)} {f : E d → ℝ}
-- N091, l. 4145; N092, l. 4184
/-- **(middle-rows), second line**, and the entropy identity before (self-entropy) -/
theorem IsDualPair.condDistrib_midM_right (h : IsDualPair ε q q f f) (hρ : ∀ i, IsCorrelation ε (β i) (ρ i))
    (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β)) :
    (∀ᵐ x ∂q.meas, condDistrib (midM ε ρ) (fun w : (E d × E d) × E d => w.1.1) (midSpace ε q) x =
      (multivariateGaussian (scalePoint (fun i => √(ρ i)) x) (Matrix.diagonal fun i => β i * (1 - ρ i))).withDensity
        fun z => ENNReal.ofReal (Real.exp ((gaussPot ε ρ x - f x) / ε.1)) * bridgeMass ε β ρ q f z) ∧
    ∫⁻ x, klDiv (condDistrib (midM ε ρ) (fun w : (E d × E d) × E d => w.1.1) (midSpace ε q) x)
      (multivariateGaussian (scalePoint (fun i => √(ρ i)) x) (Matrix.diagonal fun i => β i * (1 - ρ i))) ∂q.meas ≠ ⊤ ∧
    (∫⁻ x, klDiv (condDistrib (midM ε ρ) (fun w : (E d × E d) × E d => w.1.1) (midSpace ε q) x)
      (multivariateGaussian (scalePoint (fun i => √(ρ i)) x) (Matrix.diagonal fun i => β i * (1 - ρ i))) ∂q.meas).toReal =
      -selfExcess ε ρ q + (klDiv ((midSpace ε q).map (midM ε ρ)) γ.meas).toReal / 2 := by sorry
end
end SGF
end
namespace SGF
variable {d : ℕ} {ε : Coeff} {β ρ : Fin d → ℝ} {γ : PTwo (E d)}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N097, l. 4390
/-- the entropy functional of N097, l. 4389–4393: `ε ∫ q log q + ½ ∑ a(ρ_i) ∫ x_i² dq - A(q,γ) - ½ A(q,q)`, where `A` is the payoff -/
def entFunctional (ε : Coeff) (ρ : Fin d → ℝ) (γ q : PTwo (E d)) : ℝ :=
  ε.1 * negEntropy q.meas + 2⁻¹ * ∑ i, aCoeff (ρ i) * ∫ x, x i ^ 2 ∂q.meas - payoff ε q γ - payoff ε q q / 2
-- N100, l. 4423
theorem entFunctional_split (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) {q : PTwo (E d)} (hKL : InformationTheory.klDiv q.meas γ.meas ≠ ⊤) :
    entFunctional ε ρ γ q - entFunctional ε ρ γ γ = ε.1 * (negEntropy q.meas - negEntropy γ.meas) +
      ε.1 / 2 * ∑ i, 1 / β i * (∫ x, x i ^ 2 ∂q.meas - ∫ x, x i ^ 2 ∂γ.meas) +
        ε.1 * ((crossEntropy ε ρ q γ).toReal - selfExcess ε ρ q) ∧
    entFunctional ε ρ γ q - entFunctional ε ρ γ γ = ε.1 * ((InformationTheory.klDiv q.meas γ.meas).toReal +
      (crossEntropy ε ρ q γ).toReal - selfExcess ε ρ q) := by sorry
-- N100a, l. 4425–4426
theorem two_mul_selfExcess_eq (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) {q : PTwo (E d)} (hKL : InformationTheory.klDiv q.meas γ.meas ≠ ⊤) :
    2 * selfExcess ε ρ q = (InformationTheory.klDiv q.meas γ.meas).toReal - (crossEntropy ε ρ q q).toReal := by sorry
-- N100b, l. 4433–4453
theorem crossEntropy_le_dist_sq (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) {βs ρs : ℝ} (hβs : IsGreatest (range β) βs) (hρs : IsGreatest (range ρ) ρs)
    (q : PTwo (E d)) :
    (crossEntropy ε ρ q γ).toReal ≤ ρs / (2 * ε.1) * dist q γ ^ 2 ∧
    ENNReal.ofReal (dist q γ ^ 2) ≤ ENNReal.ofReal (2 * βs) * InformationTheory.klDiv q.meas γ.meas := by sorry
end SGF
section
open scoped ContDiff
namespace SGF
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
end SGF
end
namespace SGF
section
variable {d : ℕ}
section
variable {Ω : Fin d → Type} [∀ i, MeasurableSpace (Ω i)] (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the scalar label `i` placed on the `i`-th axis of the product space -/
def axisLp (i : Fin d) : Lp ℝ 2 (P i) →L[ℝ] Lp (E d) 2 (Measure.pi P) :=
  ((ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ) : E d)).compLpL 2 (Measure.pi P)).comp
    (Lp.compMeasurePreservingₗᵢ ℝ (Function.eval i) (measurePreserving_eval P i)).toContinuousLinearMap
/-- independent scalar labels, as one label in the product -/
def piLp (X : ∀ i, Lp ℝ 2 (P i)) : Lp (E d) 2 (Measure.pi P) := ∑ i, axisLp P i (X i)
end
/-- the product of laws on the line -/
def piLaw (r : Fin d → PTwo ℝ) : PTwo (E d) := lawOf (piLp (fun i => (r i).meas) fun i => idLp (r i))
variable {ε : Coeff} {r s : Fin d → PTwo ℝ} {f g : Fin d → ℝ → ℝ}
-- N111, l. 4834
/-- **sums of potentials of the factors are potentials of the products** -/
theorem IsDualPair.piLaw (h : ∀ i, IsDualPair ε (r i) (s i) (f i) (g i)) :
    IsDualPair ε (piLaw r) (piLaw s) (fun x => ∑ i, f i (x i)) fun y => ∑ i, g i (y i) := by sorry
end
section
variable {d : ℕ}
-- N111, l. 4834
/-- **the velocity field of a product** acts on each coordinate -/
theorem ae_velocity_piLaw (ε : Coeff) (r s : Fin d → PTwo ℝ) :
    ∀ᵐ x ∂(piLaw r).meas, ∀ i, velocity ε (piLaw r) (piLaw s) x i = velocity ε (r i) (s i) (x i) := by sorry
-- N111, l. 4834
/-- **the flow preserves products** -/
theorem IsFlow.piLaw {ε : ℝ → Coeff} {p : Fin d → PTwo ℝ} {q : Fin d → ℝ → PTwo ℝ} (h : ∀ i, IsFlow ε (p i) (q i)) :
    IsFlow ε (piLaw p) fun t => SGF.piLaw fun i => q i t := by sorry
-- N111, l. 4834
/-- **`W₂²` adds over the factors** -/
theorem dist_piLaw_sq (r s : Fin d → PTwo ℝ) : dist (piLaw r) (piLaw s) ^ 2 = ∑ i, dist (r i) (s i) ^ 2 := by sorry
end
end SGF
section
open scoped ContDiff
namespace SGF
variable {d : ℕ} {ε : Coeff} {m : ℝ}
-- N111, l. 4834
/-- **the factors of the flow**: with a separable strongly convex target, the flow from a product law is the product of
the flows on the line -/
theorem IsFlow.eq_piLaw {r s : Fin d → PTwo ℝ} {U : Fin d → ℝ → ℝ} (hm : 0 < m) (hU : ∀ i, ContDiff ℝ 2 (U i))
    (hmU : ∀ i x, m ≤ iteratedDeriv 2 (U i) x) (hs : ∀ i, HasPotential (s i) (U i)) {q : ℝ → PTwo (E d)}
    (hq : IsFlow (fun _ => ε) (SGF.piLaw s) q) (h0 : q 0 = SGF.piLaw r) :
    ∃ Q : Fin d → ℝ → PTwo ℝ, (∀ i, IsFlow (fun _ => ε) (s i) (Q i) ∧ Q i 0 = r i) ∧
      ∀ t, 0 ≤ t → q t = SGF.piLaw fun i => Q i t := by sorry
end SGF
end
namespace SGF
variable {d : ℕ} {ε : Coeff} {r s : Fin d → PTwo ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- a family of pairs of reals as a pair of vectors -/
def pairLp (w : Fin d → ℝ × ℝ) : E d × E d := (WithLp.toLp 2 fun i => (w i).1, WithLp.toLp 2 fun i => (w i).2)
-- N111, l. 4834
/-- **the optimal plan of the products is the product of the optimal plans** -/
theorem IsOptimalPlan.piLaw {π : Fin d → Measure (ℝ × ℝ)} (h : ∀ i, IsOptimalPlan ε (r i) (s i) (π i)) :
    IsOptimalPlan ε (piLaw r) (piLaw s) ((Measure.pi π).map pairLp) := by sorry
end SGF
section
open scoped ContDiff
namespace SGF
section
variable {ρ a b n : ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `Pu(x) = ∫ u dP(x,·)`, `P(x,·) = N(ρx, 1-ρ²)`, on the line -/
def lineAverage (ρ : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, u y ∂gaussianReal (ρ * x) (1 - ρ ^ 2).toNNReal
/-- `u_b(x) = 1 + a cos(νx) + b cos x`, l. 4759 -/
def delayFactor (a b n x : ℝ) : ℝ := 1 + a * Real.cos (n * x) + b * Real.cos x
/-- `F_b = u_b Pu_b / ⟨u_b, Pu_b⟩`, l. 4760 -/
def delayProduct (ρ a b n x : ℝ) : ℝ :=
  delayFactor a b n x * lineAverage ρ (delayFactor a b n) x /
    ∫ y, delayFactor a b n y * lineAverage ρ (delayFactor a b n) y ∂gaussianReal 0 1
/-- `Ψ(b) = ∫ (x²-1) u_b Pu_b dγ`, l. 4765 -/
def delayVariance (ρ a n b : ℝ) : ℝ :=
  ∫ x, (x ^ 2 - 1) * (delayFactor a b n x * lineAverage ρ (delayFactor a b n) x) ∂gaussianReal 0 1
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the potential of `F_b γ` -/
def delayPotential (ρ a b n x : ℝ) : ℝ := x ^ 2 / 2 + Real.log (√(2 * Real.pi)) - Real.log (delayProduct ρ a b n x)
end
-- N110, l. 4815; N112, l. 4855
/-- **(scalar-delay), l. 4815, for the density `p^(ν) = F_{b_ν} γ` of l. 4757-4791**, with its normalisation, curvature and
the displacement (onedtravel), l. 4855 -/
theorem scalar_delay_density (ε : Coeff) {m L ρ : ℝ} (hm : m < 1) (hL : 1 < L) (hρ : IsCorrelation ε 1 ρ) :
    ∃ a₁ > 0, a₁ ≤ 1 / 20 ∧ ∃ C > 0, ∃ ν₀ ≥ 1, ∀ a₀ ν : ℝ, 0 < a₀ → a₀ ≤ a₁ → ν₀ ≤ ν →
      ∃ b : ℝ, |b| ≤ C * (a₀ / ν ^ 2) * Real.exp (-((1 - ρ ^ 2) / 2 * ν ^ 2)) ∧ delayVariance ρ (a₀ / ν ^ 2) ν b = 0 ∧
        (AnalyticOnNhd ℝ (delayPotential ρ (a₀ / ν ^ 2) b ν) univ ∧
          (∀ x, delayPotential ρ (a₀ / ν ^ 2) b ν (-x) = delayPotential ρ (a₀ / ν ^ 2) b ν x) ∧
          (∀ x, |iteratedDeriv 2 (delayPotential ρ (a₀ / ν ^ 2) b ν) x - 1| ≤ C * a₀ ∧
            m ≤ iteratedDeriv 2 (delayPotential ρ (a₀ / ν ^ 2) b ν) x ∧
            iteratedDeriv 2 (delayPotential ρ (a₀ / ν ^ 2) b ν) x ≤ L) ∧
          ∫ x, Real.exp (-delayPotential ρ (a₀ / ν ^ 2) b ν x) = 1 ∧
          ∫ x, x ^ 2 * Real.exp (-delayPotential ρ (a₀ / ν ^ 2) b ν x) = 1) ∧
        ∃ p : PTwo ℝ, HasPotential p (delayPotential ρ (a₀ / ν ^ 2) b ν) ∧
          p.meas = (gaussianReal 0 1).withDensity (fun x => ENNReal.ofReal (delayProduct ρ (a₀ / ν ^ 2) b ν x)) ∧
          ∀ γ : PTwo ℝ, γ.meas = gaussianReal 0 1 →
            |(∫ x, Real.cos (ν * x) ∂p.meas - ∫ x, Real.cos (ν * x) ∂γ.meas) -
              a₀ / ν ^ 2 * (1 + Real.exp (-2 * ν ^ 2)) / 2| ≤ C * (a₀ / ν ^ 2) * Real.exp (-((1 - ρ ^ 2) / 2 * ν ^ 2)) ∧
            a₀ / (3 * ν ^ 2) ≤ ∫ x, Real.cos (ν * x) ∂p.meas - ∫ x, Real.cos (ν * x) ∂γ.meas ∧
            sinkhornDiv ε p γ ≤ C * a₀ * (ν ^ 2)⁻¹ * Real.exp (-((1 - ρ ^ 2) / 2 * ν ^ 2)) ∧
            ∀ q₀ s, (q₀, s) = (p, γ) ∨ (q₀, s) = (γ, p) → ∀ q, IsFlow (fun _ => ε) s q → q 0 = q₀ → ∀ t, 0 ≤ t →
              dist (q t) (q 0) ^ 2 ≤ C * a₀ * t * (ν ^ 2)⁻¹ * Real.exp (-((1 - ρ ^ 2) / 2 * ν ^ 2)) := by sorry
end SGF
end
section
open InformationTheory
open scoped ContDiff
namespace SGF
section
variable {d : ℕ} {β ρ : Fin d → ℝ} {γ p : PTwo (E d)} {U : E d → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N186, l. 9211
/-- `ψ = ∇ log (p/γ) = Σ⁻¹y - ∇U(y)`, l. 4970, in an eigenbasis of `Σ = diag(β)` -/
def relScore (β : Fin d → ℝ) (U : E d → ℝ) (y : E d) : E d := WithLp.toLp 2 fun i => (β i)⁻¹ * y i - gradient U y i
-- N186, l. 9211
/-- `J = ∑ J_i`, `J_i = ∫ ψ_i² dp`, l. 4971 -/
def relFisher (β : Fin d → ℝ) (U : E d → ℝ) (p : PTwo (E d)) : ℝ := ∑ i, ∫ y, relScore β U y i ^ 2 ∂p.meas
end
section
variable {d : ℕ} {ε : Coeff} {β ρ : Fin d → ℝ} {γ p : PTwo (E d)} {U : E d → ℝ} {m L : ℝ}
-- N115, l. 4993
/-- l. 5021–5027: (HR) for `(q,p)` and for `(p,p)` -/
theorem sinkhornDiv_split_target (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) (hKL : klDiv p.meas γ.meas ≠ ⊤) (q : PTwo (E d)) :
    sinkhornDiv ε q p / ε.1 = (crossEntropy ε ρ q p).toReal + selfExcess ε ρ q + selfExcess ε ρ p - (klDiv p.meas γ.meas).toReal ∧
    sinkhornDiv ε q p / ε.1 = (crossEntropy ε ρ q p).toReal + selfExcess ε ρ q -
      ((crossEntropy ε ρ p p).toReal + (klDiv p.meas γ.meas).toReal) / 2 ∧
    sinkhornDiv ε q p / ε.1 ≤ (crossEntropy ε ρ q p).toReal + selfExcess ε ρ q := by sorry
-- N115, l. 4993
/-- l. 5036–5040: `ε ℋ(q,p) ≤ (1/2) ∑ ρ_i E|L_i(Y) + (ε/2)ψ_i(Y)|² ≤ ∑ ρ_i (D_{c,i} + (ε²/4)J_i)` -/
theorem crossEntropy_target_le (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hp : HasPotential p U) (hβ : ∀ i, ∫ y, y i ^ 2 ∂p.meas = β i) (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) (q : PTwo (E d)) :
    crossEntropy ε ρ q p ≠ ⊤ ∧
    ε.1 * (crossEntropy ε ρ q p).toReal ≤
      2⁻¹ * ∑ i, ρ i * ∫ y, ((ρ i * y i - condMean ε p q y i + ε.1 / 2 * relScore β U y i) + ε.1 / 2 * relScore β U y i) ^ 2 ∂p.meas ∧
    2⁻¹ * ∑ i, ρ i * ∫ y, ((ρ i * y i - condMean ε p q y i + ε.1 / 2 * relScore β U y i) + ε.1 / 2 * relScore β U y i) ^ 2 ∂p.meas ≤
      ∑ i, ρ i * (crossDefect ε q p (EuclideanSpace.basisFun (Fin d) ℝ i) (ρ i) (relScore β U) +
        ε.1 ^ 2 / 4 * ∫ y, relScore β U y i ^ 2 ∂p.meas) := by sorry
-- N114, l. 4989; N115, l. 4993
/-- **(static) and (point)**, l. 4989–4993. The constants `ρ_i` solve `β_i(1-ρ_i²) = ερ_i`, `a_i = ρ_i + ρ_i⁻¹`,
`β_i = E Y_i²`, and `β_*` is the largest `β_i` -/
theorem target_comparison [NeZero d] (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hp : HasPotential p U) (hβ : ∀ i, ∫ y, y i ^ 2 ∂p.meas = β i) (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) (q : PTwo (E d)) :
    let e := EuclideanSpace.basisFun (Fin d) ℝ
    let Ds i := selfDefect ε q (e i) (ρ i)
    let Dc i := crossDefect ε q p (e i) (ρ i) (relScore β U)
    let J i := ∫ y, relScore β U y i ^ 2 ∂p.meas
    (∀ i, Ds i + Dc i = β i - ∫ x, x i ^ 2 ∂q.meas - aCoeff (ρ i) * ∫ x, x i * velocity ε q p x i ∂q.meas + ε.1 ^ 2 / 4 * J i) ∧
    sinkhornDiv ε q p ≤ ∑ i, (β i / ε.1 * Ds i + ρ i * (Dc i + ε.1 ^ 2 / 4 * J i)) ∧
    ∀ βs, IsGreatest (range β) βs →
      ∑ i, (β i / ε.1 * Ds i + ρ i * (Dc i + ε.1 ^ 2 / 4 * J i)) ≤
        βs / ε.1 * defect ε q p e ρ (relScore β U) + ε.1 ^ 2 / 4 * relFisher β U p := by sorry
-- N115, l. 4993
/-- **the consequences at a stationary measure, l. 4996–5000** -/
theorem stationary_defect (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hp : HasPotential p U) (hc : ∫ y, y ∂p.meas = 0) (hβ : ∀ i, ∫ y, y i ^ 2 ∂p.meas = β i)
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) {s : PTwo (E d)} (hs : IsStationary ε s p) :
    defect ε s p (EuclideanSpace.basisFun (Fin d) ℝ) ρ (relScore β U) =
      totalVar p - totalVar s + ε.1 ^ 2 / 4 * relFisher β U p ∧
    (s ∈ stationaryAbove ε p ↔
      defect ε s p (EuclideanSpace.basisFun (Fin d) ℝ) ρ (relScore β U) ≤ ε.1 ^ 2 / 4 * relFisher β U p) := by sorry
-- N116, l. 5055
/-- **N116, l. 5050–5056**: the time integral of the two squares for a target which need not be Gaussian;
`ℱ_p = entFunctional ε ρ p`, that is `εH(q) + (1/2) ∑ a_i ∫ x_i² dq - A(q,p) - A(q,q)/2` -/
theorem IsFlow.integral_defect_target (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hp : HasPotential p U) (hβ : ∀ i, ∫ y, y i ^ 2 ∂p.meas = β i) (hρ : ∀ i, IsCorrelation ε (β i) (ρ i))
    (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β)) {q : ℝ → PTwo (E d)} (hq : IsFlow (fun _ => ε) p q)
    (hKL : klDiv (q 0).meas γ.meas ≠ ⊤) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t => defect ε (q t) p (EuclideanSpace.basisFun (Fin d) ℝ) ρ (relScore β U)) volume 0 T ∧
    ∫ t in (0 : ℝ)..T, defect ε (q t) p (EuclideanSpace.basisFun (Fin d) ℝ) ρ (relScore β U) =
      (∫ t in (0 : ℝ)..T, (∑ i, β i - ∫ x, ‖x‖ ^ 2 ∂(q t).meas)) -
        2⁻¹ * ∑ i, aCoeff (ρ i) * (∫ x, x i ^ 2 ∂(q T).meas - ∫ x, x i ^ 2 ∂(q 0).meas) + ε.1 ^ 2 / 4 * relFisher β U p * T ∧
    ∫ t in (0 : ℝ)..T, defect ε (q t) p (EuclideanSpace.basisFun (Fin d) ℝ) ρ (relScore β U) =
      entFunctional ε ρ p (q 0) - entFunctional ε ρ p (q T) + ε.1 ^ 2 / 4 * relFisher β U p * T := by sorry
end
end SGF
end

end

end
