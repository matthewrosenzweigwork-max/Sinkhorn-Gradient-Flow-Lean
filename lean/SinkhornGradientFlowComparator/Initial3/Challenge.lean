module

public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Stability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry
public import Mathlib

/-!
# The Sinkhorn gradient flow from Gaussian initial laws, part 3 of 11

Statements from M. Rosenzweig, *Convergence and nonconvergence of the Wasserstein gradient flow of the Sinkhorn
divergence*, manuscript dated December 26, 2026. Proposition 7.3: For small steps the averaged dissipation and the
divergence of the population iteration are bounded in terms of the relative Fisher information.

It also states 29 further claims of the text, the proofs and the appendices (l. 2084 to 18505 of the manuscript), for
example: m_phi(p) <= C (1+log_+(1/J))^{-1/2}; zero if J = 0; monotonicity of the update in ranks of a scalar or
radial factor; local bound for V by the two squares; averaged bound for D(Q_j) by J, 1/(nh), mean divergence and
speed; circulant coupling matrix D_ab.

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
/-- divergence of a vector field -/
def divergence (F : V → V) (x : V) : ℝ := LinearMap.trace ℝ V (fderiv ℝ F x).toLinearMap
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
-- N021, l. 1132
/-- (s2:W) -/
def stationaryAbove (ε : Coeff) (p : PTwo V) : Set (PTwo V) := {s | IsStationary ε s p ∧ totalVar p ≤ totalVar s}
end SGF
end
namespace SGF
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
section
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
end
end SGF
section
open scoped ContDiff
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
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
/-- `e` diagonalises the covariance of `p` with eigenvalues `β` -/
def IsEigenbasis {ι : Type} [DecidableEq ι] [Fintype ι] (p : PTwo V) (e : OrthonormalBasis ι ℝ V) (β : ι → ℝ) : Prop :=
  ∀ i j, covarianceBilin p.meas (e i) (e j) = if i = j then β i else 0
-- N186, l. 9211
/-- `ψ = ∇ log (p/γ)` for the centred Gaussian `γ` of the same covariance -/
def relativeScore {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℝ V) (β : ι → ℝ) (U : V → ℝ) (y : V) : V :=
  ∑ i, (⟪e i, y⟫ / β i) • e i - gradient U y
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
/-- `x^α` -/
def monomialAt (α : ι →₀ ℕ) (x : EuclideanSpace ℝ ι) : ℝ := ∏ i, x i ^ α i
/-- `m_α(μ) = ∫ x^α dμ` -/
def rawMoment (μ : Measure (EuclideanSpace ℝ ι)) (α : ι →₀ ℕ) : ℝ := ∫ x, monomialAt α x ∂μ
open Classical in

/-- multi-indices of order `n` -/
def ofOrder (ι : Type) [Fintype ι] (n : ℕ) : Finset (ι →₀ ℕ) := Finset.finsuppAntidiag Finset.univ n
/-- the moments of `q` (left) and of `p` (right) as independent variables -/
abbrev MomentVar (ι : Type) := (ι →₀ ℕ) ⊕ (ι →₀ ℕ)
/-- the values of the moment variables for the pair `(q, p)` -/
def momentPoint (q p : Measure (EuclideanSpace ℝ ι)) : MomentVar ι → ℝ := Sum.elim (rawMoment q) (rawMoment p)
-- N363, l. 15522
/-- `J_n(x) = Σ_{1 ≤ |α| ≤ n} (∂E_n/∂m_α(q)) x^α` -/
def momentJ (En : MvPolynomial (MomentVar ι) ℝ) (n : ℕ) (q p : Measure (EuclideanSpace ℝ ι))
    (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, ∑ α ∈ ofOrder ι k,
    MvPolynomial.eval (momentPoint q p) (MvPolynomial.pderiv (Sum.inl α) En) * monomialAt α x
/-- `(x, H)` as one vector -/
def joinE (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) : EuclideanSpace ℝ (ι ⊕ κ) :=
  WithLp.toLp 2 (Sum.elim x y)
end
/-- `w` is the logarithm of the forward partition function `∫ e^{(x·y - g(y))/ε} dν(y)` with `w(0) = 0` -/
def IsLogPartition (ε : Coeff) (q ν : PTwo V) (w : V → ℝ) : Prop :=
  ∃ f g, IsDualPair ε q ν f g ∧ ∀ x, w x = Real.log
    ((∫ y, Real.exp ((⟪x, y⟫ - g y) / ε.1) ∂ν.meas) / ∫ y, Real.exp ((⟪(0 : V), y⟫ - g y) / ε.1) ∂ν.meas)
-- existence statement behind a definition
theorem existsUnique_logPartition (ε : Coeff) (q ν : PTwo V) : ∃! w, IsLogPartition ε q ν w := by sorry
/-- the logarithm of the partition function, whose gradient, times `ε`, is the conditional mean: the unique function given by `existsUnique_logPartition` -/
def logPartition (ε : Coeff) (q ν : PTwo V) : V → ℝ := (existsUnique_logPartition ε q ν).choose
/-- `J(x) = t⁻¹ (w_{q,q}(x) - w_{q,p}(x))`, `t⁻¹ = ε` -/
def energyJ (ε : Coeff) (q p : PTwo V) (x : V) : ℝ := ε.1 * (logPartition ε q q x - logPartition ε q p x)
-- N363, l. 15522
/-- the remainder `𝓡 = J - Σ_{n ≤ 49} t^{n-1} J_n` -/
def remainderJ {ι : Type} [Fintype ι] (En : ℕ → MvPolynomial (MomentVar ι) ℝ) (ε : Coeff)
    (q p : PTwo (EuclideanSpace ℝ ι)) (x : EuclideanSpace ℝ ι) : ℝ :=
  energyJ ε q p x - ∑ n ∈ Finset.Icc 1 49, ε.1⁻¹ ^ (n - 1) * momentJ (En n) n q.meas p.meas x
/-- block coordinates `x = (u, z) ∈ ℝ^{J-1} × ℝ^e`; the block dimension is `d = J - 1 + e` -/
abbrev Blk (J e : ℕ) := EuclideanSpace ℝ (Fin (J - 1) ⊕ Fin e)
/-- sites, weights, groups, and the pairing `x_i ↦ -x_i` -/
structure SiteArray (J e : ℕ) where
  n : ℕ
  x : Fin n → Blk J e
  a : Fin n → ℝ
  c : Fin n → ZMod J
  opp : Equiv.Perm (Fin n)
section
variable {J e e' : ℕ} [NeZero J]
/-- `F = h_{c(i)+c(j)}` -/
def nodeF (h : ZMod J → ℝ) (S : SiteArray J e) (S' : SiteArray J e') (ij : Fin S.n × Fin S'.n) : ℝ :=
  h (S.c ij.1 + S'.c ij.2)
-- N365, l. 16509
/-- (ng:eq:code-D) -/
def codeD (v : ZMod J → E (J - 1)) (η : ℝ) (h : ZMod J → ℝ) (S : SiteArray J e) (S' : SiteArray J e')
    (a b : Fin (J - 1)) : ℝ :=
  η ^ 2 * ∑ i, ∑ j, S.a i * S'.a j * (nodeF h S S' (i, j) * v (S.c i) a * v (S'.c j) b)
end
section
variable {ι : Type} [Fintype ι]
/-- a point without its last coordinate -/
def firstPart (z : EuclideanSpace ℝ (ι ⊕ Unit)) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => z (.inl i)
/-- the last coordinate -/
def lastPart (z : EuclideanSpace ℝ (ι ⊕ Unit)) : ℝ := z (.inr ())
/-- the point with first part `y` and last coordinate `h` -/
def withLast (y : EuclideanSpace ℝ ι) (h : ℝ) : EuclideanSpace ℝ (ι ⊕ Unit) := joinE y (WithLp.toLp 2 fun _ => h)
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
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p q γ : PTwo V} {h R : ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `T = Id + h V_{q,p}` -/
def stepMap (ε : Coeff) (p : PTwo V) (h : ℝ) (q : PTwo V) (x : V) : V := x + h • velocity ε q p x
set_option bootstrap.genMatcherCode false in
/-- `X_j` as a function of the initial position -/
def iterMap (ε : Coeff) (p : PTwo V) (h : ℝ) (γ : PTwo V) : ℕ → V → V
  | 0 => fun x => x
  | j + 1 => fun x => stepMap ε p h (iterate ε p (fun _ => h) γ j) (iterMap ε p h γ j x)
end SGF
end
namespace SGF
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- l. 8986–8998: `f` is strictly increasing on `[-r, r]`, exceeds `r/2` to the right and is below `-r/2` to the left -/
structure IsRankUpdate (r : ℝ) (f : ℝ → ℝ) : Prop where
  continuous : Continuous f
  strictMonoOn : StrictMonoOn f (Icc (-r) r)
  right : ∀ s, r ≤ s → r / 2 < f s
  left : ∀ s, s ≤ -r → f s < -(r / 2)
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p q ν : PTwo V}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
theorem hasFiniteMoment_factor (q : PTwo V) (W : Submodule ℝ V) :
    AEMeasurable (fun x => W.orthogonalProjectionOnto x) q.meas ∧
      HasFiniteMoment 2 (q.meas.map fun x => W.orthogonalProjectionOnto x) := by sorry
/-- the law of the projection to `W` -/
def factor (q : PTwo V) (W : Submodule ℝ V) : PTwo W :=
  .mk ⟨q.meas.map fun x => W.orthogonalProjectionOnto x,
    (Measure.isProbabilityMeasure_map_iff (hasFiniteMoment_factor q W).1).2 inferInstance⟩ (hasFiniteMoment_factor q W).2
/-- the first assumption of Theorem s2:exclusion: the projections to the subspaces of an orthogonal decomposition are
independent -/
def IndepFactors {ι : Type} (W : ι → Submodule ℝ V) (q : PTwo V) : Prop :=
  iIndepFun (fun i x => (W i).orthogonalProjectionOnto x) q.meas
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → Submodule ℝ V} {f g : ∀ i, W i → ℝ}
-- N178a, l. 8967–8975
/-- **sums of potentials of the factors are potentials**, l. 8969–8974 -/
theorem isDualPair_of_indepFactors (hW : OrthogonalFamily ℝ (fun i => W i) fun i => (W i).subtypeₗᵢ) (hs : (⨆ i, W i) = ⊤)
    (hq : IndepFactors W q) (hν : IndepFactors W ν)
    (h : ∀ i, IsDualPair ε (factor q (W i)) (factor ν (W i)) (f i) (g i)) :
    IsDualPair ε q ν (fun x => ∑ i, f i ((W i).orthogonalProjectionOnto x))
      fun y => ∑ i, g i ((W i).orthogonalProjectionOnto y) := by sorry
-- N178a, l. 8967–8975
/-- the conditional means act on each factor, l. 8974 -/
theorem condMean_factor (ε : Coeff) (hW : OrthogonalFamily ℝ (fun i => W i) fun i => (W i).subtypeₗᵢ) (hs : (⨆ i, W i) = ⊤)
    (hq : IndepFactors W q) (hν : IndepFactors W ν) (h : HasGaussianMoment ν.meas ∨ ν = q) (x : V) (i : ι) :
    (W i).orthogonalProjectionOnto (condMean ε q ν x) =
      condMean ε (factor q (W i)) (factor ν (W i)) ((W i).orthogonalProjectionOnto x) := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {p q γ : PTwo V}
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → Submodule ℝ V}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N178a, l. 8967–8975
theorem iterMap_factor (ε : Coeff) (hW : OrthogonalFamily ℝ (fun i => W i) fun i => (W i).subtypeₗᵢ) (hs : (⨆ i, W i) = ⊤)
    (hγ : IndepFactors W γ) (hp : IndepFactors W p) (hG : HasGaussianMoment p.meas) (h : ℝ) (j : ℕ) (x : V) (i : ι) :
    (W i).orthogonalProjectionOnto (iterMap ε p h γ j x) =
      iterMap ε (factor p (W i)) h (factor γ (W i)) j ((W i).orthogonalProjectionOnto x) := by sorry
end
/-- invariance under all linear isometries -/
def IsRadialLaw (q : PTwo V) : Prop := ∀ R : V ≃ₗᵢ[ℝ] V, q.meas.map R = q.meas
end
section
variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U] {e : U}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the signed coordinate along a unit vector of a line, or the radius -/
def IsFactorCoord (φ : U → ℝ) : Prop :=
  (Module.finrank ℝ U = 1 ∧ ∃ e : U, ‖e‖ = 1 ∧ φ = fun x => ⟪x, e⟫) ∨ φ = fun x => ‖x‖
end
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- an orthogonal decomposition into one-dimensional or radial factors of `p` -/
def IsLineRadialDecomposition {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {ι : Type} (W : ι → Submodule ℝ V) (p : PTwo V) : Prop :=
  OrthogonalFamily ℝ (fun i => W i) (fun i => (W i).subtypeₗᵢ) ∧ (⨆ i, W i) = ⊤ ∧ IndepFactors W p ∧
    ∀ i, Module.finrank ℝ (W i) = 1 ∨ IsRadialLaw (factor p (W i))
-- N178a, l. 8967–8975
theorem isProductOfLineOrRadial_iff {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (p : PTwo V) : IsProductOfLineOrRadial p ↔
      ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (W : ι → Submodule ℝ V), IsLineRadialDecomposition W p := by sorry
-- N178a, l. 8967–8975
/-- **the product structure of every `Q_j`**, l. 8967–8979: the same subspaces decompose `Q_j`, the radial factors stay
radial, and the laws of the factors are the iterates of the factors -/
theorem IsLineRadialDecomposition.iterate {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → Submodule ℝ V} {p γ : PTwo V}
    (hW : IsLineRadialDecomposition W p) (hG : HasGaussianMoment p.meas) (hγ : γ.meas = stdGaussian V) (ε : Coeff)
    (h : ℕ → ℝ) (j : ℕ) : IsLineRadialDecomposition W (iterate ε p h γ j) ∧
      (∀ i, factor (iterate ε p h γ j) (W i) = SGF.iterate ε (factor p (W i)) h (factor γ (W i)) j) ∧
      ∀ i, IsRadialLaw (factor p (W i)) → IsRadialLaw (factor (iterate ε p h γ j) (W i)) := by sorry
-- N178, l. 8996; N179, l. 9003
/-- **(ng:order)** and **(ng:ranks)** along the iteration, l. 8980–9041. For every factor there are a one-dimensional
variable `φ` (signed coordinate or radius) and its updates `f_j`; `F_j` is the law of `φ` at step `j`. The initial positions
whose rank lies in `(η, 1-η)` stay in the ball of radius `r/2` of the factor at every step. -/
theorem factor_ranks (d : ℕ) [NeZero d] (ε : Coeff) : ∃ a C ζ : ℝ, 0 < a ∧ 0 < C ∧ 0 < ζ ∧ ζ ≤ 1 ∧
    ∀ (γ p : PTwo (E d)) (U : E d → ℝ), γ.meas = stdGaussian (E d) → IsMatchedTarget ε p U →
      ∀ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (W : ι → Submodule ℝ (E d)), IsLineRadialDecomposition W p →
      ∀ h δ r η : ℝ, 0 < h → h ≤ ζ → 0 < δ → δ ^ 2 ≤ ζ → d * h ≤ δ ^ 2 → r = δ / √h / √d →
      η = C * Real.exp (-(a * (r / 2) ^ 2)) → ∀ i, W i ≠ ⊥ → ∃ (φ : W i → ℝ) (f : ℕ → ℝ → ℝ) (F : ℕ → Measure ℝ),
        IsFactorCoord φ ∧ (∀ j, IsRankUpdate r (f j)) ∧
        (∀ j, F j = (iterate ε p (fun _ => h) γ j).meas.map fun x => φ ((W i).orthogonalProjectionOnto x)) ∧
        (∀ j x, φ ((W i).orthogonalProjectionOnto (stepMap ε p h (iterate ε p (fun _ => h) γ j) x)) =
          f j (φ ((W i).orthogonalProjectionOnto x))) ∧
        (∀ j y, |y| < r / 2 → ∃ z ∈ Ioo (-r) r, f j z = y ∧ {s | f j s ≤ y} = {s | s ≤ z} ∧
          cdf (F (j + 1)) y = cdf (F j) z) ∧
        (∀ j u, u ∈ Ioo η (1 - η) → f j ((F j).quantile u) = (F (j + 1)).quantile u ∧ |(F j).quantile u| < r / 2) ∧
        ∃ S : Set ℝ, MeasurableSet S ∧ (F 0).real Sᶜ ≤ 2 * η ∧ ∀ x, φ ((W i).orthogonalProjectionOnto x) ∈ S →
          ∀ j, ‖(W i).orthogonalProjectionOnto (iterMap ε p h γ j x)‖ < r / 2 := by sorry
end SGF
section
open scoped ContDiff
namespace SGF
section
variable {d : ℕ} {ε : Coeff} {q p : PTwo (E d)} {U f g : E d → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `L(y)·u + (ε/2) ψ(y)·u`, with `g(y) = E[X | Y = y]` and `ψ(y)·u = y·u/β - ∇U(y)·u` -/
def crossM (ε : Coeff) (q p : PTwo (E d)) (U : E d → ℝ) (u : E d) (β ρ : ℝ) (y : E d) : ℝ :=
  ρ * ⟪y, u⟫ - ⟪condMean ε p q y, u⟫ + ε.1 * (⟪y, u⟫ / β - ⟪gradient U y, u⟫)
end
section
variable {d : ℕ} {ε : Coeff} {q p : PTwo (E d)} {U f g : E d → ℝ} {a : ℝ} {e : OrthonormalBasis (Fin d) ℝ (E d)} {β ρ : Fin d → ℝ}
-- N188, l. 9292; N189, l. 9294
/-- the average of the second moment of `L(Y) + (ε/2)ψ(Y)` given `X = x` -/
theorem integral_crossM_sq (h : IsMatchedTarget ε p U) (hd : IsDualPair ε q p f g) (i : Fin d) :
    Integrable (fun x => ∫ y, crossM ε q p U (e i) (β i) (ρ i) y ^ 2 ∂rowLaw ε p g x) q.meas ∧
    ∫ x, ∫ y, crossM ε q p U (e i) (β i) (ρ i) y ^ 2 ∂rowLaw ε p g x ∂q.meas ≤
      2 * crossDefect ε q p (e i) (ρ i) (relativeScore e β U) + ε.1 ^ 2 / 2 * ∫ y, ⟪relativeScore e β U y, e i⟫ ^ 2 ∂p.meas := by sorry
-- N188, l. 9292; N189, l. 9294
/-- **(ng:localV)** and **(ng:localDV)** -/
theorem exists_local_bound (d : ℕ) (ε : Coeff) (ha : 0 < a) (M : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ gaussianSet (E d) a M, ∀ p ∈ gaussianSet (E d) a M, ∀ U, IsMatchedTarget ε p U →
      ∀ (e : OrthonormalBasis (Fin d) ℝ (E d)) (β ρ : Fin d → ℝ), IsEigenbasis p e β → (∀ i, IsCorrelation ε (β i) (ρ i)) →
      let ψ := relativeScore e β U
      let J := ∫ y, ‖ψ y‖ ^ 2 ∂p.meas
      ∫ x, ‖velocity ε q p x‖ ^ 2 ∂q.meas ≤ C * (defect ε q p e ρ ψ + J) ∧
      ∀ R, 1 ≤ R → ∫ x in Metric.closedBall 0 R, hsSq (fderiv ℝ (velocity ε q p) x) ∂q.meas ≤
        C * (1 + R ^ 2) * (defect ε q p e ρ ψ + J) := by sorry
end
section
variable {d : ℕ} {q p : PTwo (E d)} {U : E d → ℝ} {e : OrthonormalBasis (Fin d) ℝ (E d)} {β ρ : Fin d → ℝ}
-- N192, l. 9404
/-- **(ng:sum)**, l. 9397, times `n h` -/
theorem defect_sum (d : ℕ) [NeZero d] (ε : Coeff) : ∃ C : ℝ, 0 < C ∧
    ∀ (γ p : PTwo (E d)) (U : E d → ℝ) (e : OrthonormalBasis (Fin d) ℝ (E d)) (β ρ : Fin d → ℝ),
      γ.meas = stdGaussian (E d) → IsMatchedTarget ε p U → IsEigenbasis p e β → (∀ i, IsCorrelation ε (β i) (ρ i)) →
      ∀ h : ℝ, 0 ≤ h → h ≤ 1 → ∀ n : ℕ,
      h * ∑ j ∈ Finset.range n, defect ε (iterate ε p (fun _ => h) γ j) p e ρ (relativeScore e β U) ≤
        n * h * (ε.1 ^ 2 / 4 * ∫ y, ‖relativeScore e β U y‖ ^ 2 ∂p.meas) + C +
          ε.1 * (h * ∑ j ∈ Finset.range n, ∫ x, divergence (velocity ε (iterate ε p (fun _ => h) γ j) p) x
            ∂(iterate ε p (fun _ => h) γ j).meas) +
          C * h ^ 2 * ∑ j ∈ Finset.range n, ∫ x, ‖velocity ε (iterate ε p (fun _ => h) γ j) p x‖ ^ 2
            ∂(iterate ε p (fun _ => h) γ j).meas := by sorry
end
-- N192, l. 9404
/-- l. 9406–9418: a bound of the divergence as in (ng:det) at the index `n` gives (ng:avg) at `n`; the constants do not depend on
`δ` -/
theorem defect_average_of_divergence (d : ℕ) [NeZero d] (ε : Coeff) {A : ℝ} (hA : 0 < A) : ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ ≤ 1 ∧
    ∀ (γ p : PTwo (E d)) (U : E d → ℝ) (e : OrthonormalBasis (Fin d) ℝ (E d)) (β ρ : Fin d → ℝ),
      γ.meas = stdGaussian (E d) → IsMatchedTarget ε p U → IsEigenbasis p e β → (∀ i, IsCorrelation ε (β i) (ρ i)) →
      ∀ h δ : ℝ, 0 < h → 0 < δ → δ ^ 2 ≤ θ → h ≤ δ ^ 2 → ∀ (c : ℝ) (n : ℕ), 1 ≤ n →
      h * ∑ j ∈ Finset.range n, ∫ x, divergence (velocity ε (iterate ε p (fun _ => h) γ j) p) x
          ∂(iterate ε p (fun _ => h) γ j).meas ≤
        A + A * n * h * Real.exp (-c / h) + h ^ 2 * ∑ j ∈ Finset.range n, ∫ x in Metric.closedBall 0 (δ / √h),
          hsSq (fderiv ℝ (velocity ε (iterate ε p (fun _ => h) γ j) p) x) ∂(iterate ε p (fun _ => h) γ j).meas →
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (defect ε (iterate ε p (fun _ => h) γ j) p e ρ (relativeScore e β U) +
          sinkhornDiv ε (iterate ε p (fun _ => h) γ j) p) ≤
        C * (∫ y, ‖relativeScore e β U y‖ ^ 2 ∂p.meas + 1 / (n * h) + Real.exp (-c / h)) := by sorry
-- N192, l. 9404
/-- l. 9402–9405: in the product case, the average of the defect with the constant `ε²/4` -/
theorem defect_average_sharp (d : ℕ) [NeZero d] (ε : Coeff) : ∃ C h₁ : ℝ, 0 < C ∧ 0 < h₁ ∧
    ∀ (γ p : PTwo (E d)) (U : E d → ℝ) (e : OrthonormalBasis (Fin d) ℝ (E d)) (β ρ : Fin d → ℝ),
      γ.meas = stdGaussian (E d) → IsMatchedTarget ε p U → IsEigenbasis p e β → (∀ i, IsCorrelation ε (β i) (ρ i)) →
      IsProductOfLineOrRadial p → ∀ h : ℝ, 0 < h → h ≤ h₁ → ∀ n : ℕ, 1 ≤ n →
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, defect ε (iterate ε p (fun _ => h) γ j) p e ρ (relativeScore e β U) ≤
        ε.1 ^ 2 / 4 * ∫ y, ‖relativeScore e β U y‖ ^ 2 ∂p.meas + C * (1 / (n * h)) + C * h := by sorry
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- Proposition 7.3, l. 9251–9265; N037, l. 2090
theorem iteration_defect (d : ℕ) [NeZero d] (ε : Coeff) : ∃ b c₀ C h₀ : ℝ, 0 < b ∧ 0 < c₀ ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧
    ∀ (γ p : PTwo (E d)) (U : E d → ℝ) (e : OrthonormalBasis (Fin d) ℝ (E d)) (β ρ : Fin d → ℝ),
      γ.meas = stdGaussian (E d) → IsMatchedTarget ε p U → IsEigenbasis p e β →
      (∀ i, IsCorrelation ε (β i) (ρ i)) →
      let ψ := relativeScore e β U
      let J : ℝ := ∫ y, ‖ψ y‖ ^ 2 ∂p.meas
      let Q (h : ℝ) : ℕ → PTwo (E d) := iterate ε p (fun _ => h) γ
      let D (h : ℝ) (j : ℕ) : ℝ := defect ε (Q h j) p e ρ ψ
      let Avg (h : ℝ) (n : ℕ) : Prop :=
        (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (D h j + sinkhornDiv ε (Q h j) p) ≤
          C * (J + 1 / (n * h) + Real.exp (-c₀ / h))
      (∀ h, 0 < h → h ≤ h₀ → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ Real.exp (b / h) →
        Avg h n ∧ sinkhornDiv ε (Q h n) p ≤ C * (J + 1 / (n * h))) ∧
      (IsProductOfLineOrRadial p → (∀ h, 0 < h → h ≤ h₀ → ∀ n : ℕ, 1 ≤ n → Avg h n) ∧
        limsup (fun h : ℝ => limsup (fun n : ℕ =>
          (((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, D h j : ℝ) : EReal)) atTop) (𝓝[>] 0) ≤ ((ε.1 ^ 2 / 4 * J : ℝ) : EReal)) := by sorry
end
section
variable {d : ℕ} {ε : Coeff} {p : PTwo (E d)} {U : E d → ℝ} {e : OrthonormalBasis (Fin d) ℝ (E d)} {β ρ : Fin d → ℝ}
-- N036, l. 2084; N187, l. 9223
/-- **(point)** in an eigenbasis of `Σ`, with the largest eigenvalue -/
theorem sinkhornDiv_le_defect_eigen [NeZero d] (h : IsMatchedTarget ε p U) (he : IsEigenbasis p e β)
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) (q : PTwo (E d)) :
    sinkhornDiv ε q p ≤ (⨆ i, β i) / ε.1 * defect ε q p e ρ (relativeScore e β U) +
      ε.1 ^ 2 / 4 * ∫ y, ‖relativeScore e β U y‖ ^ 2 ∂p.meas := by sorry
-- N036, l. 2084; N187, l. 9223
/-- **l. 9224–9238**: the two squares, the divergence and the distance at a measure of `𝒲_ε(p)`; `β_*` is the largest eigenvalue -/
theorem stationary_fisher (d : ℕ) [NeZero d] (ε : Coeff) : ∃ C : ℝ, 0 < C ∧ ∀ (p : PTwo (E d)) (U : E d → ℝ)
    (e : OrthonormalBasis (Fin d) ℝ (E d)) (β ρ : Fin d → ℝ), IsMatchedTarget ε p U → IsEigenbasis p e β →
    (∀ i, IsCorrelation ε (β i) (ρ i)) → ∀ s ∈ stationaryAbove ε p,
      let ψ := relativeScore e β U
      let J : ℝ := ∫ y, ‖ψ y‖ ^ 2 ∂p.meas
      let D : ℝ := defect ε s p e ρ ψ
      ∫ x, x ∂s.meas = 0 ∧ D = totalVar p - totalVar s + ε.1 ^ 2 / 4 * J ∧ D ≤ ε.1 ^ 2 / 4 * J ∧
      sinkhornDiv ε s p ≤ (⨆ i, β i) / ε.1 * D + ε.1 ^ 2 / 4 * J ∧ sinkhornDiv ε s p ≤ C * J ∧ (J = 0 → s = p) ∧
      ∀ φ, IsTest φ → gap φ s p ^ 2 ≤ dist s p ^ 2 ∧
        ∀ l : ℝ, 1 ≤ l → dist s p ^ 2 ≤ C / l ^ 2 + C * Real.exp (C * l ^ 2) * √J := by sorry
-- N036, l. 2084; N187, l. 9223
/-- **l. 9239–9245, and l. 2079–2087**: `m_φ(p) ≤ C_{d,ε} (1 + log₊(1/J))^{-1/2}` for `J > 0`, and `m_φ(p) = 0` for `J = 0`. The
number `μ` is `m_φ(p)` as in Theorem 2.12 -/
theorem fisher_test_bound (d : ℕ) [NeZero d] (ε : Coeff) : ∃ C : ℝ, 0 < C ∧ ∀ (p : PTwo (E d)) (U : E d → ℝ)
    (e : OrthonormalBasis (Fin d) ℝ (E d)) (β : Fin d → ℝ), IsMatchedTarget ε p U → IsEigenbasis p e β → ∀ φ, IsTest φ → ∀ μ : ℝ,
      IsGreatest ((fun s => gap φ s p) '' stationaryAbove ε p) μ →
      let J : ℝ := ∫ y, ‖relativeScore e β U y‖ ^ 2 ∂p.meas
      (0 < J → μ ≤ C / √(1 + max 0 (Real.log (1 / J)))) ∧ (J = 0 → μ = 0) := by sorry
end
end SGF
end
namespace SGF.EndText
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `A = 5000 log(1/t)`, l. 18365 -/
def timeA (t : ℝ) : ℝ := 5000 * Real.log (1 / t)
/-- `D = 16 log(1/t)`, l. 18365 -/
def timeD (t : ℝ) : ℝ := 16 * Real.log (1 / t)
end SGF.EndText
namespace SGF.StartText
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- a characteristic curve in the scaled time `τ = t u + const`, on `[r, T]`: `X' = t⁻¹ F_p(X)`, `t⁻¹ = ε` -/
def IsScaledCurve (ε : Coeff) (p : PTwo V) (X : ℝ → Lp V 2 P) (r T : ℝ) : Prop :=
  ∀ τ ∈ Icc r T, HasDerivWithinAt X (ε.1 • drift ε p (X τ)) (Icc r T) τ
end
/-- the solution `f(x)` in `(-1,1)` of `f/(1-f²) = x`, l. 16969 -/
def corrF (x : ℝ) : ℝ := 2 * x / (1 + √(1 + 4 * x ^ 2))
/-- `M_ρ v(u) = ∫ v(ρu + √(1-ρ²) z) dγ(z)`, l. 17028 -/
def mehler {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (ρ : ℝ) (v : ℝ → F) (u : ℝ) : F :=
  ∫ z, v (ρ * u + √(1 - ρ ^ 2) * z) ∂gaussianReal 0 1
/-- the scalar trajectory, l. 16981 -/
structure IsScalar (B t : ℝ) (w : ℝ → ℝ) : Prop where
  start : w 0 = B / 2
  mem : ∀ τ, w τ ∈ Ioo 0 B
  deriv : ∀ τ, HasDerivAt w (t⁻¹ * (B * corrF (t * w τ * B) - w τ * corrF (t * w τ ^ 2))) τ
variable {ι : Type} [Fintype ι]
/-- `x_* = (v(u), w u)` -/
def pathAt (v : ℝ → EuclideanSpace ℝ ι) (w u : ℝ) : EuclideanSpace ℝ (ι ⊕ Unit) := withLast (v u) (w * u)
section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- the even, centred polynomial `Σ_{1 ≤ j ≤ N} H_{2j} w_j` -/
def hermSum (N : ℕ) (w : ℕ → F) (u : ℝ) : F :=
  ∑ j ∈ Finset.Icc 1 N, (Polynomial.aeval u (Polynomial.hermite (2 * j)) : ℝ) • w j
/-- `𝒜 v = b(I - M_{c²})v - t⁻¹ M_d v`, l. 17029 -/
def opA (b t c d : ℝ) (v : ℝ → F) (u : ℝ) : F := b • (v u - mehler (c ^ 2) v u) - t⁻¹ • mehler d v u
/-- its eigenvalue `λ_n = b(1 - c^{2n}) - t⁻¹ d^n`, l. 17202 -/
def eigen (b t c d : ℝ) (n : ℕ) : ℝ := b * (1 - c ^ (2 * n)) - t⁻¹ * d ^ n
/-- `λ_n(τ)` along the scalar trajectory -/
def eigenAt (θ₀ B t : ℝ) (w : ℝ → ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  eigen (1 - θ₀ * t ^ 30) t (corrF (t * w τ * B)) (corrF (t * w τ ^ 2)) n
/-- `I_n(T) = t⁻¹ ∫_{-∞}^T c(r)^n exp(∫_r^T λ_n) dr`, l. 17208 -/
def respI (θ₀ B t : ℝ) (w : ℝ → ℝ) (n : ℕ) (T : ℝ) : ℝ :=
  t⁻¹ * ∫ r in Iic T, corrF (t * w r * B) ^ n * Real.exp (∫ l in r..T, eigenAt θ₀ B t w n l)
end
/-- `m_T = Σ_j H_{2j} α a_j / I_{2j}(T)`, l. 17205–17213; `Σ_j H_{2j} a_j` is the polynomial `W_N` -/
def inputPoly (θ₀ B t : ℝ) (w : ℝ → ℝ) (N : ℕ) (a : ℕ → EuclideanSpace ℝ ι) (α T : ℝ) : ℝ → EuclideanSpace ℝ ι :=
  hermSum N fun j => (α / respI θ₀ B t w (2 * j) T) • a j
/-- `v(τ) = Σ_j H_{2j} I_{2j}(τ) (m_T)_j` -/
def profile (θ₀ B t : ℝ) (w : ℝ → ℝ) (N : ℕ) (a : ℕ → EuclideanSpace ℝ ι) (α T τ : ℝ) : ℝ → EuclideanSpace ℝ ι :=
  hermSum N fun j => (respI θ₀ B t w (2 * j) τ * (α / respI θ₀ B t w (2 * j) T)) • a j
/-- the right side of the equation for `v`: `𝒜(τ)v + t⁻¹ M_{c(τ)} m` -/
def profileRate (θ₀ B t : ℝ) (w : ℝ → ℝ) (N : ℕ) (a : ℕ → EuclideanSpace ℝ ι) (α T τ : ℝ) (u : ℝ) : EuclideanSpace ℝ ι :=
  opA (1 - θ₀ * t ^ 30) t (corrF (t * w τ * B)) (corrF (t * w τ ^ 2)) (profile θ₀ B t w N a α T τ) u +
    t⁻¹ • mehler (corrF (t * w τ * B)) (inputPoly θ₀ B t w N a α T) u
/-- `ℓ(τ) = α e^{-a(T-τ)} min{1, e^{(2B²-a)τ}}`, `a = 0.99`, l. 17278 -/
def ell (B α T τ : ℝ) : ℝ := α * Real.exp (-0.99 * (T - τ)) * min 1 (Real.exp ((2 * B ^ 2 - 0.99) * τ))
/-- the hypotheses on the fixed perturbed target in the first stage -/
structure IsStageTarget (B b a C₁ : ℝ) (p : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))) : Prop where
  moment : GaussianMomentLE a C₁ p.meas
  centered : ∫ y, y ∂p.meas = 0
  cov : ∀ u w, covarianceBilin p.meas u w = b * ⟪firstPart u, firstPart w⟫ + B ^ 2 * (lastPart u * lastPart w)
  curvature : IsStronglyLogConcave 0.91 p
end SGF.StartText
namespace SGF.EndText
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
-- N397, l. 18505
/-- **l. 18498–18512, (ng:eq:tiny)**: the solutions for `p̃` and `p` from two close initial
positions stay within `t^1000` during `(A+D)/t` units of physical time -/
theorem tiny_distance {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (K : ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ε : Coeff, ε.1 = t⁻¹ → ∀ p p' : PTwo V,
      IsStronglyLogConcave 0.91 p → IsStronglyLogConcave 0.91 p' → dist p' p ≤ t ^ 30000 →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X Xb : ℝ → Lp V 2 P),
        IsCharacteristicCurve (fun _ => ε) p' X → IsCharacteristicCurve (fun _ => ε) p Xb →
        ‖X 0 - Xb 0‖ ≤ K * (t ^ 6860 + t ^ 50000) →
        (∀ u ∈ Icc 0 ((timeA t + timeD t) / t), ‖Xb u‖ ≤ K * √(Real.log (1 / t))) →
        ∀ u ∈ Icc 0 ((timeA t + timeD t) / t),
          eLpNorm (fun w => ε.1 • (velocity ε (lawOf (Xb u)) p' (Xb u w) - velocity ε (lawOf (Xb u)) p (Xb u w))) 2 P ≤
            ENNReal.ofReal (t ^ 14000) ∧
          ‖X u - Xb u‖ ≤ t ^ 1000 := by sorry
end SGF.EndText
section
open scoped ContDiff
namespace SGF.StartText
-- N371, l. 16969–17003, 17157–17170; N371, l. 17157
/-- **l. 16969–17003**: `f`, the scalar trajectory `w` with `w(0) = B/2`, its limits, and `w(τ) = c_* e^{B²τ}(1 + O(e^{2B²τ}))`
at `-∞` -/
theorem scalar_trajectory {B t : ℝ} (hB : 0 < B) (ht : 0 < t) :
    (∀ x, corrF x ∈ Ioo (-1 : ℝ) 1 ∧ corrF x / (1 - corrF x ^ 2) = x ∧
      ∀ y ∈ Ioo (-1 : ℝ) 1, y / (1 - y ^ 2) = x → y = corrF x) ∧
    (∀ w ∈ Ioo 0 B, 0 < corrF (t * w ^ 2) ∧ corrF (t * w ^ 2) < corrF (t * w * B) ∧
      0 < B * corrF (t * w * B) - w * corrF (t * w ^ 2)) ∧
    ∃ w : ℝ → ℝ, w 0 = B / 2 ∧
      (∀ τ, HasDerivAt w (t⁻¹ * (B * corrF (t * w τ * B) - w τ * corrF (t * w τ ^ 2))) τ) ∧
      (∀ w' : ℝ → ℝ, w' 0 = B / 2 →
        (∀ τ, HasDerivAt w' (t⁻¹ * (B * corrF (t * w' τ * B) - w' τ * corrF (t * w' τ ^ 2))) τ) →
        w' = w) ∧
      (∀ τ, w τ ∈ Ioo 0 B) ∧ StrictMono w ∧ Tendsto w atBot (𝓝 0) ∧ Tendsto w atTop (𝓝 B) ∧
      ∃ c > 0, ∃ C, ∀ τ ≤ 0, |w τ - c * Real.exp (B ^ 2 * τ)| ≤ C * Real.exp (3 * B ^ 2 * τ) := by sorry
end SGF.StartText
end
section
open InformationTheory
namespace SGF.StartText
-- N370, l. 17032
/-- **l. 17131–17149**: the rows of the self plan -/
theorem self_rows (ι : Type) [Fintype ι] {B : ℝ} (hB : 0 < B) : ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ (t w δ : ℝ), 0 < t → t ≤ 1 → w ∈ Ioo 0 B →
    δ ≤ δ₀ → ∀ ε : Coeff, ε.1 = t⁻¹ → ∀ (v : ℝ → EuclideanSpace ℝ ι) (q : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))), Measurable v →
      (∀ u, ‖v u‖ ≤ δ) → q.meas = (gaussianReal 0 1).map (pathAt v w) →
      √(∫ u, ‖firstPart (condMean ε q q (pathAt v w u)) - mehler (corrF (t * w ^ 2)) v u‖ ^ 2 ∂gaussianReal 0 1) ≤
          C * t * δ ^ 3 ∧
        √(∫ u, (lastPart (condMean ε q q (pathAt v w u)) - w * corrF (t * w ^ 2) * u) ^ 2 ∂gaussianReal 0 1) ≤
          C * w * t * δ ^ 2 := by sorry
end SGF.StartText
end
section
open Polynomial
open scoped Nat
namespace SGF.StartText
variable {ι : Type} [Fintype ι]
-- N371, l. 17157
/-- **l. 17189–17204**: `𝒜` is close to `b I` on even centred functions of `L^40`, its eigenvalues on the even degrees lie in
`[0.99, 1]`, and `exp(-∫_r^τ 𝒜)` has norm at most `e^{-0.99(τ-r)}` (on even centred polynomials, which are dense); the
threshold does not depend on the degree -/
theorem propagator_bound (ι : Type) [Fintype ι] {B θ₀ : ℝ} (hB : 0 < B) (hB2 : B ^ 2 < 1.05) (hθ : 0 ≤ θ₀) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t, 0 < t → t < t₀ →
    (∀ w ∈ Ioo 0 B, corrF (t * w * B) ∈ Ioc 0 (t * B ^ 2) ∧ corrF (t * w ^ 2) ∈ Ioc 0 (t * B ^ 2) ∧
      C * ((1 - θ₀ * t ^ 30) * corrF (t * w * B) ^ 4 + t⁻¹ * corrF (t * w ^ 2) ^ 2) ≤ C * (2 * B ^ 4) * t ∧
      (∀ g : ℝ → EuclideanSpace ℝ ι, MemLp g 40 (gaussianReal 0 1) → (∀ u, g (-u) = g u) →
        ∫ u, g u ∂gaussianReal 0 1 = 0 →
        eLpNorm (fun u => opA (1 - θ₀ * t ^ 30) t (corrF (t * w * B)) (corrF (t * w ^ 2)) g u -
            (1 - θ₀ * t ^ 30) • g u) 40 (gaussianReal 0 1) ≤
          ENNReal.ofReal (C * ((1 - θ₀ * t ^ 30) * corrF (t * w * B) ^ 4 + t⁻¹ * corrF (t * w ^ 2) ^ 2)) *
            eLpNorm g 40 (gaussianReal 0 1)) ∧
      ∀ j : ℕ, 1 ≤ j → eigen (1 - θ₀ * t ^ 30) t (corrF (t * w * B)) (corrF (t * w ^ 2)) (2 * j) ∈ Icc (0.99 : ℝ) 1) ∧
    ∀ w, IsScalar B t w → ∀ r τ, r ≤ τ → ∀ (N : ℕ) (a : ℕ → EuclideanSpace ℝ ι),
      eLpNorm (hermSum N fun j => Real.exp (-∫ l in r..τ, eigenAt θ₀ B t w (2 * j) l) • a j) 40 (gaussianReal 0 1) ≤
        ENNReal.ofReal (Real.exp (-0.99 * (τ - r))) * eLpNorm (hermSum N a) 40 (gaussianReal 0 1) := by sorry
-- N371, l. 17157
/-- **l. 17206–17223 and 17298–17303**: `I_n` for an even degree `n = 2j`: it is finite, solves `I' = λ I + t⁻¹ c^n`, and has
the bounds used for `T ≥ 0` and for `T ≤ 0` -/
theorem response_integral {B θ₀ : ℝ} (hB : 0 < B) (hB1 : 1 < B ^ 2) (hB2 : B ^ 2 < 1.05) (hθ : 0 ≤ θ₀) : ∃ t₀ > 0, ∀ t, 0 < t →
    t < t₀ → ∀ w, IsScalar B t w → ∀ j : ℕ, 1 ≤ j → ∃ c C : ℝ, 0 < c ∧ ∀ T : ℝ,
      IntegrableOn (fun r => corrF (t * w r * B) ^ (2 * j) * Real.exp (∫ l in r..T, eigenAt θ₀ B t w (2 * j) l)) (Iic T) ∧
      0 < respI θ₀ B t w (2 * j) T ∧
      HasDerivAt (respI θ₀ B t w (2 * j))
        (eigenAt θ₀ B t w (2 * j) T * respI θ₀ B t w (2 * j) T + t⁻¹ * corrF (t * w T * B) ^ (2 * j)) T ∧
      (0 ≤ T → c * Real.exp (0.99 * T) ≤ respI θ₀ B t w (2 * j) T) ∧
      (T ≤ 0 → respI θ₀ B t w (2 * j) T ≤ C * Real.exp (2 * j * B ^ 2 * T)) := by sorry
-- N371, l. 17157
/-- **l. 17221–17226**: the equation for `v` -/
theorem profile_ode {B θ₀ : ℝ} (hB : 0 < B) (hB1 : 1 < B ^ 2) (hB2 : B ^ 2 < 1.05) (hθ : 0 ≤ θ₀) : ∃ t₀ > 0, ∀ t, 0 < t →
    t < t₀ → ∀ w, IsScalar B t w → ∀ (N : ℕ) (a : ℕ → EuclideanSpace ℝ ι) (α T : ℝ),
      profile θ₀ B t w N a α T T = (fun u => α • hermSum N a u) ∧
      ∀ τ u, HasDerivAt (fun s => profile θ₀ B t w N a α T s u) (profileRate θ₀ B t w N a α T τ u) τ := by sorry
-- N371, l. 17157
/-- **l. 17281–17304**: the bounds of `v` in `L^40`: the constant `C` depends on `K` but not on `t` or on the polynomial, the
time `τ_*` and the constant `C_*` not on `T` and `α` -/
theorem profile_bounds {B θ₀ : ℝ} (hB : 0 < B) (hB1 : 1 < B ^ 2) (hB2 : B ^ 2 < 1.05) (hθ : 0 ≤ θ₀) (K : ℝ) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t, 0 < t → t < t₀ → ∀ w, IsScalar B t w → ∀ (N : ℕ) (a : ℕ → EuclideanSpace ℝ ι),
      eLpNorm (hermSum N a) 40 (gaussianReal 0 1) ≤ ENNReal.ofReal (K + 1) → ∃ τs Cs : ℝ, 0 ≤ τs ∧ ∀ α > 0, ∀ T > 1, ∀ τ ≤ T,
        eLpNorm (profile θ₀ B t w N a α T τ) 40 (gaussianReal 0 1) +
            eLpNorm (profileRate θ₀ B t w N a α T τ) 40 (gaussianReal 0 1) ≤
          ENNReal.ofReal ((if τs ≤ τ then C else Cs) * ell B α T τ) := by sorry
end SGF.StartText
end
namespace SGF.StartText
section
variable {ι : Type} [Fintype ι]
-- N371, l. 17157
/-- **l. 17306–17334**: the truncation `v̂`; `C M` is the constant if `v` and its derivative are at most `M ℓ` in `L^40`; both are
assumed locally bounded in time in `L^40`, as they are for `profile` -/
theorem truncated_profile (ι : Type) [Fintype ι] {B : ℝ} (hB1 : 1 < B ^ 2) (hB2 : B ^ 2 < 1.05) : ∃ C : ℝ → ℝ,
    ∀ α ∈ Ioc (0 : ℝ) 1, ∀ (T : ℝ) (v v₁ : ℝ → ℝ → EuclideanSpace ℝ ι), Continuous (Function.uncurry v) →
      Continuous (Function.uncurry v₁) → (∀ τ u, HasDerivAt (fun s => v s u) (v₁ τ u) τ) → (∀ τ u, v τ (-u) = v τ u) →
      (∀ τ, ∫ u, v τ u ∂gaussianReal 0 1 = 0) → (∀ r, ∃ M : ℝ, ∀ τ ∈ Icc r T,
        eLpNorm (v τ) 40 (gaussianReal 0 1) + eLpNorm (v₁ τ) 40 (gaussianReal 0 1) ≤ ENNReal.ofReal M) →
      ∃ vh vh₁ : ℝ → ℝ → EuclideanSpace ℝ ι, Measurable (Function.uncurry vh) ∧ Measurable (Function.uncurry vh₁) ∧
        (∀ τ ≤ T, (∀ u, vh τ (-u) = vh τ u) ∧ ∫ u, vh τ u ∂gaussianReal 0 1 = 0 ∧
          ∀ u, ‖vh τ u‖ ≤ 2 * ell B α T τ ^ (0.95 : ℝ)) ∧
        (∀ r τ u, r ≤ τ → τ ≤ T → IntervalIntegrable (fun s => vh₁ s u) volume r τ ∧
          vh τ u = vh r u + ∫ s in r..τ, vh₁ s u) ∧
        ∀ (M : ℝ) (S : Set ℝ), S ⊆ Iic T →
          (∀ τ ∈ S, eLpNorm (v τ) 40 (gaussianReal 0 1) + eLpNorm (v₁ τ) 40 (gaussianReal 0 1) ≤
            ENNReal.ofReal (M * ell B α T τ)) →
          ∀ᵐ τ, τ ∈ S → eLpNorm (fun u => vh τ u - v τ u) 2 (gaussianReal 0 1) +
            eLpNorm (fun u => vh₁ τ u - v₁ τ u) 2 (gaussianReal 0 1) ≤ ENNReal.ofReal (C M * ell B α T τ ^ (1.95 : ℝ)) := by sorry
end
-- N372, l. 17375
/-- **l. 17435–17439**: the growth of the scalar trajectory while it is small -/
theorem scalar_ratio {B t : ℝ} (hB : 0 < B) (ht : 0 < t) {w : ℝ → ℝ} (hw : IsScalar B t w) : ∃ C, ∀ r τ, r ≤ τ →
    |w τ / w r - Real.exp (B ^ 2 * (τ - r))| ≤ C * w τ ^ 2 * Real.exp (B ^ 2 * (τ - r)) := by sorry
section
variable {ι : Type} [Fintype ι]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the projection on the first coordinates, inside the whole space -/
def firstL : EuclideanSpace ℝ (ι ⊕ Unit) →L[ℝ] EuclideanSpace ℝ (ι ⊕ Unit) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => withLast (firstPart u) 0
      map_add' := fun u v => by
        ext (i | i) <;> simp [withLast, joinE, firstPart]
      map_smul' := fun c u => by
        ext (i | i) <;> simp [withLast, joinE, firstPart] }
/-- the projection on the last coordinate -/
def lastL : EuclideanSpace ℝ (ι ⊕ Unit) →L[ℝ] EuclideanSpace ℝ (ι ⊕ Unit) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => withLast 0 (lastPart u)
      map_add' := fun u v => by
        ext (i | i) <;> simp [withLast, joinE, lastPart]
      map_smul' := fun c u => by
        ext (i | i) <;> simp [withLast, joinE, lastPart] }
/-- `diag(b I, B²)` -/
def sigmaL (b B : ℝ) : EuclideanSpace ℝ (ι ⊕ Unit) →L[ℝ] EuclideanSpace ℝ (ι ⊕ Unit) := b • firstL + B ^ 2 • lastL
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N372, l. 17375
/-- **l. 17435–17459**: the curve that starts at `σ` times a centred variable bounded by `R_σ` follows the linear flow until
`w = u_σ = (log(1/σ))⁻³` -/
theorem early_stage {B b a C₁ t : ℝ} (hB : 0 < B) (hB1 : 1 < B ^ 2) (hb : 0 ≤ b) (hbB : b ≤ 1) (ha : 0 < a) (ht : 0 < t) (ht1 : t ≤ 1)
    {w : ℝ → ℝ} (hw : IsScalar B t w) {ε : Coeff} (hε : ε.1 = t⁻¹) (A₀ : ℝ) : ∃ C, ∀ᶠ σ in 𝓝[>] (0 : ℝ),
      ∀ p : PTwo (EuclideanSpace ℝ (ι ⊕ Unit)), IsStageTarget B b a C₁ p → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (X : ℝ → Lp (EuclideanSpace ℝ (ι ⊕ Unit)) 2 P) (τσ τu : ℝ), w τσ = σ →
      w τu = Real.log (1 / σ) ^ (-3 : ℝ) → IsScaledCurve ε p X τσ τu → ∫ ω, X τσ ω ∂P = 0 →
      (∀ᵐ ω ∂P, ‖X τσ ω‖ ≤ σ * (A₀ * √(Real.log (1 / σ)))) → ∀ τ ∈ Icc τσ τu, ∀ᵐ ω ∂P,
        ‖X τ ω‖ ≤ C * √(Real.log (1 / σ)) * w τ ∧
        ‖X τ ω - withLast (Real.exp (b * (τ - τσ)) • firstPart (X τσ ω)) (Real.exp (B ^ 2 * (τ - τσ)) * lastPart (X τσ ω))‖ ≤
          C * Real.log (1 / σ) * w τ ^ 2 := by sorry
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N372, l. 17375
/-- **l. 17377–17398 and 17461–17479**: at the time `τ_u` the curve from `σ(G,U)` is so close to `(v̂(τ_u), u_σ U)` that the
distance, multiplied by `e^{L(T-τ_u)}`, tends to zero with `σ`; `T`, the target and the bound of `v̂` are fixed -/
theorem early_limit {B b a C₁ t : ℝ} (hB : 0 < B) (hB1 : 1 < B ^ 2) (hB2 : B ^ 2 < 1.05) (hb : 0 ≤ b) (hbB : b ≤ 1) (ha : 0 < a)
    (ht : 0 < t) (ht1 : t ≤ 1) {w : ℝ → ℝ} (hw : IsScalar B t w) {ε : Coeff} (hε : ε.1 = t⁻¹) (T CT δ : ℝ) (hδ : 0 < δ)
    {p : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))} (hp : IsStageTarget B b a C₁ p) : ∀ᶠ σ in 𝓝[>] (0 : ℝ),
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (lab : Ω → EuclideanSpace ℝ (ι ⊕ Unit))
        (X : ℝ → Lp (EuclideanSpace ℝ (ι ⊕ Unit)) 2 P) (τσ τu : ℝ), HasLaw lab (stdGaussian (EuclideanSpace ℝ (ι ⊕ Unit))) P →
      w τσ = σ → w τu = Real.log (1 / σ) ^ (-3 : ℝ) → τσ ≤ τu ∧ τu ≤ T ∧ (IsScaledCurve ε p X τσ τu →
        X τσ =ᵐ[P] (fun ω => σ • lab ω) → ∀ vh : ℝ → EuclideanSpace ℝ ι, Measurable vh →
          eLpNorm vh 2 (gaussianReal 0 1) ≤ ENNReal.ofReal (CT * Real.exp (2 * B ^ 2 * τu)) →
          Real.exp (0.91⁻¹ * (T - τu)) * √(∫ ω, ‖X τu ω - withLast (vh (lastPart (lab ω))) (w τu * lastPart (lab ω))‖ ^ 2 ∂P) ≤ δ ∧
          ∀ τ ∈ Icc τσ τu, √(∫ ω, ‖firstPart (X τ ω)‖ ^ 2 ∂P) ≤ δ) := by sorry
end
end SGF.StartText
namespace SGF
-- N179, l. 9003
/-- **l. 8977–8979 and 9018–9028**: the retained set in the form of the text. The variable is the signed coordinate in a scalar factor and the radius in a
factor of dimension at least two. The retained positions are those with all ranks in `(η, 1-η)`; along them the variable is the quantile of the same rank -/
theorem retained_set (d : ℕ) [NeZero d] (ε : Coeff) : ∃ a C ζ : ℝ, 0 < a ∧ 0 < C ∧ 0 < ζ ∧ ζ ≤ 1 ∧
    ∀ (γ p : PTwo (E d)) (U : E d → ℝ), γ.meas = stdGaussian (E d) → IsMatchedTarget ε p U →
      ∀ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (W : ι → Submodule ℝ (E d)), IsLineRadialDecomposition W p →
      ∀ h δ r η : ℝ, 0 < h → h ≤ ζ → 0 < δ → δ ^ 2 ≤ ζ → d * h ≤ δ ^ 2 → r = δ / √h / √d → η = C * Real.exp (-(a * (r / 2) ^ 2)) →
        ∃ φ : ∀ i, W i → ℝ, (∀ i, Module.finrank ℝ (W i) = 1 → ∃ e : W i, ‖e‖ = 1 ∧ φ i = fun x => ⟪x, e⟫) ∧
          (∀ i, 2 ≤ Module.finrank ℝ (W i) → φ i = fun x => ‖x‖) ∧ ∃ A : Set (E d), MeasurableSet A ∧
          (A = {x | ∀ i, W i ≠ ⊥ → cdf (γ.meas.map fun y => φ i ((W i).orthogonalProjectionOnto y)) (φ i ((W i).orthogonalProjectionOnto x)) ∈ Ioo η (1 - η)}) ∧
          (∀ x ∈ A, ∀ j, ‖iterMap ε p h γ j x‖ ^ 2 ≤ (δ / √h) ^ 2 / 4 ∧ ∀ i, W i ≠ ⊥ → φ i ((W i).orthogonalProjectionOnto (iterMap ε p h γ j x)) =
            ((iterate ε p (fun _ => h) γ j).meas.map fun y => φ i ((W i).orthogonalProjectionOnto y)).quantile
              (cdf (γ.meas.map fun y => φ i ((W i).orthogonalProjectionOnto y)) (φ i ((W i).orthogonalProjectionOnto x)))) ∧
          γ.meas.real Aᶜ ≤ 2 * d * η := by sorry
end SGF

end

end
