module

public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Stability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry
public import Mathlib

/-!
# The Sinkhorn gradient flow from Gaussian initial laws, part 6 of 11

Statements from M. Rosenzweig, *Convergence and nonconvergence of the Wasserstein gradient flow of the Sinkhorn
divergence*, manuscript dated December 26, 2026. Proposition 7.1 is stated again as the result to which this part of
the paper leads: In high dimension there are nearly Gaussian analytic targets for which the iteration from a small
Gaussian keeps 98 percent of its mass in a small tube around finitely many curves.

The configuration states 9 steps of the text, the proofs and the appendices (l. 9452 to 18112 of the manuscript), for
example: if c > m_phi(p), then (s2:open) requires h > h_0 or K > e^{b/(2h)}; for products it requires h > h_0;
expansion of the vector field, F_t(Z) = (I - Sigma(Z)) Z + R_t(Z), C^2 norm of R_t at most C t; J_0 critical at the
sites with Hessian comparable to t^{31} I; a bound on the multiplier lambda_{A_0}; the curve Y_rho solves the
limiting equation with explicit rho(s).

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
end SGF
end
section
open scoped ContDiff Nat
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
section
variable {ι κ : Type} [Fintype ι] [Fintype κ]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `x^α` -/
def monomialAt (α : ι →₀ ℕ) (x : EuclideanSpace ℝ ι) : ℝ := ∏ i, x i ^ α i
/-- `m_α(μ) = ∫ x^α dμ` -/
def rawMoment (μ : Measure (EuclideanSpace ℝ ι)) (α : ι →₀ ℕ) : ℝ := ∫ x, monomialAt α x ∂μ
open Classical in

/-- multi-indices of order `n` -/
def ofOrder (ι : Type) [Fintype ι] (n : ℕ) : Finset (ι →₀ ℕ) := Finset.finsuppAntidiag Finset.univ n
/-- the moments of `q` (left) and of `p` (right) as independent variables -/
abbrev MomentVar (ι : Type) := (ι →₀ ℕ) ⊕ (ι →₀ ℕ)
/-- the order `|α|` of the moment that the variable stands for -/
def MomentVar.order (v : MomentVar ι) : ℕ := v.elim Finsupp.degree Finsupp.degree
/-- the values of the moment variables for the pair `(q, p)` -/
def momentPoint (q p : Measure (EuclideanSpace ℝ ι)) : MomentVar ι → ℝ := Sum.elim (rawMoment q) (rawMoment p)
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
section
variable {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
/-- the ambient space: two blocks and a last scalar coordinate -/
abbrev Joint (ι₁ ι₂ : Type) := EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ Unit)
/-- the point with first block `x`, second block `y` and last coordinate `H` -/
def joint (x : EuclideanSpace ℝ ι₁) (y : EuclideanSpace ℝ ι₂) (H : ℝ) : Joint ι₁ ι₂ :=
  joinE (joinE x y) (WithLp.toLp 2 fun _ => H)
/-- the first block of a point -/
def blockOne (z : Joint ι₁ ι₂) : EuclideanSpace ℝ ι₁ := WithLp.toLp 2 fun i => z (.inl (.inl i))
/-- the second block of a point -/
def blockTwo (z : Joint ι₁ ι₂) : EuclideanSpace ℝ ι₂ := WithLp.toLp 2 fun i => z (.inl (.inr i))
/-- the two blocks of a point without the last coordinate -/
def blocks (z : Joint ι₁ ι₂) : EuclideanSpace ℝ (ι₁ ⊕ ι₂) := WithLp.toLp 2 fun i => z (.inl i)
/-- the last coordinate -/
def lastCoord (z : Joint ι₁ ι₂) : ℝ := z (.inr ())
end
/-- `He_24` -/
def hermite24 (x : ℝ) : ℝ := Polynomial.aeval x (Polynomial.hermite 24)
/-- `v_c · v_{c'} = J 1_{c = c'} - 1` -/
def IsCodeFrame (J : ℕ) [NeZero J] (v : ZMod J → E (J - 1)) : Prop :=
  ∀ c c', ⟪v c, v c'⟫ = J * (if c = c' then 1 else 0) - 1
/-- block coordinates `x = (u, z) ∈ ℝ^{J-1} × ℝ^e`; the block dimension is `d = J - 1 + e` -/
abbrev Blk (J e : ℕ) := EuclideanSpace ℝ (Fin (J - 1) ⊕ Fin e)
/-- sites, weights, groups, and the pairing `x_i ↦ -x_i` -/
structure SiteArray (J e : ℕ) where
  n : ℕ
  x : Fin n → Blk J e
  a : Fin n → ℝ
  c : Fin n → ZMod J
  opp : Equiv.Perm (Fin n)
namespace SiteArray
variable {J e : ℕ} [NeZero J] (S : SiteArray J e)
/-- the law `∑ a_i δ_{x_i}` of the array -/
def law : Measure (Blk J e) := ∑ i, ENNReal.ofReal (S.a i) • Measure.dirac (S.x i)
/-- `J Σ_{c(i) = c} a_i x_i^α - Σ_i a_i x_i^α` -/
def groupDefect (c : ZMod J) (α : (Fin (J - 1) ⊕ Fin e) →₀ ℕ) : ℝ :=
  J * (∑ i, if S.c i = c then S.a i * monomialAt α (S.x i) else 0) - ∑ i, S.a i * monomialAt α (S.x i)
/-- parts 1 and 2 of Lemma C.5 -/
structure IsCode (v : ZMod J → E (J - 1)) (η : ℝ) : Prop where
  injective : Function.Injective S.x
  pos : ∀ i, 0 < S.a i
  sum_one : ∑ i, S.a i = 1
  opposite : ∀ i, S.opp i ≠ i ∧ S.x (S.opp i) = -S.x i ∧ S.a (S.opp i) = S.a i ∧ S.c (S.opp i) = S.c i
  group_low : ∀ c α, Finsupp.degree α ≤ 23 → S.groupDefect c α = 0
  covariance : ∀ u w, ∑ i, S.a i * ⟪S.x i, u⟫ * ⟪S.x i, w⟫ = ⟪u, w⟫
  hermite : ∀ i b, hermite24 (S.x i (.inl b)) = η * v (S.c i) b
  group_special : ∀ c b, S.groupDefect c (Finsupp.single (.inl b) 24) = η * v c b
  group_other : ∀ c α, Finsupp.degree α = 24 → (∀ b, α ≠ Finsupp.single (.inl b) 24) → S.groupDefect c α = 0
  group_injective : ∀ c, ∀ P Q : MvPolynomial (Fin (J - 1) ⊕ Fin e) ℝ, P.totalDegree ≤ 23 → Q.totalDegree ≤ 23 →
    (∀ i, S.c i = c → MvPolynomial.eval (S.x i) P = MvPolynomial.eval (S.x i) Q) → P = Q
  interpolation : ∀ I : Finset (Fin S.n), (∀ i, i ∈ I ↔ S.opp i ∉ I) →
    ∀ (b : Fin S.n → ℝ) (w : Fin S.n → Blk J e) (M : Fin S.n → Blk J e →ₗ[ℝ] Blk J e), (∀ i, (M i).IsSymmetric) →
      ∃ P : MvPolynomial (Fin (J - 1) ⊕ Fin e) ℝ, P.totalDegree ≤ 32 ∧
        (∀ x : Blk J e, MvPolynomial.eval (-x) P = MvPolynomial.eval x P) ∧ ∀ i ∈ I,
          let f : Blk J e → ℝ := fun x => MvPolynomial.eval x P
          f (S.x i) = b i ∧ gradient f (S.x i) = w i ∧
            ∀ y z, iteratedFDeriv ℝ 2 f (S.x i) ![y, z] = ⟪M i y, z⟫
end SiteArray
/-- standard Gaussian density -/
def gaussDensity {ι : Type} [Fintype ι] (x : EuclideanSpace ℝ ι) : ℝ :=
  (√(2 * Real.pi))⁻¹ ^ Fintype.card ι * Real.exp (-‖x‖ ^ 2 / 2)
/-- `p` has density `r` -/
def HasDensity {V : Type} [MeasureSpace V] (p : Measure V) (r : V → ℝ) : Prop :=
  p = volume.withDensity fun x => ENNReal.ofReal (r x)
/-- part 3 of Lemma C.5: the block targets `p_{block,t}`, `0 < t < t₁`, with densities `r_t`, smooth in `t` up to
zero; `c₀` and `Ck` are the constants of the comparison with the standard Gaussian -/
structure IsBlockFamily {J e : ℕ} (S : SiteArray J e) (δ θ₀ t₁ c₀ : ℝ) (Ck : ℕ → ℝ)
    (p : ℝ → PTwo (Blk J e)) (r : ℝ → Blk J e → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ (Function.uncurry r) (Ico 0 t₁ ×ˢ univ)
  density : ∀ t ∈ Ioo 0 t₁, HasDensity (p t).meas (r t)
  analytic : ∀ t ∈ Ioo 0 t₁, AnalyticOnNhd ℝ (r t) univ
  pos : ∀ t ∈ Ioo 0 t₁, ∀ x, 0 < r t x
  even : ∀ t ∈ Ioo 0 t₁, ∀ x, r t (-x) = r t x
  hessian : ∀ t ∈ Ioo 0 t₁, HessianGE (1 - δ) (fun x => -Real.log (r t x)) ∧
    HessianLE (1 + δ) fun x => -Real.log (r t x)
  covariance : ∀ t ∈ Ioo 0 t₁, ∀ u w, covarianceBilin (p t).meas u w = (1 - θ₀ * t ^ 30) * ⟪u, w⟫
  stationary : ∀ t ∈ Ioo 0 t₁, ∀ (ε : Coeff) (q : PTwo (Blk J e)), ε.1 = t⁻¹ → q.meas = S.law →
    (∀ i, velocity ε q (p t) (S.x i) = 0 ∧ ∀ u, fderiv ℝ (velocity ε q (p t)) (S.x i) u = -(θ₀ * t ^ 31) • u) ∧
    ∀ f, IsDualPair ε q q f f → ∃ g, IsDualPair ε q (p t) f g
  lower : ∀ t ∈ Ioo 0 t₁, ∀ x, c₀ ≤ r t x / gaussDensity x
  upper : ∀ t ∈ Ioo 0 t₁, ∀ k x, ‖iteratedFDeriv ℝ k (fun y => r t y / gaussDensity y) x‖ ≤ Ck k
/-- the block velocity and its first two derivatives are `O(t³¹)` on every ball (proof of Lemma C.5, l. 16399-16447) -/
def IsFlat {J e : ℕ} (S : SiteArray J e) (t₁ : ℝ) (p : ℝ → PTwo (Blk J e)) : Prop :=
  ∀ ρ : ℝ, ∃ Kρ : ℝ, ∀ t ∈ Ioo 0 t₁, ∀ (ε : Coeff) (q : PTwo (Blk J e)), ε.1 = t⁻¹ → q.meas = S.law →
    ∀ k ≤ 2, ∀ x, ‖x‖ ≤ ρ → ‖iteratedFDeriv ℝ k (velocity ε q (p t)) x‖ ≤ Kρ * t ^ 31
/-- centred Gaussian on the line with standard deviation `B` -/
def lineGaussian (B : ℝ) : Measure ℝ := gaussianReal 0 ⟨B ^ 2, sq_nonneg B⟩
/-- the rescaled nodes of Lemma C.4 with `r = 120` -/
structure IsNodes (J : ℕ) [NeZero J] (B : ℝ) (h : ZMod J → ℝ) : Prop where
  injective : Function.Injective h
  moments : ∀ k ≤ 120, (J : ℝ)⁻¹ * ∑ s, h s ^ k = ∫ x, x ^ k ∂lineGaussian B
  phases : ∀ n : ZMod J, n ≠ 0 → ∀ P Q : Polynomial ℂ, P.natDegree ≤ 52 → Q.natDegree ≤ 52 →
    (∀ s : ZMod J, P.eval (h s : ℂ) +
      Complex.exp (2 * Real.pi * Complex.I * (n * s : ZMod J).val / J) * Q.eval (h s : ℂ) = 0) → P = 0 ∧ Q = 0
section
variable {J e e' : ℕ} [NeZero J]
/-- two arrays with common `J, v, η`, the nodes, and `1 < B² < 1.05` -/
structure IsCodePair (v : ZMod J → E (J - 1)) (B η : ℝ) (h : ZMod J → ℝ) (S : SiteArray J e)
    (S' : SiteArray J e') : Prop where
  prime : J.Prime
  frame : IsCodeFrame J v
  pos : 0 < B
  gt : 1 < B ^ 2
  lt : B ^ 2 < 1.05
  nodes : IsNodes J B h
  eta_pos : 0 < η
  code : S.IsCode v η
  code' : S'.IsCode v η
/-- labels `((i,j),G)` with law `a_i a'_j ⊗ N(0,B²)` -/
def labelMeasure (B : ℝ) (S : SiteArray J e) (S' : SiteArray J e') : Measure ((Fin S.n × Fin S'.n) × ℝ) :=
  (∑ i, ∑ j, ENNReal.ofReal (S.a i * S'.a j) • Measure.dirac (i, j)).prod (lineGaussian B)
/-- `F = h_{c(i)+c(j)}` -/
def nodeF (h : ZMod J → ℝ) (S : SiteArray J e) (S' : SiteArray J e') (ij : Fin S.n × Fin S'.n) : ℝ :=
  h (S.c ij.1 + S'.c ij.2)
/-- `Y_ρ = ρ F + √(1-ρ²) G` -/
def mixY (h : ZMod J → ℝ) (S : SiteArray J e) (S' : SiteArray J e') (ρ : ℝ)
    (w : (Fin S.n × Fin S'.n) × ℝ) : ℝ := ρ * nodeF h S S' w.1 + √(1 - ρ ^ 2) * w.2
-- N365, l. 16509
/-- (ng:eq:code-D) -/
def codeD (v : ZMod J → E (J - 1)) (η : ℝ) (h : ZMod J → ℝ) (S : SiteArray J e) (S' : SiteArray J e')
    (a b : Fin (J - 1)) : ℝ :=
  η ^ 2 * ∑ i, ∑ j, S.a i * S'.a j * (nodeF h S S' (i, j) * v (S.c i) a * v (S'.c j) b)
/-- the multi-index of `H u_a^24 (u'_b)^24` -/
def specialIndex (e e' : ℕ) (a b : Fin (J - 1)) :
    (((Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e')) ⊕ Unit) →₀ ℕ :=
  Finsupp.single (.inr ()) 1 + Finsupp.single (.inl (.inl (.inl a))) 24 + Finsupp.single (.inl (.inr (.inl b))) 24
-- N367, l. 16591
/-- the target of Lemma C.7 at inverse coefficient `t`: `p` has density `r`; `r₁, r₂` are the block densities;
`C, c₁, Ck` are the constants of the comparison with `r₁ ⊗ r₂ ⊗ N(0,B²)` -/
structure IsJointTarget (v : ZMod J → E (J - 1)) (B η θ₀ t : ℝ) (h : ZMod J → ℝ) (S : SiteArray J e)
    (S' : SiteArray J e') (r₁ : Blk J e → ℝ) (r₂ : Blk J e' → ℝ) (C c₁ : ℝ) (Ck : ℕ → ℝ)
    (p : PTwo (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')))
    (r : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') → ℝ) : Prop where
  density : HasDensity p.meas r
  pos : ∀ z, 0 < r z
  analytic : AnalyticOnNhd ℝ r univ
  hessian : ∀ z u, u ≠ 0 → 0.93 * ‖u‖ ^ 2 < iteratedFDeriv ℝ 2 (fun z => -Real.log (r z)) z ![u, u] ∧
    iteratedFDeriv ℝ 2 (fun z => -Real.log (r z)) z ![u, u] < 1.05 * ‖u‖ ^ 2
  log_ratio : ∀ k ≤ 2, ∀ z, ‖iteratedFDeriv ℝ k (fun z => Real.log (r z /
    (r₁ (blockOne z) * r₂ (blockTwo z) * gaussianPDFReal 0 ⟨B ^ 2, sq_nonneg B⟩ (lastCoord z)))) z‖ ≤ C * η ^ 2
  ratio_lower : ∀ z, c₁ ≤ r z /
    (r₁ (blockOne z) * r₂ (blockTwo z) * gaussianPDFReal 0 ⟨B ^ 2, sq_nonneg B⟩ (lastCoord z))
  ratio_deriv : ∀ k z, ‖iteratedFDeriv ℝ k (fun z => r z /
    (r₁ (blockOne z) * r₂ (blockTwo z) * gaussianPDFReal 0 ⟨B ^ 2, sq_nonneg B⟩ (lastCoord z))) z‖ ≤ Ck k
  last_marginal : p.meas.map lastCoord = lineGaussian B
  block_marginal : HasDensity (p.meas.map fun z => (blockOne z, blockTwo z)) fun y => r₁ y.1 * r₂ y.2
  cond_mean : ∀ u, p.meas[fun z => ⟪blocks z, u⟫ | MeasurableSpace.comap lastCoord inferInstance] =ᵐ[p.meas] 0
  cond_cov : ∀ u w, p.meas[fun z => ⟪blocks z, u⟫ * ⟪blocks z, w⟫ | MeasurableSpace.comap lastCoord inferInstance]
    =ᵐ[p.meas] fun _ => (1 - θ₀ * t ^ 30) * ⟪u, w⟫
  special : ∀ a b, rawMoment p.meas (specialIndex e e' a b) -
    ∫ z, monomialAt (specialIndex e e' a b) z * (r₁ (blockOne z) * r₂ (blockTwo z) *
      gaussianPDFReal 0 ⟨B ^ 2, sq_nonneg B⟩ (lastCoord z)) = 2 * codeD v η h S S' a b
  other : ∀ α, Finsupp.degree α ≤ 49 → (∀ a b, α ≠ specialIndex e e' a b) → rawMoment p.meas α -
    ∫ z, monomialAt α z * (r₁ (blockOne z) * r₂ (blockTwo z) *
      gaussianPDFReal 0 ⟨B ^ 2, sq_nonneg B⟩ (lastCoord z)) = 0
  reverse : ∀ x y H, r (joint (-x) y H) = r (joint x y H) ∧ r (joint x (-y) H) = r (joint x y H)
end
end SGF
end
section
open PowerSeries Finset
namespace SGF.Fml
variable {R : Type*} [CommRing R] [Algebra ℚ R]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the formal exponential `exp(f)`, by substitution -/
def expS (f : R⟦X⟧) : R⟦X⟧ := (PowerSeries.exp R).subst f
/-- the formal logarithm `log F` -/
def logS (F : R⟦X⟧) : R⟦X⟧ := PowerSeries.logOf F
variable {R' : Type*} [CommRing R'] [Algebra ℚ R']
/-- the formal fixed point of a map that gains one order: its `n`-th coefficient is that of the `(n+1)`-st iterate from 0 -/
def fixS (Φ : R⟦X⟧ → R⟦X⟧) : R⟦X⟧ := PowerSeries.mk fun n => coeff n (Φ^[n + 1] 0)
end SGF.Fml
end
section
open PowerSeries Finset
open MvPolynomial (basisMonomials coe_basisMonomials smul_monomial C_mul' C_mul_monomial)
open scoped Nat
namespace SGF.Fml
variable {ι : Type} [Fintype ι] {A : Type*} [CommRing A] [Algebra ℚ A]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- multi-indices of order `k` -/
def ordI (ι : Type) [Fintype ι] (k : ℕ) : Finset (ι →₀ ℕ) := by
  classical exact Finset.finsuppAntidiag Finset.univ k
/-- `β!⁻¹` -/
def ifact (β : ι →₀ ℕ) : ℚ := ((β.prod fun _ k => k ! : ℕ) : ℚ)⁻¹
/-- expectation: `x^γ ↦ m γ` -/
def Em (m : (ι →₀ ℕ) → A) : MvPolynomial ι A →ₗ[A] A := (basisMonomials ι A).constr A m
/-- the order-`k` part of `∫ e^{x·y} f(x) dm(x)`, a polynomial in `y` -/
def kr (m : (ι →₀ ℕ) → A) (k : ℕ) (f : MvPolynomial ι A) : MvPolynomial ι A :=
  ∑ β ∈ ordI ι k, MvPolynomial.monomial β (Em m (MvPolynomial.monomial β 1 * f) * algebraMap ℚ A (ifact β))
/-- `∫ e^{b x·y} F(x) dm(x)` -/
def Kop (m : (ι →₀ ℕ) → A) (F : (MvPolynomial ι A)⟦X⟧) : (MvPolynomial ι A)⟦X⟧ :=
  PowerSeries.mk fun n => ∑ x ∈ antidiagonal n, kr m x.1 (PowerSeries.coeff x.2 F)
/-- a series in `b` with coefficients constant in `x` -/
abbrev cst : A⟦X⟧ →+* (MvPolynomial ι A)⟦X⟧ := PowerSeries.map (MvPolynomial.C : A →+* MvPolynomial ι A)
/-- coefficientwise expectation -/
def Eser (m : (ι →₀ ℕ) → A) (F : (MvPolynomial ι A)⟦X⟧) : A⟦X⟧ :=
  PowerSeries.mk fun n => Em m (PowerSeries.coeff n F)
/-- the value at `x = 0`, as a series constant in `x` -/
def atZero (F : (MvPolynomial ι A)⟦X⟧) : (MvPolynomial ι A)⟦X⟧ :=
  cst (PowerSeries.map (MvPolynomial.constantCoeff : MvPolynomial ι A →+* A) F)
/-- normalisation at `x = 0` -/
def nz (F : (MvPolynomial ι A)⟦X⟧) : (MvPolynomial ι A)⟦X⟧ := F - atZero F
/-- the next half step of the Sinkhorn recursion -/
def Psi (m : (ι →₀ ℕ) → A) (v : (MvPolynomial ι A)⟦X⟧) : (MvPolynomial ι A)⟦X⟧ :=
  nz (logS (Kop m (expS (-v))))
variable {m m' : (ι →₀ ℕ) → A}
/-- the potential `w_{m,m'}` -/
def Wf (m m' : (ι →₀ ℕ) → A) : (MvPolynomial ι A)⟦X⟧ := fixS (Psi m' ∘ Psi m)
/-- the formal series `S = ∫ exp(b · y - w) dm` for the potential `w = w_{m,m'}`: the operator `Kop m` applied to `exp(-w)` -/
def Sf (m m' : (ι →₀ ℕ) → A) : (MvPolynomial ι A)⟦X⟧ := Kop m (expS (-Wf m m'))
end SGF.Fml
end
section
open PowerSeries Finset
open MvPolynomial (basisMonomials coeff_sum)
open scoped Nat
namespace SGF.Fml
variable {ι : Type} [Fintype ι] {A : Type*} [CommRing A] [Algebra ℚ A]
variable {m m' e : (ι →₀ ℕ) → A}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `A(q,ν) = ∫ w dq + ∫ log S dν` -/
def Aval (m m' : (ι →₀ ℕ) → A) : A⟦X⟧ := Eser m (Wf m m') + Eser m' (logS (Sf m m'))
end SGF.Fml
end
section
open Finset
open scoped ContDiff Nat
namespace SGF.Mom
open SGF.Fml
variable {ι : Type} [Fintype ι] [DecidableEq ι]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the source moments as variables -/
def mU (ι : Type) [Fintype ι] (γ : ι →₀ ℕ) : MvPolynomial (MomentVar ι) ℝ := by
  classical exact if γ = 0 then 1 else MvPolynomial.X (.inl γ)
/-- the target moments as variables -/
def mU' (ι : Type) [Fintype ι] (γ : ι →₀ ℕ) : MvPolynomial (MomentVar ι) ℝ := by
  classical exact if γ = 0 then 1 else MvPolynomial.X (.inr γ)
/-- variables of order between `1` and `j` -/
def Rg (ι : Type) [Fintype ι] (j : ℕ) : Subalgebra ℚ (MvPolynomial (MomentVar ι) ℝ) :=
  (MvPolynomial.supported ℝ {v : MomentVar ι | 1 ≤ v.order ∧ v.order ≤ j}).restrictScalars ℚ
/-- `E_n`, the coefficient of `b^n` in `A(q,q)/2 - A(q,p)` -/
def En (ι : Type) [Fintype ι] (n : ℕ) : MvPolynomial (MomentVar ι) ℝ :=
  PowerSeries.coeff n (Aval (mU ι) (mU ι)) * MvPolynomial.C (1 / 2)
    - PowerSeries.coeff n (Aval (mU ι) (mU' ι))
end SGF.Mom
end
section
open scoped ContDiff Nat
namespace SGF.Mom
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the universal polynomials -/
def EnU (ι : Type) [Fintype ι] (n : ℕ) : MvPolynomial (MomentVar ι) ℝ := by
  classical exact En ι n
end SGF.Mom
end
section
open scoped ContDiff
namespace SGF
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `P(inf_{k ≥ K} ∫ φ d(q_k^{N,M} - p) ≥ c)`, for given samples -/
def persistProb {d : ℕ} (ε : Coeff) (p : PTwo (E d)) (φ : E d → ℝ) (c h : ℝ) (K : ℕ) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ ζ : ℕ → Ω → E d) (N M : ℕ) [NeZero N] [NeZero M] : ℝ≥0∞ :=
  P {w | ∀ k ≥ K, c ≤ gap φ (particleLaw ε (fun _ => h) ξ ζ N M k w) p}
/-- (s2:open), l. 2035: the probability tends to one as the sample sizes tend to infinity -/
def IsPersistent {d : ℕ} (ε : Coeff) (p : PTwo (E d)) (φ : E d → ℝ) (c h : ℝ) (K : ℕ) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ ζ : ℕ → Ω → E d) : Prop :=
  ∀ δ > 0, ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
    1 - ENNReal.ofReal δ ≤ persistProb ε p φ c h K P ξ ζ N M
-- N193, l. 9452
/-- **l. 9448–9457**: let `c > m_φ(p)`, and let `b, h₀` be the constants of Theorem 2.12, so that the first conclusion below holds. If
(s2:open) holds for some samples, with `h > 0` and `K` fixed, then `h > h₀` or `K > e^{b/(2h)}`; under the product assumption `h > h₀` -/
theorem persistent_necessary {d : ℕ} [NeZero d] {ε : Coeff} {γ p : PTwo (E d)} (hγ : γ.meas = stdGaussian (E d)) {U : E d → ℝ}
    (hU : IsMatchedTarget ε p U) {φ : E d → ℝ} (hφ : IsTest φ) :
    ∃ μ, IsGreatest ((fun s => gap φ s p) '' stationaryAbove ε p) μ ∧ ∀ c > μ, ∃ b h₀ : ℝ, 0 < b ∧ 0 < h₀ ∧
      (∀ h, 0 < h → h ≤ h₀ → ∀ K : ℕ, ((K : ℝ) ≤ Real.exp (b / (2 * h)) ∨ IsProductOfLineOrRadial p) →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ξ ζ : ℕ → Ω → E d), IsSampling P γ p ξ ζ →
          ∀ δ > 0, ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
            persistProb ε p φ c h K P ξ ζ N M ≤ ENNReal.ofReal δ) ∧
      ∀ h, 0 < h → ∀ K : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ξ ζ : ℕ → Ω → E d),
        IsSampling P γ p ξ ζ → IsPersistent ε p φ c h K P ξ ζ →
          (h₀ < h ∨ Real.exp (b / (2 * h)) < K) ∧ (IsProductOfLineOrRadial p → h₀ < h) := by sorry
end SGF
end
namespace SGF.EndText
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `max(-L, min(G, L))` -/
def clip (L g : ℝ) : ℝ := max (-L) (min g L)
end SGF.EndText
namespace SGF.FastText
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `F_t(Z)_i = t⁻¹ (B_{q_Z,p}(Z_i) - B_{q_Z,q_Z}(Z_i))`, `ε = 1/t` -/
def field (ε : Coeff) (p : PTwo V) (a : Weights n) (Z : Fin n → V) (i : Fin n) : V := ε.1 • centerVelocity ε p a Z i
/-- the weighted mean `∑ a_i Z_i` is zero -/
def Centered (a : Weights n) (Z : Fin n → V) : Prop := ∑ i, a.1 i • Z i = 0
/-- `Σ(Z) = Σ a_i Z_i Z_iᵀ` -/
def tupleCov (a : Weights n) (Z : Fin n → V) : V →L[ℝ] V := ∑ i, a.1 i • (innerSL ℝ (Z i)).smulRight (Z i)
/-- `F₀(Z) = (I - Σ(Z)) Z` -/
def limitField (a : Weights n) (Z : Fin n → V) (i : Fin n) : V := Z i - tupleCov a Z (Z i)
end
/-- the data of Lemma C.9 -/
structure BlockData (J e : ℕ) [NeZero J] where
  (v : ZMod J → E (J - 1)) (η : ℝ) (S : SiteArray J e) (δ θ₀ t₁ c₀ : ℝ) (Ck : ℕ → ℝ)
  (p : ℝ → PTwo (Blk J e)) (r : ℝ → Blk J e → ℝ) (a : Weights S.n)
  frame : IsCodeFrame J v
  code : S.IsCode v η
  delta_pos : 0 < δ
  delta_lt : δ < 1
  theta_pos : 0 < θ₀
  time_pos : 0 < t₁
  low_pos : 0 < c₀
  block : IsBlockFamily S δ θ₀ t₁ c₀ Ck p r
  weights : a.1 = S.a
end SGF.FastText
section
open Finset Metric
open scoped Nat ContDiff
namespace SGF.FastText
open SGF.Fml SGF.Mom
variable {J e : ℕ} [NeZero J]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N368, l. 16783–16801, 16883–16889; N368, l. 16784
/-- **l. 16783–16788, (ng:eq:fast-exp)**: `F_t(Z) = (I - Σ(Z))Z + R_t(Z)` with `R_t(0) = 0` and `‖R_t‖_{C²} ≤ Ct` on
bounded sets of centred tuples: derivatives in centred directions. L. 16797 differs from this by `θ₀ t^30 Z` -/
theorem fast_expansion (D : BlockData J e) (ρ : ℝ) : ∃ K t₀ : ℝ, 0 < t₀ ∧ ∀ t, 0 < t → t < t₀ → t < D.t₁ →
    ∀ ε : Coeff, ε.1 = t⁻¹ →
      let R : (Fin D.S.n → Blk J e) → Fin D.S.n → Blk J e := fun Z => field ε (D.p t) D.a Z - limitField D.a Z
      R 0 = 0 ∧ ∀ Z, (∀ i, ‖Z i‖ ≤ ρ) → ContDiffAt ℝ 2 R Z ∧ (Centered D.a Z → ∀ k ≤ 2,
        ∀ h : Fin k → Fin D.S.n → Blk J e, (∀ l, Centered D.a (h l)) →
          ‖iteratedFDeriv ℝ k R Z h‖ ≤ K * t * ∏ l, ‖h l‖) := by sorry
end SGF.FastText
end
section
open scoped Nat
namespace SGF.SlowText
section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the block variables `z = (x, x')` -/
abbrev Bx (J e e' : ℕ) : Type := (Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e')
/-- the ambient space of `(z, H)` -/
abbrev Jt (J e e' : ℕ) : Type := Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')
/-- multi-indices of `(z, H)` -/
abbrev Ix (J e e' : ℕ) : Type := (Bx J e e' ⊕ Unit) →₀ ℕ
/-- the hypotheses of `slow_confinement`, and the two arrays as elements of `PTwo` -/
structure Data (J e e' : ℕ) [NeZero J] where
  (v : ZMod J → E (J - 1)) (B η : ℝ) (h : ZMod J → ℝ)
  (S : SiteArray J e) (S' : SiteArray J e')
  (δ θ₀ t₁ c₀ : ℝ) (Ck : ℕ → ℝ)
  (p₁ : ℝ → PTwo (Blk J e)) (r₁ : ℝ → Blk J e → ℝ)
  (p₂ : ℝ → PTwo (Blk J e')) (r₂ : ℝ → Blk J e' → ℝ)
  (C c₁ : ℝ) (Ck' : ℕ → ℝ)
  (p : ℝ → PTwo (Jt J e e')) (r : ℝ → Jt J e e' → ℝ)
  (q₁ : PTwo (Blk J e)) (q₂ : PTwo (Blk J e'))
  pair : IsCodePair v B η h S S'
  delta_pos : 0 < δ
  delta_le : δ ≤ 0.01
  theta_pos : 0 < θ₀
  time_pos : 0 < t₁
  c₀_pos : 0 < c₀
  c₁_pos : 0 < c₁
  block₁ : IsBlockFamily S δ θ₀ t₁ c₀ Ck p₁ r₁
  block₂ : IsBlockFamily S' δ θ₀ t₁ c₀ Ck p₂ r₂
  flat₁ : IsFlat S t₁ p₁
  flat₂ : IsFlat S' t₁ p₂
  target : ∀ t ∈ Ioo 0 t₁, IsJointTarget v B η θ₀ t h S S' (r₁ t) (r₂ t) C c₁ Ck' (p t) (r t)
  source₁ : q₁.meas = S.law
  source₂ : q₂.meas = S'.law
section
variable {J e e' : ℕ}
/-- the block part of a multi-index -/
def zPart (α : Ix J e e') : Bx J e e' →₀ ℕ := Finsupp.equivFunOnFinite.symm fun s => α (.inl s)
/-- the exponent of `H` -/
def hPart (α : Ix J e e') : ℕ := α (.inr ())
/-- multi-indices of order between `a` and `b` -/
def orders (J e e' a b : ℕ) : Finset (Ix J e e') := by
  classical exact (Finset.Icc a b).biUnion (ofOrder (Bx J e e' ⊕ Unit))
/-- `∂_H x^α`, taken before evaluation -/
def dLast (α : Ix J e e') (x : Jt J e e') : ℝ :=
  hPart α * monomialAt (zPart α) (blocks x) * lastCoord x ^ (hPart α - 1)
end
variable {J e e' : ℕ} [NeZero J]
namespace Data
variable (D : Data J e e')
/-- the labels `((i,j),G)` -/
abbrev Lb : Type := (Fin D.S.n × Fin D.S'.n) × ℝ
/-- `z_*` -/
def site (ij : Fin D.S.n × Fin D.S'.n) : EuclideanSpace ℝ (Bx J e e') := joinE (D.S.x ij.1) (D.S'.x ij.2)
/-- `(z_*, H)` -/
def at' (ij : Fin D.S.n × Fin D.S'.n) (H : ℝ) : Jt J e e' := joint (D.S.x ij.1) (D.S'.x ij.2) H
/-- `F = h_{c(i)+c(j)}` -/
def F (w : D.Lb) : ℝ := nodeF D.h D.S D.S' w.1
/-- `Y_ρ` -/
def Y (ρ : ℝ) (w : D.Lb) : ℝ := mixY D.h D.S D.S' ρ w
/-- `Y^L = ρF + √(1-ρ²) G_L`, l. 18125 -/
def YL (L ρ : ℝ) (w : D.Lb) : ℝ := ρ * D.F w + √(1 - ρ ^ 2) * EndText.clip L w.2
/-- `κ = η⁴/(24!)²` -/
def kappa : ℝ := D.η ^ 4 / (24 ! : ℝ) ^ 2
/-- the selected monomials in `z`, and the coefficients of the replacements -/
structure Selection where
  sel : Finset (Bx J e e' →₀ ℕ)
  c : (Bx J e e' →₀ ℕ) → (Bx J e e' →₀ ℕ) → ℝ
  deg_le : ∀ β ∈ sel, Finsupp.degree β ≤ 48
  zero_mem : 0 ∈ sel
  indep : LinearIndependent ℝ fun (β : sel) (ij : Fin D.S.n × Fin D.S'.n) => monomialAt (β : Bx J e e' →₀ ℕ) (D.site ij)
  repl : ∀ α, α ∉ sel → Finsupp.degree α ≤ 48 → ∀ ij, monomialAt α (D.site ij) =
    ∑ β ∈ sel with Finsupp.degree β ≤ Finsupp.degree α, c α β * monomialAt β (D.site ij)
variable {D}
namespace Selection
variable (s : D.Selection)
open Classical in
/-- the basis polynomial with index `α = (β, l)`: `z^β H^l` if `β` is selected, and otherwise the replacement of `z^β` times
`H^l` -/
def bas (α : Ix J e e') (x : Jt J e e') : ℝ :=
  if zPart α ∈ s.sel then monomialAt α x else monomialAt α x -
    (∑ β ∈ s.sel with Finsupp.degree β ≤ Finsupp.degree (zPart α), s.c (zPart α) β * monomialAt β (blocks x)) *
      lastCoord x ^ hPart α
open Classical in
/-- the list `R` -/
def idxR : Finset (Ix J e e') := (orders J e e' 1 48).filter fun α => zPart α ∈ s.sel ∧ 1 ≤ hPart α
open Classical in
/-- the list `A` -/
def idxA : Finset (Ix J e e') := (orders J e e' 1 48).filter fun α => ¬(zPart α ∈ s.sel ∧ 1 ≤ hPart α)
/-- `A_0`: the entries of `A` of degree below 24 -/
def idxA0 : Finset (Ix J e e') := s.idxA.filter fun α => Finsupp.degree α < 24
open Classical in
/-- the matrix of the change of basis: `x^α = Σ_γ chg α γ · bas_γ` up to a constant -/
def chg (α γ : Ix J e e') : ℝ :=
  if α = γ then 1 else if zPart α ∉ s.sel ∧ zPart γ ∈ s.sel ∧ hPart γ = hPart α ∧
    Finsupp.degree (zPart γ) ≤ Finsupp.degree (zPart α) then s.c (zPart α) (zPart γ) else 0
end Selection
variable (D)
variable {D}
/-- `2c_* ≤ min_ρ λ_min(M(Y_ρ))`, `c_* > 0` -/
def IsGramBound (s : D.Selection) (cs : ℝ) : Prop := 0 < cs ∧ ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ b : Ix J e e' → ℝ,
  2 * cs * ∑ γ ∈ s.idxR, b γ ^ 2 ≤
    ∫ w, (∑ γ ∈ s.idxR, b γ * dLast γ (D.at' w.1 (D.Y ρ w))) ^ 2 ∂labelMeasure D.B D.S D.S'
variable (D)
/-- `J_0`, l. 17672: the sum of the frozen first variations of the two arrays, as a function of `(z, H)` -/
def J0 (ε : Coeff) (t : ℝ) (x : Jt J e e') : ℝ :=
  energyJ ε D.q₁ (D.p₁ t) (blockOne x) + energyJ ε D.q₂ (D.p₂ t) (blockTwo x)
variable {D}
variable (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs)
include hcs
variable (D) in
/-- the scalar equation `ρ' = κ(2-ρ)(1-ρ²)`, `ρ(0) = 0` -/
def IsRho (ρ : ℝ → ℝ) : Prop :=
  ρ 0 = 0 ∧ ∀ u ≥ 0, HasDerivAt ρ (D.kappa * (2 - ρ u) * (1 - ρ u ^ 2)) u
end Data
end
section
section
variable {J e e' : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the multi-index with block part `β` and exponent `l` of `H` -/
def mkIx (β : Bx J e e' →₀ ℕ) (l : ℕ) : Ix J e e' := Finsupp.equivFunOnFinite.symm (Sum.elim (fun s => β s) fun _ => l)
end
variable {J e e' : ℕ} [NeZero J]
namespace Data
variable (D : Data J e e')
-- N375, l. 17676
/-- **l. 17629–17640**: a selection exists -/
theorem selection_exists : Nonempty D.Selection := by sorry
variable {D}
-- N375, l. 17676
/-- **l. 17629–17656**: the change of basis is triangular in the degree and invertible on each degree; constants cancel in
differences -/
theorem basis_change (s : D.Selection) :
    (∀ α ∈ orders J e e' 1 48, ∀ x y, monomialAt α x - monomialAt α y =
      ∑ γ ∈ orders J e e' 1 48, s.chg α γ * (s.bas γ x - s.bas γ y)) ∧
    (∀ α γ, s.chg α γ ≠ 0 → Finsupp.degree γ ≤ Finsupp.degree α) ∧
    ∀ j ∈ Finset.Icc 1 48, ∀ b : Ix J e e' → ℝ,
      (∀ α ∈ ofOrder (Bx J e e' ⊕ Unit) j, ∑ γ ∈ ofOrder (Bx J e e' ⊕ Unit) j, s.chg α γ * b γ = 0) →
        ∀ γ ∈ ofOrder (Bx J e e' ⊕ Unit) j, b γ = 0 := by sorry
end Data
end
section
variable {J e e' : ℕ} [NeZero J]
namespace Data
section
variable {D : Data J e e'}
-- N375, l. 17676; N383, l. 17829
/-- **l. 17643–17650, 17810–17811 and 17832–17846**: at the sites the entries of `A` do not depend on `H`; those of degree below
24 are functions of `z` alone, and the gradients of their combinations are nondegenerate at the sites -/
theorem a_entries (s : D.Selection) :
    (∀ α ∈ s.idxA, (∀ ij H H', s.bas α (D.at' ij H) = s.bas α (D.at' ij H')) ∧
      (∀ ij H, deriv (fun y => s.bas α (D.at' ij y)) H = 0) ∧ (Finsupp.degree α < 24 → hPart α = 0)) ∧
    ∃ c > 0, ∀ b : Ix J e e' → ℝ, c * ∑ γ ∈ s.idxA0, b γ ^ 2 ≤
      ∑ i, ∑ j, D.S.a i * D.S'.a j * ‖∑ γ ∈ s.idxA0, b γ • gradient (s.bas γ) (D.at' (i, j) 0)‖ ^ 2 := by sorry
end
section
variable (D : Data J e e')
variable {D}
-- N375, l. 17676
/-- **l. 17656–17665**: `c_*` exists -/
theorem gram_lower (s : D.Selection) : ∃ cs, IsGramBound s cs := by sorry
end
end Data
end
end SGF.SlowText
end
section
open scoped Nat ContDiff
namespace SGF.SlowText
variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}
namespace Data
-- N375, l. 17676
/-- **l. 17673–17689 and 17976–17980, (ng:eq:old-J)**, and the bound for an individual label, l. 17970 -/
theorem old_J : ∃ r₀ c C t₀ : ℝ, 0 < r₀ ∧ 0 < c ∧ 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ ε : Coeff, ε.1 = t⁻¹ → ∀ ij,
    (∀ H, gradient (D.J0 ε t) (D.at' ij H) = 0) ∧ ∀ x : Jt J e e', ‖blocks x - D.site ij‖ ≤ r₀ →
      ContDiffAt ℝ 3 (D.J0 ε t) x ∧ ‖iteratedFDeriv ℝ 3 (D.J0 ε t) x‖ ≤ C * t ^ 31 ∧
      (∀ u, c * t ^ 31 * ‖blocks u‖ ^ 2 ≤ iteratedFDeriv ℝ 2 (D.J0 ε t) x ![u, u] ∧
        iteratedFDeriv ℝ 2 (D.J0 ε t) x ![u, u] ≤ C * t ^ 31 * ‖blocks u‖ ^ 2 ∧
        |iteratedFDeriv ℝ 2 (D.J0 ε t) x ![u, u] - D.θ₀ * t ^ 31 * ‖blocks u‖ ^ 2| ≤
          C * t ^ 31 * ‖blocks x - D.site ij‖ * ‖blocks u‖ ^ 2) ∧
      c * t ^ 31 * ‖blocks x - D.site ij‖ ^ 2 ≤ ⟪blocks (gradient (D.J0 ε t) x), blocks x - D.site ij⟫ ∧
      ‖gradient (D.J0 ε t) x‖ ≤ C * t ^ 31 * ‖blocks x - D.site ij‖ := by sorry
end Data
end SGF.SlowText
end
section
open scoped Nat
namespace SGF.SlowText.Data
variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}
-- N391, l. 18112; N392, l. 18128
variable (D) in
/-- **l. 18112–18122 and 18171–18173, (ng:eq:rho)**, second part: the scalar equation; `Y_{ρ(s)}` and `Y^L` follow the field -/
theorem rho_curve : 0 < D.kappa ∧ (∃ ρ, D.IsRho ρ) ∧ ∀ ρ, D.IsRho ρ → ∀ u ≥ 0, ρ u ∈ Ico (0 : ℝ) 1 ∧
    1 - ρ u ≤ Real.exp (-D.kappa * u) ∧ ∀ w : D.Lb,
      HasDerivAt (fun u => D.Y (ρ u) w) (D.kappa * (2 - ρ u) * (D.F w - ρ u * D.Y (ρ u) w)) u ∧
      ∀ L, HasDerivAt (fun u => D.YL L (ρ u) w) (D.kappa * (2 - ρ u) * (D.F w - ρ u * D.YL L (ρ u) w)) u := by sorry
end SGF.SlowText.Data
end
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
end SGF
end
section
open Metric Asymptotics
open scoped ContDiff Nat
namespace SGF
open SGF.Fml
variable {ι : Type} [Fintype ι]
-- l. 15708–15720
/-- **l. 15718–15720**: `E_n` is the coefficient of `b^n` in `A_b(q,q)/2 - A_b(q,p)`, as an expansion at `b = 0` -/
theorem energy_coefficient {ι : Type} [Fintype ι] (q p : PTwo (EuclideanSpace ℝ ι))
    (hq : ∃ R, ∀ᵐ x ∂q.meas, ‖x‖ ≤ R) (hp : HasGaussianMoment p.meas) (ε : ℝ → Coeff)
    (hε : ∀ b > 0, (ε b).1 = b⁻¹) :
    (fun b : ℝ => b * payoff (ε b) q q / 2 - b * payoff (ε b) q p -
      ∑ n ∈ Finset.Icc 1 49, b ^ n * MvPolynomial.eval (momentPoint q.meas p.meas) (Mom.EnU ι n))
      =O[𝓝[>] 0] fun b => b ^ 50 := by sorry
end SGF
end

end

end
