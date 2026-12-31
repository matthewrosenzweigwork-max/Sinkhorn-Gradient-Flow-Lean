module

public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Stability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry
public import Mathlib

/-!
# The Sinkhorn gradient flow from Gaussian initial laws, part 2 of 11

Statements from M. Rosenzweig, *Convergence and nonconvergence of the Wasserstein gradient flow of the Sinkhorn
divergence*, manuscript dated December 26, 2026. Corollary 7.2: The nonconvergence from Gaussian initial laws holds
at every regularization parameter for a suitable anisotropic Gaussian initial law.

It also states 40 further claims of the text, the proofs and the appendices (l. 8707 to 18375 of the manuscript), for
example: p_*{dist(pi_1 x, Gamma_*) <= 2r} <= C r^{d_1 - 1}, hence one test phi with int phi dp_* <= 0.01; mass of
labels leaving the ball delta/sqrt(h); set of initial ranks retained for all times; lower bound for the increase of
A(q,p) in one step; self mean through the midpoint variable.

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
/-- centred isotropic Gaussian -/
def scaledGaussian (d : ℕ) (σ : ℝ) : Measure (E d) := (stdGaussian (E d)).map fun x => σ • x
end
end SGF
end
namespace SGF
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
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `q_k^{N,M}` from the first `N` initial and the first `M` target samples -/
def particleLaw {Ω : Type*} (ε : Coeff) (h : ℕ → ℝ) (ξ ζ : ℕ → Ω → V) (N M : ℕ) [NeZero N] [NeZero M] (k : ℕ) (w : Ω) : PTwo V :=
  iterate ε (empirical fun j : Fin M => ζ j w) h (empirical fun i : Fin N => ξ i w) k
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q ν : PTwo V} {f g : V → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
instance (ε : Coeff) (q : PTwo V) (f : V → ℝ) : SigmaFinite (selfFactor ε q f) := by
  unfold selfFactor; infer_instance
end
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
-- N076, l. 3834
/-- `β_i (1-ρ_i²) = ε ρ_i`, `0 < ρ_i < 1` -/
def IsCorrelation (ε : Coeff) (β ρ : ℝ) : Prop := 0 < ρ ∧ ρ < 1 ∧ β * (1 - ρ ^ 2) = ε.1 * ρ
/-- convolution with the centred Gaussian of variance `a` -/
def heat (a : ℝ) (u : V → ℝ) (x : V) : ℝ := ∫ g, u (x + √a • g) ∂stdGaussian V
-- N137, l. 6219
/-- the background density (eq:background) for precision `diag lam`, `A = diag α`, `D = (εA)^{1/2}` -/
def IsBackground {d : ℕ} (ε : Coeff) (lam α : Fin d → ℝ) (u : E d → ℝ) (b : PTwo (E d)) : Prop :=
  b.meas = (multivariateGaussian 0 (Matrix.diagonal lam)⁻¹).tilted fun y =>
    let w : E d := WithLp.toLp 2 fun i => y i / √(ε.1 * α i)
    Real.log (u w * heat 1 u (WithLp.toLp 2 fun i => α i * w i))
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
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `w` is the logarithm of the forward partition function `∫ e^{(x·y - g(y))/ε} dν(y)` with `w(0) = 0` -/
def IsLogPartition (ε : Coeff) (q ν : PTwo V) (w : V → ℝ) : Prop :=
  ∃ f g, IsDualPair ε q ν f g ∧ ∀ x, w x = Real.log
    ((∫ y, Real.exp ((⟪x, y⟫ - g y) / ε.1) ∂ν.meas) / ∫ y, Real.exp ((⟪(0 : V), y⟫ - g y) / ε.1) ∂ν.meas)
-- existence statement behind a definition
theorem existsUnique_logPartition (ε : Coeff) (q ν : PTwo V) : ∃! w, IsLogPartition ε q ν w := by sorry
/-- the logarithm of the partition function, whose gradient, times `ε`, is the conditional mean: the unique function given by `existsUnique_logPartition` -/
def logPartition (ε : Coeff) (q ν : PTwo V) : V → ℝ := (existsUnique_logPartition ε q ν).choose
/-- centred Gaussian on the line with standard deviation `B` -/
def lineGaussian (B : ℝ) : Measure ℝ := gaussianReal 0 ⟨B ^ 2, sq_nonneg B⟩
end SGF
end
section
open scoped ContDiff
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m : ℝ} {p : PTwo V} {ε : Coeff} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
-- N362, l. 15371
/-- (ng:eq:transfer-rough) for the drift -/
theorem norm_drift_target_sub_le (hm : 0 < m) (hp : IsStronglyLogConcave m p) (p' : PTwo V) (X : Lp V 2 P) :
    ‖drift ε p' X - drift ε p X‖ ≤ dist p' p + √(4 * ‖X‖ * dist p' p / (m * ε.1)) := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q ν : PTwo V} {f g : V → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `F(x) = ε log ∫ e^{(x·y - g(y))/ε} dν(y)` -/
def rowPotential (ε : Coeff) (ν : PTwo V) (g : V → ℝ) (x : V) : ℝ :=
  ε.1 * Real.log (∫ y, Real.exp ((⟪x, y⟫ - g y) / ε.1) ∂ν.meas)
end
end SGF
end
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q : PTwo V} {f : V → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `e^{-|x-z|²/ε}` -/
def midWeight (ε : Coeff) (z x : V) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-‖x - z‖ ^ 2 / ε.1))
/-- `(2/(πε))^{d/2}` -/
def midConst (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ε : Coeff) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 / (Real.pi * ε.1)) ^ ((Module.finrank ℝ V : ℝ) / 2))
/-- the total weight at `z` -/
def midMass (ε : Coeff) (q : PTwo V) (f : V → ℝ) (z : V) : ℝ≥0∞ := ∫⁻ x, midWeight ε z x ∂selfFactor ε q f
/-- the common conditional law of `X` and `X'` given `Z = z`, proportional to `e^{-|x-z|²/ε} σ_q(dx)` -/
def midRow (ε : Coeff) (q : PTwo V) (f : V → ℝ) : Kernel V V :=
  Kernel.withDensity (Kernel.const V (selfFactor ε q f)) fun z x => (midMass ε q f z)⁻¹ * midWeight ε z x
end SGF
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
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the regular potential of the self plan -/
def selfPot (ε : Coeff) (p : PTwo V) : V → ℝ := rowPotential ε p (exists_isDualPair_self ε p).choose
end SGF.Lin
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {q q' : PTwo V}
-- N182, l. 9086
/-- **l. 9116–9138**: `A(q⁺,q⁺) - A(q,q) ≤ ∫ |W|² dq + ∫ (f_q(x + 2W(x)) - f_q(x)) dq` for `q⁺ = (Id + W)_# q`; the map
need not be injective -/
theorem payoff_self_sub_le (ε : Coeff) {W : V → V} (hW : Measurable W) (hW2 : MemLp W 2 q.meas)
    (hT : MeasurePreserving (fun x => x + W x) q.meas q'.meas)
    (hi : Integrable (fun x => Lin.selfPot ε q (x + (2 : ℝ) • W x) - Lin.selfPot ε q x) q.meas) :
    payoff ε q' q' - payoff ε q q ≤ ∫ x, ‖W x‖ ^ 2 ∂q.meas +
      ∫ x, (Lin.selfPot ε q (x + (2 : ℝ) • W x) - Lin.selfPot ε q x) ∂q.meas := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {p q : PTwo V} {a : ℝ}
-- N183, l. 9099
/-- **(ng:crosschange)**, l. 9099 -/
theorem payoff_cross_step_ge (ε : Coeff) (p q : PTwo V) (h : ℝ) :
    h * ∫ x, ⟪velocity ε q p x, condMean ε q p x⟫ ∂q.meas ≤ payoff ε (step ε p h q) p - payoff ε q p := by sorry
-- N182, l. 9086
/-- **l. 9139–9143**: the change of `S_ε(·,p)` in one step -/
theorem sinkhornDiv_step_sub_le (ε : Coeff) (p q : PTwo V) (h : ℝ)
    (hi : Integrable (fun x => Lin.selfPot ε q (x + (2 * h) • velocity ε q p x) - Lin.selfPot ε q x) q.meas) :
    sinkhornDiv ε (step ε p h q) p - sinkhornDiv ε q p ≤
      -h * ∫ x, ‖velocity ε q p x‖ ^ 2 ∂q.meas + h ^ 2 / 2 * ∫ x, ‖velocity ε q p x‖ ^ 2 ∂q.meas +
        1 / 2 * ∫ x, (Lin.selfPot ε q (x + (2 * h) • velocity ε q p x) - Lin.selfPot ε q x -
          2 * h * ⟪velocity ε q p x, condMean ε q q x⟫) ∂q.meas := by sorry
-- N182, l. 9086
/-- **(ng:inc)**, l. 9086: the constants depend only on the space, `ε` and the common moment -/
theorem descent_step (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (ε : Coeff) (ha : 0 < a) (M : ℝ≥0) :
    ∃ c₁ C h₀ : ℝ, 0 < c₁ ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ q ∈ gaussianSet V a M, ∀ p ∈ gaussianSet V a M,
      ∀ h ∈ Ioc 0 h₀, sinkhornDiv ε (step ε p h q) p - sinkhornDiv ε q p ≤
        -(h / 2) * ∫ x, ‖velocity ε q p x‖ ^ 2 ∂q.meas + C * h ^ 2 * Real.exp (-c₁ / h) := by sorry
end
-- N182, l. 9086; N184, l. 9154
/-- **(ng:inc)** along the iteration, l. 9086, and **(ng:speed)**, l. 9154 -/
theorem iteration_descent_speed (d : ℕ) (ε : Coeff) : ∃ c₁ C h₀ : ℝ, 0 < c₁ ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧
    ∀ (γ p : PTwo (E d)) (U : E d → ℝ), γ.meas = stdGaussian (E d) → IsMatchedTarget ε p U → ∀ h ∈ Ioc 0 h₀,
      (∀ j, sinkhornDiv ε (iterate ε p (fun _ => h) γ (j + 1)) p - sinkhornDiv ε (iterate ε p (fun _ => h) γ j) p ≤
        -(h / 2) * ∫ x, ‖velocity ε (iterate ε p (fun _ => h) γ j) p x‖ ^ 2 ∂(iterate ε p (fun _ => h) γ j).meas +
          C * h ^ 2 * Real.exp (-c₁ / h)) ∧
      ∀ n : ℕ, 1 ≤ n → (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
        ∫ x, ‖velocity ε (iterate ε p (fun _ => h) γ j) p x‖ ^ 2 ∂(iterate ε p (fun _ => h) γ j).meas ≤
          2 * sinkhornDiv ε γ p / (n * h) + C * h * Real.exp (-c₁ / h) := by sorry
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
set_option bootstrap.genMatcherCode false in
/-- `X_j` as a function of the initial position -/
def iterMap (ε : Coeff) (p : PTwo V) (h : ℝ) (γ : PTwo V) : ℕ → V → V
  | 0 => fun x => x
  | j + 1 => fun x => stepMap ε p h (iterate ε p (fun _ => h) γ j) (iterMap ε p h γ j x)
end
-- N177, l. 8958; N180, l. 9065
/-- **(ng:discard)**, l. 8958 -/
theorem discard_bound (d : ℕ) (ε : Coeff) : ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ (γ p : PTwo (E d)) (U : E d → ℝ),
    γ.meas = stdGaussian (E d) → IsMatchedTarget ε p U → ∀ h δ : ℝ, 0 < h → h ≤ 1 → 0 < δ → ∀ n : ℕ,
      γ.meas.real {x | ∃ j < n, δ / √h ≤ ‖iterMap ε p h γ j x‖} ≤ C * n * Real.exp (-(a * (δ / √h) ^ 2)) ∧
      ((n : ℝ) ≤ Real.exp (a * δ ^ 2 / (2 * h)) →
        γ.meas.real {x | ∃ j < n, δ / √h ≤ ‖iterMap ε p h γ j x‖} ≤ C * Real.exp (-(a * δ ^ 2 / (2 * h)))) := by sorry
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- there is a set of initial positions with `P(Eᶜ) ≤ C exp(-2c/h)` on which `X_j ∈ B_R` for every `j < n` -/
def HasRetained (ε : Coeff) {d : ℕ} (p γ : PTwo (E d)) (h δ C c : ℝ) (n : ℕ) : Prop :=
  ∃ S : Set (E d), MeasurableSet S ∧ (∀ x ∈ S, ∀ j < n, ‖iterMap ε p h γ j x‖ ≤ δ / √h) ∧
    γ.meas.real Sᶜ ≤ C * Real.exp (-(2 * c / h))
-- N180, l. 9065
/-- l. 9018–9026, the general case -/
theorem hasRetained_of_le (d : ℕ) (ε : Coeff) : ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ (γ p : PTwo (E d)) (U : E d → ℝ),
    γ.meas = stdGaussian (E d) → IsMatchedTarget ε p U → ∀ h δ : ℝ, 0 < h → h ≤ 1 → 0 < δ → ∀ n : ℕ,
      (n : ℝ) ≤ Real.exp (a * δ ^ 2 / 2 / h) → HasRetained ε p γ h δ C (a * δ ^ 2 / 4) n := by sorry
-- N180, l. 9065; N181, l. 9074
/-- **(ng:det)** and **(ng:divavg)**, l. 9065–9077. `C` is independent of `δ` -/
theorem divergence_average_of_retained (d : ℕ) (ε : Coeff) {C₁ : ℝ} (hC₁ : 0 < C₁) : ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ η ≤ 1 ∧
    ∀ (γ p : PTwo (E d)) (U : E d → ℝ), γ.meas = stdGaussian (E d) → IsMatchedTarget ε p U →
      ∀ h δ : ℝ, 0 < h → h ≤ η → 0 < δ → δ ^ 2 ≤ η → ∀ (c : ℝ) (n : ℕ), HasRetained ε p γ h δ C₁ c n →
      h * ∑ j ∈ Finset.range n, ∫ x, divergence (velocity ε (iterate ε p (fun _ => h) γ j) p) x
          ∂(iterate ε p (fun _ => h) γ j).meas ≤
        C + C * n * h * Real.exp (-c / h) + h ^ 2 * ∑ j ∈ Finset.range n, ∫ x in Metric.closedBall 0 (δ / √h),
          hsSq (fderiv ℝ (velocity ε (iterate ε p (fun _ => h) γ j) p) x) ∂(iterate ε p (fun _ => h) γ j).meas ∧
      (1 ≤ n → (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ∫ x, divergence (velocity ε (iterate ε p (fun _ => h) γ j) p) x
          ∂(iterate ε p (fun _ => h) γ j).meas ≤ C * (1 / (n * h) + h + Real.exp (-c / h))) := by sorry
-- N177, l. 8958; N180, l. 9065; N181, l. 9074
/-- **(ng:det)** and **(ng:divavg)** for at most `exp(b₀/h)` steps, `b₀ = aδ²/2`, `c_δ = aδ²/4` -/
theorem divergence_average (d : ℕ) (ε : Coeff) : ∃ a C η : ℝ, 0 < a ∧ 0 < C ∧ 0 < η ∧ η ≤ 1 ∧
    ∀ (γ p : PTwo (E d)) (U : E d → ℝ), γ.meas = stdGaussian (E d) → IsMatchedTarget ε p U →
      ∀ h δ : ℝ, 0 < h → h ≤ η → 0 < δ → δ ^ 2 ≤ η → ∀ n : ℕ, (n : ℝ) ≤ Real.exp (a * δ ^ 2 / 2 / h) →
      h * ∑ j ∈ Finset.range n, ∫ x, divergence (velocity ε (iterate ε p (fun _ => h) γ j) p) x
          ∂(iterate ε p (fun _ => h) γ j).meas ≤
        C + C * n * h * Real.exp (-(a * δ ^ 2 / 4) / h) + h ^ 2 * ∑ j ∈ Finset.range n,
          ∫ x in Metric.closedBall 0 (δ / √h), hsSq (fderiv ℝ (velocity ε (iterate ε p (fun _ => h) γ j) p) x)
            ∂(iterate ε p (fun _ => h) γ j).meas ∧
      (1 ≤ n → (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ∫ x, divergence (velocity ε (iterate ε p (fun _ => h) γ j) p) x
          ∂(iterate ε p (fun _ => h) γ j).meas ≤ C * (1 / (n * h) + h + Real.exp (-(a * δ ^ 2 / 4) / h))) := by sorry
end SGF
end
namespace SGF
-- N179, l. 9003
/-- **one set of initial positions for all times**, l. 9024–9041: `|X_j|² ≤ R²/4` for every `j`, and the discarded mass is
at most `C exp(-2c_δ/h)` with `c_δ = aδ²/(8d)` -/
theorem exists_retained_forall (d : ℕ) [NeZero d] (ε : Coeff) : ∃ a C ζ : ℝ, 0 < a ∧ 0 < C ∧ 0 < ζ ∧ ζ ≤ 1 ∧
    ∀ (γ p : PTwo (E d)) (U : E d → ℝ), γ.meas = stdGaussian (E d) → IsMatchedTarget ε p U → IsProductOfLineOrRadial p →
      ∀ h δ : ℝ, 0 < h → h ≤ ζ → 0 < δ → δ ^ 2 ≤ ζ → d * h ≤ δ ^ 2 → ∃ S : Set (E d), MeasurableSet S ∧
        (∀ x ∈ S, ∀ j, ‖iterMap ε p h γ j x‖ ^ 2 ≤ (δ / √h) ^ 2 / 4) ∧
        γ.meas.real Sᶜ ≤ C * Real.exp (-(2 * (a * δ ^ 2 / (8 * d)) / h)) := by sorry
-- N180, l. 9065; N181, l. 9074
/-- one set of initial positions is retained for every `n`, l. 9042–9046 -/
theorem hasRetained_of_product (d : ℕ) [NeZero d] (ε : Coeff) : ∃ a C ζ : ℝ, 0 < a ∧ 0 < C ∧ 0 < ζ ∧ ζ ≤ 1 ∧
    ∀ (γ p : PTwo (E d)) (U : E d → ℝ), γ.meas = stdGaussian (E d) → IsMatchedTarget ε p U → IsProductOfLineOrRadial p →
      ∀ h δ : ℝ, 0 < h → h ≤ ζ → 0 < δ → δ ^ 2 ≤ ζ → d * h ≤ δ ^ 2 → ∀ n, HasRetained ε p γ h δ C (a * δ ^ 2 / (8 * d)) n := by sorry
-- N180, l. 9065; N181, l. 9074
/-- **(ng:det)** and **(ng:divavg)** for every `n` in the product case, l. 9065–9077; `C` does not depend on `δ` -/
theorem divergence_average_product (d : ℕ) [NeZero d] (ε : Coeff) : ∃ a C η : ℝ, 0 < a ∧ 0 < C ∧ 0 < η ∧ η ≤ 1 ∧
    ∀ (γ p : PTwo (E d)) (U : E d → ℝ), γ.meas = stdGaussian (E d) → IsMatchedTarget ε p U → IsProductOfLineOrRadial p →
      ∀ h δ : ℝ, 0 < h → h ≤ η → 0 < δ → δ ^ 2 ≤ η → d * h ≤ δ ^ 2 → ∀ n : ℕ,
      h * ∑ j ∈ Finset.range n, ∫ x, divergence (velocity ε (iterate ε p (fun _ => h) γ j) p) x
          ∂(iterate ε p (fun _ => h) γ j).meas ≤
        C + C * n * h * Real.exp (-(a * δ ^ 2 / (8 * d)) / h) + h ^ 2 * ∑ j ∈ Finset.range n,
          ∫ x in Metric.closedBall 0 (δ / √h), hsSq (fderiv ℝ (velocity ε (iterate ε p (fun _ => h) γ j) p) x)
            ∂(iterate ε p (fun _ => h) γ j).meas ∧
      (1 ≤ n → (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ∫ x, divergence (velocity ε (iterate ε p (fun _ => h) γ j) p) x
          ∂(iterate ε p (fun _ => h) γ j).meas ≤ C * (1 / (n * h) + h + Real.exp (-(a * δ ^ 2 / (8 * d)) / h))) := by sorry
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q : PTwo V}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the law of `(X', G)` given `X = x` -/
def rowMid (ε : Coeff) (q : PTwo V) (x : V) : Measure (V × V) :=
  (rowLaw ε q (Lin.selfPot ε q) x).prod (stdGaussian V)
/-- `Z` given `X = x`, as a function of `(X', G)` -/
def midAt (ε : Coeff) (x : V) (w : V × V) : V := smoothMidpoint ε ((x, w.1), w.2)
/-- the common conditional law of `X` and `X'` given `Z = z` -/
def midCond (ε : Coeff) (q : PTwo V) : Kernel V V := midRow ε q (Lin.selfPot ε q)
-- N190, l. 9303
/-- the joint law of `(Z, X')` given `X = x` -/
theorem lintegral_rowMid (x : V) {F : V × V → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F (midAt ε x w, w.1) ∂rowMid ε q x = ENNReal.ofReal (Real.exp ((‖x‖ ^ 2 / 2 - Lin.selfPot ε q x) / ε.1)) *
      ∫⁻ z, midConst V ε * midWeight ε z x * ∫⁻ x', midWeight ε z x' * F (z, x') ∂selfFactor ε q (Lin.selfPot ε q) := by sorry
-- N190, l. 9303
/-- **given `Z = z`, the variable `X'` has the law `midCond z`, independently of `x`**, l. 9317–9321 -/
theorem map_rowMid (x : V) : (rowMid ε q x).map (fun w => (midAt ε x w, w.1)) =
    ((rowMid ε q x).map (midAt ε x)) ⊗ₘ midCond ε q := by sorry
/-- `w(z)·u`, the mean of `X·u` given `Z = z` -/
def midCondMean (ε : Coeff) (q : PTwo V) (u : V) (z : V) : ℝ := ∫ y, ⟪y, u⟫ ∂midCond ε q z
-- N190, l. 9303
theorem midCondMean_ae_eq (x u : V) : (fun w => midCondMean ε q u (midAt ε x w)) =ᵐ[rowMid ε q x]
    (rowMid ε q x)[fun w => ⟪w.1, u⟫ | MeasurableSpace.comap (midAt ε x) inferInstance] := by sorry
-- N190, l. 9303
/-- `E[X'·u φ(Z) | X = x] = E[w(Z)·u φ(Z) | X = x]` -/
theorem integral_mul_midAt (x u : V) {φ : V → ℝ} (hφ : Measurable φ)
    (hi : MemLp (fun w => φ (midAt ε x w)) 2 (rowMid ε q x)) :
    ∫ w, ⟪w.1, u⟫ * φ (midAt ε x w) ∂rowMid ε q x = ∫ w, midCondMean ε q u (midAt ε x w) * φ (midAt ε x w) ∂rowMid ε q x := by sorry
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `W(z)·u = (1+ρ) w(z)·u - 2ρ z·u` -/
def midW (ε : Coeff) (q : PTwo V) (u : V) (ρ : ℝ) (z : V) : ℝ := (1 + ρ) * midCondMean ε q u z - 2 * ρ * ⟪z, u⟫
-- N190, l. 9303
/-- the first and second moments of `(X', G)` given `X = x` -/
theorem rowMid_moments (x u v : V) :
    ∫ w, ⟪w.1, u⟫ ∂rowMid ε q x = ⟪condMean ε q q x, u⟫ ∧ ∫ w, ⟪w.2, u⟫ ∂rowMid ε q x = 0 ∧
    ∫ w, ⟪w.1, u⟫ * ⟪w.2, v⟫ ∂rowMid ε q x = 0 ∧ ∫ w, ⟪w.2, u⟫ * ⟪w.2, v⟫ ∂rowMid ε q x = ⟪u, v⟫ ∧
    ∫ w, ⟪w.1, u⟫ * ⟪w.1, v⟫ ∂rowMid ε q x - ⟪condMean ε q q x, u⟫ * ⟪condMean ε q q x, v⟫ =
      ε.1 * ⟪fderiv ℝ (condMean ε q q) x v, u⟫ := by sorry
-- N190, l. 9303
/-- **(ng:selfmean)**, l. 9298, for every `x` -/
theorem integral_midW (x u : V) (ρ : ℝ) :
    ∫ w, midW ε q u ρ (midAt ε x w) ∂rowMid ε q x = ⟪condMean ε q q x, u⟫ - ρ * ⟪x, u⟫ := by sorry
-- N190, l. 9303
/-- **the derivative of the self mean**, l. 9322: `DB_{q,q}(x) - Γ = (2/ε) Cov(W(Z), Z | X = x)` -/
theorem covariance_midW (x u v : V) (ρ : ℝ) :
    2 * cov[fun w => midW ε q u ρ (midAt ε x w), fun w => ⟪midAt ε x w, v⟫; rowMid ε q x] =
      ε.1 * (⟪fderiv ℝ (condMean ε q q) x v, u⟫ - ρ * ⟪v, u⟫) := by sorry
-- N189, l. 9294
/-- `E[(Z·v)² | X = x] ≤ C (1 + |x|²)`, in terms of the row -/
theorem integral_midAt_sq_le (x v : V) : ∫ w, ⟪midAt ε x w, v⟫ ^ 2 ∂rowMid ε q x ≤
    ‖v‖ ^ 2 * (‖x‖ ^ 2 + ∫ y, ‖y‖ ^ 2 ∂rowLaw ε q (Lin.selfPot ε q) x + ε.1) := by sorry
end
end SGF
section
open scoped ContDiff
namespace SGF
section
variable {d : ℕ} {ε : Coeff} {q p : PTwo (E d)} {U f g : E d → ℝ} {a : ℝ} {M : ℝ≥0}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `L(y)·u + (ε/2) ψ(y)·u`, with `g(y) = E[X | Y = y]` and `ψ(y)·u = y·u/β - ∇U(y)·u` -/
def crossM (ε : Coeff) (q p : PTwo (E d)) (U : E d → ℝ) (u : E d) (β ρ : ℝ) (y : E d) : ℝ :=
  ρ * ⟪y, u⟫ - ⟪condMean ε p q y, u⟫ + ε.1 * (⟪y, u⟫ / β - ⟪gradient U y, u⟫)
-- N191, l. 9321
/-- the cross conditional law at `x` has the potential `U + (ζ - x·y)/ε`, l. 9303 -/
theorem exists_row_potential (h : IsMatchedTarget ε p U) (hp : p ∈ gaussianSet (E d) a M) (ha : 0 < a)
    (hd : IsDualPair ε q p f g) (x : E d) : ∃ (r : PTwo (E d)) (Ũ : E d → ℝ), r.meas = rowLaw ε p g x ∧ HasPotential r Ũ ∧
      ContDiff ℝ 1 Ũ ∧ ∀ y v, ε.1 * fderiv ℝ Ũ y v = ε.1 * ⟪gradient U y, v⟫ + ⟪condMean ε p q y, v⟫ - ⟪x, v⟫ := by sorry
-- N191, l. 9321
/-- **(ng:crossmean)** and **the derivative of the cross mean**, l. 9301–9327, for every `x` -/
theorem crossM_moments (h : IsMatchedTarget ε p U) (hq : q ∈ gaussianSet (E d) a M)
    (hp : p ∈ gaussianSet (E d) a M) (ha : 0 < a) (hd : IsDualPair ε q p f g) (x u : E d) {β ρ : ℝ} (hβ : β ≠ 0) (hρ : IsCorrelation ε β ρ) :
    MemLp (crossM ε q p U u β ρ) 2 (rowLaw ε p g x) ∧
    ∫ y, crossM ε q p U u β ρ y ∂rowLaw ε p g x = ρ⁻¹ * ⟪condMean ε q p x, u⟫ - ⟪x, u⟫ ∧
    ∀ v, ρ * cov[crossM ε q p U u β ρ, fun y => ⟪y, v⟫; rowLaw ε p g x] =
      ε.1 * (⟪fderiv ℝ (condMean ε q p) x v, u⟫ - ρ * ⟪v, u⟫) := by sorry
-- N188, l. 9292
/-- l. 9315–9318: Jensen's inequality for the difference of `Γ` times (ng:crossmean) and (ng:selfmean) -/
theorem inner_velocity_sq_le (h : IsMatchedTarget ε p U) (hq : q ∈ gaussianSet (E d) a M) (hp : p ∈ gaussianSet (E d) a M)
    (ha : 0 < a) (hd : IsDualPair ε q p f g) (x u : E d) {β ρ : ℝ} (hβ : β ≠ 0) (hρ : IsCorrelation ε β ρ) :
    ⟪velocity ε q p x, u⟫ ^ 2 ≤ 2 * ∫ w, midW ε q u ρ (midAt ε x w) ^ 2 ∂rowMid ε q x +
      2 * ∫ y, crossM ε q p U u β ρ y ^ 2 ∂rowLaw ε p g x := by sorry
-- N189, l. 9294
/-- l. 9350–9361: the Cauchy–Schwarz inequality for the two covariances -/
theorem exists_inner_fderiv_velocity_sq_le (d : ℕ) (ε : Coeff) (ha : 0 < a) (M : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ gaussianSet (E d) a M, ∀ p ∈ gaussianSet (E d) a M, ∀ U, IsMatchedTarget ε p U →
      ∀ f g, IsDualPair ε q p f g → ∀ (u : E d) {β ρ : ℝ}, β ≠ 0 → IsCorrelation ε β ρ → ∀ x v : E d,
      ⟪fderiv ℝ (velocity ε q p) x v, u⟫ ^ 2 ≤ C * (‖v‖ ^ 2 * (1 + ‖x‖ ^ 2)) *
        (∫ w, midW ε q u ρ (midAt ε x w) ^ 2 ∂rowMid ε q x + ∫ y, crossM ε q p U u β ρ y ^ 2 ∂rowLaw ε p g x) := by sorry
end
-- N180, l. 9065; N181, l. 9074
/-- **l. 9039–9058**: the restricted laws `μ_j`, their densities and the entropy identity -/
theorem restricted_entropy (d : ℕ) (ε : Coeff) : ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ (γ p : PTwo (E d)) (U : E d → ℝ),
    γ.meas = stdGaussian (E d) → IsMatchedTarget ε p U →
    ∀ h δ : ℝ, 0 < h → h ≤ η → 0 < δ → δ ^ 2 ≤ η → ∀ (n : ℕ) (S : Set (E d)), MeasurableSet S →
      (∀ x ∈ S, ∀ j < n, ‖iterMap ε p h γ j x‖ ≤ δ / √h) →
      let Q (j : ℕ) : PTwo (E d) := iterate ε p (fun _ => h) γ j
      let μ (j : ℕ) : Measure (E d) := (γ.meas.restrict S).map (iterMap ε p h γ j)
      (∀ j : ℕ, μ j ≤ (Q j).meas ∧ μ (j + 1) = (μ j).map (stepMap ε p h (Q j))) ∧ (∀ j ≤ n, μ j ≪ volume) ∧
      (∀ j < n, ∀ᵐ x ∂(μ j), (μ (j + 1)).rnDeriv volume (stepMap ε p h (Q j) x) *
        ENNReal.ofReal (fderiv ℝ (stepMap ε p h (Q j)) x).det = (μ j).rnDeriv volume x) ∧
      ∑ j ∈ Finset.range n, ∫ x, Real.log (fderiv ℝ (stepMap ε p h (Q j)) x).det ∂(μ j) = negEntropy (μ 0) - negEntropy (μ n) ∧
      negEntropy (μ 0) ≤ 0 ∧ -C ≤ negEntropy (μ n) := by sorry
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N180, l. 9039–9058; N180, l. 9065
/-- under the hypotheses of `restricted_entropy`, the logarithms of the densities are integrable, so the entropies in
that theorem are finite, and the entropy is given by the divergence from `γ_d` -/
theorem restricted_entropy_integrable (d : ℕ) (ε : Coeff) : ∃ η : ℝ, 0 < η ∧ ∀ (γ p : PTwo (E d)) (U : E d → ℝ),
    γ.meas = stdGaussian (E d) → IsMatchedTarget ε p U →
    ∀ h δ : ℝ, 0 < h → h ≤ η → 0 < δ → δ ^ 2 ≤ η → ∀ (n : ℕ) (S : Set (E d)), MeasurableSet S →
      (∀ x ∈ S, ∀ j < n, ‖iterMap ε p h γ j x‖ ≤ δ / √h) →
      let Q (j : ℕ) : PTwo (E d) := iterate ε p (fun _ => h) γ j
      let μ (j : ℕ) : Measure (E d) := (γ.meas.restrict S).map (iterMap ε p h γ j)
      (∀ j ≤ n, Integrable (logDensity (μ j)) (μ j)) ∧
      (∀ j < n, Integrable (fun x => Real.log (fderiv ℝ (stepMap ε p h (Q j)) x).det) (μ j)) ∧
      ∀ j ≤ n, 0 < (μ j).real univ →
        InformationTheory.klDiv ((μ j univ)⁻¹ • μ j) (stdGaussian (E d)) ≠ ⊤ ∧ Integrable (logDensity (stdGaussian (E d))) (μ j) ∧
        negEntropy (μ j) = (μ j).real univ * (InformationTheory.klDiv ((μ j univ)⁻¹ • μ j) (stdGaussian (E d))).toReal +
          (μ j).real univ * Real.log ((μ j).real univ) + ∫ x, logDensity (stdGaussian (E d)) x ∂(μ j) := by sorry
end SGF
end
namespace SGF.EndText
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `max(-L, min(G, L))` -/
def clip (L g : ℝ) : ℝ := max (-L) (min g L)
/-- `L = Λ √log(1/t)`, l. 18361; the source takes `Λ = 1000`. Proposition C.11 gives its conclusion for all
`Λ ≥ Λ₀` with an unspecified `Λ₀`, so `Λ` stays a parameter here -/
def cutL (Λ t : ℝ) : ℝ := Λ * √(Real.log (1 / t))
-- N394, l. 18375
/-- **l. 18362**: `‖G - G_L‖₂ ≤ t^50000` -/
theorem clip_norm_le {B Λ : ℝ} (hB : 0 < B) (hB2 : B ^ 2 < 1.05) (hΛ : 1000 ≤ Λ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), eLpNorm (fun g => g - clip (cutL Λ t) g) 2 (lineGaussian B) ≤ ENNReal.ofReal (t ^ 50000) := by sorry
end SGF.EndText
namespace SGF.StartText
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- a characteristic curve in the scaled time `τ = t u + const`, on `[r, T]`: `X' = t⁻¹ F_p(X)`, `t⁻¹ = ε` -/
def IsScaledCurve (ε : Coeff) (p : PTwo V) (X : ℝ → Lp V 2 P) (r T : ℝ) : Prop :=
  ∀ τ ∈ Icc r T, HasDerivWithinAt X (ε.1 • drift ε p (X τ)) (Icc r T) τ
-- l. 16952–16965
/-- **l. 16952–16965**, and **l. 18400–18405** with the same constant `1/0.91`: comparison of a scaled characteristic curve
with an approximate one, `Y' = Y₁`, whose residual is at most `R` -/
theorem approx_comparison {m : ℝ} (hm : 0 < m) {ε : Coeff} {p : PTwo V} (hp : IsStronglyLogConcave m p)
    {X Y Y₁ : ℝ → Lp V 2 P} {R : ℝ → ℝ} {r T : ℝ} (hX : IsScaledCurve ε p X r T) (hY₁ : IntervalIntegrable Y₁ volume r T)
    (hY : ∀ τ ∈ Icc r T, Y τ = Y r + ∫ s in r..τ, Y₁ s) (hR : IntervalIntegrable R volume r T)
    (hRY : ∀ᵐ s, s ∈ Icc r T → ‖Y₁ s - ε.1 • drift ε p (Y s)‖ ≤ R s) :
    ∀ τ ∈ Icc r T, ‖X τ - Y τ‖ ≤ Real.exp (m⁻¹ * (τ - r)) * ‖X r - Y r‖ +
      ∫ s in r..τ, Real.exp (m⁻¹ * (τ - s)) * R s := by sorry
end
section
variable {d : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `π₁`, the projection onto the coordinates in `I`, as in Proposition 7.1 -/
def proj (I : Finset (Fin d)) (x : E d) : E d := WithLp.toLp 2 fun j => if j ∈ I then x j else 0
/-- `{x : dist(π₁ x, Γ) ≤ r}`, the set of Proposition 7.1 -/
def tube {n : ℕ} (I : Finset (Fin d)) (Γ : Fin n → ℝ → E d) (r : ℝ) : Set (E d) :=
  {x | ∃ i, ∃ s ∈ Icc (0 : ℝ) 1, dist (proj I x) (Γ i s) ≤ r}
/-- `Γ_*`, the union of the curves -/
def curves {n : ℕ} (Γ : Fin n → ℝ → E d) : Set (E d) := ⋃ i, Γ i '' Icc (0 : ℝ) 1
/-- `φ(x) = min {1, (2 - r⁻¹ dist(π₁ x, Γ_*))₊}` -/
def cutoff {n : ℕ} (I : Finset (Fin d)) (Γ : Fin n → ℝ → E d) (r : ℝ) (x : E d) : ℝ :=
  min 1 (max 0 (2 - r⁻¹ * Metric.infDist (proj I x) (curves Γ)))
/-- the curves of Proposition 7.1: `n` curves in the coordinates `I` of total length at most `l` -/
def IsCurveFamily {n : ℕ} (I : Finset (Fin d)) (l : ℝ≥0) (Γ : Fin n → ℝ → E d) : Prop :=
  (∀ i, ContinuousOn (Γ i) (Icc 0 1) ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ j ∉ I, Γ i s j = 0) ∧
    ∑ i, eVariationOn (Γ i) (Icc 0 1) ≤ l
/-- (ng:inputs) and (ng:tube) at the initial variance `σ²`, with the test `φ` in place of the tube -/
def TestAtLeast (ε : Coeff) (p : PTwo (E d)) (φ : E d → ℝ) (m₀ σ : ℝ) : Prop :=
  ∃ h₀ δ₀ a₀ C₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ 0 < δ₀ ∧ 0 < a₀ ∧ a₀ < m₀ / 8 ∧
    ∫ y, Real.exp (a₀ * ‖y‖ ^ 2) ∂p.meas < C₀ ∧
    ∀ g : PTwo (E d), g.meas = scaledGaussian d σ → ∀ (N M : ℕ) [NeZero N] [NeZero M]
      (x : Fin N → E d) (y : Fin M → E d), dist (empirical x) g + dist (empirical y) p < δ₀ →
      ∫ y, Real.exp (a₀ * ‖y‖ ^ 2) ∂(empirical y).meas ≤ C₀ →
      ∀ h : ℕ → ℝ, (∀ j, 0 < h j ∧ h j ≤ h₀) → ∀ k,
      0.98 ≤ ∫ x, φ x ∂(iterate ε (empirical y) h (empirical x) k).meas
/-- the conclusions of Theorem 2.11 for one target `p` (`GaussianStartFailure` without the quantifier over `p`) -/
def FailsAt (ε : Coeff) (δ κ : ℝ) (γ p : PTwo (E d)) : Prop :=
  ∃ (U φ : E d → ℝ) (h₀ m : ℝ), HasPotential p U ∧ AnalyticOnNhd ℝ U univ ∧
    ∫ x, x ∂p.meas = 0 ∧ IsTest φ ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ 0 < m ∧ HessianGE m U ∧
    HessianLE ((1 + δ) * m) U ∧
    ∃ 𝒱 𝒰 : Set (PTwo (E d)), IsOpen 𝒱 ∧ γ ∈ 𝒱 ∧ IsOpen 𝒰 ∧ p ∈ 𝒰 ∧
      ∀ q₀ ∈ 𝒱, ∀ p' ∈ 𝒰 ∩ targetClass ⊤ m ((1 + δ) * m),
        (∀ q, IsFlow (fun _ => ε) p' q → q 0 = q₀ → ∀ t ≥ 0, κ ≤ gap φ (q t) p') ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (ξ ζ : ℕ → Ω → E d), IsSampling P q₀ p' ξ ζ → ∀ᵐ w ∂P, ∃ n₀ : ℕ,
          ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M → ∀ h : ℕ → ℝ,
          (∀ j, 0 < h j ∧ h j ≤ h₀) → ∀ k, κ ≤ gap φ (particleLaw ε h ξ ζ N M k w) p'
end
end SGF.StartText
section
open scoped ContDiff
namespace SGF.StartText
variable {d : ℕ}
-- N171, l. 8744
/-- **l. 8716–8747 and 8753–8763**: (ng:rawgap) and its passage to the flow. If a test of mass at most `0.01` under `p_*` has mass at
least `0.98` along every empirical iteration close to the data, then the gap is at least `0.96` for all pairs of laws near
`(γ_σ, p_*)`: for the flow at all times, and almost surely for all large samples, all steps and all iterations -/
theorem raw_gap {ε : Coeff} {m₀ M₀ σ : ℝ} (hm : 0 < m₀) (hmM : m₀ ≤ M₀) {ps γ : PTwo (E d)} (hγ : γ.meas = scaledGaussian d σ)
    (hps : ps ∈ targetClass ⊤ m₀ M₀) {φ : E d → ℝ} (h0 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) {K : ℝ≥0} (hL : LipschitzWith K φ)
    (hφ : ∫ x, φ x ∂ps.meas ≤ 0.01) (H : TestAtLeast ε ps φ m₀ σ) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ ∃ 𝒱 𝒰 : Set (PTwo (E d)), IsOpen 𝒱 ∧ γ ∈ 𝒱 ∧ IsOpen 𝒰 ∧ ps ∈ 𝒰 ∧
      ∀ q₀ ∈ 𝒱, ∀ p ∈ 𝒰 ∩ targetClass ⊤ m₀ M₀, ∫ x, φ x ∂p.meas ≤ 0.02 ∧
        (∀ q, IsFlow (fun _ => ε) p q → q 0 = q₀ → ∀ t ≥ 0, 0.96 ≤ gap φ (q t) p) ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (ξ ζ : ℕ → Ω → E d), IsSampling P q₀ p ξ ζ → ∀ᵐ w ∂P, ∃ n₀ : ℕ,
          ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M → ∀ h : ℕ → ℝ,
          (∀ j, 0 < h j ∧ h j ≤ h₀) → ∀ k, 0.96 ≤ gap φ (particleLaw ε h ξ ζ N M k w) p := by sorry
end SGF.StartText
end
namespace SGF.StartText
section
variable {d : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N170, l. 8707
/-- **l. 8623–8627 and 8710–8714**: the cutoff is a function with values in `[0,1]` and Lipschitz constant `1/r`, it equals one on the
`r`-neighbourhood and zero outside the `2r`-neighbourhood; so its integrals are bounded by the masses of the two tubes -/
theorem cutoff_bounds {n : ℕ} [NeZero n] {I : Finset (Fin d)} {l : ℝ≥0} {Γ : Fin n → ℝ → E d} (hΓ : IsCurveFamily I l Γ)
    {r : ℝ≥0} (hr : 0 < r) :
    (∀ x, 0 ≤ cutoff I Γ r x ∧ cutoff I Γ r x ≤ 1) ∧ LipschitzWith r⁻¹ (cutoff I Γ r) ∧
      (∀ x ∈ tube I Γ r, cutoff I Γ r x = 1) ∧ (∀ x ∉ tube I Γ (2 * r), cutoff I Γ r x = 0) ∧
      ∀ q : PTwo (E d), q.meas.real (tube I Γ r) ≤ ∫ x, cutoff I Γ r x ∂q.meas ∧
        ∫ x, cutoff I Γ r x ∂q.meas ≤ q.meas.real (tube I Γ (2 * r)) := by sorry
end
-- N170, l. 8707
/-- **l. 8628–8630 and 8704–8709**: the mass of the `2r`-neighbourhood is at most `C (1 + 1/r) r^{d₁} ≤ C r^{d₁-1}`, with `C` independent
of `r`, of the target in the class and of the curves -/
theorem tube_mass (d : ℕ) {m₀ M₀ : ℝ} (hm : 0 < m₀) (hmM : m₀ ≤ M₀) (n : ℕ) (l : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Finset (Fin d)), 2 ≤ I.card → ∀ p ∈ targetClass (V := E d) ⊤ m₀ M₀,
      ∀ Γ : Fin n → ℝ → E d, IsCurveFamily I l Γ → ∀ r : ℝ, 0 < r → r < 1 →
        p.meas.real (tube I Γ (2 * r)) ≤ C * (1 + r⁻¹) * r ^ I.card ∧
          p.meas.real (tube I Γ (2 * r)) ≤ C * r ^ (I.card - 1) := by sorry
end SGF.StartText
section
open scoped ContDiff
namespace SGF.StartText
-- N170, l. 8707
/-- **l. 8693–8714** from the statement of Proposition 7.1: a single test for all the iterates; `r`, the target and the test are fixed
before `σ` tends to zero -/
theorem single_test_of (H71 : ∀ᶠ d : ℕ in atTop, ∀ δ > 0, ∃ (m₀ : ℝ) (C : ℕ) (I : Finset (Fin d)),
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
              dist (WithLp.toLp 2 fun j => if j ∈ I then x j else 0) (Γ i s) ≤ r}) :
    ∀ᶠ d : ℕ in atTop, ∀ δ > 0, ∃ (m₀ : ℝ) (r : ℝ≥0) (ε : Coeff) (p : PTwo (E d)) (φ : E d → ℝ),
    0 < m₀ ∧ 0 < r ∧ r < 1 ∧ p ∈ targetClass ⊤ m₀ ((1 + δ) * m₀) ∧ HasAnalyticDensity p.meas ∧ ∫ x, x ∂p.meas = 0 ∧
      (∀ v : E d, 1 / 2 * ‖v‖ ^ 2 ≤ covarianceBilin p.meas v v ∧ covarianceBilin p.meas v v ≤ 2 * ‖v‖ ^ 2) ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ LipschitzWith r⁻¹ φ ∧ ∫ x, φ x ∂p.meas ≤ 0.01 ∧
      ∀ᶠ σ in 𝓝[>] (0 : ℝ), TestAtLeast ε p φ m₀ σ := by sorry
-- N173, l. 8832
/-- **l. 8778–8799** from the single test of l. 8693–8714 -/
theorem start_failure_cov_of (H : ∀ᶠ d : ℕ in atTop, ∀ δ > 0, ∃ (m₀ : ℝ) (r : ℝ≥0) (ε : Coeff) (p : PTwo (E d)) (φ : E d → ℝ),
    0 < m₀ ∧ 0 < r ∧ r < 1 ∧ p ∈ targetClass ⊤ m₀ ((1 + δ) * m₀) ∧ HasAnalyticDensity p.meas ∧ ∫ x, x ∂p.meas = 0 ∧
      (∀ v : E d, 1 / 2 * ‖v‖ ^ 2 ≤ covarianceBilin p.meas v v ∧ covarianceBilin p.meas v v ≤ 2 * ‖v‖ ^ 2) ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ LipschitzWith r⁻¹ φ ∧ ∫ x, φ x ∂p.meas ≤ 0.01 ∧
      ∀ᶠ σ in 𝓝[>] (0 : ℝ), TestAtLeast ε p φ m₀ σ) :
    ∀ᶠ d : ℕ in atTop, ∀ δ > 0, ∃ es ε₀ : ℝ, 0 < es ∧ ∀ ε : Coeff, ε₀ ≤ ε.1 →
    ∀ γ : PTwo (E d), γ.meas = stdGaussian (E d) → ∃ p : PTwo (E d), FailsAt ε δ (4 / 5) γ p ∧
      ∀ v : E d, ε.1 / (2 * es) * ‖v‖ ^ 2 ≤ covarianceBilin p.meas v v ∧
        covarianceBilin p.meas v v ≤ 2 * ε.1 / es * ‖v‖ ^ 2 := by sorry
-- N173, l. 8832
/-- **l. 8802–8807 and 8825–8833** from l. 8778–8799 -/
theorem aniso_ratio_of (H : ∀ᶠ d : ℕ in atTop, ∀ δ > 0, ∃ es ε₀ : ℝ, 0 < es ∧ ∀ ε : Coeff, ε₀ ≤ ε.1 →
    ∀ γ : PTwo (E d), γ.meas = stdGaussian (E d) → ∃ p : PTwo (E d), FailsAt ε δ (4 / 5) γ p ∧
      ∀ v : E d, ε.1 / (2 * es) * ‖v‖ ^ 2 ≤ covarianceBilin p.meas v v ∧
        covarianceBilin p.meas v v ≤ 2 * ε.1 / es * ‖v‖ ^ 2) :
    ∀ᶠ d : ℕ in atTop, ∀ δ > 0, ∃ es ε₀ : ℝ, 0 < es ∧ ∀ ε ε' : Coeff, ε₀ ≤ ε'.1 →
    ∃ (S : Matrix (Fin d) (Fin d) ℝ) (γ p : PTwo (E d)), S.PosDef ∧ (∀ c : ℝ, S ≠ c • 1) ∧
      γ.meas = multivariateGaussian 0 S ∧ FailsAt ε δ (4 / 5 * min 1 √(ε.1 / ε'.1)) γ p ∧
      ∀ u v : E d, covarianceBilin γ.meas u u * ‖v‖ ^ 2 ≤ 4 * es / ε'.1 * covarianceBilin p.meas v v * ‖u‖ ^ 2 := by sorry
end SGF.StartText
end
namespace SGF.EndText
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N394, l. 18375
/-- **l. 18381–18385**: the last velocity vanishes at the law `N(0,B²)`, and clipping changes the scaled last velocity
by at most `t^20000` on `[-L,L]` -/
theorem clip_velocity_le {B Λ : ℝ} (hB : 0 < B) (hB2 : B ^ 2 < 1.05) (hΛ : 1000 ≤ Λ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ε : Coeff, ε.1 = t⁻¹ → ∀ q g : PTwo ℝ, g.meas = lineGaussian B →
      q.meas = (lineGaussian B).map (clip (cutL Λ t)) →
      (∀ x, velocity ε g g x = 0) ∧ ∀ x ∈ Icc (-cutL Λ t) (cutL Λ t), ε.1 * |velocity ε q g x| ≤ t ^ 20000 := by sorry
end SGF.EndText
section
open scoped ContDiff
namespace SGF
namespace StartText
-- N170, l. 8707
/-- **l. 8693–8714**: a single test for all the iterates; `r`, the target and the test are fixed before `σ` tends to zero -/
theorem single_test : ∀ᶠ d : ℕ in atTop, ∀ δ > 0, ∃ (m₀ : ℝ) (r : ℝ≥0) (ε : Coeff) (p : PTwo (E d)) (φ : E d → ℝ),
    0 < m₀ ∧ 0 < r ∧ r < 1 ∧ p ∈ targetClass ⊤ m₀ ((1 + δ) * m₀) ∧ HasAnalyticDensity p.meas ∧ ∫ x, x ∂p.meas = 0 ∧
      (∀ v : E d, 1 / 2 * ‖v‖ ^ 2 ≤ covarianceBilin p.meas v v ∧ covarianceBilin p.meas v v ≤ 2 * ‖v‖ ^ 2) ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ LipschitzWith r⁻¹ φ ∧ ∫ x, φ x ∂p.meas ≤ 0.01 ∧
      ∀ᶠ σ in 𝓝[>] (0 : ℝ), TestAtLeast ε p φ m₀ σ := by sorry
-- N173, l. 8832
/-- **l. 8802–8807 and 8825–8833**: Corollary 7.2 with the ratio of the variances: `λ_max(Cov γ') / λ_min(Cov p) ≤ 4ε_*/ε'`, where `ε'`
may be any sufficiently large number and `ε_*` depends only on `d` and `δ` -/
theorem aniso_ratio : ∀ᶠ d : ℕ in atTop, ∀ δ > 0, ∃ es ε₀ : ℝ, 0 < es ∧ ∀ ε ε' : Coeff, ε₀ ≤ ε'.1 →
    ∃ (S : Matrix (Fin d) (Fin d) ℝ) (γ p : PTwo (E d)), S.PosDef ∧ (∀ c : ℝ, S ≠ c • 1) ∧
      γ.meas = multivariateGaussian 0 S ∧ FailsAt ε δ (4 / 5 * min 1 √(ε.1 / ε'.1)) γ p ∧
      ∀ u v : E d, covarianceBilin γ.meas u u * ‖v‖ ^ 2 ≤ 4 * es / ε'.1 * covarianceBilin p.meas v v * ‖u‖ ^ 2 := by sorry
end StartText
-- Corollary 7.2, l. 8801–8807
/-- **Corollary 7.2** -/
theorem anisotropic_start_failure : ∀ᶠ d : ℕ in atTop, ∀ δ > 0, ∀ ε : Coeff,
    ∃ (S : Matrix (Fin d) (Fin d) ℝ) (γ : PTwo (E d)) (κ : ℝ), S.PosDef ∧ (∀ c : ℝ, S ≠ c • 1) ∧
      γ.meas = multivariateGaussian 0 S ∧ 0 < κ ∧ GaussianStartFailure ε δ κ γ := by sorry
end SGF
end
section
open scoped ContDiff Nat
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- l. 15708–15720
/-- **l. 15708–15717**: the value of the variational problem through the normalised potential -/
theorem value_formula {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (ε : Coeff) (q ν : PTwo V) (hq : ∃ R, ∀ᵐ x ∂q.meas, ‖x‖ ≤ R)
    (hν : HasGaussianMoment ν.meas) :
    IsGreatest {a : ℝ | ∃ π, IsCoupling π q.meas ν.meas ∧ InformationTheory.klDiv π (q.meas.prod ν.meas) ≠ ⊤ ∧
      a = ε.1⁻¹ * ∫ z, ⟪z.1, z.2⟫ ∂π - (InformationTheory.klDiv π (q.meas.prod ν.meas)).toReal}
      (∫ x, logPartition ε q ν x ∂q.meas +
        ∫ y, Real.log (∫ x, Real.exp (ε.1⁻¹ * ⟪x, y⟫ - logPartition ε q ν x) ∂q.meas) ∂ν.meas) := by sorry
end SGF
end
section
open Asymptotics
open scoped ContDiff
namespace SGF
-- l. 15721–15737
/-- **l. 15721–15737**: the first variation of the value in a direction `ξ = ρ q` of mass zero, for bounded marginals,
in the first marginal alone and in both marginals of the self value -/
theorem value_variation {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (ε : Coeff) (q ν : PTwo V) (hq : ∃ R, ∀ᵐ x ∂q.meas, ‖x‖ ≤ R)
    (hν : ∃ R, ∀ᵐ x ∂ν.meas, ‖x‖ ≤ R) {ρ : V → ℝ} (hρ : Measurable ρ) (hρb : ∃ M, ∀ x, |ρ x| ≤ M)
    (hρ0 : ∫ x, ρ x ∂q.meas = 0) (qs : ℝ → PTwo V)
    (hqs : ∀ᶠ s in 𝓝 (0 : ℝ), (qs s).meas = q.meas.withDensity fun x => ENNReal.ofReal (1 + s * ρ x)) :
    HasDerivAt (fun s => ε.1⁻¹ * payoff ε (qs s) ν) (∫ x, logPartition ε q ν x * ρ x ∂q.meas) 0 ∧
    HasDerivAt (fun s => ε.1⁻¹ * payoff ε (qs s) (qs s)) (2 * ∫ x, logPartition ε q q x * ρ x ∂q.meas) 0 := by sorry
end SGF
end

end

end
