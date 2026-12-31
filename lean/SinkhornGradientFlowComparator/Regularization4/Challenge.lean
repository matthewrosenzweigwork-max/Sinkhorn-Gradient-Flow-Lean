module

public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Stability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry
public import Mathlib
public import TauCeti.Algebra.Module.ZLattice.Dual

/-!
# Dependence of the Sinkhorn gradient flow on the regularization parameter, part 4 of 5

Statements from M. Rosenzweig, *Convergence and nonconvergence of the Wasserstein gradient flow of the Sinkhorn
divergence*, manuscript dated December 26, 2026. Theorem 2.13 is stated again as the result to which this part of the
paper leads: For small m eps the long-time error of the flow in W_2 is at most C sqrt(eps/(1+log(1/(m eps)))) for
every absolutely continuous initial law; in dimension d >= 3 this order is attained on open balls of initial laws,
even for W_1.

The configuration states 13 steps of the text, the proofs and the appendices (l. 10044 to 10248 of the manuscript),
for example: frequency and array parameters; self factor bounds uniform in the array; truncation error of the array;
loss of derivatives in the original variables.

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
/-- `σ_q = e^{(|x|²/2 - f)/ε} q`, with `f` the symmetric self potential -/
def selfFactor (ε : Coeff) (q : PTwo V) (f : V → ℝ) : Measure V :=
  q.meas.withDensity fun x => ENNReal.ofReal (Real.exp ((‖x‖ ^ 2 / 2 - f x) / ε.1))
/-- frequencies of a lattice of periods: `ℓ · 𝓛 ⊆ 2π ℤ` -/
def frequencies (𝓛 : Submodule ℤ V) : Set V := {l | ∀ x ∈ 𝓛, ∃ k : ℤ, ⟪l, x⟫ = 2 * Real.pi * k}
/-- positive cubature on `V / 𝓛` with distinct nodes, cancelling the nonzero frequencies `|ℓ|² < M` -/
structure IsCubature (𝓛 : Submodule ℤ V) (M : ℝ) {N : ℕ} (w : Fin N → V) (om : Fin N → ℝ) : Prop where
  pos : ∀ i, 0 < om i
  sum_one : ∑ i, om i = 1
  distinct : ∀ i j, i ≠ j → w i - w j ∉ 𝓛
  cancel : ∀ l ∈ frequencies 𝓛, l ≠ 0 → ‖l‖ ^ 2 < M →
    ∑ i, (om i : ℂ) * Complex.exp (Complex.I * (⟪l, w i⟫ : ℝ)) = 0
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
/-- `q_k^{N,M}` from the first `N` initial and the first `M` target samples -/
def particleLaw {Ω : Type*} (ε : Coeff) (h : ℕ → ℝ) (ξ ζ : ℕ → Ω → V) (N M : ℕ) [NeZero N] [NeZero M] (k : ℕ) (w : Ω) : PTwo V :=
  iterate ε (empirical fun j : Fin M => ζ j w) h (empirical fun i : Fin N => ξ i w) k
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
/-- `p = e^v b` with `v` smooth -/
def HasLogRatio (p b : PTwo V) (v : V → ℝ) : Prop :=
  ContDiff ℝ ∞ v ∧ p.meas = b.meas.withDensity fun x => ENNReal.ofReal (Real.exp (v x))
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
/-- `v` is bounded below by a positive constant and `v - 1` is Schwartz with compact Fourier support -/
def IsBandLimitedFactor {d : ℕ} (v : E d → ℝ) : Prop :=
  (∃ c > 0, ∀ x, c ≤ v x) ∧ ∃ (g : SchwartzMap (E d) ℂ) (R : ℝ), (∀ x, (v x : ℂ) = 1 + g x) ∧
    ∀ ξ, R < ‖ξ‖ → FourierTransform.fourier (g : E d → ℂ) ξ = 0
-- N215, l. 9994
/-- the density (sh:background) with precision `lam`, `1 - α² = ε lam α` -/
def IsScaledBackground {d : ℕ} (ε : Coeff) (lam α : ℝ) (v : E d → ℝ) (b : PTwo (E d)) : Prop :=
  b.meas = (multivariateGaussian 0 (lam⁻¹ • 1)).tilted fun y => Real.log (v y * heat (α * ε.1) v (α • y))
end SGF
end
section
open Complex ContinuousMultilinearMap
open scoped Nat
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {Ω : Type} [MeasurableSpace Ω] {M : Measure Ω} {S : Ω → V} {C : Ω → ℂ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- a superposition of plane waves with frequencies `S ω` and amplitudes `C ω` -/
def wave (M : Measure Ω) (S : Ω → V) (C : Ω → ℂ) (y : V) : ℂ := ∫ ω, cexp (I * ⟪S ω, y⟫) * C ω ∂M
end SGF
end
section
open Complex SchwartzMap Submodule
open scoped FourierTransform Real
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the mass per period cell of `T 𝓛` divided by the normalisation of the standard Gaussian density -/
def latticeMass (𝓛 : Submodule ℤ V) (T : ℝ) : ℝ :=
  ZLattice.covolume 𝓛 * (T / √(2 * π)) ^ Module.finrank ℝ V
/-- the Gaussian without its normalising constant -/
def gauss (x : V) : ℝ := Real.exp (-(‖x‖ ^ 2 / 2))
end SGF
end
section
open Complex
open scoped Nat
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {Ω : Type} [MeasurableSpace Ω] {M : Measure Ω} {S : Ω → V} {C C' : Ω → ℂ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the real part of a superposition of plane waves -/
def rwave (M : Measure Ω) (S : Ω → V) (C : Ω → ℂ) (y : V) : ℝ := (wave M S C y).re
end SGF
end
section
open Complex
open scoped Nat Real
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {I : Type} [Fintype I]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the frequency `(2π/T) m` -/
def freqOf (T : ℝ) (m : V) : V := (2 * π / T) • m
/-- the Fourier coefficient of the array with shares `q` at the nodes `z` -/
def coef (q : I → ℝ) (z : I → V) (k : V) : ℂ := ∑ i, (q i : ℂ) * cexp (-(Complex.I * ⟪k, z i⟫))
variable (𝓛 : Submodule ℤ V)
/-- the frequencies of the array times `u`, indexed by a dual lattice vector and a frequency of `u` -/
def arrayFreq (T : ℝ) (p : ZLattice.dual 𝓛 × V) : V := freqOf T (p.1 : V) + p.2
/-- the amplitudes of the array times `u` -/
def arrayAmp (T : ℝ) (q : I → ℝ) (z : I → V) (θ : V → ℂ) (p : ZLattice.dual 𝓛 × V) : ℂ :=
  coef q z (freqOf T (p.1 : V)) * θ p.2
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the frequencies of the array up to `ρ` -/
def level (𝓛 : Submodule ℤ V) (T ρ : ℝ) : Set (ZLattice.dual 𝓛) := {m | ‖freqOf T (m : V)‖ ≤ ρ}
/-- keep only the amplitudes with first index in `A` -/
def bandCut {Γ : Type} (A : Set Γ) (C : Γ × V → ℂ) : Γ × V → ℂ := (Prod.fst ⁻¹' A).indicator C
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℤ 𝓛) {N : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the lattice points of the cell `{∑ s_j b_j : -n ≤ s_j < n}` -/
def cellPt (n : ℕ) (k : κ → Fin (2 * n)) : 𝓛 := ∑ j, ((k j : ℤ) - n) • b j
/-- the shares of the nodes in the cell -/
def nodeShare (n : ℕ) (om : Fin N → ℝ) (p : Fin N × (κ → Fin (2 * n))) : ℝ := om p.1 / (2 * n : ℕ) ^ Fintype.card κ
/-- the nodes in the cell, moved by `X` -/
def nodePos (n : ℕ) (a : ℝ) (w : Fin N → V) (X : Fin N × 𝓛 → V) (p : Fin N × (κ → Fin (2 * n))) : V :=
  a • (w p.1 + (cellPt b n p.2 : V)) + X (p.1, cellPt b n p.2)
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {I : Type} [Fintype I] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (𝓛 : Submodule ℤ V)
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `u` times the frequencies in `A` of the array -/
def bandU (ν : Measure V) (T : ℝ) (q : I → ℝ) (z : I → V) (θ : V → ℂ) (A : Set (ZLattice.dual 𝓛)) : V → ℝ :=
  rwave (Measure.count.prod ν) (arrayFreq 𝓛 T) (bandCut A (arrayAmp 𝓛 T q z θ))
/-- the Gaussian convolution of `bandU` -/
def bandH (ν : Measure V) (T : ℝ) (q : I → ℝ) (z : I → V) (θ : V → ℂ) (A : Set (ZLattice.dual 𝓛)) : V → ℝ :=
  rwave (Measure.count.prod ν) (arrayFreq 𝓛 T)
    (fun p => bandCut A (arrayAmp 𝓛 T q z θ) p * gauss (arrayFreq 𝓛 T p))
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- one frequency of the correction -/
def corrAmp (T : ℝ) (q : I → ℝ) (z : I → V) (θ : V → ℂ) (A : Set (ZLattice.dual 𝓛)) (c : ℂ) (b : V)
    (p : ZLattice.dual 𝓛 × V) : ℂ :=
  c * (bandCut A (arrayAmp 𝓛 T q z θ) p * ((gauss (arrayFreq 𝓛 T p) / gauss (arrayFreq 𝓛 T p + b) : ℝ) : ℂ))
/-- the inverse Gaussian convolution of `Q · bandH A` for `Q(y) = ∑ c_l e^{i B_l·y}` -/
def bandCorr (ν : Measure V) (T : ℝ) (q : I → ℝ) (z : I → V) (θ : V → ℂ) (A : Set (ZLattice.dual 𝓛)) (F : Finset V)
    (c : V → ℂ) (B : V → V) (w : V) : ℝ :=
  ∑ l ∈ F, rwave (Measure.count.prod ν) (fun p => arrayFreq 𝓛 T p + B l) (corrAmp 𝓛 T q z θ A (c l) (B l)) w
end
end SGF
end
section
open scoped Nat Real
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℤ 𝓛) {N : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
open Classical in
/-- the retained sites: the indices `(i, λ)` in the cell with `|a (w_i + λ)| ≤ R` -/
def retained (n : ℕ) (a R : ℝ) (w : Fin N → V) : Finset (Fin N × 𝓛) :=
  (Finset.univ.image fun p : Fin N × (κ → Fin (2 * n)) => (p.1, cellPt b n p.2)).filter
    fun j => ‖a • (w j.1 + (j.2 : V))‖ ≤ R
/-- the position of a site with motion `X` -/
def nodeSite (a : ℝ) (w : Fin N → V) (X : Fin N × 𝓛 → V) (j : Fin N × 𝓛) : V := a • (w j.1 + (j.2 : V)) + X j
end SGF
end
section
open scoped ContDiff Nat Real
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the normalising constant of the standard Gaussian density -/
def gaussConst (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : ℝ :=
  (2 * π) ^ (-(Module.finrank ℝ V : ℝ) / 2)
/-- the weight that replaces the band-limited factor `c` after truncation -/
def truncFactor (A : V →L[ℝ] V) (c κ ρ : V → ℝ) (w : V) : ℝ := c w * (κ (A w) / ρ (A w))
end SGF
end
section
open scoped ContDiff Nat
namespace SGF
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {f g : V → ℝ} {y : V} {n : ℕ} {C C' : ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N149, l. 7536; N221, l. 10307
/-- the derivatives of `f` of order at most `n` are bounded by `C` at `y` -/
def JetLe (n : ℕ) (f : V → W) (y : V) (C : ℝ) : Prop := ∀ j ≤ n, ‖iteratedFDeriv ℝ j f y‖ ≤ C
end SGF
end
namespace SGF
variable {ι : Type*} {L : Filter ι} {a : ι → ℝ} {s s' : ℝ} {f g : ι → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `f` is of order at most `exp (-s/a²)`, up to factors of smaller exponential order -/
def Rate (L : Filter ι) (a : ι → ℝ) (s : ℝ) (f : ι → ℝ) : Prop :=
  ∀ s' < s, ∀ᶠ i in L, |f i| ≤ Real.exp (-(s' / a i ^ 2))
end SGF
section
open scoped ContDiff Nat Real
namespace SGF
section
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the quotient `F/G` of the two Laplace factors at the point `z`, in the variable `y = A z` -/
def factorRatio (A : V →L[ℝ] V) (c κ ρ : V → ℝ) (z : V) : ℝ := heat 1 (truncFactor A c κ ρ) (A z) / ρ (A z)
/-- the functions of one array and the bounds that enter the residual -/
def ResidualData (n : ℕ) (α : ℝ) (c κ Ψ ρ Q : V → ℝ) (l C₁ m₀ e₁ e₂ S D R δ : ℝ) : Prop :=
  (Continuous c ∧ ContDiff ℝ ∞ κ ∧ ContDiff ℝ ∞ Ψ ∧ ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ Q) ∧
  ((∀ w, |c w| ≤ C₁) ∧ (∀ w, |κ w| ≤ C₁) ∧ (∀ y, heat 1 c y = κ y + l * (Q y * Ψ y))) ∧
  ((0 < m₀ ∧ m₀ ≤ 1 ∧ 1 ≤ D ∧ 0 ≤ δ ∧ α * R + δ ≤ R) ∧
    ∀ y, m₀ * Real.exp (-((max (‖y‖ - R) 0 + 1) ^ 2 / 2)) ≤ ρ y) ∧
  (∀ y, ‖y‖ + δ ≤ R → JetLe n (fun y => κ y - ρ y) y e₁ ∧ JetLe n (fun y => Ψ y - ρ y) y e₂ ∧ JetLe n ρ y D ∧
    JetLe n Q y S)
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {𝓛 : Submodule ℤ V} {N : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the heat integral of `h` times a finite array of sites `z` with masses `m` -/
def siteSum (S : Finset (Fin N × 𝓛)) (m : Fin N → ℝ) (z : Fin N × 𝓛 → V) (h : V → ℝ) (y : V) : ℝ :=
  ∑ j ∈ S, m j.1 * h (z j) * gauss (y - z j)
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
/-- the mass of a site with cubature weight `t` at scale `a` -/
def siteMass (𝓛 : Submodule ℤ V) (a t : ℝ) : ℝ := latticeMass 𝓛 a * t
end
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- half the number of lattice cells per direction at scale `a` -/
def cellSize (Cn B₀ a : ℝ) : ℕ := ⌈Cn * (B₀ / a / a + 1)⌉₊
/-- the period of the array -/
def period (Cn B₀ a : ℝ) : ℝ := 2 * (cellSize Cn B₀ a : ℝ) * a
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {𝓛 : Submodule ℤ V} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛]
variable {κ : Type} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℤ 𝓛) {N : ℕ} {ι : Type*} {a : ι → ℝ} {Cn B₀ : ℝ} {ν : Measure V} [IsFiniteMeasure ν] {θ : V → ℂ} {u : V → ℝ} {om : Fin N → ℝ} {w' : ι → Fin N → V} {X : ι → Fin N × 𝓛 → V}
/-- the band-limited factor of the array, before the Gaussian convolution -/
def famU (ν : Measure V) (θ : V → ℂ) (Cn B₀ : ℝ) (om : Fin N → ℝ) (ϑ a : ℝ) (w' : Fin N → V) (X : Fin N × 𝓛 → V) :
    V → ℝ :=
  bandU 𝓛 ν (period Cn B₀ a) (nodeShare (κ := κ) (cellSize Cn B₀ a) om) (nodePos b (cellSize Cn B₀ a) a w' X) θ
    (level 𝓛 (period Cn B₀ a) (ϑ / a))
/-- the band-limited factor of the array, after the Gaussian convolution -/
def famH (ν : Measure V) (θ : V → ℂ) (Cn B₀ : ℝ) (om : Fin N → ℝ) (ϑ a : ℝ) (w' : Fin N → V) (X : Fin N × 𝓛 → V) :
    V → ℝ :=
  bandH 𝓛 ν (period Cn B₀ a) (nodeShare (κ := κ) (cellSize Cn B₀ a) om) (nodePos b (cellSize Cn B₀ a) a w' X) θ
    (level 𝓛 (period Cn B₀ a) (ϑ / a))
/-- the heat integral of the retained sites with radius `B₀ / a` -/
def famρ (Cn B₀ : ℝ) (om : Fin N → ℝ) (u : V → ℝ) (a : ℝ) (w' : Fin N → V) (X : Fin N × 𝓛 → V) : V → ℝ :=
  siteSum (retained b (cellSize Cn B₀ a) a (B₀ / a) w') (fun i => siteMass 𝓛 a (om i)) (nodeSite a w' X) u
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {𝓛 : Submodule ℤ V} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] {κ : Type} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℤ 𝓛) {N : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `P` is the real trigonometric polynomial with frequencies `F` and coefficients `c` -/
def IsTrig (F : Finset V) (c : V → ℂ) (P : V → ℝ) : Prop :=
  ∀ w, (P w : ℂ) = ∑ l ∈ F, c l * Complex.exp (Complex.I * (⟪l, w⟫ : ℝ))
/-- the correction of the array with the frequencies `|k| ≤ δ/a` and the polynomial `P (A⁻¹ y / a)` -/
def famCorr (ν : Measure V) (θ : V → ℂ) (Cn B₀ : ℝ) (om : Fin N → ℝ) (δ : ℝ) (Ai : V →L[ℝ] V) (F : Finset V) (c : V → ℂ)
    (a : ℝ) (w' : Fin N → V) (X : Fin N × 𝓛 → V) : V → ℝ :=
  bandCorr 𝓛 ν (period Cn B₀ a) (nodeShare (κ := κ) (cellSize Cn B₀ a) om) (nodePos b (cellSize Cn B₀ a) a w' X) θ
    (level 𝓛 (period Cn B₀ a) (δ / a)) F c fun l => a⁻¹ • Ai l
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N140, l. 6464
/-- the factor `c` of the target: the band-limited array times `u`, plus the correction -/
def famC (ν : Measure V) (θ : V → ℂ) (Cn B₀ : ℝ) (om : Fin N → ℝ) (ϑ δ : ℝ) (Ai : V →L[ℝ] V) (F : Finset V)
    (c : V → ℂ) (l a : ℝ) (w' : Fin N → V) (X : Fin N × 𝓛 → V) (y : V) : ℝ :=
  famU b ν θ Cn B₀ om ϑ a w' X y + l * famCorr b ν θ Cn B₀ om δ Ai F c a w' X y
variable {ι : Type*} {L : Filter ι} {a : ι → ℝ} {ϑ δ : ℝ} {c : ι → V → ℂ} {S l : ι → ℝ}
variable {A : V →L[ℝ] V} {α : ℝ} {P : ι → V → ℝ}
-- N141, l. 6560
/-- what the residual estimate gives for one array -/
def ResidualOK (A : V →L[ℝ] V) (α U : ℝ) (c κ Ψ ρ P : V → ℝ) (Q : V → ℝ) (l R a E : ℝ) : Prop :=
  (∃ m₀ e₁ e₂ S D δ, ResidualData 2 α c κ Ψ ρ Q l U m₀ e₁ e₂ S D R δ) ∧
    ∀ z, ‖z‖ ≤ R + 1 → JetLe 2 (fun z => factorRatio A c κ ρ z - 1 - l * P (a⁻¹ • z)) z E
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the data of the arrays -/
structure ArraySpec (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] (𝓛 : Submodule ℤ V)
    (κ : Type) (N : ℕ) where
  /-- a basis of the lattice -/
  b : Module.Basis κ ℤ 𝓛
  /-- the Fourier measure of `u` and its phase -/
  ν : Measure V
  θ : V → ℂ
  u : V → ℝ
  /-- the band of `u`, its lower and upper bound -/
  K : ℝ
  cu : ℝ
  U : ℝ
  /-- the cubature -/
  w : Fin N → V
  om : Fin N → ℝ
  M : ℝ
  /-- the matrix `A`, its inverse and its norm bound -/
  A : V →L[ℝ] V
  Ai : V →L[ℝ] V
  α : ℝ
  /-- bounds of the frequencies of the interpolants, for `A⁻¹ l` and for `l` -/
  η : ℝ
  D₀ : ℝ
  /-- the cutoffs and rates -/
  ϑ : ℝ
  δ : ℝ
  γ : ℝ
  β : ℝ
  Δ : ℝ
  B₀ : ℝ
  J : ℕ
  /-- constants of the interpolation and of the geometry -/
  c₀ : ℝ
  C₀ : ℝ
  Cn : ℝ
  Cc : ℝ
  W : ℝ
  /-- the perturbed nodes and the interpolants at scale `a` -/
  w' : ℝ → Fin N → V
  F : ℝ → Finset V
  c : ℝ → V → ℂ
  P : ℝ → V → ℝ
namespace ArraySpec
variable (D : ArraySpec V 𝓛 κ N)
/-- the perturbation `t` of the cubature at scale `a` -/
def t (a : ℝ) : ℝ := Real.exp (-(D.β / a ^ 2))
/-- the radius `t^{J+1}` of the motions -/
def r (a : ℝ) : ℝ := Real.exp (-((D.J + 1) * D.β / a ^ 2))
/-- the rate of the amplitude -/
def sl : ℝ := (D.η + 2 * D.δ) ^ 2 / 2 + (D.J + 1) * D.β
/-- the amplitude `ℓ` of the correction -/
def l (a : ℝ) : ℝ := Real.exp (-(D.sl / a ^ 2))
/-- the retained sites at scale `a` -/
def sites (a : ℝ) : Finset (Fin N × 𝓛) := retained D.b (cellSize D.Cn D.B₀ a) a (D.B₀ / a) (D.w' a)
/-- the positions of the sites -/
def pos (a : ℝ) (X : Fin N × 𝓛 → V) : Fin N × 𝓛 → V := nodeSite a (D.w' a) X
/-- the mass of the sites with first index `k` -/
def mass (a : ℝ) (k : Fin N) : ℝ := siteMass 𝓛 a (D.om k)
/-- the factor `c` -/
def cX (a : ℝ) (X : Fin N × 𝓛 → V) : V → ℝ :=
  famC D.b D.ν D.θ D.Cn D.B₀ D.om D.ϑ D.δ D.Ai (D.F a) (D.c a) (D.l a) a (D.w' a) X
/-- the band-limited factor `κ` -/
def κX (a : ℝ) (X : Fin N × 𝓛 → V) : V → ℝ := famH D.b D.ν D.θ D.Cn D.B₀ D.om D.ϑ a (D.w' a) X
/-- the band-limited factor `Ψ` -/
def ΨX (a : ℝ) (X : Fin N × 𝓛 → V) : V → ℝ := famH D.b D.ν D.θ D.Cn D.B₀ D.om D.δ a (D.w' a) X
/-- the heat integral `ρ` of the retained sites -/
def ρX (a : ℝ) (X : Fin N × 𝓛 → V) : V → ℝ := famρ D.b D.Cn D.B₀ D.om D.u a (D.w' a) X
/-- the quotient of the two Laplace factors -/
def ratio (a : ℝ) (X : Fin N × 𝓛 → V) : V → ℝ := factorRatio D.A (D.cX a X) (D.κX a X) (D.ρX a X)
/-- the motions: at most `r`, and zero at the sites that are not retained -/
def IsMotion (a : ℝ) (X : Fin N × 𝓛 → V) : Prop := (∀ j, ‖X j‖ ≤ D.r a) ∧ ∀ j ∉ D.sites a, X j = 0
/-- the properties of the perturbed nodes and interpolants at scale `a` -/
structure NodeOK (a : ℝ) : Prop where
  trig : IsTrig (D.F a) (D.c a) (D.P a)
  freq : ∀ k ∈ D.F a, k ∈ frequencies 𝓛 ∧ ‖D.Ai k‖ ≤ D.η ∧ ‖k‖ ≤ D.D₀
  coeff : ∑ k ∈ D.F a, ‖D.c a k‖ ≤ D.C₀ * (D.t a)⁻¹ ^ D.J
  near : ∀ k, ‖D.w' a k - D.w k‖ ≤ D.C₀ * D.t a
  crit : ∀ k, gradient (D.P a) (D.w' a k) = 0
  hess : ∀ k v, iteratedFDeriv ℝ 2 (D.P a) (D.w' a k) ![v, v] ≤ -D.c₀ * ‖v‖ ^ 2
variable [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛]
/-- the properties of the data -/
structure OK : Prop where
  finite : IsFiniteMeasure D.ν
  band : D.ν (Metric.closedBall 0 D.K)ᶜ = 0
  K_nonneg : 0 ≤ D.K
  meas : Measurable D.θ
  phase : ∀ x, ‖D.θ x‖ ≤ 1
  fourier : ∀ w, (D.u w : ℂ) = ∫ x, Complex.exp (Complex.I * (⟪x, w⟫ : ℝ)) * D.θ x ∂D.ν
  cu_pos : 0 < D.cu
  cu_le : ∀ w, D.cu ≤ D.u w
  le_U : ∀ w, |D.u w| ≤ D.U
  cubature : IsCubature 𝓛 D.M D.w D.om
  α_nonneg : 0 ≤ D.α
  α_lt_one : D.α < 1
  norm_A : ∀ w, ‖D.A w‖ ≤ D.α * ‖w‖
  inv_A : ∀ y, D.Ai (D.A y) = y
  symm_Ai : ∀ x y, ⟪D.Ai x, y⟫ = ⟪x, D.Ai y⟫
  ϑ_pos : 0 < D.ϑ
  ϑ_sq : D.ϑ ^ 2 < D.M
  δ_pos : 0 < D.δ
  γ_sq : D.γ ^ 2 < 1
  β_pos : 0 < D.β
  Δ_nonneg : 0 ≤ D.Δ
  B₀_pos : 0 < D.B₀
  range : D.α * D.B₀ + D.α + D.Δ ≤ D.B₀
  rate₁ : (D.η + 2 * D.δ) ^ 2 / 2 + (3 * D.J + 4) * D.β ≤ D.γ ^ 2 * D.ϑ ^ 2 / 2
  rate₂ : (3 * D.J + 3) * D.β ≤ D.γ ^ 2 * D.δ ^ 2 / 2
  rate₃ : (D.η + 2 * D.δ) ^ 2 / 2 + (3 * D.J + 4) * D.β ≤ (1 - D.α ^ 2) / 8 * D.Δ ^ 2
  c₀_pos : 0 < D.c₀
  C₀_pos : 0 < D.C₀
  node : ∀ᶠ a in 𝓝[>] 0, D.NodeOK a
  one_le_Cn : 1 ≤ D.Cn
  Cc_pos : 0 < D.Cc
  le_W : ∀ k, ‖D.w k‖ + 1 ≤ D.W
  scale : ∀ (n : ℕ) (a R r : ℝ) (w : Fin N → V)
    (X : Fin N × 𝓛 → V), 0 < a → (∀ i, ‖w i‖ ≤ D.W) → 0 ≤ r → r ≤ R → a * D.Cc ≤ R → D.Cn * (R / a + 1) ≤ n →
      (∀ j, ‖X j‖ ≤ r) → (∀ j ∉ retained D.b n a R w, X j = 0) →
      (∀ j, j ∈ retained D.b n a R w ↔ ‖a • (w j.1 + (j.2 : V))‖ ≤ R) ∧
      (∀ (p : Fin N × (κ → Fin (2 * n))) (l : 𝓛), ¬ (l = 0 ∧ (p.1, cellPt D.b n p.2) ∈ retained D.b n a R w) →
        R ≤ ‖nodePos D.b n a w X p + (2 * n * a) • (l : V)‖) ∧
      ∀ (i : Fin N) (y : V), ∃ x : 𝓛, (i, x) ∈ retained D.b n a R w ∧
        ‖nodeSite a w X (i, x) - y‖ ≤ max (‖y‖ - R) 0 + 2 * (a * D.Cc) + r
end ArraySpec
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛]
namespace ArraySpec
variable (D : ArraySpec V 𝓛 κ N)
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the estimates at one scale `a`, for all motions -/
structure Good (a : ℝ) : Prop where
  pos : 0 < a
  lt_one : a < 1
  node : D.NodeOK a
  res : ∀ X, D.IsMotion a X → ResidualOK D.A D.α (D.U + 1) (D.cX a X) (D.κX a X) (D.ΨX a X)
    (D.ρX a X) (D.P a) (fun y => D.P a (a⁻¹ • D.Ai y)) (D.l a) (D.B₀ / a) a (D.l a * D.r a ^ 2)
  bounds : ∀ X, D.IsMotion a X → ∀ y, (D.cu / 2 ≤ D.cX a X y ∧ |D.cX a X y| ≤ D.U + 1) ∧
    (D.cu / 2 ≤ D.κX a X y ∧ |D.κX a X y| ≤ D.U + 1)
  low : ∀ X, D.IsMotion a X → ∀ k y, D.mass a k * D.cu *
    Real.exp (-((max (‖y‖ - D.B₀ / a) 0 + 1) ^ 2 / 2)) ≤ D.ρX a X y
  smooth : ∀ X, D.IsMotion a X → AnalyticOnNhd ℝ (D.cX a X) univ ∧ AnalyticOnNhd ℝ (D.κX a X) univ
  mem : ∀ j, j ∈ D.sites a ↔ ‖a • (D.w' a j.1 + (j.2 : V))‖ ≤ D.B₀ / a
  per : 1 ≤ period D.Cn D.B₀ a
  perϑ : 1 ≤ period D.Cn D.B₀ a * (D.ϑ / a)
  perδ : 1 ≤ period D.Cn D.B₀ a * (D.δ / a)
  r_le : D.r a ≤ 1 / 2
  r_lt : D.r a < D.c₀ / 2
  taylor : D.C₀ * (D.t a)⁻¹ ^ D.J * max 1 D.D₀ ^ 3 * (a⁻¹ * D.r a) ≤ D.c₀ / 2
end ArraySpec
end
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the diagonal map with entries `s` -/
def diagMap {d : ℕ} (s : Fin d → ℝ) : E d →L[ℝ] E d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun i => s i * x i
      map_add' := fun x y => by ext i; simp [mul_add]
      map_smul' := fun c x => by ext i; simp [mul_left_comm] }
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛]
namespace ArraySpec
variable (D : ArraySpec V 𝓛 κ N) (a : ℝ) (X : Fin N × 𝓛 → V)
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the weight of a site, without the mass and the constant -/
def wt (z : V) : ℝ := D.u z * gauss z * (Real.exp (‖D.A z‖ ^ 2 / 2) * D.ρX a X (D.A z))
/-- the normalising constant -/
def Zn : ℝ := ∑ j ∈ D.sites a, D.mass a j.1 * D.wt a X (D.pos a X j)
/-- the heat integral `ρ` with the sites weighted by the inverse quotient -/
def ρt : V → ℝ := siteSum (D.sites a) (D.mass a) (D.pos a X) fun z => D.u z / D.ratio a X z
/-- the density of the second law in the coordinate `w`, without the constant -/
def pd (w : V) : ℝ := gaussConst V * gauss w * Real.exp (‖D.A w‖ ^ 2 / 2) *
  (D.cX a X w * D.κX a X (D.A w) * (D.ρt a X (D.A w) / D.ρX a X (D.A w)))
end ArraySpec
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛]
namespace ArraySpec
variable {D : ArraySpec V 𝓛 κ N}
section
variable {a : ℝ} {X : Fin N × 𝓛 → V}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the bound of the quotient minus one -/
def ratioErr (D : ArraySpec V 𝓛 κ N) (a : ℝ) : ℝ := D.l a * (D.C₀ * (D.t a)⁻¹ ^ D.J) + D.l a * D.r a ^ 2
/-- the logarithm of the product of the three quotients, in the coordinate `w` -/
def logL (D : ArraySpec V 𝓛 κ N) (a : ℝ) (X : Fin N × 𝓛 → V) (w : V) : ℝ :=
  Real.log (D.cX a X w / D.u w) + (Real.log (D.κX a X (D.A w) / heat 1 D.u (D.A w)) +
    Real.log (D.ρt a X (D.A w) / D.ρX a X (D.A w)))
end
end ArraySpec
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the background density in the coordinate `w`, without the constant -/
def backDens (A : V →L[ℝ] V) (u : V → ℝ) (w : V) : ℝ := gauss w * Real.exp (‖A w‖ ^ 2 / 2) * (u w * heat 1 u (A w))
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛]
namespace ArraySpec
variable {D : ArraySpec V 𝓛 κ N}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the log ratio -/
def logV (D : ArraySpec V 𝓛 κ N) (a : ℝ) (X : Fin N × 𝓛 → V) (K : ℝ) (T' : V →L[ℝ] V) (x : V) : ℝ :=
  Real.log (gaussConst V / (K * D.Zn a X)) + D.logL a X (T' x)
end ArraySpec
end
end SGF
end
section
open scoped ContDiff Nat
namespace SGF
section
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {ι : Type*} {L : Filter ι} {a : ι → ℝ} {s s' : ℝ} {n : ℕ} {F G : ι → V → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the derivatives of order at most `n` are uniformly of order `exp (-s/a²)` -/
def RateJet (n : ℕ) (L : Filter ι) (a : ι → ℝ) (s : ℝ) (F : ι → V → ℝ) : Prop :=
  ∃ r : ι → ℝ, Rate L a s r ∧ ∀ᶠ i in L, ∀ x, JetLe n (F i) x (r i)
end
end SGF
end
section
open scoped ContDiff Nat Real
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the data that change with `ε`: the factor, the matrix and the size of the box -/
structure VarSpec (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] where
  ν : Measure V
  θ : V → ℂ
  u : V → ℝ
  A : V →L[ℝ] V
  Ai : V →L[ℝ] V
  α : ℝ
  Δ : ℝ
  B₀ : ℝ
/-- the array with the changed data -/
def ArraySpec.vary (D : ArraySpec V 𝓛 κ N) (v : VarSpec V) : ArraySpec V 𝓛 κ N :=
  { D with ν := v.ν, θ := v.θ, u := v.u, A := v.A, Ai := v.Ai, α := v.α, Δ := v.Δ, B₀ := v.B₀ }
/-- the properties that hold uniformly along the family -/
structure UnifVar (D : ArraySpec V 𝓛 κ N) {ι : Type*} (L : Filter ι) (a : ι → ℝ) (v : ι → VarSpec V) (m CA p : ℝ) :
    Prop where
  ok : ∀ i, (D.vary (v i)).OK
  mass : ∀ i, (v i).ν.real univ ≤ m
  one_le : ∀ i, 1 ≤ (v i).B₀
  p_nonneg : 0 ≤ p
  rate : Rate L a (-p) fun i => (v i).B₀
  Δ_pos : 0 < D.Δ
  Δ_le : ∀ i, D.Δ ≤ (v i).Δ
  rate₃ : (D.η + 2 * D.δ) ^ 2 / 2 + (3 * D.J + 4) * D.β ≤ D.Δ ^ 2 / 8
  norm_Ai : ∀ i, ‖(v i).Ai‖ ≤ CA
  node : ∀ᶠ i in L, (D.vary (v i)).NodeOK (a i)
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] {D : ArraySpec V 𝓛 κ N} {ι : Type*} {L : Filter ι} {a : ι → ℝ} {v : ι → VarSpec V} {m CA p : ℝ} (hU : UnifVar D L a v m CA p) (ha : Tendsto a L (𝓝[>] 0)) {X : ι → Fin N × 𝓛 → V} (hX : ∀ᶠ i in L, (D.vary (v i)).IsMotion (a i) (X i))
-- N218, l. 10116
include hU ha hX in
/-- the retained sites against the band-limited array, uniformly along the family -/
theorem UnifVar.exists_band_sub_ρ_le (n : ℕ) {ϑ : ℝ} (hϑ : 0 < ϑ) {U : ℝ} (hUu : ∀ i w, |(v i).u w| ≤ U) {s : ℝ}
    (hs1 : s ≤ D.γ ^ 2 * ϑ ^ 2 / 2) (hs2 : s ≤ D.Δ ^ 2 / 8) :
    ∃ e : ι → ℝ, Rate L a (s - Module.finrank ℝ V * p) e ∧ ∀ᶠ i in L, ∀ y : V, ‖y‖ + D.Δ / a i ≤ (v i).B₀ / a i →
      JetLe n (fun y => famH D.b (v i).ν (v i).θ D.Cn (v i).B₀ D.om ϑ (a i) (D.w' (a i)) (X i) y -
        famρ D.b D.Cn (v i).B₀ D.om (v i).u (a i) (D.w' (a i)) (X i) y) y (e i) := by sorry
-- N217, l. 10100
include hU ha hX in
/-- (sh:factor-bound): the factor `c` is analytic and tends to `u` with a rate -/
theorem UnifVar.rateJet_c [L.NeBot] (n : ℕ) : (∀ᶠ i in L, AnalyticOnNhd ℝ ((D.vary (v i)).cX (a i) (X i)) univ) ∧
    RateJet n L a (D.β - Module.finrank ℝ V * p) fun i y => (D.vary (v i)).cX (a i) (X i) y - (v i).u y := by sorry
-- N217, l. 10100
include hU ha hX in
/-- (sh:factor-bound): the factor `κ` is analytic and tends to `H u` with a rate -/
theorem UnifVar.rateJet_κ [L.NeBot] (n : ℕ) : (∀ᶠ i in L, AnalyticOnNhd ℝ ((D.vary (v i)).κX (a i) (X i)) univ) ∧
    RateJet n L a (D.β - Module.finrank ℝ V * p) fun i y => (D.vary (v i)).κX (a i) (X i) y - heat 1 (v i).u y := by sorry
-- N218, l. 10116
include hU ha hX in
/-- the lower bound of `ρ`, uniformly along the family -/
theorem UnifVar.ρ_ge [L.NeBot] (k : Fin N) : ∀ᶠ i in L, ∀ y, D.mass (a i) k * D.cu *
    Real.exp (-((max (‖y‖ - (v i).B₀ / a i) 0 + 1) ^ 2 / 2)) ≤ (D.vary (v i)).ρX (a i) (X i) y := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] {D : ArraySpec V 𝓛 κ N}
section
variable {ι : Type} {L : Filter ι} {a : ι → ℝ} {v : ι → VarSpec V} {m CA p : ℝ} (hU : UnifVar D L a v m CA p) (ha : Tendsto a L (𝓝[>] 0)) {X : ι → Fin N × 𝓛 → V} (hX : ∀ᶠ i in L, (D.vary (v i)).IsMotion (a i) (X i)) (hp : Module.finrank ℝ V * p < D.β)
-- N219, l. 10248
include hU ha hX hp in
theorem UnifVar.residual [L.NeBot] : ∀ᶠ i in L,
    ResidualOK (v i).A (v i).α (D.U + 1) ((D.vary (v i)).cX (a i) (X i)) ((D.vary (v i)).κX (a i) (X i))
      ((D.vary (v i)).ΨX (a i) (X i)) ((D.vary (v i)).ρX (a i) (X i)) (D.P (a i))
      (fun y => D.P (a i) ((a i)⁻¹ • (v i).Ai y)) (D.l (a i)) ((v i).B₀ / a i) (a i) (D.l (a i) * D.r (a i) ^ 2) := by sorry
-- N217, l. 10100
include hU ha hX hp in
theorem UnifVar.factor_bounds [L.NeBot] : ∀ᶠ i in L, ∀ y,
    (D.cu / 2 ≤ (D.vary (v i)).cX (a i) (X i) y ∧ |(D.vary (v i)).cX (a i) (X i) y| ≤ D.U + 1) ∧
      (D.cu / 2 ≤ (D.vary (v i)).κX (a i) (X i) y ∧ |(D.vary (v i)).κX (a i) (X i) y| ≤ D.U + 1) := by sorry
end
end
end SGF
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
end SGF
end
section
open scoped ContDiff Nat Real
namespace SGF
section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the pairs `(ε, α)` with `1 - α² = ε λ α` and `α₀ ≤ α` -/
def MeshIndex (lam α₀ : ℝ) : Type :=
  {i : ℝ × ℝ // (0 < i.1 ∧ i.1 < 1) ∧ (α₀ ≤ i.2 ∧ i.2 < 1) ∧ 1 - i.2 ^ 2 = i.1 * lam * i.2}
namespace MeshIndex
variable {lam α₀ : ℝ}
/-- the first component `ε` of the pair -/
def e (i : MeshIndex lam α₀) : ℝ := i.1.1
/-- the second component `α` of the pair -/
def α (i : MeshIndex lam α₀) : ℝ := i.1.2
end MeshIndex
/-- `ε → 0` -/
def meshFilter (lam α₀ : ℝ) : Filter (MeshIndex lam α₀) := comap MeshIndex.e (𝓝[>] 0)
/-- the scale `a` with `a⁻² = K log (1/ε)` -/
def meshScale (K e : ℝ) : ℝ := (√(K * Real.log (1 / e)))⁻¹
variable {d N : ℕ} {𝓛 : Submodule ℤ (E d)}
/-- the array data with the bounds of the factor -/
def ArraySpec.withFactor (D : ArraySpec (E d) 𝓛 (Fin d) N) (K cu U : ℝ) : ArraySpec (E d) 𝓛 (Fin d) N :=
  { D with K := K, cu := cu, U := U }
-- N216, l. 10044
/-- the size of the range for `α` -/
def meshΔ (D : ArraySpec (E d) 𝓛 (Fin d) N) (α : ℝ) : ℝ :=
  max D.Δ (8 * ((D.η + 2 * D.δ) ^ 2 / 2 + (3 * D.J + 4) * D.β) / (1 - α ^ 2) + 1)
-- N216, l. 10044
/-- the changing data: the factor `v (√(α ε) ·)`, the matrix `α I` and the box -/
def meshVar (D : ArraySpec (E d) 𝓛 (Fin d) N) (ν : Measure (E d)) (θ : E d → ℂ) (u : E d → ℝ) (e α : ℝ) : VarSpec (E d) where
  ν := ν.map fun x => √(α * e) • x
  θ := fun x => θ ((√(α * e))⁻¹ • x)
  u := fun w => u (√(α * e) • w)
  A := diagMap fun _ => α
  Ai := diagMap fun _ => α⁻¹
  α := α
  Δ := meshΔ D α
  B₀ := (1 + meshΔ D α) / (1 - α)
variable [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] {D : ArraySpec (E d) 𝓛 (Fin d) N} (hD : D.OK) {α₀ : ℝ} (hα₀ : 0 < α₀) (hA : D.A = diagMap fun _ => α₀)
-- N216, l. 10044
include hD hα₀ hA in
omit [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] in
/-- all properties of the array for one pair `(ε, α)` -/
theorem ok_mesh {K cu U : ℝ} {ν : Measure (E d)} {θ : E d → ℂ} {u : E d → ℝ} (hν : FactorRep ν θ K u) (hcu : 0 < cu)
    (hu : ∀ w, cu ≤ u w) (hU : ∀ w, |u w| ≤ U) {e α : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hα : α₀ ≤ α) (hα1 : α < 1) :
    ((D.withFactor K cu U).vary (meshVar D ν θ u e α)).OK := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] {D : ArraySpec V 𝓛 κ N}
namespace ArraySpec
section
variable {a : ℝ} {X : Fin N × 𝓛 → V} (hD : D.OK) (hg : D.Good a) (hX : D.IsMotion a X)
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N219, l. 10248
include hD hg hX in
/-- the change of the weights: each derivative costs one factor of the radius -/
theorem jetLe_ρt_linear (h : D.ratioErr a ≤ 1 / 2) (hR : 1 ≤ D.B₀ / a + 1) (n : ℕ) (y : V) :
    JetLe n (fun y => D.ρt a X y / D.ρX a X y - 1) y
      (2 ^ n * (2 * D.ratioErr a) * (n ! * n !) * (D.B₀ / a + 1) ^ n) := by sorry
-- N219, l. 10248
include hD hg hX in
theorem contDiff_ρ_quot : ContDiff ℝ ∞ fun w => D.ρt a X w / D.ρX a X w := by sorry
variable {ε : Coeff} {T T' : V →L[ℝ] V} (hT : ∀ z w, ⟪T z, T w⟫ = ε.1 * ⟪D.A z, w⟫) (hTT' : ∀ x, T' (T x) = x) {K : ℝ} (hK : 0 < K)
-- N219, l. 10248
include hD hg hX hT hTT' hK in
/-- the log ratio at one scale from the bound of the three logarithms -/
theorem jetLe_logV {p b : PTwo V}
    (hp : p.meas = (volume.withDensity fun w => ENNReal.ofReal (D.pd a X w / D.Zn a X)).map T)
    (hb : b.meas = (volume.withDensity fun w => ENNReal.ofReal (K * backDens D.A D.u w)).map T)
    (hL : ContDiff ℝ ∞ (D.logL a X)) {n : ℕ} {η R : ℝ} (hη : ∀ x, JetLe n (D.logL a X) x η) (hR : 1 ≤ R) (hR' : ‖T'‖ ≤ R) :
    HasLogRatio p b (D.logV a X K T') ∧ ∀ x, JetLe n (D.logV a X K T') x (2 * R ^ n * η) := by sorry
end
end ArraySpec
section
variable {ι : Type} {L : Filter ι} {a : ι → ℝ} {v : ι → VarSpec V} {m CA p : ℝ} (hU : UnifVar D L a v m CA p) (ha : Tendsto a L (𝓝[>] 0)) {X : ι → Fin N × 𝓛 → V} (hX : ∀ᶠ i in L, (D.vary (v i)).IsMotion (a i) (X i)) (hp : Module.finrank ℝ V * p < D.β)
-- N219, l. 10248
include hU ha hX hp in
/-- the three logarithms have a rate, uniformly along the family -/
theorem UnifVar.rateJet_logL [L.NeBot] {n : ℕ} {s : ℝ} (hs : 0 < s) (hs1 : s ≤ D.β - Module.finrank ℝ V * p)
    (hs2 : s ≤ D.β - n * p) : (∀ᶠ i in L, ContDiff ℝ ∞ ((D.vary (v i)).logL (a i) (X i))) ∧
      RateJet n L a s fun i => (D.vary (v i)).logL (a i) (X i) := by sorry
-- N219, l. 10248
include hU ha in
omit [BorelSpace V] [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] in
/-- the moved sites are separated by a fixed multiple of the scale -/
theorem UnifVar.eventually_separated {σ : ℝ} (hσ : 0 < σ)
    (hsep : ∀ p q : Fin N × 𝓛, p ≠ q → σ ≤ ‖(D.w p.1 + (p.2 : V)) - (D.w q.1 + (q.2 : V))‖) :
    ∀ᶠ i in L, ∀ X, (D.vary (v i)).IsMotion (a i) X → ∀ p q, p ≠ q →
      a i * (σ / 2) ≤ ‖(D.vary (v i)).pos (a i) X p - (D.vary (v i)).pos (a i) X q‖ := by sorry
end
end
section
variable {d N : ℕ} {𝓛 : Submodule ℤ (E d)}
section
variable [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] {D : ArraySpec (E d) 𝓛 (Fin d) N} (hD : D.OK) {α₀ : ℝ} (hα₀ : 0 < α₀) (hA : D.A = diagMap fun _ => α₀)
-- N219, l. 10248
include hD hα₀ hA in
/-- the conclusion for the pairs `(ε, α)` with `α₀ ≤ α` -/
theorem mesh_index {σ : ℝ} (hσ : 0 < σ)
    (hsep : ∀ p q : Fin N × 𝓛, p ≠ q → σ ≤ ‖(D.w p.1 + (p.2 : E d)) - (D.w q.1 + (q.2 : E d))‖) [NeZero d] {lam : ℝ}
    (hlam : 1 ≤ lam) {k : ℕ} {K : ℝ} (hK : 0 < K) (hdK : d * (2 / K) < D.β)
    (hkK : k / (2 * K) < D.β - max (d : ℝ) k * (2 / K)) {v : E d → ℝ} (hv : IsBandLimitedFactor v) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i : MeshIndex lam α₀ in meshFilter lam α₀, ∀ (ε : Coeff) (b : PTwo (E d)), ε.1 = i.e →
      IsScaledBackground ε lam i.α v b →
      ∃ (p s : PTwo (E d)) (n : ℕ) (x : Fin n → E d) (a : Fin n → ℝ) (κ : ℝ) (g : E d → ℝ),
        HasAnalyticDensity p.meas ∧ IsStrictEquilibrium ε p x a s κ ∧ HasLogRatio p b g ∧
        (∀ i' j, i' ≠ j → √α₀ * σ / 2 * meshScale K i.e * √i.e ≤ dist (x i') (x j)) ∧
        ∀ j ≤ k, ∀ y, ‖iteratedFDeriv ℝ j g y‖ ≤ δ := by sorry
end
end
end SGF
end
section
open scoped ContDiff
namespace SGF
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
end SGF
end

end

end
