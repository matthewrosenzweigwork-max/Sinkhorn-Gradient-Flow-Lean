module

public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Stability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry
public import Mathlib
public import TauCeti.Algebra.Module.ZLattice.Dual

/-!
# Dependence of the Sinkhorn gradient flow on the regularization parameter, part 3 of 5

Statements from M. Rosenzweig, *Convergence and nonconvergence of the Wasserstein gradient flow of the Sinkhorn
divergence*, manuscript dated December 26, 2026. Theorem 2.13 is stated again as the result to which this part of the
paper leads: For small m eps the long-time error of the flow in W_2 is at most C sqrt(eps/(1+log(1/(m eps)))) for
every absolutely continuous initial law; in dimension d >= 3 this order is attained on open balls of initial laws,
even for W_1.

The configuration states 21 steps of the text, the proofs and the appendices (l. 698 to 10307 of the manuscript), for
example: frequency and array parameters; self factor bounds uniform in the array; truncation error of the array; loss
of derivatives in the original variables; single target along a subsequence, C^k with c >= c_k and smooth with factor
omega.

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
/-- real trigonometric polynomial with squared frequencies at most `n₀` and coefficient sum at most `S` -/
def IsTrigPoly (𝓛 : Submodule ℤ V) (n₀ S : ℝ) (P : V → ℝ) : Prop :=
  ∃ (F : Finset V) (c : V → ℂ), (∀ l ∈ F, l ∈ frequencies 𝓛 ∧ ‖l‖ ^ 2 ≤ n₀) ∧ ∑ l ∈ F, ‖c l‖ ≤ S ∧
    ∀ w, (P w : ℂ) = ∑ l ∈ F, c l * Complex.exp (Complex.I * (⟪l, w⟫ : ℝ))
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
/-- `v` is bounded below by a positive constant and `v - 1` is Schwartz with compact Fourier support -/
def IsBandLimitedFactor {d : ℕ} (v : E d → ℝ) : Prop :=
  (∃ c > 0, ∀ x, c ≤ v x) ∧ ∃ (g : SchwartzMap (E d) ℂ) (R : ℝ), (∀ x, (v x : ℂ) = 1 + g x) ∧
    ∀ ξ, R < ‖ξ‖ → FourierTransform.fourier (g : E d → ℂ) ξ = 0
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
open scoped ContDiff Nat
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {X : Type*} [MeasurableSpace X] {ν : Measure X} {Z : X → V} {w : X → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the superposition `y ↦ ∫ e^{-|y - Z|²/2} w dν` -/
def gconv (ν : Measure X) (Z : X → V) (w : X → ℝ) (y : V) : ℝ := ∫ x, gauss (y - Z x) * w x ∂ν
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
/-- the positions of the periodic array -/
def arraySite (T : ℝ) (z : I → V) (j : I × 𝓛) : V := z j.1 + T • (j.2 : V)
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
/-- the masses of the periodic array, times `u` at the site -/
def arrayWeight (T : ℝ) (q : I → ℝ) (z : I → V) (u : V → ℝ) (j : I × 𝓛) : ℝ :=
  latticeMass 𝓛 T * q j.1 * u (arraySite 𝓛 T z j)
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
open scoped ContDiff Nat Real
namespace SGF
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
end
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the diagonal map with entries `s` -/
def diagMap {d : ℕ} (s : Fin d → ℝ) : E d →L[ℝ] E d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun i => s i * x i
      map_add' := fun x y => by ext i; simp [mul_add]
      map_smul' := fun c x => by ext i; simp [mul_left_comm] }
end SGF
end
section
open scoped ContDiff
namespace SGF.Dense
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m L : ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `U` lies in the class of l. 7667–7670, without the normalisation `U(0) = 0` -/
def IsClass (m L : ℝ) (U : V → ℝ) : Prop := ContDiff ℝ ∞ U ∧ HessianGE m U ∧ HessianLE L U
/-- `U'` is within `δ` of `U` on the ball of radius `R` through order `k` -/
def Near (R δ : ℝ) (k : ℕ) (U' U : V → ℝ) : Prop := ∀ i ≤ k, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ i U' x - iteratedFDeriv ℝ i U x‖ ≤ δ
end SGF.Dense
end
section
open Complex
open scoped Nat Real
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (𝓛 : Submodule ℤ V) [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] {K : ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N217, l. 10100
/-- the low frequencies of the array other than zero change `u` and `H u` by little, with all derivatives, uniformly in `u` -/
theorem exists_band_sub_unif (m K : ℝ) :
    ∃ B > 0, ∀ (ν : Measure V) [IsFiniteMeasure ν], ν.real univ ≤ m → ν (Metric.closedBall 0 K)ᶜ = 0 → 
      ∀ (θ : V → ℂ), Measurable θ → (∀ x, ‖θ x‖ ≤ 1) → ∀ (u : V → ℝ),
      (∀ w, (u w : ℂ) = ∫ x, cexp (Complex.I * (⟪x, w⟫ : ℝ)) * θ x ∂ν) →
      ∀ (I : Type) [Fintype I] (q : I → ℝ) (z : I → V), (∀ i, 0 ≤ q i) → ∑ i, q i = 1 →
      ∀ T > 0, ∀ ρ > 0, 1 ≤ T * ρ → ∀ τ ≥ 0, (∀ m ∈ level 𝓛 T ρ, m ≠ 0 → ‖coef q z (freqOf T (m : V))‖ ≤ τ) →
      ∀ (n : ℕ) (y : V),
        ‖iteratedFDeriv ℝ n (fun y => bandU 𝓛 ν T q z θ (level 𝓛 T ρ) y - u y) y‖ ≤
          n ! * (B * (T * ρ) ^ Module.finrank ℝ V * (Real.exp (ρ + K) * τ)) ∧
        ‖iteratedFDeriv ℝ n (fun y => bandH 𝓛 ν T q z θ (level 𝓛 T ρ) y - heat 1 u y) y‖ ≤
          n ! * (B * (T * ρ) ^ Module.finrank ℝ V * (Real.exp (ρ + K) * τ)) := by sorry
-- N217, l. 10100
/-- the heat integral of `u` times the whole array differs from its band-limited part by `e^{-κ²ρ²/2}`, uniformly in `u` -/
theorem exists_array_sub_bandH_unif (m : ℝ) (hK : 0 ≤ K) {κ : ℝ} (hκ : κ ^ 2 < 1) :
    ∃ B > 0, ∀ (ν : Measure V) [IsFiniteMeasure ν], ν.real univ ≤ m → ν (Metric.closedBall 0 K)ᶜ = 0 → 
      ∀ (θ : V → ℂ), Measurable θ → (∀ x, ‖θ x‖ ≤ 1) → ∀ (u : V → ℝ),
      (∀ w, (u w : ℂ) = ∫ x, cexp (Complex.I * (⟪x, w⟫ : ℝ)) * θ x ∂ν) →
      ∀ (I : Type) [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] (q : I → ℝ) (z : I → V),
      (∀ i, 0 ≤ q i) → ∑ i, q i = 1 → ∀ T ≥ 1, ∀ ρ > 0, 1 ≤ T * ρ → ∀ (n : ℕ) (y : V),
        ‖iteratedFDeriv ℝ n (fun y => gconv Measure.count (arraySite 𝓛 T z) (arrayWeight 𝓛 T q z u) y -
          bandH 𝓛 ν T q z θ (level 𝓛 T ρ) y) y‖ ≤
          n ! * (B * T ^ Module.finrank ℝ V * Real.exp (-(κ ^ 2 * ρ ^ 2 / 2))) := by sorry
-- N217, l. 10100
/-- the correction with all its derivatives costs `e^{σ + σ²/2}`, uniformly in the measure -/
theorem exists_bandCorr_unif (m K : ℝ) :
    ∃ B₀ > 0, ∀ (ν : Measure V) [IsFiniteMeasure ν], ν.real univ ≤ m → ν (Metric.closedBall 0 K)ᶜ = 0 → 
      ∀ (θ : V → ℂ), Measurable θ → (∀ x, ‖θ x‖ ≤ 1) →
      ∀ (I : Type) [Fintype I] (q : I → ℝ) (z : I → V), (∀ i, 0 ≤ q i) → ∑ i, q i = 1 →
      ∀ T > 0, ∀ ρ > 0, 1 ≤ T * ρ → ∀ (F : Finset V) (c : V → ℂ) (B : V → V) (σ : ℝ),
        (∀ l ∈ F, ρ + K + ‖B l‖ ≤ σ) →
        AnalyticOnNhd ℝ (bandCorr 𝓛 ν T q z θ (level 𝓛 T ρ) F c B) univ ∧
        ∀ (n : ℕ) (w : V), ‖iteratedFDeriv ℝ n (bandCorr 𝓛 ν T q z θ (level 𝓛 T ρ) F c B) w‖ ≤
          n ! * (B₀ * (T * ρ) ^ Module.finrank ℝ V * Real.exp (σ + σ ^ 2 / 2) * ∑ l ∈ F, ‖c l‖) := by sorry
end SGF
end
section
open scoped ContDiff Nat Real
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {𝓛 : Submodule ℤ V} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛]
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
end
section
variable {d N : ℕ} {𝓛 : Submodule ℤ (E d)}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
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
end
end SGF
end
section
open scoped ContDiff
namespace SGF
section
variable {d : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- there are a neighborhood of `p`, a ball of initial laws and one bounded `1`-Lipschitz test function such that all flows with target in the neighborhood
and in `C_{m,L}` (`C²` potentials) that start in the ball keep a gap of at least `r` -/
def IsSeparated (ε : Coeff) (m L r : ℝ) (p : PTwo (E d)) : Prop :=
  ∃ (B 𝒰 : Set (PTwo (E d))) (φ : E d → ℝ), IsGoodBall B ∧ IsOpen 𝒰 ∧ p ∈ 𝒰 ∧ (∃ K, ∀ x, |φ x| ≤ K) ∧ LipschitzWith 1 φ ∧
    ∀ p' ∈ 𝒰 ∩ targetClass 2 m L, ∀ q, IsFlow (fun _ => ε) p' q → q 0 ∈ B → ∀ t : ℝ, 0 ≤ t →
      r ≤ gap φ (q t) p' ∧ gap φ (q t) p' ≤ W1 (q t) p'
end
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
open SGF.Dense
open scoped ContDiff Convolution
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m L : ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- potentials of class `C^k` with curvature between `m` and `L` -/
def IsClassOf (k : ℕ∞) (m L : ℝ) (U : V → ℝ) : Prop := ContDiff ℝ k U ∧ HessianGE m U ∧ HessianLE L U
end SGF
end
section
open SGF.Dense
open scoped ContDiff
namespace SGF
section
variable {d : ℕ} {m L l : ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N221, l. 10307; N222, l. 10390
/-- **approximation of an arbitrary potential by separated targets**, l. 10307–10358 -/
theorem separated_approx (hd : 3 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) : ∃ c₀ > 0, ∀ m L : ℝ, 0 < m → L / m = Λ → ∀ (K : ℕ∞) (U : E d → ℝ), IsClassOf K m L U →
    ∀ (R δ : ℝ) (k : ℕ), 0 < δ → 2 ≤ k → (k : ℕ∞) ≤ K → ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ ε : Coeff, ε.1 = e → ∃ (p : PTwo (E d)) (U' : E d → ℝ),
      IsClass m L U' ∧ HasPotential p U' ∧ Near R δ k U' U ∧ HasAnalyticDensity p.meas ∧ IsSeparated ε m L (c₀ / √k * sharpRate m ε.1) p := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m L : ℝ} {K : ℕ∞}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- derivatives through order `K`, as continuous functions -/
abbrev JetOf (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (K : ℕ∞) := ∀ i : {i : ℕ // (i : ℕ∞) ≤ K}, C(V, V [×i.1]→L[ℝ] ℝ)
-- N221, l. 10307
/-- **the normalized potentials of class `C^K`**, l. 10313–10318 -/
def NormPot (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (K : ℕ∞) (m L : ℝ) : Type := {U : V → ℝ // IsClassOf K m L U ∧ U 0 = 0}
/-- the derivatives of a normalized potential -/
def NormPot.jet (U : NormPot V K m L) : JetOf V K := fun i => ⟨iteratedFDeriv ℝ i U.1, U.2.1.1.continuous_iteratedFDeriv (by exact WithTop.coe_le_coe.2 i.2)⟩
/-- the local `C^K` topology -/
instance : TopologicalSpace (NormPot V K m L) := .induced NormPot.jet inferInstance
end
section
variable {d : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the normalized potentials whose target has the lower bound `r j` for infinitely many coefficients of the sequence, l. 10378–10380 -/
def separatedPots (K : ℕ∞) (m L : ℝ) (ε : ℕ → Coeff) (r : ℕ → ℝ) : Set (NormPot (E d) K m L) :=
  {U | ∃ p, HasPotential p U.1 ∧ ∀ N : ℕ, ∃ j ≥ N, IsSeparated (ε j) m L (r j) p}
-- N221, l. 10307; N222, l. 10390
/-- **the dense `G_δ` sets**, l. 10358–10395, both topologies, with one constant for the first -/
theorem dense_separatedPots (hd : 3 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) : ∃ c₀ > 0, ∀ m L : ℝ, 0 < m → L / m = Λ → ∀ ε : ℕ → Coeff, Tendsto (fun j => (ε j).1) atTop (𝓝 0) →
    (∀ k : ℕ, 2 ≤ k → IsGδ (separatedPots (d := d) k m L ε fun j => c₀ / √k * sharpRate m (ε j).1) ∧
      Dense (separatedPots (d := d) k m L ε fun j => c₀ / √k * sharpRate m (ε j).1)) ∧
    ∀ om : ℝ → ℝ, Tendsto om (𝓝[>] 0) (𝓝 0) → IsGδ (separatedPots (d := d) ⊤ m L ε fun j => om (ε j).1 * sharpRate m (ε j).1) ∧
      Dense (separatedPots (d := d) ⊤ m L ε fun j => om (ε j).1 * sharpRate m (ε j).1) := by sorry
-- N221, l. 10307
/-- one target serves infinitely many members of the sequence -/
theorem exists_target_of_dense {K : ℕ∞} (hK : 2 ≤ K) {m L : ℝ} (hmL : m ≤ L) {ε : ℕ → Coeff} {r : ℕ → ℝ} (h : Dense (separatedPots (d := d) K m L ε r)) :
    ∃ p ∈ targetClass (V := E d) K m L, ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j, ∃ B : Set (PTwo (E d)), IsGoodBall B ∧
      ∀ q, IsFlow (fun _ => ε (σ j)) p q → q 0 ∈ B → ∀ t : ℝ, 0 ≤ t → r (σ j) ≤ W1 (q t) p := by sorry
end
section
variable {d : ℕ} {m L κ : ℝ}
-- N221, l. 10307
/-- **l. 10360–10362**: `separated_approx` with both curvature margins positive -/
theorem SingleText.separated_approx_margins (hd : 3 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) : ∃ c₀ > 0, ∀ m L : ℝ, 0 < m → L / m = Λ → 
    ∀ (K : ℕ∞) (U : E d → ℝ), IsClassOf K m L U → ∀ (R δ : ℝ) (k : ℕ), 0 < δ → 2 ≤ k → (k : ℕ∞) ≤ K → ∃ κ > 0,
      ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ ε : Coeff, ε.1 = e → ∃ (p : PTwo (E d)) (U' : E d → ℝ), IsClass (m + κ) (L - κ) U' ∧
        HasPotential p U' ∧ Near R δ k U' U ∧ HasAnalyticDensity p.meas ∧ IsSeparated ε m L (c₀ / √k * sharpRate m ε.1) p := by sorry
end
end SGF
namespace SGF.SingleText
variable {d : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the potentials with the bound `r j ≤ inf_t W₁(q_t, p')` for infinitely many `j`, on a relative neighborhood of the target
and a ball of initial laws, l. 10363–10384 -/
def lowerPots (K : ℕ∞) (m L : ℝ) (ε : ℕ → Coeff) (r : ℕ → ℝ) : Set (NormPot (E d) K m L) :=
  {U | ∃ p, HasPotential p U.1 ∧ ∀ N : ℕ, ∃ j ≥ N, ∃ B 𝒰 : Set (PTwo (E d)), IsGoodBall B ∧ IsOpen 𝒰 ∧ p ∈ 𝒰 ∧
    ∀ p' ∈ 𝒰 ∩ targetClass 2 m L, ∀ q, IsFlow (fun _ => ε j) p' q → q 0 ∈ B → ∀ t : ℝ, 0 ≤ t → r j ≤ W1 (q t) p'}
-- N221, l. 10307
/-- **l. 10373–10388 and 10390–10399**: the sets of the source, defined by the bound for `W₁` alone, are dense `G_δ` sets -/
theorem dense_lowerPots (hd : 3 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) : ∃ c₀ > 0, ∀ m L : ℝ, 0 < m → L / m = Λ → ∀ ε : ℕ → Coeff,
    Tendsto (fun j => (ε j).1) atTop (𝓝 0) →
    (∀ k : ℕ, 2 ≤ k → IsGδ (lowerPots (d := d) k m L ε fun j => c₀ / √k * sharpRate m (ε j).1) ∧
      Dense (lowerPots (d := d) k m L ε fun j => c₀ / √k * sharpRate m (ε j).1)) ∧
    ∀ om : ℝ → ℝ, Tendsto om (𝓝[>] 0) (𝓝 0) → IsGδ (lowerPots (d := d) ⊤ m L ε fun j => om (ε j).1 * sharpRate m (ε j).1) ∧
      Dense (lowerPots (d := d) ⊤ m L ε fun j => om (ε j).1 * sharpRate m (ε j).1) := by sorry
end SGF.SingleText
end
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
end SGF
namespace SGF.Arr
variable {d : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the standard Gaussian density `g` -/
def g (x : E d) : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)
/-- the convolution kernel of the multiplier with symbol `φ(aξ)` -/
def ker (φ : E d → ℝ) (a : ℝ) (x : E d) : ℝ := (2 * Real.pi) ^ (-(d : ℝ)) * ∫ ξ : E d, φ (a • ξ) * Real.cos ⟪ξ, x⟫
/-- `f` is the Fourier transform of a finite measure on `|ξ| ≤ K` of total variation at most `m` -/
def HasBand (K m : ℝ) (f : E d → ℝ) : Prop :=
  ∃ (ν : Measure (E d)) (θ : E d → ℂ), IsFiniteMeasure ν ∧ Measurable θ ∧ (∀ ξ, ‖θ ξ‖ ≤ 1) ∧ ν (Metric.closedBall 0 K)ᶜ = 0 ∧
    ν univ ≤ ENNReal.ofReal m ∧ ∀ y, (f y : ℂ) = ∫ ξ, Complex.exp (Complex.I * (⟪ξ, y⟫ : ℝ)) * θ ξ ∂ν
end SGF.Arr
namespace SGF.MeshText
variable {d : ℕ}
/-- the standard Gaussian density -/
def g (x : E d) : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)
/-- a smooth real radial symbol, one for `|ξ| ≤ s` and zero for `|ξ| ≥ s'` -/
structure IsSymbol (φ : E d → ℝ) (s s' : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  radial : ∀ ξ ξ' : E d, ‖ξ‖ = ‖ξ'‖ → φ ξ = φ ξ'
  one : ∀ ξ, ‖ξ‖ ≤ s → φ ξ = 1
  zero : ∀ ξ, s' ≤ ‖ξ‖ → φ ξ = 0
/-- the convolution kernel of the multiplier with symbol `φ(aξ)` -/
def ker (φ : E d → ℝ) (a : ℝ) (x : E d) : ℝ := (2 * Real.pi) ^ (-(d : ℝ)) * ∫ ξ : E d, φ (a • ξ) * Real.cos ⟪ξ, x⟫
/-- `f` is the Fourier transform of a finite measure on `|ξ| ≤ K` of total variation at most `m` -/
def HasBand (K m : ℝ) (f : E d → ℝ) : Prop :=
  ∃ (ν : Measure (E d)) (θ : E d → ℂ), IsFiniteMeasure ν ∧ Measurable θ ∧ (∀ ξ, ‖θ ξ‖ ≤ 1) ∧ ν (Metric.closedBall 0 K)ᶜ = 0 ∧
    ν univ ≤ ENNReal.ofReal m ∧ ∀ y, (f y : ℂ) = ∫ ξ, Complex.exp (Complex.I * (⟪ξ, y⟫ : ℝ)) * θ ξ ∂ν
end SGF.MeshText
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- l. 698–701
/-- **l. 698–701** for the counterexample of Corollary 5.4 (l. 6068–6073, l. 506–512) on a closed ball, with a smooth initial density supported in the interior -/
theorem ball_kept [Nontrivial V] (ε : Coeff) {m L : ℝ} (hm : 0 < m) (hmL : m < L) {ps : PTwo V} (hps : ps ∈ targetClass ⊤ m L) {n : ℕ} {z : Fin n → V}
    {a : Weights n} {κ : ℝ} (hs : IsStrictEquilibrium ε ps z a.1 (discrete a z) κ) :
    ∃ R > 0, ∃ pR q₀ : PTwo V, pR.meas = ps.meas[|Metric.closedBall 0 R] ∧
      (∃ ρ : V → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ x, 0 ≤ ρ x) ∧ HasCompactSupport ρ ∧ tsupport ρ ⊆ Metric.ball 0 R ∧
        q₀.meas = volume.withDensity fun x => ENNReal.ofReal (ρ x)) ∧ KeptThenConverges ε pR q₀ := by sorry
end SGF
namespace SGF.MeshText
section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the constants of l. 10025–10048, chosen before `ε` and `v` -/
structure Par (d N : ℕ) where
  𝓛 : Submodule ℤ (E d)
  w : Fin N → E d
  om : Fin N → ℝ
  wt : ℝ → Fin N → E d
  P : ℝ → E d → ℝ
  Mg : ℝ
  n₀ : ℝ
  c : ℝ
  C : ℝ
  J : ℕ
  α₀ : ℝ
  δ : ℝ
  θ₀ : ℝ
  θ₁ : ℝ
  θ₂ : ℝ
  B : ℝ
  L₁ : ℝ
  b : ℝ
  B₀ : ℝ
variable {d N : ℕ}
namespace Par
variable (D : Par d N)
/-- `u_* = √n₀ / α₀ + δ` -/
def us : ℝ := √D.n₀ / D.α₀ + D.δ
/-- the displacement `t = exp(-b/a²)` on the torus -/
def t (a : ℝ) : ℝ := Real.exp (-(D.b / a ^ 2))
/-- the radius `r_a = t^{L₁}` -/
def r (a : ℝ) : ℝ := D.t a ^ D.L₁
/-- the amplitude `ℓ_a = exp(-u_*²/(2a²)) t^B` -/
def l (a : ℝ) : ℝ := Real.exp (-(D.us ^ 2 / (2 * a ^ 2))) * D.t a ^ D.B
/-- `R = B₀ / (ε a)` -/
def R (e a : ℝ) : ℝ := D.B₀ / (e * a)
/-- the points `a (w_i(t) + m)` for `m` in the lattice -/
def pos0 (a : ℝ) (j : Fin N × D.𝓛) : E d := a • (D.wt (D.t a) j.1 + (j.2 : E d))
/-- the box `[-R,R]^d` -/
def Q (e a : ℝ) : Set (E d) := {z | ∀ i, |z i| ≤ D.R e a}
/-- the retained points -/
def ret (e a : ℝ) : Set (Fin N × D.𝓛) := {j | D.pos0 a j ∈ D.Q e a}
/-- the masses `a^d |Ω| ω_i` -/
def mass (a : ℝ) (j : Fin N × D.𝓛) : ℝ := a ^ d * ZLattice.covolume D.𝓛 * D.om j.1
/-- the independent motions; the omitted sites stay in place -/
def IsMotion (e a : ℝ) (X : Fin N × D.𝓛 → E d) : Prop := (∀ j, ‖X j‖ ≤ D.r a) ∧ ∀ j ∉ D.ret e a, X j = 0
/-- the points after the motions `X` -/
def pos (a : ℝ) (X : Fin N × D.𝓛 → E d) (j : Fin N × D.𝓛) : E d := D.pos0 a j + X j
/-- `∫ f dμ_X` -/
def S (a : ℝ) (X : Fin N × D.𝓛 → E d) (f : E d → ℝ) : ℝ := ∑' j, D.mass a j * f (D.pos a X j)
/-- `∫ f dμ_X^R` -/
def SR (e a : ℝ) (X : Fin N × D.𝓛 → E d) (f : E d → ℝ) : ℝ := ∑' j : D.ret e a, D.mass a j.1 * f (D.pos a X j.1)
/-- the box `|z|_∞ ≤ R + 2 r_a` -/
def box (e a : ℝ) : Set (E d) := {z | ∀ i, |z i| ≤ D.R e a + 2 * D.r a}
/-- `η = b/2`, `M_k = max{d,k} + k/2`, `K_k = (M_k + 2)/η`, l. 10104–10107 -/
def KK (k : ℕ) : ℝ := (max (d : ℝ) k + k / 2 + 2) / (D.b / 2)
/-- l. 10025–10039 -/
structure OK : Prop where
  dim : 0 < d
  discrete : DiscreteTopology D.𝓛
  span : Submodule.span ℝ (D.𝓛 : Set (E d)) = ⊤
  cubature : IsCubature D.𝓛 D.Mg D.w D.om
  n₀_nonneg : 0 ≤ D.n₀
  c_pos : 0 < D.c
  C_pos : 0 < D.C
  interp : ∀ᶠ t in 𝓝[>] (0 : ℝ), IsTrigPoly D.𝓛 D.n₀ (D.C * t⁻¹ ^ D.J) (D.P t) ∧ ∀ i, ‖D.wt t i - D.w i‖ ≤ D.C * t ∧
    gradient (D.P t) (D.wt t i) = 0 ∧ ∀ v, iteratedFDeriv ℝ 2 (D.P t) (D.wt t i) ![v, v] ≤ -D.c * ‖v‖ ^ 2
  α₀_pos : 0 < D.α₀
  α₀_lt : D.α₀ < 1
  δ_pos : 0 < D.δ
  us_lt : D.us < D.θ₀
  θ₀_lt : D.θ₀ < D.θ₁
  θ₁_lt : D.θ₁ < D.θ₂
  θ₂_lt : D.θ₂ < √D.Mg
  B_gt : D.J + 2 < D.B
  L₁_gt : D.J + 2 < D.L₁
  b_pos : 0 < D.b
  b_low : (D.B + 2 * D.L₁) * D.b < (D.θ₀ ^ 2 - D.us ^ 2) / 2
  b_high : (D.J + 2 * D.L₁ + 1) * D.b < D.δ ^ 2 / 16
  B₀_pos : 0 < D.B₀
end Par
/-- `Q` holds for all small `ε`, with `a⁻² = K log (1/ε)` and `1 - α² = ελα` -/
def Along (K lam : ℝ) (Q : ℝ → ℝ → ℝ → Prop) : Prop :=
  ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e α : ℝ, 0 < e → e < e₀ → 0 < α → α < 1 → 1 - α ^ 2 = e * lam * α → Q e (√(K * Real.log (1 / e)))⁻¹ α
/-- `u(w) = v(√(αε) w)` -/
def uu (e α : ℝ) (v : E d → ℝ) (w : E d) : ℝ := v (√(α * e) • w)
namespace Par
variable (D : Par d N) (ϑ χ : E d → ℝ) (e a α : ℝ) (v : E d → ℝ) (X : Fin N × D.𝓛 → E d)
/-- `ρ_X = H(u μ_X)` -/
def ρ (y : E d) : ℝ := D.S a X fun z => uu e α v z * g (y - z)
/-- `T_a μ_X` -/
def Tμ (y : E d) : ℝ := D.S a X fun z => ker ϑ a (y - z)
/-- `Ψ_X` -/
def Ψ (y : E d) : ℝ := ∫ x, ker χ a (y - x) * D.ρ e a α v X x
/-- the correction `f = H⁻¹[Ψ_X P_t(· / (α a))]` -/
def IsInverse (f : E d → ℝ) : Prop := (∃ K m, HasBand K m f) ∧ ∀ y, heat 1 f y = D.Ψ χ e a α v X y * D.P (D.t a) ((α * a)⁻¹ • y)
/-- the factor `c_X`, l. 10085–10088 -/
def cX (f : E d → ℝ) (w : E d) : ℝ := uu e α v w * D.Tμ ϑ a X w + D.l a * f w
end Par
/-- the constants and the two symbols -/
structure Full (D : Par d N) (ϑ χ : E d → ℝ) : Prop where
  ok : D.OK
  symϑ : IsSymbol ϑ D.θ₁ D.θ₂
  symχ : IsSymbol χ (D.δ / 2) D.δ
end
section
variable {d N : ℕ}
-- N219, l. 10248
/-- **l. 10256–10259**: the separation; `c` depends on the periods and the nodes only and is chosen before the other constants, `ε`, `v` and `L` -/
theorem lattice_separation {𝓛 : Submodule ℤ (E d)} (h𝓛 : DiscreteTopology 𝓛) {w : Fin N → E d} (hw : ∀ i j, i ≠ j → w i - w j ∉ 𝓛) : ∃ c : ℝ, 0 < c ∧
    (∀ a : ℝ, 0 < a → ∀ i j : Fin N × 𝓛, i ≠ j → c * a ≤ ‖a • (w i.1 + (i.2 : E d)) - a • (w j.1 + (j.2 : E d))‖) ∧
    ∀ D : Par d N, D.OK → D.𝓛 = 𝓛 → D.w = w → ∃ C : ℝ, ∀ lam : ℝ, 0 < lam → ∀ K : ℝ, 0 < K → Along K lam fun e a α => ∀ X, D.IsMotion e a X →
      (∀ j, ‖D.pos a X j - a • (D.w j.1 + (j.2 : E d))‖ ≤ C * (a * D.t a) + D.r a) ∧
      ∀ i j, i ≠ j → c / 2 * a * √(α * e) ≤ ‖√(α * e) • D.pos a X i - √(α * e) • D.pos a X j‖ := by sorry
end
section
variable {d : ℕ}
-- N216, l. 10044
/-- **l. 10025–10042**: for `d ≥ 3` there are a cubature with `J = 1` and `n₀/M_g ≤ 11/12`, constants and symbols as in `Full`, for every `α₀` in
`(√(11/12), 1)`; they are chosen before `ε`, `v` and `L` -/
theorem exists_full (hd : 3 ≤ d) {α₀ : ℝ} (h1 : √(11 / 12) < α₀) (h2 : α₀ < 1) :
    ∃ (N : ℕ) (D : Par d N) (ϑ χ : E d → ℝ), Full D ϑ χ ∧ D.J = 1 ∧ D.n₀ / D.Mg ≤ 11 / 12 ∧ D.α₀ = α₀ := by sorry
end
section
variable {d N : ℕ}
-- N218, l. 10116
/-- **l. 10127–10138**: the distances, with `τ = (1-α²)R` and `h = w - αz` -/
theorem truncation_geometry {D : Par d N} (hD : D.OK) {lam e a α : ℝ} (he : 0 < e) (ha : 0 < a) (hα : 0 < α) (hα1 : α < 1) (h : 1 - α ^ 2 = e * lam * α)
    (hr : 2 * D.r a ≤ (1 - α ^ 2) * D.R e a) {z : E d} (hz : z ∈ D.box e a) : (1 - α ^ 2) * D.R e a = lam * α * D.B₀ / a ∧ (∀ i, (1 - α ^ 2) * D.R e a - 2 * D.r a ≤ D.R e a - |α ^ 2 * z i|) ∧
      ∀ w : E d, Metric.infDist (α • w) (D.Q e a) ≤ max (α * ‖w - α • z‖ - (1 - α ^ 2) * D.R e a + 2 * D.r a) 0 ∧
        ∀ i, (1 - α ^ 2) * D.R e a - 2 * D.r a - α * ‖w - α • z‖ ≤ D.R e a - |α * w i| := by sorry
namespace Par
variable {D : Par d N} {e a α : ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the scale is small enough for the shared lemmas; `W` bounds the displaced nodes -/
def Small (D : Par d N) (W a : ℝ) : Prop := 0 < a ∧ a ≤ 1 ∧ D.r a ≤ a ∧ ∀ k, ‖D.wt (D.t a) k‖ ≤ W
end Par
-- N217, l. 10100
/-- **l. 10064–10065** -/
theorem low_frequency {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) : ∃ C : ℝ, ∀ K : ℝ, 0 < K →
    Along K lam fun e a _ => ∀ X, D.IsMotion e a X → ∀ i ≤ k, ∀ y,
      ‖iteratedFDeriv ℝ i (fun y => D.Tμ ϑ a X y - 1) y‖ ≤ C * (a⁻¹ ^ k * D.t a + a⁻¹ ^ (k + 1) * D.r a) := by sorry
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N217, l. 10100
/-- **l. 10071–10080**: the total variation of the change of the array, tested with functions bounded by one, and the Fourier masses -/
theorem fourier_mass {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) :
    (∃ C : ℝ, ∀ K : ℝ, 0 < K → Along K lam fun e a _ => ∀ X, D.IsMotion e a X → ∀ f : E d → ℝ, (∀ w, |f w| ≤ 1) →
      D.SR e a X f - D.SR e a 0 f ≤ 2 * D.SR e a 0 (fun _ => 1) ∧ D.SR e a 0 (fun _ => 1) ≤ C * (1 + D.R e a) ^ d) ∧
    ∀ v : E d → ℝ, IsBandLimitedFactor v → ∃ C : ℝ, ∀ K : ℝ, 0 < K → Along K lam fun e a α => ∀ X, D.IsMotion e a X →
      HasBand (D.δ / a) (C * (1 + D.R e a) ^ d * a⁻¹ ^ d) (D.Ψ χ e a α v X) ∧ HasBand (D.θ₂ / a) (C * (1 + D.R e a) ^ d * a⁻¹ ^ d) (D.Tμ ϑ a X) := by sorry
-- N217, l. 10100
/-- **l. 10066–10069**: the powers of `a⁻¹` do not depend on `v` -/
theorem high_frequency {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) : ∃ C' : ℝ,
    ∀ v : E d → ℝ, IsBandLimitedFactor v → ∃ C : ℝ, ∀ K : ℝ, 0 < K → Along K lam fun e a α => ∀ X, D.IsMotion e a X → ∀ y,
      (∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun y => heat 1 (fun w => uu e α v w * D.Tμ ϑ a X w) y - D.ρ e a α v X y) y‖ ≤
          C * a⁻¹ ^ C' * Real.exp (-(D.θ₀ ^ 2 / (2 * a ^ 2)))) ∧
      ∀ i ≤ 2, ‖iteratedFDeriv ℝ i (fun y => D.Ψ χ e a α v X y - D.ρ e a α v X y) y‖ ≤ C * a⁻¹ ^ C' * Real.exp (-(D.δ ^ 2 / (16 * a ^ 2))) := by sorry
-- N217, l. 10100
/-- **l. 10084–10094**: `H⁻¹` of the bracket exists for every motion and is unique; its frequencies lie in `|ξ| ≤ u_*/a`, with the bound of the mass -/
theorem exists_inverse {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) {v : E d → ℝ} (hv : IsBandLimitedFactor v) :
    ∃ C : ℝ, ∀ K : ℝ, 0 < K → Along K lam fun e a α => ∀ X, D.IsMotion e a X → ∃ f, D.IsInverse χ e a α v X f ∧
      HasBand (D.us / a) (C * (1 + D.R e a) ^ d * a⁻¹ ^ d * (D.t a)⁻¹ ^ D.J * Real.exp (D.us ^ 2 / (2 * a ^ 2))) f ∧
      ∀ f', D.IsInverse χ e a α v X f' → f' = f := by sorry
-- N217, l. 10100
/-- **l. 10084–10096** -/
theorem second_factor_change {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) {v : E d → ℝ}
    (hv : IsBandLimitedFactor v) : ∃ C : ℝ, ∀ K : ℝ, 0 < K → Along K lam fun e a α => ∀ X, D.IsMotion e a X → ∀ f, D.IsInverse χ e a α v X f →
      (∀ i ≤ k, ∀ w, ‖iteratedFDeriv ℝ i (fun w => D.cX ϑ e a α v X f w - uu e α v w * D.Tμ ϑ a X w) w‖ ≤
        C * (1 + D.R e a) ^ d * a⁻¹ ^ (d + k) * D.l a * (D.t a)⁻¹ ^ D.J * Real.exp (D.us ^ 2 / (2 * a ^ 2))) ∧
      C * (1 + D.R e a) ^ d * a⁻¹ ^ (d + k) * D.l a * (D.t a)⁻¹ ^ D.J * Real.exp (D.us ^ 2 / (2 * a ^ 2)) ≤
        C * (1 + D.B₀) ^ d * e⁻¹ ^ d * a⁻¹ ^ (2 * d + k) * Real.exp (-((D.B - D.J) * D.b / a ^ 2)) := by sorry
-- N217, l. 10100
/-- **(sh:factor-bound)**, l. 10097–10103, with `η = b/2` -/
theorem factor_bound {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) {v : E d → ℝ}
    (hv : IsBandLimitedFactor v) : ∃ C : ℝ, ∀ K : ℝ, 0 < K → Along K lam fun e a α => ∀ X, D.IsMotion e a X → ∀ f, D.IsInverse χ e a α v X f → ∀ i ≤ k, ∀ y,
      ‖iteratedFDeriv ℝ i (fun w => D.cX ϑ e a α v X f w - uu e α v w) y‖ ≤ C * e⁻¹ ^ d * Real.exp (-(D.b / 2 / a ^ 2)) ∧
      ‖iteratedFDeriv ℝ i (fun y => D.ρ e a α v X y - heat 1 (uu e α v) y) y‖ ≤ C * Real.exp (-(D.b / 2 / a ^ 2)) := by sorry
-- N217, l. 10100
/-- **l. 10104–10114**: with `K = K_k` the factors lie between two positive constants, uniformly in the motions -/
theorem factors_bounded {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) {v : E d → ℝ}
    (hv : IsBandLimitedFactor v) : ∃ m C : ℝ, 0 < m ∧ Along (D.KK k) lam fun e a α =>
      Real.exp (-(D.b / 2 / a ^ 2)) = e ^ (max (d : ℝ) k + k / 2 + 2) ∧ ∀ X, D.IsMotion e a X → ∀ f, D.IsInverse χ e a α v X f → ∀ y,
      m ≤ D.cX ϑ e a α v X f y ∧ D.cX ϑ e a α v X f y ≤ C ∧ m ≤ D.ρ e a α v X y ∧ D.ρ e a α v X y ≤ C := by sorry
end
end SGF.MeshText
end

end

end
