module

public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Stability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry
public import Mathlib

/-!
# Dependence of the Sinkhorn gradient flow on the regularization parameter, part 5 of 5

Statements from M. Rosenzweig, *Convergence and nonconvergence of the Wasserstein gradient flow of the Sinkhorn
divergence*, manuscript dated December 26, 2026. Theorem 2.13 is stated again as the result to which this part of the
paper leads: For small m eps the long-time error of the flow in W_2 is at most C sqrt(eps/(1+log(1/(m eps)))) for
every absolutely continuous initial law; in dimension d >= 3 this order is attained on open balls of initial laws,
even for W_1.

The configuration states 12 steps of the text, the proofs and the appendices (l. 10116 to 10248 of the manuscript),
for example: truncation error of the array; loss of derivatives in the original variables.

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
/-- `s` is a strict finite equilibrium for `p` at `ε` -/
def HasStrictEquilibrium (ε : Coeff) (p s : PTwo V) : Prop :=
  ∃ (n : ℕ) (z : Fin n → V) (a : Fin n → ℝ) (κ : ℝ), IsStrictEquilibrium ε p z a s κ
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
/-- the weight has all exponential moments relative to the Gaussian -/
def HasTail (ν : Measure X) (Z : X → V) (w : X → ℝ) : Prop :=
  AEStronglyMeasurable Z ν ∧ AEStronglyMeasurable w ν ∧
    ∀ r : ℝ, Integrable (fun x => Real.exp (r * ‖Z x‖) * (gauss (Z x) * ‖w x‖)) ν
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
section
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
end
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
/-- the same constants with another `B₀` -/
def withB (B₀ : ℝ) : Par d N := { D with B₀ := B₀ }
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
/-- `ρ_R = H(u μ_X^R)` -/
def ρR (y : E d) : ℝ := D.SR e a X fun z => uu e α v z * g (y - z)
/-- `T_a μ_X` -/
def Tμ (y : E d) : ℝ := D.S a X fun z => ker ϑ a (y - z)
/-- `Ψ_X` -/
def Ψ (y : E d) : ℝ := ∫ x, ker χ a (y - x) * D.ρ e a α v X x
/-- the correction `f = H⁻¹[Ψ_X P_t(· / (α a))]` -/
def IsInverse (f : E d → ℝ) : Prop := (∃ K m, HasBand K m f) ∧ ∀ y, heat 1 f y = D.Ψ χ e a α v X y * D.P (D.t a) ((α * a)⁻¹ • y)
/-- the factor `c_X`, l. 10085–10088 -/
def cX (f : E d → ℝ) (w : E d) : ℝ := uu e α v w * D.Tμ ϑ a X w + D.l a * f w
/-- the second density -/
def βd (f : E d → ℝ) (w : E d) : ℝ := g w * D.cX ϑ e a α v X f w * (D.ρ e a α v X (α • w) / D.ρR e a α v X (α • w))
/-- `G(Dz)`, `D = √(αε)` -/
def GD (z : E d) : ℝ := D.SR e a X fun w => g w * uu e α v w * Real.exp ⟪α • z, w⟫
/-- `F(Dz)` -/
def FD (f : E d → ℝ) (z : E d) : ℝ := ∫ w, D.βd ϑ e a α v X f w * Real.exp ⟪α • z, w⟫
/-- `𝓡_a(z)`, l. 10208 -/
def Rem (f : E d → ℝ) (z : E d) : ℝ := (D.FD ϑ e a α v X f z - D.GD e a α v X z) / D.GD e a α v X z - D.l a * D.P (D.t a) (a⁻¹ • z)
/-- `f_X(z) = log (F/G)(Dz)` -/
def fX (f : E d → ℝ) (z : E d) : ℝ := Real.log (D.FD ϑ e a α v X f z / D.GD e a α v X z)
/-- the two sums in (eq:physical-target) -/
def L₀ (w : E d) : ℝ := D.SR e a X fun z => g z * uu e α v z * Real.exp ⟪α • z, w⟫
/-- the second sum in (eq:physical-target), with the factor `G/F` of the corrected transform -/
def Lsum (f : E d → ℝ) (w : E d) : ℝ := D.SR e a X fun z => g z * uu e α v z * (D.GD e a α v X z / D.FD ϑ e a α v X f z) * Real.exp ⟪α • z, w⟫
/-- the first factor `σ` -/
def sig : Measure (E d) := (Measure.sum fun j : D.ret e a => ENNReal.ofReal (D.mass a j.1 * (g (D.pos a X j.1) * uu e α v (D.pos a X j.1))) •
  Measure.dirac (D.pos a X j.1)).map fun z => √(α * e) • z
/-- the second factor `β` -/
def bet (f : E d → ℝ) : Measure (E d) := ((volume : Measure (E d)).withDensity fun w => ENNReal.ofReal (D.βd ϑ e a α v X f w)).map fun z => √(α * e) • z
end Par
/-- (eq:density-inverse) in the form of integrals -/
def IsPair (ε : Coeff) (σ β : Measure (E d)) (s p : PTwo (E d)) : Prop :=
  s.meas = σ.withDensity (fun x => ENNReal.ofReal ((∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂σ) / ∫ x, ∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂σ ∂σ)) ∧
    p.meas = β.withDensity fun y => ENNReal.ofReal (∫ x, (∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂σ) / (∫ x, ∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂σ ∂σ) /
      (∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂β) * Real.exp (⟪x, y⟫ / ε.1) ∂σ)
/-- the constants and the two symbols -/
structure Full (D : Par d N) (ϑ χ : E d → ℝ) : Prop where
  ok : D.OK
  symϑ : IsSymbol ϑ D.θ₁ D.θ₂
  symχ : IsSymbol χ (D.δ / 2) D.δ
/-- the conclusion of `truncated_transform` for the constant `B₀` of `D` -/
def IsLarge (D : Par d N) (ϑ χ : E d → ℝ) (lam : ℝ) (k : ℕ) : Prop := ∀ v : E d → ℝ, IsBandLimitedFactor v → ∃ C : ℝ, Along (D.KK k) lam fun e a α =>
  ∀ X, D.IsMotion e a X → ∀ f, D.IsInverse χ e a α v X f → ∀ z ∈ D.box e a, ∀ i ≤ 2,
    ‖iteratedFDeriv ℝ i (fun z => Real.exp (-‖α • z‖ ^ 2 / 2) * D.FD ϑ e a α v X f z - heat 1 (D.cX ϑ e a α v X f) (α • z)) z‖ +
      ‖iteratedFDeriv ℝ i (fun z => D.ρ e a α v X (α • z) - D.ρR e a α v X (α • z)) z‖ ≤ C * a⁻¹ ^ d * Real.exp (-(D.θ₀ ^ 2 / (2 * a ^ 2)))
end
section
variable {d N : ℕ}
-- N218, l. 10116
/-- **l. 10117–10124** -/
theorem transforms {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) {v : E d → ℝ} (hv : IsBandLimitedFactor v) :
    Along (D.KK k) lam fun e a α => ∀ X, D.IsMotion e a X → ∀ f, D.IsInverse χ e a α v X f → ∀ z,
      Real.exp (-‖α • z‖ ^ 2 / 2) * D.GD e a α v X z = D.ρR e a α v X (α • z) ∧ Real.exp (-‖α • z‖ ^ 2 / 2) * D.FD ϑ e a α v X f z =
        ∫ w, g (w - α • z) * D.cX ϑ e a α v X f w * (D.ρ e a α v X (α • w) / D.ρR e a α v X (α • w)) := by sorry
namespace Par
variable {D : Par d N} {e a α : ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the scale is small enough for the shared lemmas; `W` bounds the displaced nodes -/
def Small (D : Par d N) (W a : ℝ) : Prop := 0 < a ∧ a ≤ 1 ∧ D.r a ≤ a ∧ ∀ k, ‖D.wt (D.t a) k‖ ≤ W
end Par
-- N218, l. 10116
/-- **l. 10142–10156**: the lower bound of `ρ_R`, the Gaussian bound of the quotient, and the Gaussian moment of the second factor -/
theorem lower_bound {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) : ∃ C : ℝ, ∀ v : E d → ℝ, IsBandLimitedFactor v →
    ∃ c Cv : ℝ, 0 < c ∧ ∀ B₀ : ℝ, 0 < B₀ → Along (D.KK k) lam fun e a α => ∀ X, (D.withB B₀).IsMotion e a X → (∀ w : E d,
      c * a ^ d * Real.exp (-(1 / 2 * (Metric.infDist (α • w) ((D.withB B₀).Q e a) + C * a) ^ 2)) ≤ (D.withB B₀).ρR e a α v X (α • w) ∧
      g w / (D.withB B₀).ρR e a α v X (α • w) ≤ Cv * a⁻¹ ^ d * Real.exp (-(1 / 2 * (1 - α ^ 2) * ‖w‖ ^ 2) + C * a * ‖w‖ + C * a ^ 2)) ∧
      ∀ f, (D.withB B₀).IsInverse χ e a α v X f → ∃ b : ℝ, 0 < b ∧ Integrable fun w => (D.withB B₀).βd ϑ e a α v X f w * Real.exp (b * ‖w‖ ^ 2) := by sorry
end
end SGF.MeshText
end
section
open scoped Nat ContDiff
namespace SGF.MeshText
variable {d N : ℕ}
-- N218, l. 10116
/-- **l. 10158–10175**: the region `|h| ≤ τ/2` and the points of the box; `c` does not depend on `B₀`, `v`, `ε` -/
theorem interior_region {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ v : E d → ℝ,
    IsBandLimitedFactor v → ∀ B₀ : ℝ, 0 < B₀ → ∃ C : ℝ, Along (D.KK k) lam fun e a α => ∀ X, (D.withB B₀).IsMotion e a X → ∀ z ∈ (D.withB B₀).box e a,
      (∀ w : E d, ‖w - α • z‖ ≤ (1 - α ^ 2) * (D.withB B₀).R e a / 2 → (∀ i, (1 - α ^ 2) * (D.withB B₀).R e a / 3 ≤ (D.withB B₀).R e a - |α * w i|) ∧
        0 ≤ (D.withB B₀).ρ e a α v X (α • w) - (D.withB B₀).ρR e a α v X (α • w) ∧
        (D.withB B₀).ρ e a α v X (α • w) - (D.withB B₀).ρR e a α v X (α • w) ≤ C * Real.exp (-(c * ((1 - α ^ 2) * (D.withB B₀).R e a) ^ 2)) ∧
        |(D.withB B₀).ρ e a α v X (α • w) / (D.withB B₀).ρR e a α v X (α • w) - 1| ≤ C * Real.exp (-(c * ((1 - α ^ 2) * (D.withB B₀).R e a) ^ 2))) ∧
      (∀ i, (1 - α ^ 2) * (D.withB B₀).R e a / 3 ≤ (D.withB B₀).R e a - |α * z i|) ∧
      ∀ i ≤ 2, ‖iteratedFDeriv ℝ i (fun z => (D.withB B₀).ρ e a α v X (α • z) - (D.withB B₀).ρR e a α v X (α • z)) z‖ ≤
        C * Real.exp (-(c * ((1 - α ^ 2) * (D.withB B₀).R e a) ^ 2)) := by sorry
-- N218, l. 10116
/-- **l. 10186–10193**: the exterior integral. The integrand is integrable, and `c` does not depend on
`B₀`, `v`, `ε` -/
theorem exterior_integral {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ v : E d → ℝ,
    IsBandLimitedFactor v → ∀ B₀ : ℝ, 0 < B₀ → ∃ C : ℝ, Along (D.KK k) lam fun e a α => ∀ X, (D.withB B₀).IsMotion e a X → ∀ z ∈ (D.withB B₀).box e a, ∀ i ≤ 2,
      IntegrableOn (fun w => ‖iteratedFDeriv ℝ i (fun z => g (w - α • z)) z‖ / (D.withB B₀).ρR e a α v X (α • w))
          {w : E d | (1 - α ^ 2) * (D.withB B₀).R e a / 2 ≤ ‖w - α • z‖} ∧
        ∫ w in {w : E d | (1 - α ^ 2) * (D.withB B₀).R e a / 2 ≤ ‖w - α • z‖}, ‖iteratedFDeriv ℝ i (fun z => g (w - α • z)) z‖ /
          (D.withB B₀).ρR e a α v X (α • w) ≤ C * a⁻¹ ^ d * Real.exp (-(c * ((1 - α ^ 2) * (D.withB B₀).R e a) ^ 2)) := by sorry
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N218, l. 10116
/-- the functions of the construction are smooth, so that the bounds by `iteratedFDeriv` in the other texts are bounds of derivatives -/
theorem factors_smooth {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) {v : E d → ℝ} (hv : IsBandLimitedFactor v) :
    Along (D.KK k) lam fun e a α => ∀ X, D.IsMotion e a X → ContDiff ℝ ∞ (D.Tμ ϑ a X) ∧ ContDiff ℝ ∞ (D.ρ e a α v X) ∧ ContDiff ℝ ∞ (D.ρR e a α v X) ∧
      ContDiff ℝ ∞ (D.Ψ χ e a α v X) ∧ ContDiff ℝ ∞ (D.GD e a α v X) ∧
      ∀ f, D.IsInverse χ e a α v X f → ContDiff ℝ ∞ (D.cX ϑ e a α v X f) ∧ ContDiff ℝ ∞ (D.FD ϑ e a α v X f) := by sorry
-- N218, l. 10116
/-- **l. 10194–10202**: for one `B₀`, chosen before `v` and `ε`, the second transform is `(H c_X)(αz)` up to `O(a^{-d} e^{-θ₀²/(2a²)})` in `C²` -/
theorem truncated_transform {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) : ∃ B₁ : ℝ, 0 < B₁ ∧ ∀ B₀ : ℝ, B₁ ≤ B₀ →
    ∀ v : E d → ℝ, IsBandLimitedFactor v → ∃ C : ℝ, Along (D.KK k) lam fun e a α => ∀ X, (D.withB B₀).IsMotion e a X →
      ∀ f, (D.withB B₀).IsInverse χ e a α v X f → ∀ z ∈ (D.withB B₀).box e a, ∀ i ≤ 2,
        ‖iteratedFDeriv ℝ i (fun z => Real.exp (-‖α • z‖ ^ 2 / 2) * (D.withB B₀).FD ϑ e a α v X f z - heat 1 ((D.withB B₀).cX ϑ e a α v X f) (α • z)) z‖ ≤
          C * a⁻¹ ^ d * Real.exp (-(D.θ₀ ^ 2 / (2 * a ^ 2))) := by sorry
-- N218, l. 10116
/-- **l. 10195–10202**: `B₀` can be fixed so large that both errors are at most `O(a^{-d} e^{-θ₀²/(2a²)})`; this is the hypothesis `IsLarge` of the texts of N219 -/
theorem exists_large {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    ∃ B₁ : ℝ, 0 < B₁ ∧ ∀ B₀ : ℝ, B₁ ≤ B₀ → IsLarge (D.withB B₀) ϑ χ lam k := by sorry
-- N219, l. 10248
/-- **l. 10204–10214**: the residual in `C²` on the box, with the two positive exponents -/
theorem residual {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) (hB : IsLarge D ϑ χ lam k) :
    0 < (D.θ₀ ^ 2 - D.us ^ 2) / 2 - (D.B + 2 * D.L₁) * D.b ∧ 0 < D.δ ^ 2 / 16 - (D.J + 2 * D.L₁) * D.b ∧ ∃ C' : ℝ, ∀ v : E d → ℝ, IsBandLimitedFactor v → ∃ C : ℝ,
      Along (D.KK k) lam fun e a α => ∀ X, D.IsMotion e a X → ∀ f, D.IsInverse χ e a α v X f → ∀ z ∈ D.box e a, ∀ i ≤ 2,
        ‖iteratedFDeriv ℝ i (D.Rem ϑ e a α v X f) z‖ ≤ D.l a * D.r a ^ 2 * (C * a⁻¹ ^ C' * (Real.exp (-(((D.θ₀ ^ 2 - D.us ^ 2) / 2 - (D.B + 2 * D.L₁) * D.b) / a ^ 2)) +
          Real.exp (-((D.δ ^ 2 / 16 - (D.J + 2 * D.L₁) * D.b) / a ^ 2)))) := by sorry
-- N219, l. 10248
/-- **l. 10215–10220** -/
theorem log_ratio_at_sites {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) (hB : IsLarge D ϑ χ lam k) : ∃ c₁ : ℝ, 0 < c₁ ∧
    ∀ v : E d → ℝ, IsBandLimitedFactor v → ∀ η : ℝ, 0 < η → Along (D.KK k) lam fun e a α => ∀ X, D.IsMotion e a X → ∀ f, D.IsInverse χ e a α v X f → ∀ j ∈ D.ret e a,
      ‖gradient (D.fX ϑ e a α v X f) (D.pos0 a j)‖ ≤ η * (D.l a * D.r a ^ 2) ∧
      (∀ z ∈ Metric.closedBall (D.pos0 a j) (D.r a), ∀ y, iteratedFDeriv ℝ 2 (D.fX ϑ e a α v X f) z ![y, y] ≤ -(c₁ * D.l a * a⁻¹ ^ 2) * ‖y‖ ^ 2) ∧
      ∀ z, ‖z - D.pos0 a j‖ = D.r a → ⟪gradient (D.fX ϑ e a α v X f) z, z - D.pos0 a j⟫ < 0 := by sorry
-- N219, l. 10248
/-- **l. 10228–10240**: the last logarithm in `C^k_b`; the constant depends on `k`, `D` only -/
theorem last_logarithm {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) (hB : IsLarge D ϑ χ lam k) : ∃ C : ℝ,
    ∀ v : E d → ℝ, IsBandLimitedFactor v → Along (D.KK k) lam fun e a α => ∀ X, D.IsMotion e a X → ∀ f, D.IsInverse χ e a α v X f →
      (∀ i ≤ k, ∀ w, ‖iteratedFDeriv ℝ i (fun w => Real.log (D.Lsum ϑ e a α v X f w / D.L₀ e a α v X w)) w‖ ≤ C * (1 + D.R e a) ^ k * D.l a * (D.t a)⁻¹ ^ D.J) ∧
      (1 + D.R e a) ^ k * D.l a * (D.t a)⁻¹ ^ D.J ≤ C * e⁻¹ ^ k * a⁻¹ ^ k * Real.exp (-((D.B - D.J) * D.b / a ^ 2)) ∧
      e⁻¹ ^ k * a⁻¹ ^ k * Real.exp (-((D.B - D.J) * D.b / a ^ 2)) ≤ C * e⁻¹ ^ k * Real.exp (-(D.b / 2 / a ^ 2)) := by sorry
end SGF.MeshText
end
section
open scoped ContDiff
namespace SGF.MeshText
variable {d N : ℕ}
-- N219, l. 10248
/-- **l. 10221–10233** -/
theorem strict_target_and_log_ratio {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) (hB : IsLarge D ϑ χ lam k) {v : E d → ℝ}
    (hv : IsBandLimitedFactor v) : Along (D.KK k) lam fun e a α => (∃ X, D.IsMotion e a X ∧ ∃ f, D.IsInverse χ e a α v X f ∧
        ∀ j ∈ D.ret e a, gradient (D.fX ϑ e a α v X f) (D.pos a X j) = 0) ∧
      ∀ X, D.IsMotion e a X → ∀ f, D.IsInverse χ e a α v X f → (∀ j ∈ D.ret e a, gradient (D.fX ϑ e a α v X f) (D.pos a X j) = 0) → ∀ ε : Coeff, ε.1 = e →
        (∃ s p : PTwo (E d), IsPair ε (D.sig e a α v X) (D.bet ϑ e a α v X f) s p) ∧
        ∀ s p b : PTwo (E d), IsPair ε (D.sig e a α v X) (D.bet ϑ e a α v X f) s p → IsScaledBackground ε lam α v b →
          HasStrictEquilibrium ε p s ∧ HasAnalyticDensity p.meas ∧ ∃ K : ℝ, HasLogRatio p b fun y => K +
            Real.log (D.cX ϑ e a α v X f ((√(α * e))⁻¹ • y) / uu e α v ((√(α * e))⁻¹ • y)) +
            Real.log (D.ρ e a α v X (α • (√(α * e))⁻¹ • y) / heat 1 (uu e α v) (α • (√(α * e))⁻¹ • y)) +
            Real.log (D.Lsum ϑ e a α v X f ((√(α * e))⁻¹ • y) / D.L₀ e a α v X ((√(α * e))⁻¹ • y)) := by sorry
end SGF.MeshText
end
section
open scoped Nat ContDiff
namespace SGF.MeshText
variable {d N : ℕ}
-- N219, l. 10248
/-- **(sh:loss)**, l. 10241–10253 -/
theorem loss {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) (hB : IsLarge D ϑ χ lam k) {v : E d → ℝ}
    (hv : IsBandLimitedFactor v) : ∃ C : ℝ, Along (D.KK k) lam fun e a α => ∀ X, D.IsMotion e a X → ∀ f, D.IsInverse χ e a α v X f → ∀ ε : Coeff, ε.1 = e →
      ∀ (s p b : PTwo (E d)) (G : E d → ℝ), IsPair ε (D.sig e a α v X) (D.bet ϑ e a α v X f) s p → IsScaledBackground ε lam α v b → HasLogRatio p b G →
        (∀ i ≤ k, ∀ y, ‖iteratedFDeriv ℝ i G y‖ ≤ C * (α * e) ^ (-(k / 2 : ℝ)) * (e⁻¹ ^ d + 1 + e⁻¹ ^ k) * Real.exp (-(D.b / 2 / a ^ 2))) ∧
        C * (α * e) ^ (-(k / 2 : ℝ)) * (e⁻¹ ^ d + 1 + e⁻¹ ^ k) * Real.exp (-(D.b / 2 / a ^ 2)) ≤ C * 3 * D.α₀ ^ (-(k / 2 : ℝ)) * e ^ 2 := by sorry
end SGF.MeshText
end

end

end
