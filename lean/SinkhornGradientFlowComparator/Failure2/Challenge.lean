module

public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Stability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry
public import Mathlib

/-!
# Lyapunov stability and failure of convergence for the Sinkhorn gradient flow, part 2 of 7

Statements from M. Rosenzweig, *Convergence and nonconvergence of the Wasserstein gradient flow of the Sinkhorn
divergence*, manuscript dated December 26, 2026. Theorem 2.6: Under a condition on the regularization, arbitrarily
small analytic perturbations of a Gaussian target admit analytic initial densities arbitrarily close to the target
from which neither the flow nor, with probability tending to one, the particle iteration converges to the target.
Theorem 2.7: In dimension d >= 3, under a condition on the regularization, local convergence fails on a dense G_delta
set of smooth uniformly log-concave targets, and there is a single real analytic target for which it fails on open
balls of initial laws in every neighborhood. Proposition 5.5: From a periodic cubature and a trigonometric polynomial
with prescribed critical points one obtains non-Gaussian analytic targets, arbitrarily close to a given background
density, with strict finite equilibria. Lemma 5.9: Cubatures on the torus with O(d^k) nodes whose Fourier
coefficients vanish for squared frequencies below 2k+2. Lemma 5.10: Trigonometric polynomials with squared
frequencies at most k+3 and prescribed second-order jets at displaced nodes. Lemma 5.11: Compactly supported
perturbations of Gaussian densities are approximated by the background densities of the construction.

It also states 41 further claims of the text, the proofs and the appendices (l. 453 to 7869 of the manuscript), for
example: fixed analytic target: total variation tends to 1 and ct-C <= KL(q_t|p) <= dt+C; sites are strict maxima of
F/G; high-frequency Fourier estimate; the target p_a; W_2 convergence s_a, p_a -> b_u; table verifying the admissible
ranges from the cubatures.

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
/-- a compactly supported Lipschitz function with values in `[0,1]` -/
def IsCutoff (φ : V → ℝ) : Prop :=
  HasCompactSupport φ ∧ (∃ K : ℝ≥0, LipschitzWith K φ) ∧ ∀ x, 0 ≤ φ x ∧ φ x ≤ 1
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
/-- the two hypotheses of Proposition 5.5 on the periods `𝓛`: cubature with cutoff `M` and interpolants
with squared frequencies at most `n₀`, coefficient sum `O(t^{-J})`; `Z` adds `P_t = 0` at the nodes -/
def HasInterpolatedCubature (𝓛 : Submodule ℤ V) (M n₀ : ℝ) (J : ℕ) (Z : Prop) : Prop :=
  ∃ (N : ℕ) (w : Fin N → V) (om : Fin N → ℝ), IsCubature 𝓛 M w om ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ (w' : Fin N → V) (P : V → ℝ), IsTrigPoly 𝓛 n₀ (C * t⁻¹ ^ J) P ∧
      ∀ i, ‖w' i - w i‖ ≤ C * t ∧ (Z → P (w' i) = 0) ∧ gradient P (w' i) = 0 ∧
        ∀ v, iteratedFDeriv ℝ 2 P (w' i) ![v, v] ≤ -c * ‖v‖ ^ 2
/-- the periods `2πℤ^d` of the standard torus -/
def standardPeriods (d : ℕ) : Submodule ℤ (E d) :=
  Submodule.span ℤ (range fun i : Fin d => (2 * Real.pi) • EuclideanSpace.single i (1 : ℝ))
/-- centred isotropic Gaussian -/
def scaledGaussian (d : ℕ) (σ : ℝ) : Measure (E d) := (stdGaussian (E d)).map fun x => σ • x
/-- existence of a full-rank lattice with an interpolated cubature -/
def LatticeCubature (d : ℕ) (M n₀ : ℝ) (Z : Prop) : Prop :=
  ∃ 𝓛 : Submodule ℤ (E d), DiscreteTopology 𝓛 ∧ Submodule.span ℝ (𝓛 : Set (E d)) = ⊤ ∧
    HasInterpolatedCubature 𝓛 M n₀ 1 Z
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
end SGF
end
section
open scoped Nat
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {w : V → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `∫ e^{t·y} w(y) dμ(y)` -/
def laplace (w : V → ℝ) (μ : Measure V) (t : V) : ℝ := ∫ y, Real.exp ⟪t, y⟫ * w y ∂μ
/-- the mean of the exponential tilt of `μ` with parameter `t` -/
def tiltMean (μ : Measure V) (t : V) : V := ∫ y, y ∂(μ.tilted fun y => ⟪t, y⟫)
/-- the Riesz isomorphism as a real linear map -/
def riesz : (V →L[ℝ] ℝ) →L[ℝ] V where
  toFun := (InnerProductSpace.toDual ℝ V).symm
  map_add' := map_add _
  map_smul' c x := by simp
  cont := (InnerProductSpace.toDual ℝ V).symm.continuous
end SGF
end
section
open Real Polynomial
-- Lemma 5.9, l. 7213–7217
open SGF in
theorem SGF.torus_cubature (k : ℕ) (hk : 1 ≤ k) : ∃ C : ℝ, ∀ᶠ d : ℕ in atTop,
    ∃ (N : ℕ) (w : Fin N → E d) (om : Fin N → ℝ), (N : ℝ) ≤ C * (d : ℝ) ^ k ∧
      IsCubature (standardPeriods d) (2 * k + 2) w om := by sorry
namespace SGF.Interp
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- jet indices: value, first derivatives, second derivatives -/
abbrev JT (d : ℕ) := Unit ⊕ Fin d ⊕ {p : Fin d × Fin d // p.1 ≤ p.2}
end SGF.Interp
end
section
open Real Matrix
-- Lemma 5.10, l. 7258–7269
open SGF SGF.Interp in
theorem SGF.torus_interpolation (k : ℕ) (hk : 1 ≤ k) (L₀ : ℝ) (hL : 0 < L₀) : ∀ᶠ d : ℕ in atTop,
    ∀ (N : ℕ) (w : Fin N → E d), (N : ℝ) ≤ L₀ * (d : ℝ) ^ k → ∃ (C : ℝ) (J : ℕ), 0 < C ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ (w' : Fin N → E d) (P : E d → ℝ),
        IsTrigPoly (standardPeriods d) (k + 3) (C * t⁻¹ ^ J) P ∧
        ∀ i, ‖w' i - w i‖ ≤ C * t ∧ P (w' i) = 0 ∧ gradient P (w' i) = 0 ∧
          ∀ u v : E d, iteratedFDeriv ℝ 2 P (w' i) ![u, v] = -⟪u, v⟫ := by sorry
end
section
open scoped ContDiff
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N027, l. 1423; N031, l. 2027
/-- the first three rows of (s2:ranges) at `a = ε m` -/
def ExplicitRange (d : ℕ) (a : ℝ) : Prop :=
  (3 ≤ d ∧ a < 1 / √132) ∨ ((d = 4 ∨ d = 8) ∧ a < 1 / √56) ∨ (9 ≤ d ∧ a < 1 / √12)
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
/-- `O` is relatively open and dense in the class `K` -/
def IsRelOpenDense (K O : Set (PTwo V)) : Prop :=
  O ⊆ K ∧ (∃ G, IsOpen G ∧ O = K ∩ G) ∧ K ⊆ closure O
/-- local `C^∞` density of analytic targets in `O` -/
def LocallySmoothlyDense (m L : ℝ) (O : Set (PTwo V)) : Prop :=
  ∀ U : V → ℝ, ContDiff ℝ ∞ U → HessianGE m U → HessianLE L U → ∀ (R δ : ℝ) (k : ℕ), 0 < δ →
    ∃ p ∈ O, HasAnalyticDensity p.meas ∧ ∃ U' : V → ℝ, HasPotential p U' ∧ ContDiff ℝ ∞ U' ∧
      ∀ i ≤ k, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ i U' x - iteratedFDeriv ℝ i U x‖ ≤ δ
/-- local convergence to `p` -/
def LocallyConverges (ε : Coeff) (p : PTwo V) : Prop :=
  ∃ r > 0, ∀ q, IsFlow (fun _ => ε) p q → (q 0).meas ≪ volume → dist (q 0) p < r → Tendsto q atTop (𝓝 p)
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
/-- `u` is real, bounded below by a positive constant, with finite Fourier measure of compact support;
the complex measure is written as a bounded density against a finite measure -/
def IsFactor (u : V → ℝ) : Prop :=
  (∃ c > 0, ∀ w, c ≤ u w) ∧ ∃ (ν : Measure V) (θ : V → ℂ) (K : ℝ), IsFiniteMeasure ν ∧ Measurable θ ∧
    (∀ x, ‖θ x‖ ≤ 1) ∧ ν (Metric.closedBall 0 K)ᶜ = 0 ∧
    ∀ w, (u w : ℂ) = ∫ x, Complex.exp (Complex.I * (⟪x, w⟫ : ℝ)) * θ x ∂ν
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
section
open TopologicalSpace InformationTheory
open scoped ContDiff
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {p q s : PTwo V}
-- l. 5564–5615, 5871–5919, 6007–6048
/-- l. 5895–5900: one rounding for all laws with a common Gaussian moment bound -/
theorem exists_rounding {b : ℝ} (hb : 0 < b) (K : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : V → V, Measurable T ∧ (range T).Finite ∧ (∃ R : ℝ, ∀ y, R < ‖y‖ → T y = 0) ∧
      ∀ p ∈ gaussianSet V b (K : ℝ≥0∞), Integrable (fun y => ‖y - T y‖ ^ 2) p.meas ∧ ∫ y, ‖y - T y‖ ^ 2 ∂p.meas < δ ^ 2 := by sorry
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
open scoped ContDiff Nat Real
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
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
variable {ι : Type*} {L : Filter ι} {F G : ι → V → ℝ}
-- N149, l. 7536; N221, l. 10307
/-- every derivative tends to zero, uniformly in space -/
def SmallJets (L : Filter ι) (F : ι → V → W) : Prop := ∀ n : ℕ, ∀ δ > 0, ∀ᶠ i in L, ∀ x, JetLe n (F i) x δ
end SGF
end
section
open scoped ContDiff Nat Real
namespace SGF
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
variable [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛]
-- N139, l. 6370; N218, l. 10116
theorem contDiff_siteSum {S : Finset (Fin N × 𝓛)} {m : Fin N → ℝ} {z : Fin N × 𝓛 → V} {h : V → ℝ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (siteSum S m z h) := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {𝓛 : Submodule ℤ V} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] {κ : Type} [Fintype κ] [DecidableEq κ]
variable {ι : Type*} {L : Filter ι} {a : ι → ℝ} {ϑ δ : ℝ} {c : ι → V → ℂ} {S l : ι → ℝ}
variable {A : V →L[ℝ] V} {α : ℝ} {P : ι → V → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N141, l. 6560
/-- what the residual estimate gives for one array -/
def ResidualOK (A : V →L[ℝ] V) (α U : ℝ) (c κ Ψ ρ P : V → ℝ) (Q : V → ℝ) (l R a E : ℝ) : Prop :=
  (∃ m₀ e₁ e₂ S D δ, ResidualData 2 α c κ Ψ ρ Q l U m₀ e₁ e₂ S D R δ) ∧
    ∀ z, ‖z‖ ≤ R + 1 → JetLe 2 (fun z => factorRatio A c κ ρ z - 1 - l * P (a⁻¹ • z)) z E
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
open scoped ContDiff SchwartzMap
namespace SGF.Scaling
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N147, l. 7423; N148, l. 7461
/-- `P h(x) = E h(αx + √s g)` -/
def avg (α s : ℝ) (h : V → ℝ) (x : V) : ℝ := heat s h (α • x)
end SGF.Scaling
end
section
open scoped ContDiff
namespace SGF.Scaling
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {α s : ℝ} {f v w : V → ℝ}
-- N149, l. 7536
/-- **the cutoff in frequency**, l. 7567–7575 -/
theorem exists_factor_family (hs : 0 < s) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    ∃ U : ℕ → V → ℝ, (∀ n, ContDiff ℝ ∞ (U n)) ∧ (∃ c > 0, ∀ n x, c ≤ U n x) ∧ (∃ C, ∀ n x, U n x ≤ C) ∧
      (∀ n, ∀ c : ℝ, 0 < c → IsFactor fun y => U n (c • y)) ∧ SmallJets atTop (fun n x => U n x - Real.exp (w x)) ∧
      SmallJets atTop fun n x => Real.log (U n x) + Real.log (avg α s (U n) x) - (w x + Real.log (avg α s (fun y => Real.exp (w y)) x)) := by sorry
end SGF.Scaling
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- Lemma 5.11, l. 7405–7412
theorem self_localization {d : ℕ} (ε : Coeff) {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) (hα1 : α < 1)
    (h : ε.1 * lam = (1 - α ^ 2) / α) {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {p₀ : PTwo (E d)} (hp₀ : p₀.meas = (multivariateGaussian 0 (lam⁻¹ • 1)).tilted f) :
    ∃ (u v : ℕ → E d → ℝ) (b : ℕ → PTwo (E d)),
      (∀ j, IsFactor (u j) ∧ IsBackground ε (fun _ => lam) (fun _ => α) (u j) (b j) ∧ HasLogRatio (b j) p₀ (v j)) ∧
      ∀ k : ℕ, ∀ δ > 0, ∀ᶠ j in atTop, ∀ x, ‖iteratedFDeriv ℝ k (v j) x‖ ≤ δ := by sorry
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the logarithm of the quotient of the Laplace transforms of `β` and `σ` -/
def logQuot (β σ : Measure V) (t : V) : ℝ :=
  Real.log (laplace (fun _ => 1) β t) - Real.log (laplace (fun _ => 1) σ t)
variable {β σ : Measure V} [NeZero β] [NeZero σ] {b : ℝ} (hb : 0 < b) (hβ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) β) (hσ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) σ)
-- N136, l. 6176
include hb hβ hσ in
/-- the velocity is `ε ∇ log (F/G)` -/
theorem velocity_of_factors {ε : Coeff} {s p : PTwo V} (h1 : ∀ x, condMean ε s p x = tiltMean β ((ε.1)⁻¹ • x))
    (h2 : ∀ x, condMean ε s s x = tiltMean σ ((ε.1)⁻¹ • x)) (x : V) :
    velocity ε s p x = riesz (fderiv ℝ (logQuot β σ) ((ε.1)⁻¹ • x)) := by sorry
-- N136, l. 6176
include hb hβ hσ in
/-- strict critical points of the quotient at all sites give a strict equilibrium -/
theorem isStrictEquilibrium_of_factors {ε : Coeff} {s p : PTwo V}
    (h1 : ∀ x, condMean ε s p x = tiltMean β ((ε.1)⁻¹ • x)) (h2 : ∀ x, condMean ε s s x = tiltMean σ ((ε.1)⁻¹ • x))
    {n : ℕ} {z : Fin n → V} {a : Fin n → ℝ} (hz : Function.Injective z) (ha : ∀ i, 0 < a i)
    (hs : s.meas = ∑ i, ENNReal.ofReal (a i) • Measure.dirac (z i)) {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {T : E' →L[ℝ] V} {S : V → E'} (hS : ∀ x, T (S x) = x) {R : E' → ℝ}
    (hR : ∀ w, R w = Real.exp (logQuot β σ (T w))) {w : Fin n → E'} (hw : ∀ i, T (w i) = (ε.1)⁻¹ • z i)
    (hcrit : ∀ i, fderiv ℝ R (w i) = 0) {c : ℝ} (hc : 0 < c)
    (hneg : ∀ i v, iteratedFDeriv ℝ 2 R (w i) ![v, v] ≤ -c * ‖v‖ ^ 2) {C : ℝ} (hC : ∀ i, R (w i) ≤ C) :
    HasStrictEquilibrium ε p s := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N135, l. 6151
/-- the atomic factor -/
def atomic (c : Fin n → ℝ) (x : Fin n → V) : Measure V := ∑ i, ENNReal.ofReal (c i) • Measure.dirac (x i)
/-- the Laplace transform at `x/ε` -/
def lap (ε : Coeff) (μ : Measure V) (x : V) : ℝ := laplace (fun _ => 1) μ ((ε.1)⁻¹ • x)
/-- the normalising constant `Z` -/
def facZ (ε : Coeff) (c : Fin n → ℝ) (x : Fin n → V) : ℝ := ∑ i, c i * lap ε (atomic c x) (x i)
/-- the density `H` of the second law, without the constant -/
def facH (ε : Coeff) (β : Measure V) (c : Fin n → ℝ) (x : Fin n → V) (y : V) : ℝ :=
  ∑ i, c i * (lap ε (atomic c x) (x i) / lap ε β (x i) * Real.exp (⟪x i, y⟫ / ε.1))
variable {c : Fin n → ℝ} {x : Fin n → V}
variable {β : Measure V} [NeZero β] {b : ℝ}
section
variable {ε : Coeff} [Nonempty (Fin n)] (hc : ∀ i, 0 < c i) (hb : 0 < b) (hβ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) β)
-- N135, l. 6151
variable (ε) (x) in
include hc hb hβ in
/-- the two laws of the factors -/
theorem exists_factor_pair : ∃ s p : PTwo V,
      s.meas = ∑ i, ENNReal.ofReal (c i * (lap ε (atomic c x) (x i) / facZ ε c x)) • Measure.dirac (x i) ∧
      p.meas = β.withDensity (fun y => ENNReal.ofReal (facH ε β c x y / facZ ε c x)) ∧
      (∀ z, condMean ε s p z = tiltMean β ((ε.1)⁻¹ • z)) ∧
      ∀ z, condMean ε s s z = tiltMean (atomic c x) ((ε.1)⁻¹ • z) := by sorry
end
end
end SGF
end
section
open scoped ContDiff Nat Real
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the background density in the coordinate `w`, without the constant -/
def backDens (A : V →L[ℝ] V) (u : V → ℝ) (w : V) : ℝ := gauss w * Real.exp (‖A w‖ ^ 2 / 2) * (u w * heat 1 u (A w))
end
variable {d : ℕ} {ε : Coeff} {lam α : Fin d → ℝ}
/-- the map `(εA)^{1/2}` and its inverse -/
def rootMap (ε : Coeff) (α : Fin d → ℝ) : E d →L[ℝ] E d := diagMap fun i => √(ε.1 * α i)
section
variable (hα : ∀ i, 0 < α i ∧ α i < 1)
include hα
-- N137, l. 6219
theorem inner_rootMap (z w : E d) : ⟪rootMap ε α z, rootMap ε α w⟫ = ε.1 * ⟪diagMap α z, w⟫ := by sorry
-- N137, l. 6219
theorem quadratic_rootMap (hlam : ∀ i, ε.1 * lam i = (1 - α i ^ 2) / α i) (w : E d) :
    ⟪rootMap ε α w, (Matrix.diagonal lam).toEuclideanLin (rootMap ε α w)⟫ = ‖w‖ ^ 2 - ‖diagMap α w‖ ^ 2 := by sorry
-- N137, l. 6219
/-- the background law as an image -/
theorem exists_background_eq (hlam : ∀ i, ε.1 * lam i = (1 - α i ^ 2) / α i) {u : E d → ℝ} (hu0 : ∀ w, 0 < u w)
    (hu : Continuous u) (hH0 : ∀ w, 0 < heat 1 u w) (hH : Continuous (heat 1 u)) {b : PTwo (E d)}
    (hb : IsBackground ε lam α u b) : ∃ K > 0, b.meas =
      (volume.withDensity fun w => ENNReal.ofReal (K * backDens (diagMap α) u w)).map (rootMap ε α) := by sorry
end
end SGF
end
section
open scoped ContDiff
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- Proposition 5.5, l. 6236–6267
theorem background {d : ℕ} [NeZero d] (ε : Coeff) {lam α : Fin d → ℝ} (hα : ∀ i, 0 < α i ∧ α i < 1)
    (hlam : ∀ i, ε.1 * lam i = (1 - α i ^ 2) / α i) {u : E d → ℝ} (hu : IsFactor u) {b : PTwo (E d)}
    (hb : IsBackground ε lam α u b) (𝓛 : Submodule ℤ (E d)) [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛]
    {M n₀ : ℝ} {J : ℕ} (hcub : HasInterpolatedCubature 𝓛 M n₀ J False)
    (hrange : ∀ i, n₀ / α i ^ 2 < M) :
    ∃ (p s : ℝ → PTwo (E d)) (v : ℝ → E d → ℝ), (∀ᶠ a in 𝓝[>] 0, ¬ IsGaussian (p a).meas ∧
        HasAnalyticDensity (p a).meas ∧ HasStrictEquilibrium ε (p a) (s a) ∧ HasLogRatio (p a) b (v a)) ∧
      (∀ j : ℕ, ∀ δ > 0, ∀ᶠ a in 𝓝[>] 0, ∀ x, ‖iteratedFDeriv ℝ j (v a) x‖ ≤ δ) ∧
      Tendsto s (𝓝[>] 0) (𝓝 b) := by sorry
end
section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N144, l. 6882
/-- a full lattice of periods with an interpolated cubature of cutoff one and squared frequencies at most `r` -/
def UnitCubature (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (r : ℝ) : Prop :=
  ∃ 𝓛 : Submodule ℤ V, DiscreteTopology 𝓛 ∧ Submodule.span ℝ (𝓛 : Set V) = ⊤ ∧ ∃ J, HasInterpolatedCubature 𝓛 1 r J False
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
-- N144, l. 6882
/-- **dilation**, l. 6883: frequencies are divided by `√M`, periods and nodes multiplied by `√M`; `T` is an isometry -/
theorem unitCubature_of_dilation {𝓛 : Submodule ℤ V} [hd : DiscreteTopology 𝓛] (hs : Submodule.span ℝ (𝓛 : Set V) = ⊤)
    {M n₀ : ℝ} {J : ℕ} (hM : 0 < M) (h : HasInterpolatedCubature 𝓛 M n₀ J False) (T : V ≃ₗᵢ[ℝ] W) : UnitCubature W (n₀ / M) := by sorry
end
section
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
-- N144, l. 6882
/-- **products of cubatures**: with cutoff one in both blocks the larger ratio suffices -/
theorem UnitCubature.prod {r₁ r₂ r : ℝ} (h₁ : UnitCubature V r₁) (h₂ : UnitCubature W r₂) (hr₁ : r₁ ≤ r) (hr₂ : r₂ ≤ r) :
    UnitCubature (WithLp 2 (V × W)) r := by sorry
end
-- N144, l. 6882
theorem LatticeCubature.unitCubature {d : ℕ} {M n₀ : ℝ} (hM : 0 < M) (h : LatticeCubature d M n₀ False) : UnitCubature (E d) (n₀ / M) := by sorry
-- N144, l. 6882
theorem UnitCubature.add {m n : ℕ} {r : ℝ} (h₁ : UnitCubature (E m) r) (h₂ : UnitCubature (E n) r) : UnitCubature (E (m + n)) r := by sorry
-- N146, l. 7340
theorem unitCubature_four : UnitCubature (E 4) (7 / 8) := by sorry
-- N144, l. 6882
/-- **products**, l. 6896–6901: every `d ≥ 6` is a sum of threes and fours; with five, `11/12` suffices for `d ≥ 3` -/
theorem unitCubature_of_three_le {d : ℕ} (hd : 3 ≤ d) : UnitCubature (E d) (11 / 12) := by sorry
-- N146, l. 7340
theorem unitCubature_of_nine_le {d : ℕ} (hd : 9 ≤ d) : UnitCubature (E d) (3 / 4) := by sorry
-- N145, l. 7332
/-- l. 7336: cubature with `M = 2k+2` and interpolants with `n₀ = k+3`, in large dimension -/
theorem unitCubature_large {k : ℕ} (hk : 1 ≤ k) : ∀ᶠ d : ℕ in atTop, UnitCubature (E d) (((k : ℝ) + 3) / (2 * k + 2)) := by sorry
-- N146, l. 7340
/-- **the choice of the cubature**, l. 7340–7374: a function `D` of `a` alone such that in each of the admissible ranges at `a` there are a full lattice
and an interpolated cubature with `n₀/β² < M` for all `β` with `(1-β²)/β ≤ a` -/
theorem exists_admissible_cubature : ∃ D : ℝ → ℕ, ∀ (d : ℕ) (a : ℝ), (ExplicitRange d a ∨ (D a ≤ d ∧ a < 1 / √2)) →
    ∃ (𝓛 : Submodule ℤ (E d)) (_ : DiscreteTopology 𝓛) (_ : IsZLattice ℝ 𝓛) (M n₀ : ℝ) (J : ℕ), HasInterpolatedCubature 𝓛 M n₀ J False ∧
      ∀ β : ℝ, 0 < β → (1 - β ^ 2) / β ≤ a → n₀ / β ^ 2 < M := by sorry
end SGF
end
section
open Complex
namespace SGF
variable {d : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `ℂ^d` with the Euclidean norm -/
abbrev CE (d : ℕ) := EuclideanSpace ℂ (Fin d)
/-- a real point as a complex point -/
def toC (x : E d) : CE d := WithLp.toLp 2 fun i => (x i : ℂ)
end SGF
end
section
open scoped ContDiff Nat Real
namespace SGF
variable {d : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- a diagonal matrix at complex points -/
def scaleC (s : Fin d → ℝ) (z : CE d) : CE d := WithLp.toLp 2 fun i => (s i : ℂ) * z i
end SGF
end
section
open scoped ContDiff
namespace SGF
section
variable {d : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `w = D⁻¹ z` at complex points, for `D = diag √(ε α_i)` -/
def coordC (ε : Coeff) (α : Fin d → ℝ) (z : CE d) : CE d := WithLp.toLp 2 fun i => z i / ((√(ε.1 * α i) : ℝ) : ℂ)
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {p b : PTwo V} {m L δ : ℝ}
-- N143, l. 6632
/-- **uniformly small log ratios give `W₂` convergence** (domination) -/
theorem tendsto_of_logRatio {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {P : ι → PTwo V} {w : ι → V → ℝ} (hb : HasGaussianMoment b.meas)
    (h : ∀ᶠ i in l, HasLogRatio (P i) b (w i)) (hw : ∀ δ > 0, ∀ᶠ i in l, ∀ x, |w i x| ≤ δ) : Tendsto P l (𝓝 b) := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ps s : PTwo V} {m L : ℝ}
-- N150, l. 7580
theorem exists_fail_ball [Nontrivial V] (ε : Coeff) (hm : 0 < m) (hmL : m < L) (hps : ps ∈ targetClass ⊤ m L) (hS : HasStrictEquilibrium ε ps s)
    {ρ : ℝ} (hρ : 0 < ρ) {η : ℝ} (hη : 0 < η) (hη2 : η < 1 / 2) :
    ∃ (r₁ r₂ : ℝ) (φ : V → ℝ) (hs' C : ℝ) (J : Set Coeff), 0 < r₁ ∧ r₁ ≤ ρ ∧ 0 < r₂ ∧ r₂ ≤ ρ ∧ IsGoodBall (Metric.ball s r₂) ∧ IsCutoff φ ∧
      0 < hs' ∧ 0 < C ∧ IsOpen J ∧ ε ∈ J ∧
      ∀ p ∈ Metric.ball ps r₁ ∩ targetClass ⊤ m L, FailsOnBall J (dist s ps + 2 * ρ) (1 - η) (Metric.ball s r₂) φ hs' C p := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- Theorem 2.6, l. 1436–1459
theorem failure_near_gaussian : ∃ D : ℝ → ℕ, ∀ (d : ℕ) (ε : Coeff) (Λ : Matrix (Fin d) (Fin d) ℝ),
    Λ.PosDef → ∀ lam, IsGreatest (spectrum ℝ Λ) lam →
    (ExplicitRange d (ε.1 * lam) ∨ (D (ε.1 * lam) ≤ d ∧ ε.1 * lam < 1 / √2)) →
    ∃ (p q₀ : ℕ → PTwo (E d)) (v : ℕ → E d → ℝ), (∀ j, ¬ IsGaussian (p j).meas) ∧
      (∀ j, HasAnalyticDensity (p j).meas ∧ HasAnalyticDensity (q₀ j).meas) ∧
      (∀ j, ContDiff ℝ ∞ (v j) ∧ (p j).meas = (multivariateGaussian 0 Λ⁻¹).withDensity
        fun x => ENNReal.ofReal (Real.exp (v j x))) ∧
      (∀ k : ℕ, ∀ δ > 0, ∀ᶠ j in atTop, ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i (v j) x‖ ≤ δ) ∧
      Tendsto (fun j => dist (q₀ j) (p j)) atTop (𝓝 0) ∧
      ∀ j, ∃ φ : E d → ℝ, IsCutoff φ ∧
        (∀ q, IsFlow (fun _ => ε) (p j) q → q 0 = q₀ j → ∀ t ≥ 0, 1 / 2 ≤ gap φ (q t) (p j)) ∧
        ∃ hs > 0, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (ξ ζ : ℕ → Ω → E d), IsSampling P (q₀ j) (p j) ξ ζ →
          ∀ δ > 0, ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
            P {w | ¬ ∀ (h : ℕ → ℝ), (∀ i, 0 < h i ∧ h i ≤ hs) → ∀ k,
              1 / 2 ≤ gap φ (particleLaw ε h ξ ζ N M k w) (p j)} ≤ ENNReal.ofReal δ := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n : ℕ} {c : Fin n → ℝ} {x : Fin n → V} {β : Measure V} [NeZero β] {b : ℝ} {ε : Coeff} [Nonempty (Fin n)]
-- N135, l. 6151
/-- **l. 6171**: the logarithm of the sum grows at most linearly -/
theorem abs_log_sum_le (hc : ∀ i, 0 < c i) (hb : 0 < b) (hβ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) β) :
    ∃ C : ℝ, ∀ y, |Real.log (∑ j, c j * (lap ε (atomic c x) (x j) / facZ ε c x) * Real.exp (⟪x j, y⟫ / ε.1) / lap ε β (x j))| ≤ C * (1 + ‖y‖) := by sorry
end
end SGF
namespace SGF.Dense
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {m L : ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `U` lies in the class of l. 7667–7670, without the normalisation `U(0) = 0` -/
def IsClass (m L : ℝ) (U : V → ℝ) : Prop := ContDiff ℝ ∞ U ∧ HessianGE m U ∧ HessianLE L U
/-- `U'` is within `δ` of `U` on the ball of radius `R` through order `k` -/
def Near (R δ : ℝ) (k : ℕ) (U' U : V → ℝ) : Prop := ∀ i ≤ k, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ i U' x - iteratedFDeriv ℝ i U x‖ ≤ δ
/-- `s` is a strict finite equilibrium of a target of the class at distance less than `r`, l. 7638–7643 with `r/3` for `r` -/
def IsStrictPair (ε : Coeff) (m L r : ℝ) (p s : PTwo V) : Prop := p ∈ targetClass ⊤ m L ∧ HasStrictEquilibrium ε p s ∧ dist s p < r
end SGF.Dense
end
section
open SGF.Scaling
open scoped ContDiff
namespace SGF.Dense
variable {d : ℕ} {m L : ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N150, l. 7580
/-- **l. 7580–7588, 7623–7635**: every target of the class is approximated, locally with derivatives and in `W₂`, by analytic non-Gaussian targets of the class
with a strict finite equilibrium as close as we want -/
theorem approximation : ∃ D : ℝ → ℝ → ℕ, ∀ (d : ℕ) (ε : Coeff) (m L : ℝ), 0 < m → m < L →
    (ExplicitRange d (ε.1 * m) ∨ (D (ε.1 * m) (ε.1 * L) ≤ d ∧ ε.1 * m < 1 / √2)) →
    ∀ (U : E d → ℝ) (p : PTwo (E d)), IsClass m L U → HasPotential p U → ∀ (R δ : ℝ) (k : ℕ), 0 < δ →
      ∃ (p' s : PTwo (E d)) (U' : E d → ℝ), IsStrictPair ε m L δ p' s ∧ HasAnalyticDensity p'.meas ∧ ¬ IsGaussian p'.meas ∧ dist p' p < δ ∧
        IsClass m L U' ∧ HasPotential p' U' ∧ Near R δ k U' U := by sorry
end SGF.Dense
end
section
open scoped ContDiff
namespace SGF.Dense
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {m L lam : ℝ}
-- N150, l. 7580
/-- **l. 7637–7663**: the balls of the definition of `𝒪_r`, and `𝒪_r` is relatively open and contains every target with a strict pair -/
theorem exists_open_family [Nontrivial V] (hm : 0 < m) (hmL : m < L) {r : ℝ} (hr : 0 < r) {η : ℝ} (hη : 0 < η) (hη2 : η < 1 / 2) :
    ∃ ρ ρ' : PTwo V → PTwo V → ℝ, (∀ ps s, IsStrictPair ε m L (r / 3) ps s → 0 < ρ ps s ∧ ρ ps s < r / 3 ∧ 0 < ρ' ps s ∧ ρ' ps s < r / 3 ∧
      IsGoodBall (Metric.ball s (ρ' ps s)) ∧ ∃ (φ : V → ℝ) (hs C : ℝ) (J : Set Coeff), IsCutoff φ ∧ 0 < hs ∧ 0 < C ∧ IsOpen J ∧ ε ∈ J ∧
        ∀ p ∈ Metric.ball ps (ρ ps s) ∩ targetClass ⊤ m L, FailsOnBall J r (1 - η) (Metric.ball s (ρ' ps s)) φ hs C p) ∧
      ∃ O : Set (PTwo V), O = {p ∈ targetClass ⊤ m L | ∃ ps s, IsStrictPair ε m L (r / 3) ps s ∧ dist p ps < ρ ps s} ∧
        (∃ G, IsOpen G ∧ O = targetClass ⊤ m L ∩ G) ∧ ∀ ps s, IsStrictPair ε m L (r / 3) ps s → ps ∈ O := by sorry
end SGF.Dense
end
section
open SGF.Dense
open scoped ContDiff
namespace SGF.Strip
variable {d : ℕ} {ε : Coeff} {m L lam α : ℝ}
-- N154, l. 7869
/-- **l. 7870–7925**: one analytic target in the intersection of relatively open sets that contain the targets with a close strict finite equilibrium -/
theorem single_target (hm : 0 < m) (h1 : m < lam) (h2 : lam < L) (hα : 0 < α) (hα1 : α < 1) (h : ε.1 * lam = (1 - α ^ 2) / α)
    (𝓛 : Submodule ℤ (E d)) [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] [NeZero d] {M n₀ : ℝ} {J : ℕ} (hcub : HasInterpolatedCubature 𝓛 M n₀ J False) (hrange : n₀ / α ^ 2 < M)
    {O : ℕ → Set (PTwo (E d))} (hO : ∀ j, ∃ G, IsOpen G ∧ O j = targetClass ⊤ m L ∩ G) {r : ℕ → ℝ} (hr : ∀ j, 0 < r j)
    (hOs : ∀ j p s, p ∈ targetClass ⊤ m L → HasStrictEquilibrium ε p s → dist s p < r j → p ∈ O j) :
    ∃ p ∈ targetClass ⊤ m L, HasAnalyticDensity p.meas ∧ p ∈ ⋂ j, O j := by sorry
end SGF.Strip
end
section
open SGF.Scaling SGF.Dense SGF.Strip
open scoped ContDiff
namespace SGF.OneTarget
variable {d : ℕ} {ε : Coeff} {m L lam α s : ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the box `D_j(ϱ)` of l. 7708–7711 -/
def box (d : ℕ) (j ϱ : ℝ) : Set (CE d) := {z | (∀ i, |(z i).re| ≤ j) ∧ √(∑ i, (z i).im ^ 2) ≤ ϱ}
/-- `g` extends holomorphically past `K`, with extension `F` -/
def ExtendsPast (g : E d → ℝ) (K : Set (CE d)) (F : CE d → ℂ) : Prop := ∃ W, IsOpen W ∧ K ⊆ W ∧ DifferentiableOn ℂ F W ∧ ∀ x, toC x ∈ W → F (toC x) = (g x : ℝ)
/-- `g` is the positive density of `p` -/
def IsDens (p : PTwo (E d)) (g : E d → ℝ) : Prop := (∀ x, 0 < g x) ∧ p.meas = volume.withDensity fun x => ENNReal.ofReal (g x)
/-- `P_α h` at complex points, l. 7746–7750 -/
def avgC (α s : ℝ) (h : E d → ℝ) (z : CE d) : ℂ :=
  ((2 * Real.pi * s) ^ (-(d : ℝ) / 2) : ℝ) * ∫ y : E d, Complex.exp (-(∑ i, ((y i : ℂ) - α * z i) ^ 2) / (2 * s)) * (h y : ℂ)
-- N152, l. 7770
/-- **l. 7819–7822**: the conclusion of the subsection, for `p_cut ∝ γ_λ e^f` with `f` smooth of compact support -/
theorem complex_approximation (hm : 0 < m) (hlam : 0 < lam) (hα : 0 < α) (hα1 : α < 1) (h : ε.1 * lam = (1 - α ^ 2) / α) {f : E d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) {p : PTwo (E d)} {g : E d → ℝ} (hp : HasPotential p fun x => lam * ‖x‖ ^ 2 / 2 - f x) (hpm : IsStronglyLogConcave m p) (hg : IsDens p g)
    {j ϱ : ℝ} (hj : 0 ≤ j) (hϱ : 0 < ϱ) (hϱ1 : ϱ < min (1 / 8) (ε.1 * √m / 8)) {F : CE d → ℂ} (hF : ExtendsPast g (box d (j + 2) (2 * ϱ)) F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (u v gb : E d → ℝ) (b : PTwo (E d)) (Fb : CE d → ℂ), IsFactor u ∧ IsBackground ε (fun _ => lam) (fun _ => α) u b ∧ HasLogRatio b p v ∧
      (∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k v x‖ ≤ δ) ∧ dist b p ≤ δ ∧ IsDens b gb ∧ Differentiable ℂ Fb ∧ (∀ x, Fb (toC x) = (gb x : ℝ)) ∧
      ∀ z ∈ box d j ϱ, ‖Fb z - F z‖ ≤ δ := by sorry
-- N153, l. 7825
/-- **l. 7850–7853**: the denominator has no zeros on the boxes -/
theorem background_ne_zero (hm : 0 < m) (hα : 0 < α) (hα1 : α < 1) (h : ε.1 * lam = (1 - α ^ 2) / α) {u : E d → ℝ} (hu : IsFactor u) {b : PTwo (E d)}
    (hb : IsBackground ε (fun _ => lam) (fun _ => α) u b) (hbm : IsStronglyLogConcave m b) {ℋ : CE d → ℂ} (hℋ : Differentiable ℂ ℋ)
    (hu1 : ∀ w : E d, ℋ (toC w) = (heat 1 u w : ℝ)) {j ϱ : ℝ} (hϱ : ϱ < ε.1 * √m) {z : CE d} (hz : z ∈ box d j ϱ) :
    ℋ (scaleC (fun _ => α) (coordC ε (fun _ => α) z)) ≠ 0 := by sorry
-- N154, l. 7869
/-- **l. 7871–7894**: one step of the choice; the cubature is that of the range of `ελ` -/
theorem inductive_step (hm : 0 < m) (hα : 0 < α) (hα1 : α < 1) (h : ε.1 * lam = (1 - α ^ 2) / α) {μ : ℝ} (hμ : 0 < μ) (h1 : m + μ ≤ lam) (h2 : lam ≤ L - μ)
    (𝓛 : Submodule ℤ (E d)) [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] [NeZero d] {M n₀ : ℝ} {J : ℕ} (hcub : HasInterpolatedCubature 𝓛 M n₀ J False) (hrange : n₀ / α ^ 2 < M)
    {ϱ : ℝ} (hϱ : 0 < ϱ) (hϱ1 : ϱ < min (1 / 8) (ε.1 * √m / 8)) {j : ℝ} (hj : 0 ≤ j) {p : PTwo (E d)} {U g : E d → ℝ} {F : CE d → ℂ} (hp : HasPotential p U)
    (hU : IsClass (m + μ) (L - μ) U) (hg : IsDens p g) (hF : ExtendsPast g (box d (j + 2) (2 * ϱ)) F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (p' s : PTwo (E d)) (U' g' : E d → ℝ) (F' : CE d → ℂ), HasPotential p' U' ∧ IsClass (m + μ - δ) (L - μ + δ) U' ∧ HasAnalyticDensity p'.meas ∧
      HasStrictEquilibrium ε p' s ∧ dist s p' < δ ∧ IsDens p' g' ∧ ExtendsPast g' (box d (j + 3) (2 * ϱ)) F' ∧ (∀ z ∈ box d j ϱ, ‖F' z - F z‖ < δ) ∧ dist p' p < δ := by sorry
-- N154, l. 7869
/-- **l. 7902–7923**: the limit law has a positive analytic density in the class -/
theorem limit_density (hm : 0 < m) {ϱ : ℝ} (hϱ : 0 < ϱ) {pj : ℕ → PTwo (E d)} {ν : PTwo (E d)} (hν : Tendsto pj atTop (𝓝 ν)) {Uj gj : ℕ → E d → ℝ} {Fj : ℕ → CE d → ℂ}
    (hU : ∀ j, IsClass m L (Uj j) ∧ HasPotential (pj j) (Uj j)) (hg : ∀ j, IsDens (pj j) (gj j)) (hF : ∀ j : ℕ, ExtendsPast (gj j) (box d (j + 1) ϱ) (Fj j))
    (h : ∀ j : ℕ, ∀ z ∈ box d (j + 1) ϱ, ‖Fj (j + 1) z - Fj j z‖ ≤ (1 / 2) ^ (j + 1)) : ν ∈ targetClass ⊤ m L ∧ HasAnalyticDensity ν.meas := by sorry
end SGF.OneTarget
end
section
open scoped ContDiff
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- Theorem 2.7, l. 1475–1506
theorem generic_failure : ∃ D : ℝ → ℝ → ℕ, ∀ (d : ℕ) (ε : Coeff) (m L : ℝ), 0 < m → m < L →
    (ExplicitRange d (ε.1 * m) ∨ (D (ε.1 * m) (ε.1 * L) ≤ d ∧ ε.1 * m < 1 / √2)) →
    (∀ η : ℝ, 0 < η → η < 1 / 2 → ∃ O : ℝ → Set (PTwo (E d)),
      (∀ r > 0, IsRelOpenDense (targetClass ⊤ m L) (O r) ∧
        (∀ p ∈ O r, ∃ (𝒰 B : Set (PTwo (E d))) (φ : E d → ℝ) (hs C : ℝ) (J : Set Coeff),
          IsOpen 𝒰 ∧ p ∈ 𝒰 ∧ IsGoodBall B ∧ IsCutoff φ ∧ 0 < hs ∧ 0 < C ∧ IsOpen J ∧ ε ∈ J ∧
          ∀ p' ∈ 𝒰 ∩ targetClass ⊤ m L, FailsOnBall J r (1 - η) B φ hs C p') ∧
        targetClass ⊤ m L ⊆ closure {p ∈ O r | HasAnalyticDensity p.meas} ∧
        LocallySmoothlyDense m L (O r)) ∧
      targetClass ⊤ m L ⊆ closure (⋂ j : ℕ, O (1 / (j + 1)))) ∧
    (∃ Z : Set (PTwo (E d)), IsGδ Z ∧ targetClass ⊤ m L ⊆ closure (targetClass ⊤ m L ∩ Z) ∧
      ∀ p ∈ targetClass ⊤ m L ∩ Z, ¬ LocallyConverges ε p) ∧
    ∃ p ∈ targetClass ⊤ m L, HasAnalyticDensity p.meas ∧ ∀ r > 0,
      ∃ (B : Set (PTwo (E d))) (φ : E d → ℝ) (hs C : ℝ), IsGoodBall B ∧ IsCutoff φ ∧ 0 < hs ∧ 0 < C ∧
        FailsOnBall {ε} r (1 / 2) B φ hs C p := by sorry
end SGF
end
section
open SGF.Dense
open scoped ContDiff
namespace SGF.OneTarget
-- N003, l. 453; N155, l. 7940
/-- **the assertion of the introduction, l. 442–463, and of l. 7940–8000**: for one analytic target and every `r > 0` there is a good ball on which the flow and the
particles fail with gap `3/4`; its flows stay within `r` of `p` and away from `p`, their total variation tends to one and their relative entropy grows at least
linearly; one of them starts from an analytic density comparable to `p`, and its relative entropy grows at most linearly -/
theorem concentration_near_target : ∃ D : ℝ → ℝ → ℕ, ∀ (d : ℕ) (ε : Coeff) (m L : ℝ), 0 < m → m < L →
    (ExplicitRange d (ε.1 * m) ∨ (D (ε.1 * m) (ε.1 * L) ≤ d ∧ ε.1 * m < 1 / √2)) →
    ∃ p ∈ targetClass ⊤ m L, HasAnalyticDensity p.meas ∧ ∀ r > 0, ∃ (B : Set (PTwo (E d))) (φ : E d → ℝ) (hs C₁ : ℝ),
      IsGoodBall B ∧ IsCutoff φ ∧ 0 < hs ∧ 0 < C₁ ∧ FailsOnBall {ε} r (3 / 4) B φ hs C₁ p ∧
      (∃ (c₀ r' c C : ℝ), 0 < c₀ ∧ r' < r ∧ 0 < c ∧ ∀ q : ℝ → PTwo (E d), IsFlow (fun _ => ε) p q → q 0 ∈ B →
        (∀ t ≥ 0, c₀ ≤ dist (q t) p ∧ dist (q t) p ≤ r' ∧ ENNReal.ofReal (c * t - C) ≤ InformationTheory.klDiv (q t).meas p.meas) ∧
        Tendsto (fun t => ⨆ A : {A : Set (E d) // MeasurableSet A}, |(q t).meas.real A.1 - p.meas.real A.1|) atTop (𝓝 1)) ∧
      ∃ q : ℝ → PTwo (E d), IsFlow (fun _ => ε) p q ∧ q 0 ∈ B ∧ HasAnalyticDensity (q 0).meas ∧
        (∃ (δ K : ℝ) (ρ : E d → ℝ), 0 < δ ∧ Measurable ρ ∧ (∀ x, δ ≤ ρ x ∧ ρ x ≤ K) ∧ (q 0).meas = p.meas.withDensity fun x => ENNReal.ofReal (ρ x)) ∧
        ∃ C : ℝ, ∀ t ≥ 0, InformationTheory.klDiv (q t).meas p.meas ≠ ⊤ ∧ (InformationTheory.klDiv (q t).meas p.meas).toReal ≤ d * t + C := by sorry
end SGF.OneTarget
end
section
open scoped ContDiff
namespace SGF
section
variable {d : ℕ} {ε : Coeff} {lam α : Fin d → ℝ}
namespace TwoFactor
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `diag (a_i)` on `ℝ^d` -/
def dg {d : ℕ} (a : Fin d → ℝ) (x : E d) : E d := WithLp.toLp 2 fun i => a i * x i
-- N137, l. 6219
/-- **(eq:background)**, l. 6217–6224: the background density exists, with the normalising integral `Z_u` -/
theorem exists_background (hα : ∀ i, 0 < α i ∧ α i < 1) (hlam : ∀ i, ε.1 * lam i = (1 - α i ^ 2) / α i) {u : E d → ℝ} (hu : IsFactor u) :
    ∃ b : PTwo (E d), IsBackground ε lam α u b ∧ ∃ Z : ℝ, 0 < Z ∧ b.meas = (volume : Measure (E d)).withDensity fun y =>
      ENNReal.ofReal (Z⁻¹ * (√(∏ i, lam i / (2 * Real.pi)) * Real.exp (-⟪y, dg lam y⟫ / 2)) *
        (u (dg (fun i => (√(ε.1 * α i))⁻¹) y) * heat 1 u (dg α (dg (fun i => (√(ε.1 * α i))⁻¹) y)))) := by sorry
end TwoFactor
end
namespace TwoFactor
variable {d : ℕ} {ε : Coeff} {lam α : Fin d → ℝ}
-- N137, l. 6219
/-- **l. 6223–6228**: the common Laplace transform of the two factors `D_#(g u dw)` at `Dz`, and `b_u` is the law of (eq:density-inverse) for them -/
theorem background_from_factors (hα : ∀ i, 0 < α i ∧ α i < 1) (hlam : ∀ i, ε.1 * lam i = (1 - α i ^ 2) / α i) {u : E d → ℝ} (hu : IsFactor u)
    {b : PTwo (E d)} (hb : IsBackground ε lam α u b) {μ : Measure (E d)}
    (hμ : μ = ((stdGaussian (E d)).withDensity fun w => ENNReal.ofReal (u w)).map (dg fun i => √(ε.1 * α i))) :
    (∀ z, ∫ y, Real.exp (⟪dg (fun i => √(ε.1 * α i)) z, y⟫ / ε.1) ∂μ = Real.exp (‖dg α z‖ ^ 2 / 2) * heat 1 u (dg α z)) ∧
      ∃ Z : ℝ, Z = ∫ x, ∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂μ ∂μ ∧ 0 < Z ∧
        b.meas = μ.withDensity fun x => ENNReal.ofReal ((∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂μ) / Z) := by sorry
end TwoFactor
end SGF
end
section
open InformationTheory
open scoped ContDiff
namespace SGF.TwoFactor
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- N413, l. 6281–6292
/-- the derivative bounds of a trigonometric polynomial used in l. 6287–6288 -/
theorem trigPoly_third {𝓛 : Submodule ℤ V} {n₀ S : ℝ} {P : V → ℝ} (hP : IsTrigPoly 𝓛 n₀ S P) (hn : 0 ≤ n₀) (y : V) :
    ‖gradient (Laplacian.laplacian P) y‖ ≤ n₀ ^ (3 / 2 : ℝ) * S := by sorry
-- N412, l. 6275–6281
/-- **l. 6275–6281**: a cubature with `n₀ < M` integrates `ΔP` exactly, so the Hessian is not negative definite at all nodes -/
theorem cubature_laplacian {𝓛 : Submodule ℤ V} {M n₀ S : ℝ} {N : ℕ} {w : Fin N → V} {om : Fin N → ℝ} (h : IsCubature 𝓛 M w om) (hM : n₀ < M)
    {P : V → ℝ} (hP : IsTrigPoly 𝓛 n₀ S P) :
    ∑ i, om i * Laplacian.laplacian P (w i) = 0 ∧
      (0 < Module.finrank ℝ V → ¬ ∀ i, ∀ v : V, v ≠ 0 → iteratedFDeriv ℝ 2 P (w i) ![v, v] < 0) := by sorry
-- N413, l. 6281–6292
/-- **l. 6283–6289**: the four members of the chain -/
theorem coefficient_growth {𝓛 : Submodule ℤ V} {M n₀ S c C t : ℝ} {N : ℕ} {w w' : Fin N → V} {om : Fin N → ℝ} (h : IsCubature 𝓛 M w om) (hM : n₀ < M)
    (hn : 0 ≤ n₀) {P : V → ℝ} (hP : IsTrigPoly 𝓛 n₀ S P) (hw : ∀ i, ‖w' i - w i‖ ≤ C * t)
    (hneg : ∀ i v, iteratedFDeriv ℝ 2 P (w' i) ![v, v] ≤ -c * ‖v‖ ^ 2) :
    Module.finrank ℝ V * c ≤ -∑ i, om i * Laplacian.laplacian P (w' i) ∧
      -∑ i, om i * Laplacian.laplacian P (w' i) =
        ∑ i, om i * (Laplacian.laplacian P (w i) - Laplacian.laplacian P (w' i)) ∧
      ∑ i, om i * (Laplacian.laplacian P (w i) - Laplacian.laplacian P (w' i)) ≤
        C * t * ⨆ y, ‖gradient (Laplacian.laplacian P) y‖ ∧
      C * t * ⨆ y, ‖gradient (Laplacian.laplacian P) y‖ ≤ C * t * (n₀ ^ (3 / 2 : ℝ) * S) := by sorry
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- a cubature with cutoff `M` and, for all small `t > 0`, interpolants as in Proposition 5.5 whose coefficient sums lie between `c₁/t` and `C/t` -/
def HasSharpInterpolants (𝓛 : Submodule ℤ V) (M n₀ : ℝ) (Z : Prop) : Prop :=
  ∃ (N : ℕ) (w : Fin N → V) (om : Fin N → ℝ), IsCubature 𝓛 M w om ∧ ∃ c C c₁ : ℝ, 0 < c ∧ 0 < C ∧ 0 < c₁ ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ (w' : Fin N → V) (P : V → ℝ), IsTrigPoly 𝓛 n₀ (C * t⁻¹) P ∧ (∀ S : ℝ, IsTrigPoly 𝓛 n₀ S P → c₁ * t⁻¹ ≤ S) ∧
      ∀ i, ‖w' i - w i‖ ≤ C * t ∧ (Z → P (w' i) = 0) ∧ gradient P (w' i) = 0 ∧
        ∀ v, iteratedFDeriv ℝ 2 P (w' i) ![v, v] ≤ -c * ‖v‖ ^ 2
-- N413, l. 6281–6292
/-- **l. 6281–6291**: for given displacements `C t` and a given Hessian bound `c` the coefficient sum of every interpolant is at least `c₁/t`, with
one constant `c₁` for all `t` and all interpolants -/
theorem coefficient_lower {𝓛 : Submodule ℤ V} {M n₀ c C : ℝ} {N : ℕ} {w : Fin N → V} {om : Fin N → ℝ} (h : IsCubature 𝓛 M w om) (hM : n₀ < M)
    (hn : 0 ≤ n₀) (hd : 0 < Module.finrank ℝ V) (hc : 0 < c) (hC : 0 < C) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ t : ℝ, 0 < t → ∀ (w' : Fin N → V) (P : V → ℝ), (∀ i, ‖w' i - w i‖ ≤ C * t) →
      (∀ i v, iteratedFDeriv ℝ 2 P (w' i) ![v, v] ≤ -c * ‖v‖ ^ 2) → ∀ S : ℝ, IsTrigPoly 𝓛 n₀ S P → c₁ * t⁻¹ ≤ S := by sorry
-- N413, l. 6281–6292
/-- **l. 6291–6292**: the constructions of Lemmas 5.6 (`d = 3, 4`), 5.7 (`d = 5`) and 5.8 (`d ≥ 9`) attain the order `1/t` -/
theorem order_attained :
    (∃ 𝓛 : Submodule ℤ (E 3), DiscreteTopology 𝓛 ∧ Submodule.span ℝ (𝓛 : Set (E 3)) = ⊤ ∧ HasSharpInterpolants 𝓛 (3 / 4) (11 / 12 * (3 / 4)) False) ∧
    (∃ 𝓛 : Submodule ℤ (E 4), DiscreteTopology 𝓛 ∧ Submodule.span ℝ (𝓛 : Set (E 4)) = ⊤ ∧ HasSharpInterpolants 𝓛 (4 / 5) (7 / 8 * (4 / 5)) False) ∧
    (∃ 𝓛 : Submodule ℤ (E 5), DiscreteTopology 𝓛 ∧ Submodule.span ℝ (𝓛 : Set (E 5)) = ⊤ ∧ HasSharpInterpolants 𝓛 (3 / 4) (11 / 16) False) ∧
    ∀ d : ℕ, 9 ≤ d → HasSharpInterpolants (standardPeriods d) 8 6 True := by sorry
end SGF.TwoFactor
end
section
open scoped ContDiff
namespace SGF.Arr
variable {d : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the standard Gaussian density `g` -/
def g (x : E d) : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)
/-- a smooth real radial symbol, one for `|ξ| ≤ s` and zero for `|ξ| ≥ s'` -/
structure IsSymbol (φ : E d → ℝ) (s s' : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  radial : ∀ ξ ξ' : E d, ‖ξ‖ = ‖ξ'‖ → φ ξ = φ ξ'
  one : ∀ ξ, ‖ξ‖ ≤ s → φ ξ = 1
  zero : ∀ ξ, s' ≤ ‖ξ‖ → φ ξ = 0
/-- the convolution kernel of the multiplier with symbol `φ(aξ)` -/
def ker (φ : E d → ℝ) (a : ℝ) (x : E d) : ℝ := (2 * Real.pi) ^ (-(d : ℝ)) * ∫ ξ : E d, φ (a • ξ) * Real.cos ⟪ξ, x⟫
end SGF.Arr
end
namespace SGF.Arr
variable {d : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `Φ` is the entire extension of `f`; it is unique -/
def IsEntireExt (f : E d → ℝ) (Φ : CE d → ℂ) : Prop := Differentiable ℂ Φ ∧ ∀ x : E d, Φ (toC x) = ((f x : ℝ) : ℂ)
-- N153, l. 7825
/-- **l. 7848–7849**: the common limit at `Aw`, `w = D⁻¹y`, is `P_α ũ(y)` with `ũ(y) = u(D⁻¹y)`; here `A = αI` and `D = (εα)^{1/2}I`. That it has no zeros
on the boxes is the `background_ne_zero` -/
theorem limit_is_average {ε : Coeff} {α : ℝ} (hα : 0 < α) {u : E d → ℝ} (hu : IsFactor u) {ℋ : CE d → ℂ} (hℋ : IsEntireExt (heat 1 u) ℋ) (y : CE d) :
    ℋ (scaleC (fun _ => α) (coordC ε (fun _ => α) y)) = OneTarget.avgC α (α * ε.1) (fun x => u ((√(ε.1 * α))⁻¹ • x)) y := by sorry
end SGF.Arr
section
open scoped ContDiff
namespace SGF.Arr
variable {d N : ℕ}
-- N138, l. 6368
/-- **l. 6382–6385**: the kernel of `T_a` -/
theorem kernel_bound {s s' : ℝ} {φ : E d → ℝ} (hφ : IsSymbol φ s s') (j : ℕ) : ∃ C : ℝ, ∀ a : ℝ, 0 < a → ∀ x : E d,
    ‖iteratedFDeriv ℝ (j + 1) (ker φ a) x‖ ≤ C * a⁻¹ ^ (d + j + 1) * (1 + ‖x‖ / a)⁻¹ ^ (d + 1) := by sorry
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N143, l. 6632
/-- **l. 6682–6683**: by (trace) a strict finite equilibrium has the larger total variance; no Gaussian assumption is needed for this half -/
theorem totalVar_lt_of_strict [NeZero d] {ε : Coeff} {p s : PTwo (E d)} (hp : HasGaussianMoment p.meas) (h : HasStrictEquilibrium ε p s) :
    totalVar p < totalVar s := by sorry
end SGF.Arr
end

end

end
