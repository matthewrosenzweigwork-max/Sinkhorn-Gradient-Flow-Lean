module

public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Stability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry
public import Mathlib
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic

/-!
# Lyapunov stability and failure of convergence for the Sinkhorn gradient flow, part 1 of 7

Statements from M. Rosenzweig, *Convergence and nonconvergence of the Wasserstein gradient flow of the Sinkhorn
divergence*, manuscript dated December 26, 2026. Theorem 2.5: Every target with Hessian bounds is Lyapunov stable for
the flow; the linearization is compact, self-adjoint and nonpositive with trivial kernel, and its semigroup tends to
zero strongly while its norm stays one.

It also states 83 further claims of the text, the proofs and the appendices (l. 416 to 7825 of the manuscript), for
example: fixed analytic target: total variation tends to 1 and ct-C <= KL(q_t|p) <= dt+C; comparable variances:
hypothesis (s2:matched), and the hypotheses of (s2:open); grad P, H -> P f_H and H -> grad P f_H are Hilbert-Schmidt;
the linearised operator is compact; relative neighbourhoods in C_{m,L} have a common Gaussian moment; choice of k
with (k+3)/alpha_-^2 < 2k+2 in large dimension.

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
end SGF
end
section
open scoped Nat
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {μ : Measure V}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the mean of the exponential tilt of `μ` with parameter `t` -/
def tiltMean (μ : Measure V) (t : V) : V := ∫ y, y ∂(μ.tilted fun y => ⟪t, y⟫)
end SGF
end
section
open scoped ContDiff
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- closure in `L²(p)` of gradients of test functions -/
def gradientSpace (p : PTwo V) : Submodule ℝ (Lp V 2 p.meas) :=
  (Submodule.span ℝ {H : Lp V 2 p.meas | ∃ φ : V → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
    H =ᵐ[p.meas] gradient φ}).topologicalClosure
/-- `𝒢_p` as a Hilbert space -/
def GradientFields (p : PTwo V) : Type := gradientSpace p
instance (p : PTwo V) : NormedAddCommGroup (GradientFields p) :=
  inferInstanceAs (NormedAddCommGroup (gradientSpace p))
instance (p : PTwo V) : InnerProductSpace ℝ (GradientFields p) :=
  inferInstanceAs (InnerProductSpace ℝ (gradientSpace p))
/-- the underlying `L²` field -/
def GradientFields.toLp {p : PTwo V} (H : GradientFields p) : Lp V 2 p.meas := H.1
/-- the conditional expectation operator of the self plan, on functions -/
def rowAverage (ε : Coeff) (p : PTwo V) (g : V → ℝ) (u : V → ℝ) (x : V) : ℝ :=
  ∫ y, u y ∂(rowLaw ε p g x)
-- N027, l. 1423; N031, l. 2027
/-- the first three rows of (s2:ranges) at `a = ε m` -/
def ExplicitRange (d : ℕ) (a : ℝ) : Prop :=
  (3 ≤ d ∧ a < 1 / √132) ∨ ((d = 4 ∨ d = 8) ∧ a < 1 / √56) ∨ (9 ≤ d ∧ a < 1 / √12)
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
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p q s ν : PTwo V} {m : ℝ}
-- N028, l. 1599
/-- **every stationary measure different from the target is singular** (line 1599) -/
theorem IsStationary.mutuallySingular (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hs : IsStationary ε s p)
    (hne : s ≠ p) : s.meas ⟂ₘ volume := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q ν : PTwo V} {f g : V → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `F(x) = ε log ∫ e^{(x·y - g(y))/ε} dν(y)` -/
def rowPotential (ε : Coeff) (ν : PTwo V) (g : V → ℝ) (x : V) : ℝ :=
  ε.1 * Real.log (∫ y, Real.exp ((⟪x, y⟫ - g y) / ε.1) ∂ν.meas)
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `|∫ φ dq - ∫ φ dq̃| ≤ δ` for all `φ` bounded by one and `1`-Lipschitz -/
def IsWeaklyClose (q r : PTwo V) (δ : ℝ) : Prop :=
  ∀ φ : V → ℝ, (∀ x, |φ x| ≤ 1) → LipschitzWith 1 φ → |∫ x, φ x ∂q.meas - ∫ x, φ x ∂r.meas| ≤ δ
-- N133, l. 5791
/-- (strict-error) -/
theorem exists_uniform_velocity_close (ε : Coeff) {p : PTwo V} (hp : HasGaussianMoment p.meas) (R : ℝ) {lam : ℝ} (hl : 0 < lam)
    (K : ℝ≥0) {e : ℝ} (he : 0 < e) :
    ∃ δ > 0, ∀ (ε' : Coeff) (p' q r : PTwo V), |ε'.1 - ε.1| ≤ δ → dist p' p ≤ δ →
      ∫⁻ y, ENNReal.ofReal (Real.exp (lam * ‖y‖ ^ 2)) ∂p'.meas ≤ K → r.meas (Metric.closedBall 0 R)ᶜ = 0 →
      IsWeaklyClose q r δ → ∀ x ∈ Metric.closedBall (0 : V) R,
        ‖velocity ε' q p' x - velocity ε r p x‖ ≤ e ∧
        ‖fderiv ℝ (velocity ε' q p') x - fderiv ℝ (velocity ε r p) x‖ ≤ e := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m L : ℝ} {p : PTwo V}
-- N134, l. 5956
/-- a Gaussian moment bounded uniformly in the class near a given law -/
theorem exists_uniform_gaussianMoment (hm : 0 < m) (ps : PTwo V) (L : ℝ) :
    ∃ W, IsOpen W ∧ ps ∈ W ∧ ∃ b > 0, ∃ K : ℝ≥0, ∀ p ∈ W ∩ targetClass ⊤ m L,
      ∫⁻ y, ENNReal.ofReal (Real.exp (b * ‖y‖ ^ 2)) ∂p.meas ≤ K := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m : ℝ} {p s : PTwo V} {ε : Coeff}
-- N028, l. 1599
/-- **a flow from a law of unbounded support does not converge to a law of bounded support** -/
theorem IsFlow.not_tendsto_of_unbounded (hm : 0 < m) (hp : IsStronglyLogConcave m p) {q : ℝ → PTwo V} (hq : IsFlow (fun _ => ε) p q)
    (h0 : ∀ R : ℝ, 0 < (q 0).meas (Metric.closedBall 0 R)ᶜ) {Rs : ℝ} (hs : ∀ᵐ y ∂s.meas, ‖y‖ ≤ Rs) : ¬ Tendsto q atTop (𝓝 s) := by sorry
end
end SGF
end
section
open InformationTheory
open scoped ContDiff
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p q s : PTwo V}
-- l. 5564–5615, 5871–5919, 6007–6048
/-- l. 5590–5595: the entropies of the rows of a coupling with respect to the rows built from `g`; here `g = -ε log v`,
`rowPotential ε p g = ε log F_*` -/
theorem row_entropy_identity {π : Measure (V × V)} [IsFiniteMeasure π] (hπ : IsCoupling π q.meas p.meas) {g : V → ℝ} (hg : Measurable g)
    (ig : Integrable g p.meas) (hR : ∀ x, Integrable (fun y => Real.exp ((⟪x, y⟫ - g y) / ε.1)) p.meas)
    (iF : Integrable (rowPotential ε p g) q.meas) :
    (∫⁻ x, klDiv (π.condKernel x) (rowLaw ε p g x) ∂q.meas = ⊤ ↔ klDiv π (q.meas.prod p.meas) = ⊤) ∧
    (klDiv π (q.meas.prod p.meas) ≠ ⊤ →
      ε.1 * (∫⁻ x, klDiv (π.condKernel x) (rowLaw ε p g x) ∂q.meas).toReal =
        ε.1 * (klDiv π (q.meas.prod p.meas)).toReal - ∫ z, ⟪z.1, z.2⟫ ∂π + ∫ x, rowPotential ε p g x ∂q.meas +
          ∫ y, g y ∂p.meas) := by sorry
-- l. 5564–5615, 5871–5919, 6007–6048
/-- l. 5605–5608: comparison of the self potentials, with the middle term -/
theorem self_potential_comparison {φ f : V → ℝ} (hφ : IsDualPair ε q q φ φ) (hf : IsDualPair ε s s f f)
    (iF : Integrable (rowPotential ε s f) q.meas) :
    ∫ x, (rowPotential ε s f x - φ x) / ε.1 ∂q.meas ≤
      Real.log (∫ z, Real.exp ((⟪z.1, z.2⟫ - φ z.1 - f z.2) / ε.1) ∂(q.meas.prod s.meas)) ∧
    Real.log (∫ z, Real.exp ((⟪z.1, z.2⟫ - φ z.1 - f z.2) / ε.1) ∂(q.meas.prod s.meas)) ≤ 0 := by sorry
-- l. 5564–5615, 5871–5919, 6007–6048
/-- l. 5611–5615: the kernel is positive definite; the square of the tensor norm is written in coordinates -/
theorem exp_kernel_quadratic_form {d : ℕ} (ε : Coeff) {N : ℕ} (c : Fin N → ℝ) (x : Fin N → E d) :
    HasSum (fun j : ℕ => 1 / ((j.factorial : ℝ) * ε.1 ^ j) * ∑ k : Fin j → Fin d, (∑ i, c i * ∏ l, x i (k l)) ^ 2)
      (∑ i, ∑ i', c i * c i' * Real.exp (⟪x i, x i'⟫ / ε.1)) := by sorry
end SGF
end
section
open TopologicalSpace InformationTheory
open scoped ContDiff
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- l. 5564–5615, 5871–5919, 6007–6048
/-- (eq:strict-error), l. 5791, with the probability of `X ≠ A` -/
theorem exists_velocity_close (ε : Coeff) {p : PTwo V} (hp : HasGaussianMoment p.meas) (R : ℝ) {b : ℝ} (hb : 0 < b) (K : ℝ≥0)
    {e : ℝ} (he : 0 < e) : ∃ δ > 0, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X A : Lp V 2 P)
      (ε' : Coeff) (p' : PTwo V), (∀ᵐ w ∂P, ‖A w‖ ≤ R) → ∫⁻ y, ENNReal.ofReal (Real.exp (b * ‖y‖ ^ 2)) ∂p'.meas ≤ K →
      P.real {w | X w ≠ A w} + dist p' p + |ε'.1 - ε.1| ≤ δ → ∀ x ∈ Metric.closedBall (0 : V) R,
        ‖velocity ε' (lawOf X) p' x - velocity ε (lawOf A) p x‖ ≤ e ∧
        ‖fderiv ℝ (velocity ε' (lawOf X) p') x - fderiv ℝ (velocity ε (lawOf A) p) x‖ ≤ e := by sorry
-- l. 5564–5615, 5871–5919, 6007–6048
/-- l. 5871–5873 -/
theorem dist_gaussian_smoothing_le {s q : PTwo V} {σ : ℝ} (hσ : 0 ≤ σ) (hq : q.meas = s.meas ∗ (stdGaussian V).map (σ • ·)) :
    dist q s ≤ σ * √(Module.finrank ℝ V) := by sorry
-- l. 5564–5615, 5871–5919, 6007–6048
/-- l. 5903–5908: rounding to a finite set -/
theorem dist_le_of_finite_range {T : V → V} (hT : Measurable T) {Z : Finset V} (hZ : ∀ y, T y ∈ Z) (q p : PTwo V) :
    dist q p ≤ √(∫ y, ‖y - T y‖ ^ 2 ∂q.meas) +
      Metric.diam (Z : Set V) * √(1 / 2 * ∑ z ∈ Z, |(q.meas.map T).real {z} - (p.meas.map T).real {z}|) +
      √(∫ y, ‖y - T y‖ ^ 2 ∂p.meas) := by sorry
-- l. 5564–5615, 5871–5919, 6007–6048
/-- l. 5918–5919: the fourth moment of an average -/
theorem integral_average_pow_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    {m₂ m₄ : ℝ} (hi : iIndepFun X P) (h4 : ∀ i, MemLp (X i) 4 P) (h0 : ∀ i, ∫ w, X i w ∂P = 0)
    (h2 : ∀ i, ∫ w, X i w ^ 2 ∂P = m₂) (hM : ∀ i, ∫ w, X i w ^ 4 ∂P = m₄) (N : ℕ) :
    ∫ w, ((N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, X i w) ^ 4 ∂P = (N * m₄ + 3 * N * (N - 1) * m₂ ^ 2) / N ^ 4 := by sorry
end SGF
end
section
open InformationTheory
open scoped ContDiff
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m L : ℝ} {p ps : PTwo V} {U : V → ℝ}
-- N134, l. 5956
/-- **N134, l. 5959–5973, the displays of the passage in one theorem.** For `p` with density proportional to `e^{-U}`,
`mI ≤ D²U ≤ LI`, in the `W₂` ball of radius one about `p_*`: the minimiser `x_*` of `U`, `m E|Y - x_*|² ≤ E[(Y - x_*)·∇U(Y)] = d`,
`|x_*| ≤ R_*`, the lower bound of the normalizer, the bound of the density, and `E e^{4λ|Y|²} ≤ (2L/m)^{d/2} e^{m R_*²/4}` with
`λ = m/32` -/
theorem uniform_moment_bounds (hm : 0 < m) (hmL : m ≤ L) (ps : PTwo V) {R : ℝ}
    (hR : R = ‖∫ y, y ∂ps.meas‖ + 1 + √(Module.finrank ℝ V / m)) (hd : dist p ps ≤ 1) (hU : ContDiff ℝ 2 U)
    (h1 : HessianGE m U) (h2 : HessianLE L U) (hp : HasPotential p U) :
    ∃ xs : V, IsMinOn U univ xs ∧ (∀ x, IsMinOn U univ x → x = xs) ∧
      Integrable (fun y => ‖y - xs‖ ^ 2) p.meas ∧ Integrable (fun y => ⟪y - xs, gradient U y⟫) p.meas ∧
      m * ∫ y, ‖y - xs‖ ^ 2 ∂p.meas ≤ ∫ y, ⟪y - xs, gradient U y⟫ ∂p.meas ∧
      ∫ y, ⟪y - xs, gradient U y⟫ ∂p.meas = Module.finrank ℝ V ∧
      ‖xs‖ ≤ R ∧
      Real.exp (-U xs) * (2 * Real.pi / L) ^ ((Module.finrank ℝ V : ℝ) / 2) ≤ ∫ y, Real.exp (-U y) ∧
      p.meas = volume.withDensity (fun y => ENNReal.ofReal (Real.exp (-U y) / ∫ z, Real.exp (-U z))) ∧
      (∀ y, Real.exp (-U y) / ∫ z, Real.exp (-U z) ≤
        (L / (2 * Real.pi)) ^ ((Module.finrank ℝ V : ℝ) / 2) * Real.exp (-(m * ‖y - xs‖ ^ 2) / 2)) ∧
      ∫⁻ y, ENNReal.ofReal (Real.exp (4 * (m / 32) * ‖y‖ ^ 2)) ∂p.meas ≤
        ENNReal.ofReal ((2 * L / m) ^ ((Module.finrank ℝ V : ℝ) / 2) * Real.exp (m * R ^ 2 / 4)) := by sorry
end
section
section
variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
-- l. 5564–5615, 5871–5919, 6007–6048
/-- l. 6007–6011: the relative entropy and the masses of one set -/
theorem klDiv_two_sets (hK : klDiv μ ν ≠ ⊤) {A : Set Ω} (hA : MeasurableSet A) :
    μ.real A * Real.log (μ.real A / ν.real A) + (1 - μ.real A) * Real.log ((1 - μ.real A) / (1 - ν.real A)) ≤
        (klDiv μ ν).toReal ∧
      μ.real A * Real.log (1 / ν.real A) - Real.log 2 ≤
        μ.real A * Real.log (μ.real A / ν.real A) + (1 - μ.real A) * Real.log ((1 - μ.real A) / (1 - ν.real A)) := by sorry
end
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m : ℝ} {p q s : PTwo V} {ε : Coeff} {f g : V → ℝ}
-- l. 5564–5615, 5871–5919, 6007–6048
/-- l. 6028–6032: the support of `q_t` is unbounded at each finite time -/
theorem IsFlow.unbounded_support (hp : HasGaussianMoment p.meas) {q : ℝ → PTwo V} (hq : IsFlow (fun _ => ε) p q)
    (h0 : ∀ R : ℝ, 0 < (q 0).meas (Metric.closedBall 0 R)ᶜ) {t : ℝ} (ht : 0 ≤ t) (R : ℝ) :
    0 < (q t).meas (Metric.closedBall 0 R)ᶜ := by sorry
-- l. 5564–5615, 5871–5919, 6007–6048
/-- l. 6041–6042: a common lower bound for `β{y : θ·y > M}`, `β = e^{-g/ε} p` -/
theorem IsDualPair.exists_halfspace_mass_ge (hm : 0 < m) (hp : IsStronglyLogConcave m p) (h : IsDualPair ε s p f g) (M : ℝ) :
    ∃ δ > 0, ∀ θ : V, ‖θ‖ = 1 → δ ≤ ∫ y in {y | M < ⟪θ, y⟫}, Real.exp (-g y / ε.1) ∂p.meas := by sorry
-- l. 5564–5615, 5871–5919, 6007–6048
/-- l. 6037–6040: the radial component of the cross mean; `Z(x) = ∫ e^{x·y/ε} dβ` -/
theorem IsDualPair.radial_condMean (hm : 0 < m) (hp : IsStronglyLogConcave m p) (h : IsDualPair ε s p f g) :
    (∀ (θ : V) (R : ℝ), 0 < R →
      ε.1 / R * Real.log ((∫ y, Real.exp ((⟪R • θ, y⟫ - g y) / ε.1) ∂p.meas) / ∫ y, Real.exp (-g y / ε.1) ∂p.meas) ≤
        ⟪θ, condMean ε s p (R • θ)⟫) ∧
    ∀ M : ℝ, ∃ R₀ > 0, ∀ R ≥ R₀, ∀ θ : V, ‖θ‖ = 1 →
      M ≤ ε.1 / R * Real.log ((∫ y, Real.exp ((⟪R • θ, y⟫ - g y) / ε.1) ∂p.meas) / ∫ y, Real.exp (-g y / ε.1) ∂p.meas) := by sorry
-- l. 5564–5615, 5871–5919, 6007–6048
/-- l. 6045–6048: near a limit of bounded support the mass outside a large closed ball does not decrease at late times -/
theorem IsFlow.exists_mass_outside_mono (hm : 0 < m) (hp : IsStronglyLogConcave m p) {q : ℝ → PTwo V}
    (hq : IsFlow (fun _ => ε) p q) (hlim : Tendsto q atTop (𝓝 s)) {Rs : ℝ} (hs : ∀ᵐ y ∂s.meas, ‖y‖ ≤ Rs) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ T ≥ T₀, ∀ t ≥ T,
      (q T).meas (Metric.closedBall 0 R)ᶜ ≤ (q t).meas (Metric.closedBall 0 R)ᶜ := by sorry
end
end SGF
end
section
open scoped ContDiff
namespace SGF.Lin
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {p : PTwo V} {m L : ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `U` is a potential of `p` normalised by `p = e^{-U}` -/
def IsPotential (m L : ℝ) (p : PTwo V) (U : V → ℝ) : Prop :=
  ContDiff ℝ ∞ U ∧ HessianGE m U ∧ HessianLE L U ∧ p.meas = volume.withDensity fun x => ENNReal.ofReal (Real.exp (-U x))
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {U : V → ℝ} {H : V → V}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `-e^{U} div(e^{-U} H)` -/
def score (U : V → ℝ) (H : V → V) (x : V) : ℝ := fderiv ℝ U x (H x) - divergence H x
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {p : PTwo V} {m L : ℝ}
-- N125, l. 5234
/-- **`𝒢_p` has infinite dimension** -/
theorem not_finiteDimensional [Nontrivial V] (hm : 0 < m) (hp : IsStronglyLogConcave m p) : ¬ FiniteDimensional ℝ (GradientFields p) := by sorry
end
end SGF.Lin
end
namespace SGF
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {A : E →L[ℝ] E}
-- N125, l. 5234
/-- **decay of every orbit** of a symmetric, nonpositive, injective operator -/
theorem tendsto_exp_smul_apply (hs : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hA : ∀ x, ⟪A x, x⟫ ≤ 0) (hi : ∀ x, A x = 0 → x = 0) (x : E) :
    Tendsto (fun t : ℝ => NormedSpace.exp (t • A) x) atTop (𝓝 0) := by sorry
-- N125, l. 5234
/-- **the norm of the semigroup is one at every time** -/
theorem norm_exp_smul_eq_one (hA : ∀ x, ⟪A x, x⟫ ≤ 0) (hc : IsCompactOperator A) (hE : ¬ FiniteDimensional ℝ E) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • A)‖ = 1 := by sorry
end SGF
section
open scoped ContDiff
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {m : ℝ}
-- N118, l. 5098
theorem exists_stability (hm : 0 < m) (hp : IsStronglyLogConcave m p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ q, IsFlow (fun _ => ε) p q → dist (q 0) p < r → ∀ t ≥ 0, dist (q t) p ≤ δ := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- N121, l. 5161; N125, l. 5234
theorem linearization_real {d : ℕ} [NeZero d] (ε : Coeff) {m L : ℝ} (hm : 0 < m) (hmL : m < L)
    {p : PTwo (E d)} (hp : p ∈ targetClass ⊤ m L) :
    (∀ δ > 0, ∃ r > 0, ∀ q, IsFlow (fun _ => ε) p q → dist (q 0) p < r →
      ∀ t ≥ 0, dist (q t) p ≤ δ) ∧
    ∃ A : GradientFields p →L[ℝ] GradientFields p,
      IsCompactOperator A ∧ (∀ H K, ⟪A H, K⟫ = ⟪H, A K⟫) ∧ (∀ H, ⟪A H, H⟫ ≤ 0) ∧ (∀ H, A H = 0 → H = 0) ∧
      (∀ (φ : E d → ℝ) (H : GradientFields p), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        H.toLp =ᵐ[p.meas] gradient φ →
        ∀ f g (ρ : E d → ℝ), IsDualPair ε p p f g → (∀ x, 0 < ρ x) → ContDiff ℝ ∞ ρ →
          p.meas = volume.withDensity (fun x => ENNReal.ofReal (ρ x)) →
          ∃ u : E d → ℝ, MemLp u 2 p.meas ∧ ∫ x, u x ∂p.meas = 0 ∧
            (∀ᵐ x ∂p.meas, u x - rowAverage ε p g (rowAverage ε p g u) x =
              -(ρ x)⁻¹ * ∑ i, fderiv ℝ (fun y => ρ y * gradient φ y i) x (EuclideanSpace.single i 1)) ∧
            Differentiable ℝ (rowAverage ε p g u) ∧
            (A H).toLp =ᵐ[p.meas]
              fun x => -ε.1 • gradient (rowAverage ε p g u) x) ∧
      (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (G : Lp (E d) 2 P),
        lawOf G = p → ∀ (H : GradientFields p) (T : ℝ), ∀ κ > 0, ∃ δ₀ > 0, ∀ δ : ℝ, |δ| ≤ δ₀ →
        ∀ X : ℝ → Lp (E d) 2 P, IsCharacteristicCurve (fun _ => ε) p X →
          X 0 =ᵐ[P] (fun w => G w + δ • H.toLp (G w)) →
          ∀ t, 0 ≤ t → t ≤ T →
            eLpNorm (fun w => X t w - G w - δ • (NormedSpace.exp (t • A) H).toLp (G w)) 2 P ≤ ENNReal.ofReal (κ * |δ|)) ∧
      (∀ H, Tendsto (fun t : ℝ => NormedSpace.exp (t • A) H) atTop (𝓝 0)) ∧
      ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ = 1 := by sorry
-- Theorem 2.5, l. 1383–1403
theorem linearization {d : ℕ} [NeZero d] (ε : Coeff) {m L : ℝ} (hm : 0 < m) (hmL : m < L)
    {p : PTwo (E d)} (hp : p ∈ targetClass ⊤ m L) :
    (∀ δ > 0, ∃ r > 0, ∀ q, IsFlow (fun _ => ε) p q → dist (q 0) p < r →
      ∀ t ≥ 0, dist (q t) p ≤ δ) ∧
    ∃ A : GradientFields p →L[ℝ] GradientFields p,
      IsCompactOperator A ∧ (∀ H K, ⟪A H, K⟫ = ⟪H, A K⟫) ∧ (∀ H, ⟪A H, H⟫ ≤ 0) ∧ (∀ H, A H = 0 → H = 0) ∧
      (∀ (φ : E d → ℝ) (H : GradientFields p), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        H.toLp =ᵐ[p.meas] gradient φ →
        ∀ f g (ρ : E d → ℝ), IsDualPair ε p p f g → (∀ x, 0 < ρ x) → ContDiff ℝ ∞ ρ →
          p.meas = volume.withDensity (fun x => ENNReal.ofReal (ρ x)) →
          ∃ u : E d → ℝ, MemLp u 2 p.meas ∧ ∫ x, u x ∂p.meas = 0 ∧
            (∀ᵐ x ∂p.meas, u x - rowAverage ε p g (rowAverage ε p g u) x =
              -(ρ x)⁻¹ * ∑ i, fderiv ℝ (fun y => ρ y * gradient φ y i) x (EuclideanSpace.single i 1)) ∧
            Differentiable ℝ (rowAverage ε p g u) ∧
            (A H).toLp =ᵐ[p.meas]
              fun x => -ε.1 • gradient (rowAverage ε p g u) x) ∧
      (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (G : Lp (E d) 2 P),
        lawOf G = p → ∀ (H : GradientFields p) (T : ℝ), ∀ κ > 0, ∃ δ₀ > 0, ∀ δ : ℝ, |δ| ≤ δ₀ →
        ∀ X : ℝ → Lp (E d) 2 P, IsCharacteristicCurve (fun _ => ε) p X →
          X 0 =ᵐ[P] (fun w => G w + δ • H.toLp (G w)) →
          ∀ t, 0 ≤ t → t ≤ T →
            eLpNorm (fun w => X t w - G w - δ • (NormedSpace.exp (t • A) H).toLp (G w)) 2 P ≤ ENNReal.ofReal (κ * |δ|)) ∧
      (∀ H, Tendsto (fun t : ℝ => NormedSpace.exp (t • A) H) atTop (𝓝 0)) ∧
      ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ = 1 := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m : ℝ} {p : PTwo V}
-- N026, l. 1372; N117, l. 5070
/-- N117, l. 5070–5071: if `q_0` is supported on at most `N` points, then so is `q_t` for every `t ≥ 0` -/
theorem IsFlow.exists_finset_support {ε : ℝ → Coeff} (hε : Continuous ε) (hp : HasGaussianMoment p.meas) {q : ℝ → PTwo V}
    (hq : IsFlow ε p q) {N : ℕ} (h0 : ∃ F : Finset V, F.card ≤ N ∧ (q 0).meas (F : Set V)ᶜ = 0) {t : ℝ} (ht : 0 ≤ t) :
    ∃ F : Finset V, F.card ≤ N ∧ (q t).meas (F : Set V)ᶜ = 0 := by sorry
-- N026, l. 1372; N117, l. 5070
/-- **N117, l. 5068–5074**: the flow from a finitely supported law does not converge to `p`, and such initial laws exist in every
ball about `p`. So local convergence to `p` fails if the initial laws are not required to have a density -/
theorem finite_support_obstruction [Nontrivial V] (ε : Coeff) (hm : 0 < m) (hp : IsStronglyLogConcave m p) :
    (∀ (N : ℕ) (q : ℝ → PTwo V), IsFlow (fun _ => ε) p q → (∃ F : Finset V, F.card ≤ N ∧ (q 0).meas (F : Set V)ᶜ = 0) →
      (∀ t : ℝ, 0 ≤ t → ∃ F : Finset V, F.card ≤ N ∧ (q t).meas (F : Set V)ᶜ = 0) ∧ ¬ Tendsto q atTop (𝓝 p)) ∧
    ∀ r : ℝ, 0 < r → ∃ q : ℝ → PTwo V, IsFlow (fun _ => ε) p q ∧ (∃ F : Finset V, (q 0).meas (F : Set V)ᶜ = 0) ∧
      dist (q 0) p < r ∧ ¬ Tendsto q atTop (𝓝 p) := by sorry
end
end SGF
namespace SGF.Lin
-- N125, l. 5234
/-- **N125, l. 5257–5269**: the eigenbasis of the linearized operator. `A` is any operator with the four properties of Theorem 2.5 -/
theorem linearized_eigenbasis {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Nontrivial V] {m : ℝ} {p : PTwo V} (hm : 0 < m) (hp : IsStronglyLogConcave m p) {A : GradientFields p →L[ℝ] GradientFields p}
    (hc : IsCompactOperator A) (hs : ∀ H K, ⟪A H, K⟫ = ⟪H, A K⟫) (hA : ∀ H, ⟪A H, H⟫ ≤ 0) (hi : ∀ H, A H = 0 → H = 0) :
    ∃ (e : HilbertBasis ℕ ℝ (GradientFields p)) (l : ℕ → ℝ), (∀ j, 0 < l j) ∧ (∀ j, A (e j) = -l j • e j) ∧ Tendsto l atTop (𝓝 0) ∧
      ∀ t : ℝ, 0 ≤ t → IsLUB (range fun j => Real.exp (-t * l j)) ‖NormedSpace.exp (t • A)‖ ∧ ‖NormedSpace.exp (t • A)‖ = 1 ∧
        ∀ H : GradientFields p, HasSum (fun j => Real.exp (-(2 * t * l j)) * ⟪H, e j⟫ ^ 2) (‖NormedSpace.exp (t • A) H‖ ^ 2) := by sorry
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {m : ℝ}
-- N125, l. 5234
/-- **N125, l. 5235–5256**: for a field `H ∈ L²(p)`, if the right side of (linpf) vanishes, then `div(pH) = 0` in the sense of distributions, that is
`H` is orthogonal to all test gradients. The law `rowLaw ε p g x` is the conditional law `P(x,·)` -/
theorem inner_gradient_eq_zero_of_linpf (hm : 0 < m) (hp : IsStronglyLogConcave m p) {f g : V → ℝ} (hfg : IsDualPair ε p p f g) {H : V → V}
    (hH : MemLp H 2 p.meas) (h : ∀ᵐ x ∂p.meas, (ε.1)⁻¹ * ∫ y, ⟪H y, x - condMean ε p p y⟫ ∂(rowLaw ε p g x) = 0) {φ : V → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) : ∫ y, ⟪gradient φ y, H y⟫ ∂p.meas = 0 := by sorry
-- N125, l. 5234
/-- in particular a field of `𝒢_p` with this property is zero, l. 5257 -/
theorem eq_zero_of_linpf (hm : 0 < m) (hp : IsStronglyLogConcave m p) {f g : V → ℝ} (hfg : IsDualPair ε p p f g) (H : GradientFields p)
    (h : ∀ᵐ x ∂p.meas, (ε.1)⁻¹ * ∫ y, ⟪H.toLp y, x - condMean ε p p y⟫ ∂(rowLaw ε p g x) = 0) : H = 0 := by sorry
end
end SGF.Lin
end
namespace SGF.Lin
variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `T` has finite Hilbert–Schmidt energy in an orthonormal basis -/
def IsHilbertSchmidt (T : E →L[ℝ] F) : Prop := ∃ (w : Set E) (b : HilbertBasis w ℝ E), T.hilbertSchmidtEnergy b ≠ ∞
end SGF.Lin
section
open scoped ContDiff
namespace SGF.Lin
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {m L : ℝ} {U : V → ℝ} {H : V → V}
-- N122, l. 5210
/-- **(linpf)**: `P f_H` and `ε ∇ P f_H` as conditional expectations, for any normalized pair of potentials -/
theorem linpf (hm : 0 < m) (hU : IsPotential m L p U) (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) {f g : V → ℝ} (hfg : IsDualPair ε p p f g) (x : V) :
    rowAverage ε p g (score U H) x = (ε.1)⁻¹ * ∫ y, ⟪H y, x - condMean ε p p y⟫ ∂(rowLaw ε p g x) ∧
    ε.1 • gradient (rowAverage ε p g (score U H)) x = ∫ y, H y ∂(rowLaw ε p g x) +
      (ε.1)⁻¹ • ∫ y, ⟪H y, x - condMean ε p p y⟫ • (y - condMean ε p p x) ∂(rowLaw ε p g x) := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {m L : ℝ} {U : V → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N119, l. 5135; N120, l. 5152
/-- **the conditional expectation operator** (l. 5113–5152) -/
theorem exists_conditionalExpectation (hm : 0 < m) (hmL : m < L) (hp : p ∈ targetClass ⊤ m L) {f g : V → ℝ} (hfg : IsDualPair ε p p f g) :
    ∃ P : Lp ℝ 2 p.meas →L[ℝ] Lp ℝ 2 p.meas, (∀ u, P u =ᵐ[p.meas] rowAverage ε p g u) ∧ (∀ u v, ⟪P u, v⟫ = ⟪u, P v⟫) ∧ (∀ u, 0 ≤ ⟪u, P u⟫) ∧
      (∀ u, ‖P u‖ ≤ ‖u‖) ∧ (∀ u, ∫ x, P u x ∂p.meas = ∫ x, u x ∂p.meas) ∧
      (∀ u, ∫ x, u x ∂p.meas = 0 → ‖P u‖ ≤ (√(1 + m ^ 2 * ε.1 ^ 2))⁻¹ * ‖u‖) ∧ (√(1 + m ^ 2 * ε.1 ^ 2))⁻¹ < 1 ∧ IsHilbertSchmidt P := by sorry
-- N123, l. 5216
/-- **the three Hilbert–Schmidt operators** (l. 5216–5218). The first is `∇P`. The other two are given for every square-integrable field by
the right-hand sides of (linpf), and on test fields they are `P f_H` and `∇ P f_H`. -/
theorem exists_hilbertSchmidt_derivatives (hm : 0 < m) (hmL : m < L) (hp : p ∈ targetClass ⊤ m L) (hU : IsPotential m L p U) {f g : V → ℝ}
    (hfg : IsDualPair ε p p f g) :
    ∃ (D : Lp ℝ 2 p.meas →L[ℝ] Lp V 2 p.meas) (Q : Lp V 2 p.meas →L[ℝ] Lp ℝ 2 p.meas) (R : Lp V 2 p.meas →L[ℝ] Lp V 2 p.meas),
      IsHilbertSchmidt D ∧ IsHilbertSchmidt Q ∧ IsHilbertSchmidt R ∧
      (∀ u, D u =ᵐ[p.meas] gradient (rowAverage ε p g u)) ∧
      (∀ h, Q h =ᵐ[p.meas] fun x => (ε.1)⁻¹ * ∫ y, ⟪h y, x - condMean ε p p y⟫ ∂(rowLaw ε p g x)) ∧
      (∀ h, R h =ᵐ[p.meas] fun x => (ε.1)⁻¹ • ∫ y, (h y + (ε.1)⁻¹ • ⟪h y, x - condMean ε p p y⟫ • (y - condMean ε p p x)) ∂(rowLaw ε p g x)) ∧
      ∀ (H : V → V) (h : Lp V 2 p.meas), ContDiff ℝ ∞ H → HasCompactSupport H → h =ᵐ[p.meas] H →
        Q h =ᵐ[p.meas] rowAverage ε p g (score U H) ∧ R h =ᵐ[p.meas] gradient (rowAverage ε p g (score U H)) := by sorry
end
-- N120, l. 5152; N123, l. 5216
/-- `IsHilbertSchmidt` is the usual condition: finite energy in one orthonormal basis, or in every one -/
theorem isHilbertSchmidt_iff {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (T : E →L[ℝ] F) {ι : Type*} (b : HilbertBasis ι ℝ E) :
    IsHilbertSchmidt T ↔ ∑' i, ‖T (b i)‖ₑ ^ 2 ≠ (⊤ : ℝ≥0∞) := by sorry
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m L : ℝ} {p : PTwo V} {U : V → ℝ} {H : V → V}
-- l. 1378–1380
/-- **l. 1378–1380**: `f_H` is the first variation of `(Id + δH)_# p` relative to `p`: for every `v ∈ C¹ ∩ L¹(p)` the derivative of
`∫ v d(Id + δH)_# p` at `δ = 0` is `∫ v f_H dp` -/
theorem first_variation (hU : IsPotential m L p U) (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) {v : V → ℝ} (hv : ContDiff ℝ 1 v)
    (hvi : Integrable v p.meas) :
    (∀ δ : ℝ, Integrable v (p.meas.map fun x => x + δ • H x)) ∧
      HasDerivAt (fun δ : ℝ => ∫ x, v x ∂(p.meas.map fun x => x + δ • H x)) (∫ x, v x * score U H x ∂p.meas) 0 := by sorry
end
end SGF.Lin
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
namespace SGF
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {S : Type*} [Fintype S]
-- N142, l. 6605
/-- a continuous field on a product of balls that points strictly inward on every face vanishes somewhere -/
theorem exists_zero_of_inward {r : ℝ} (hr : 0 < r) {v : (S → V) → S → V}
    (hv : ContinuousOn v {X | ∀ j, ‖X j‖ ≤ r}) (h : ∀ X, (∀ j, ‖X j‖ ≤ r) → ∀ j, ‖X j‖ = r → inner ℝ (v X j) (X j) < 0) :
    ∃ X, (∀ j, ‖X j‖ ≤ r) ∧ v X = 0 := by sorry
end SGF
section
open scoped ContDiff
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {p : PTwo V} {m L : ℝ}
-- l. 5479–5498
/-- **l. 5479–5481**: the projected paths `H_n(t)` and their derivatives converge uniformly on `[0,T]` -/
theorem projected_paths {S : ℕ → Submodule ℝ (GradientFields p)} [∀ n, FiniteDimensional ℝ (S n)] (hS : Monotone S)
    (hd : ⊤ ≤ (⨆ n, S n).topologicalClosure) (A : GradientFields p →L[ℝ] GradientFields p) (H : GradientFields p) (T : ℝ) :
    (∀ n t, HasDerivAt (fun s : ℝ => (S n).starProjection (NormedSpace.exp (s • A) H)) ((S n).starProjection (A (NormedSpace.exp (t • A) H))) t) ∧
      TendstoUniformlyOn (fun n (t : ℝ) => (S n).starProjection (NormedSpace.exp (t • A) H)) (fun t => NormedSpace.exp (t • A) H) atTop (Icc 0 T) ∧
      TendstoUniformlyOn (fun n (t : ℝ) => (S n).starProjection (A (NormedSpace.exp (t • A) H))) (fun t => A (NormedSpace.exp (t • A) H)) atTop
        (Icc 0 T) ∧
      TendstoUniformlyOn (fun n (t : ℝ) => (S n).starProjection (A (NormedSpace.exp (t • A) H)) - A ((S n).starProjection (NormedSpace.exp (t • A) H)))
        (fun _ => 0) atTop (Icc 0 T) := by sorry
end SGF.Lin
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
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {α s θ : ℝ} {f v : V → ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N148, l. 7461; N149, l. 7536
/-- a bounded continuous solution of `v + θ log P e^v = f` -/
def IsSolution (α s θ : ℝ) (f v : V → ℝ) : Prop :=
  Continuous v ∧ (∃ M, ∀ x, |v x| ≤ M) ∧ ∀ x, v x + θ * Real.log (avg α s (fun y => Real.exp (v y)) x) = f x
-- N149, l. 7536
theorem contDiff_log_avg (hs : 0 < s) (hv : Continuous v) {M : ℝ} (hM : ∀ x, |v x| ≤ M) :
    ContDiff ℝ ∞ fun x => Real.log (avg α s (fun y => Real.exp (v y)) x) := by sorry
end SGF.Scaling
end
section
open scoped ContDiff BoundedContinuousFunction
namespace SGF.Scaling
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {α s θ : ℝ} {f v : V → ℝ}
-- N147, l. 7423; N148, l. 7461; N149, l. 7536
/-- **the scaling equation** (eq:relative-scaling), l. 7414–7459: for `f ∈ C_c^∞` there is a smooth `v`, with Lipschitz constant at most
`sup |∇f| / (1 - α)` and bounded, such that `v + log P_α(e^v) = f`, where `P_α h(x) = E h(αx + √s g)`. -/
theorem relative_scaling (hα : 0 < α) (hα1 : α < 1) (hs : 0 < s) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ v : V → ℝ, ContDiff ℝ ∞ v ∧ (∀ F, (∀ x, ‖fderiv ℝ f x‖ ≤ F) → ∀ x y, |v x - v y| ≤ F / (1 - α) * ‖x - y‖) ∧ (∃ M, ∀ x, |v x| ≤ M) ∧
      ∀ x, v x + Real.log (∫ z, Real.exp (v (α • x + √s • z)) ∂stdGaussian V) = f x := by sorry
-- N147, l. 7423; N148, l. 7461; N149, l. 7536
/-- **decay of the scaling potential**, l. 7461–7535, for every bounded solution `v` of `v + log P_α(e^v) = f`: `|∇v(x)| ≤ C |x|^{-1/2}`,
`|v(x) + v(αx)| ≤ C |x|^{-1/2}`, `|v| ≤ C`, and all derivatives of positive order of `P_α e^v` and of `v` tend to zero at infinity. -/
theorem scaling_decay (hα : 0 < α) (hα1 : α < 1) (hs : 0 < s) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ C, ∀ v : V → ℝ, IsSolution α s 1 f v →
      (∀ x, ‖fderiv ℝ v x‖ * √‖x‖ ≤ C) ∧ (∀ x, |v x + v (α • x)| * √‖x‖ ≤ C) ∧ (∀ x, |v x| ≤ C) ∧
      (∀ j : ℕ, 1 ≤ j → Tendsto (iteratedFDeriv ℝ j (avg α s fun y => Real.exp (v y))) (Bornology.cobounded V) (𝓝 0)) ∧
      ∀ j : ℕ, 1 ≤ j → Tendsto (iteratedFDeriv ℝ j v) (Bornology.cobounded V) (𝓝 0) := by sorry
end SGF.Scaling
end
section
open scoped ContDiff
namespace SGF.Scaling
section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {R : ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N149, l. 7536
/-- `χ_R` -/
def logCutoff (R : ℝ) (x : V) : ℝ := Real.smoothTransition (2 - Real.log ‖x‖ / Real.log R)
-- N149, l. 7536
theorem logCutoff_eq_one (hR : 1 < R) {x : V} (hx : ‖x‖ ≤ R) : logCutoff R x = 1 := by sorry
-- N149, l. 7536
theorem logCutoff_eq_zero (hR : 1 < R) {x : V} (hx : R ^ 2 ≤ ‖x‖) : logCutoff R x = 0 := by sorry
-- N149, l. 7536
/-- the values of the cutoff at `x` and `αx` differ by `O(1/log R)` -/
theorem exists_logCutoff_sub_le {α : ℝ} (hα : 0 < α) : ∃ C ≥ 0, ∀ R > 1, ∀ x : V, |logCutoff R (α • x) - logCutoff R x| ≤ C / Real.log R := by sorry
-- N149, l. 7536
/-- **the derivatives of the cutoff**, l. 7543–7545: `|D^k χ_R(x)| ≤ C_k |x|^{-k} / log R` for `k ≥ 1` -/
theorem exists_logCutoff_bound [FiniteDimensional ℝ V] {k : ℕ} (hk : 1 ≤ k) : ∃ C ≥ 0, ∀ R, Real.exp 1 ≤ R → ∀ x : V,
    ‖iteratedFDeriv ℝ k (logCutoff R) x‖ * ‖x‖ ^ k ≤ C / Real.log R ∧ ‖iteratedFDeriv ℝ k (logCutoff R) x‖ ≤ C / Real.log R := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {α s : ℝ} {f v : V → ℝ}
-- N147, l. 7423; N148, l. 7461; N149, l. 7536
/-- **(eq:approx-f)**, l. 7536–7566: for a bounded solution `v` of `v + log P_α(e^v) = f` and `v_R = χ_R v`,
`f_R = v_R + log P_α(e^{v_R})` tends to `f` with all derivatives, uniformly in space -/
theorem approx_f (hα : 0 < α) (hα1 : α < 1) (hs : 0 < s) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hv : IsSolution α s 1 f v) :
    ∀ k : ℕ, ∀ δ > 0, ∀ᶠ R in atTop, ∀ x,
      ‖iteratedFDeriv ℝ k (fun x => logCutoff R x * v x + Real.log (avg α s (fun y => Real.exp (logCutoff R y * v y)) x) - f x) x‖ ≤ δ := by sorry
-- N149, l. 7536
/-- **the region `|x| > R/2`** in the proof of (eq:approx-f) -/
theorem cutoff_outside (hα : 0 < α) (hα1 : α < 1) (hs : 0 < s) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hv : IsSolution α s 1 f v) :
    (∀ k : ℕ, 1 ≤ k → ∀ δ > 0, ∀ᶠ R in atTop, ∀ x, R / 2 < ‖x‖ →
      ‖iteratedFDeriv ℝ k (fun x => logCutoff R x * v x) x‖ ≤ δ ∧
      ‖iteratedFDeriv ℝ k (fun x => Real.log (avg α s (fun y => Real.exp (logCutoff R y * v y)) x)) x‖ ≤ δ) ∧
    ∀ δ > 0, ∀ᶠ R in atTop, ∀ x, R / 2 < ‖x‖ →
      |logCutoff R x * v x + logCutoff R (α • x) * v (α • x)| ≤ δ ∧
      |Real.log (avg α s (fun y => Real.exp (logCutoff R y * v y)) x) - logCutoff R (α • x) * v (α • x)| ≤ δ := by sorry
end
end SGF.Scaling
end
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {ε : Coeff} {σ β : Measure V} {F G H : V → ℝ} {Z : ℝ} {s p : PTwo V}
-- N135, l. 6151
/-- the dual pair of the two factors -/
theorem isDualPair_of_factors (hFm : Measurable F) (hGm : Measurable G) (hHm : Measurable H) (hF : ∀ x, 0 < F x)
    (hG : ∀ x, 0 < G x) (hH : ∀ y, 0 < H y) (hZ : 0 < Z)
    (hFi : ∀ x, Integrable (fun y => Real.exp (⟪x, y⟫ / ε.1)) β) (hFe : ∀ x, ∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂β = F x)
    (hHi : ∀ y, Integrable (fun x => G x / F x * Real.exp (⟪x, y⟫ / ε.1)) σ)
    (hHe : ∀ y, ∫ x, G x / F x * Real.exp (⟪x, y⟫ / ε.1) ∂σ = H y)
    (hs : s.meas = σ.withDensity fun x => ENNReal.ofReal (G x / Z))
    (hp : p.meas = β.withDensity fun y => ENNReal.ofReal (H y / Z)) :
    IsDualPair ε s p (fun x => ε.1 * Real.log (F x)) (fun y => ε.1 * Real.log (H y / Z)) := by sorry
-- N135, l. 6151
/-- the conditional mean of the two factors is the mean of a tilt of `β` -/
theorem condMean_of_factors (hHm : Measurable H) (hH : ∀ y, 0 < H y) (hZ : 0 < Z) {f : V → ℝ}
    (hp : p.meas = β.withDensity fun y => ENNReal.ofReal (H y / Z))
    (h : IsDualPair ε s p f (fun y => ε.1 * Real.log (H y / Z))) (x : V) :
    condMean ε s p x = tiltMean β ((ε.1)⁻¹ • x) := by sorry
end SGF
section
open scoped ContDiff
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N135, l. 6151
/-- the atomic factor -/
def atomic (c : Fin n → ℝ) (x : Fin n → V) : Measure V := ∑ i, ENNReal.ofReal (c i) • Measure.dirac (x i)
end
-- N146, l. 7340
/-- **the first display of l. 7340**: `α² > r ⟺ (1-α²)/α < (1-r)/√r` -/
theorem lt_sq_iff_range {r β : ℝ} (hr : 0 < r) (hβ : 0 < β) : r < β ^ 2 ↔ (1 - β ^ 2) / β < (1 - r) / √r := by sorry
-- N146, l. 7340
/-- **the table**, l. 7353–7362 -/
theorem range_table : (1 - 11 / 12) / √(11 / 12 : ℝ) = 1 / √132 ∧ (1 - 7 / 8) / √(7 / 8 : ℝ) = 1 / √56 ∧ (1 - 3 / 4) / √(3 / 4 : ℝ) = 1 / √12 := by sorry
-- N146, l. 7340
/-- **the last range**, l. 7363–7368: `(k+3)/(2k+2) → 1/2`, so `k` can be chosen as a function of `a < 1/√2` alone -/
theorem exists_gap {a : ℝ} (ha : a < 1 / √2) : ∃ k : ℕ, 1 ≤ k ∧ a < (1 - ((k : ℝ) + 3) / (2 * k + 2)) / √(((k : ℝ) + 3) / (2 * k + 2)) := by sorry
-- N145, l. 7332
/-- **(eq:gap)**: for `α² > 1/2` there is `k` with `(k+3)/α² < 2k+2` -/
theorem exists_gap_sq {α : ℝ} (hα : 0 < α) (h : 1 / 2 < α ^ 2) : ∃ k : ℕ, 1 ≤ k ∧ ((k : ℝ) + 3) / α ^ 2 < 2 * k + 2 := by sorry
end SGF
end
section
open Complex
namespace SGF
variable {d : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `ℂ^d` with the Euclidean norm -/
abbrev CE (d : ℕ) := EuclideanSpace ℂ (Fin d)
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
-- N150, l. 7580
/-- **l. 7613–7619**: within the class, local uniform convergence of the potentials gives convergence of the normalisers and convergence in `W₂` -/
theorem tendsto_of_local (hm : 0 < m) {Uj : ℕ → V → ℝ} {U : V → ℝ} (hj : ∀ j, IsClass m L (Uj j)) (hU : IsClass m L U) (h : TendstoLocallyUniformly Uj U atTop)
    {pj : ℕ → PTwo V} {p : PTwo V} (hpj : ∀ j, HasPotential (pj j) (Uj j)) (hp : HasPotential p U) :
    Tendsto (fun j => ∫ x, Real.exp (-Uj j x)) atTop (𝓝 (∫ x, Real.exp (-U x))) ∧ Tendsto pj atTop (𝓝 p) := by sorry
end SGF.Dense
end
section
open SGF.Scaling
open scoped ContDiff
namespace SGF.Dense
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m L lam : ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N150, l. 7580
/-- **l. 7592–7611**: a potential of the class is approximated, locally with derivatives, by compact smooth perturbations of `Q = λ|x|²/2` with strict margins -/
theorem compact_perturbation (h1 : m < lam) (h2 : lam < L) {U : V → ℝ} (hU : IsClass m L U) (h0 : U 0 = 0) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∃ (f : V → ℝ) (κ : ℝ), ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ f 0 = 0 ∧ 0 < κ ∧ IsClass (m + κ) (L - κ) (fun x => lam * ‖x‖ ^ 2 / 2 - f x) ∧
      Near R δ k (fun x => lam * ‖x‖ ^ 2 / 2 - f x) U := by sorry
end SGF.Dense
end
section
open scoped ContDiff
namespace SGF.Dense
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m L : ℝ}
-- N150, l. 7580
/-- **l. 7667–7674**: the class is closed, and the smooth functions are complete for local convergence of all derivatives -/
theorem class_closed : (∀ (Uj : ℕ → V → ℝ) (U : V → ℝ), (∀ j, IsClass m L (Uj j)) → ContDiff ℝ ∞ U →
      (∀ i : ℕ, TendstoLocallyUniformly (fun j => iteratedFDeriv ℝ i (Uj j)) (iteratedFDeriv ℝ i U) atTop) → IsClass m L U) ∧
    ∀ Uj : ℕ → V → ℝ, (∀ j, ContDiff ℝ ∞ (Uj j)) → (∀ (i : ℕ) (R δ : ℝ), 0 < δ → ∃ n, ∀ j ≥ n, ∀ j' ≥ n, Near R δ i (Uj j) (Uj j')) →
      ∃ U, ContDiff ℝ ∞ U ∧ ∀ i : ℕ, TendstoLocallyUniformly (fun j => iteratedFDeriv ℝ i (Uj j)) (iteratedFDeriv ℝ i U) atTop := by sorry
-- N150, l. 7580
/-- **l. 7666–7682**: Baire's theorem in the class of potentials; both closures of the display -/
theorem baire_closures (hm : 0 < m) {O : ℕ → Set (PTwo V)} (hO : ∀ j, ∃ G, IsOpen G ∧ O j = targetClass ⊤ m L ∩ G)
    (hd : ∀ j, ∀ U : V → ℝ, IsClass m L U → ∀ (R δ : ℝ) (k : ℕ), 0 < δ → ∃ p ∈ O j, ∃ U', IsClass m L U' ∧ HasPotential p U' ∧ Near R δ k U' U) :
    (∀ U : V → ℝ, IsClass m L U → ∀ (R δ : ℝ) (k : ℕ), 0 < δ → ∃ p ∈ ⋂ j, O j, ∃ U', IsClass m L U' ∧ HasPotential p U' ∧ Near R δ k U' U) ∧
      targetClass ⊤ m L ⊆ closure (⋂ j, O j) := by sorry
end SGF.Dense
end
section
open SGF.Scaling SGF.Dense
open scoped ContDiff
namespace SGF.OneTarget
variable {d : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `g` is the positive density of `p` -/
def IsDens (p : PTwo (E d)) (g : E d → ℝ) : Prop := (∀ x, 0 < g x) ∧ p.meas = volume.withDensity fun x => ENNReal.ofReal (g x)
end SGF.OneTarget
end
section
open SGF.Dense InformationTheory
open scoped ContDiff
namespace SGF.OneTarget
variable {d : ℕ} {ε : Coeff} {m L : ℝ}
-- N003, l. 453; N155, l. 7940
/-- **l. 7976–7981** -/
theorem gaussian_ratio_bound {U : E d → ℝ} (hU : IsClass m L U) {σ : ℝ} (hσ : 0 < σ) (z x : E d) :
    U x - ‖x - z‖ ^ 2 / (2 * σ ^ 2) ≤ U 0 + ⟪gradient U 0 + (σ ^ 2)⁻¹ • z, x⟫ - ((σ ^ 2)⁻¹ - L) * ‖x‖ ^ 2 / 2 := by sorry
-- N003, l. 453; N155, l. 7940
/-- **l. 7995–7998**: the entropy along the flow, without centring -/
theorem entropy_identity {p : PTwo (E d)} {U : E d → ℝ} (hm : 0 < m) (hU : IsClass m L U) (hp : HasPotential p U) {q : ℝ → PTwo (E d)} (hq : IsFlow (fun _ => ε) p q)
    (h0 : InformationTheory.klDiv (q 0).meas p.meas ≠ ⊤) {t : ℝ} (ht : 0 ≤ t) : InformationTheory.klDiv (q t).meas p.meas ≠ ⊤ ∧
      (InformationTheory.klDiv (q t).meas p.meas).toReal - (InformationTheory.klDiv (q 0).meas p.meas).toReal =
        -(∫ τ in (0 : ℝ)..t, (∫ x, divergence (velocity ε (q τ) p) x ∂(q τ).meas)) + (∫ x, U x ∂(q t).meas - ∫ x, U x ∂(q 0).meas) := by sorry
-- N003, l. 453; N155, l. 7940
/-- **l. 7984–8000**: linear growth from above, for a flow whose initial density is comparable to the target -/
theorem entropy_upper {p : PTwo (E d)} {U : E d → ℝ} (hm : 0 < m) (hU : IsClass m L U) (hp : HasPotential p U) {q : ℝ → PTwo (E d)} (hq : IsFlow (fun _ => ε) p q)
    {δ K : ℝ} (hδ : 0 < δ) (h0 : ∃ ρ : E d → ℝ, Measurable ρ ∧ (∀ x, δ ≤ ρ x ∧ ρ x ≤ K) ∧ (q 0).meas = p.meas.withDensity fun x => ENNReal.ofReal (ρ x)) :
    ∃ C : ℝ, ∀ t ≥ 0, InformationTheory.klDiv (q t).meas p.meas ≠ ⊤ ∧ (InformationTheory.klDiv (q t).meas p.meas).toReal ≤ d * t + C := by sorry
end SGF.OneTarget
end
section
open SGF.Dense
open scoped ContDiff
namespace SGF.OneTarget
-- N003, l. 453; N154, l. 7869; N155, l. 7940
/-- **l. 7930–7937 and 7949–7955**: the Lipschitz constants of the tests tend to infinity -/
theorem lipschitz_tests {d : ℕ} {p : PTwo (E d)} {φ : ℕ → E d → ℝ} {K : ℕ → ℝ≥0} (hK : ∀ j, LipschitzWith (K j) (φ j)) {q : ℕ → PTwo (E d)}
    (hq : Tendsto q atTop (𝓝 p)) (h : ∀ j, 1 / 2 ≤ gap (φ j) (q j) p) : (∀ j, 1 / 2 ≤ K j * dist (q j) p) ∧ Tendsto K atTop atTop := by sorry
end SGF.OneTarget
end
section
open SGF.Scaling SGF.Dense
open scoped ContDiff
namespace SGF.OneTarget
variable {d : ℕ} {m L lam μ : ℝ}
-- N151, l. 7715
/-- **l. 7716–7726**: the cutoff of the real log ratio -/
theorem cutoff_step {p : PTwo (E d)} {U g : E d → ℝ} {μ : ℝ} (hμ : 0 < μ) (h1 : m + μ ≤ lam) (h2 : lam ≤ L - μ) (hm : 0 < m) (hU : IsClass (m + μ) (L - μ) U)
    (hp : HasPotential p U) (hg : IsDens p g) (hgc : Continuous g) :
    ∃ C : ℝ, ∀ δ > 0, ∀ᶠ T in atTop, ∃ (pT : PTwo (E d)) (gT : E d → ℝ) (c : ℝ),
      IsClass (m + μ - C / Real.log T) (L - μ + C / Real.log T) (fun x => lam * ‖x‖ ^ 2 / 2 - logCutoff T x * (lam * ‖x‖ ^ 2 / 2 - U x)) ∧
      HasPotential pT (fun x => lam * ‖x‖ ^ 2 / 2 - logCutoff T x * (lam * ‖x‖ ^ 2 / 2 - U x)) ∧ IsDens pT gT ∧ dist pT p ≤ δ ∧ |c - 1| ≤ δ ∧
      ∀ x, ‖x‖ ≤ T → gT x = c * g x := by sorry
end SGF.OneTarget
end
section
open scoped ContDiff
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- N025, l. 1363
/-- **l. 1363**: a strict finite equilibrium has larger covariance than the target, `Cov(s) - Cov(p) ⪰ εκ I` -/
theorem strict_covariance_gap (ε : Coeff) {s p : PTwo V} (hp : HasGaussianMoment p.meas) {n : ℕ} {z : Fin n → V} {a : Fin n → ℝ} {κ : ℝ}
    (h : IsStrictEquilibrium ε p z a s κ) (v : V) : ε.1 * κ * ‖v‖ ^ 2 ≤ covarianceBilin s.meas v v - covarianceBilin p.meas v v := by sorry
end
-- N027, l. 1423
/-- **l. 416–418 and 1465–1466**: the first line of (s2:ranges) holds for the Gaussian of covariance `σ² I` if `σ² ≥ 12 ε` -/
theorem explicit_scale {d : ℕ} (hd : 3 ≤ d) (ε : Coeff) {σ : ℝ} (h : 12 * ε.1 ≤ σ ^ 2) : ExplicitRange d (ε.1 * (1 / σ ^ 2)) := by sorry
-- N029, l. 1709
/-- **l. 1707–1714**: a measure with `n` sites at distance less than `r` from the target has at least `c r^{-d}` sites -/
theorem site_count_lower (d : ℕ) {L : ℝ} (hL : 0 < L) : ∃ c : ℝ, 0 < c ∧ ∀ (m : ℝ) (s p : PTwo (E d)) (n : ℕ) (z : Fin n → E d) (a : Fin n → ℝ) (r : ℝ),
    0 < m → p ∈ targetClass 2 m L → s.meas = ∑ i, ENNReal.ofReal (a i) • Measure.dirac (z i) → dist s p < r →
      3 / 4 ≤ p.meas.real (⋃ i, Metric.ball (z i) (2 * r)) ∧
      p.meas.real (⋃ i, Metric.ball (z i) (2 * r)) ≤
        n * (L / (2 * Real.pi)) ^ ((d : ℝ) / 2) * (volume : Measure (E d)).real (Metric.ball 0 1) * (2 * r) ^ d ∧ c / r ^ d ≤ n := by sorry
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N126, l. 5306
/-- both conditional means of `r` under `π` vanish: the range of `𝖯`, l. 5304 -/
def HasZeroMeans (π : Measure (V × V)) (r : V × V → ℝ) : Prop :=
  π[r | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[π] 0 ∧ π[r | MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[π] 0
end
end SGF
end
section
open InformationTheory Asymptotics SGF.Lin
open scoped ContDiff
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N126, l. 5306
/-- `D = (H(X)·Y + X·J(Y))/ε`, l. 5290 -/
def planSlope (ε : Coeff) (H J : V → V) (z : V × V) : ℝ := (⟪H z.1, z.2⟫ + ⟪z.1, J z.2⟫) / ε.1
end SGF
end
section
open scoped ContDiff
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- N411, l. 416–418, 1465–1466
/-- **l. 416–418**: for `σ² ≥ 12ε` the first condition holds for the covariance `σ² I_d`, whose precision is `1/σ²` -/
theorem explicit_scale_first {d : ℕ} (hd : 3 ≤ d) (ε : Coeff) {σ : ℝ} (h : 12 * ε.1 ≤ σ ^ 2) :
    ε.1 * (1 / σ ^ 2) < 1 / √132 ∧ ExplicitRange d (ε.1 * (1 / σ ^ 2)) := by sorry
-- N411, l. 416–418, 1465–1466
/-- **l. 1465–1466**: the dilation `x ↦ l x` changes the precision `Λ` to `l⁻² Λ`, and the first condition holds for all large `l` -/
theorem dilated_first_range {d : ℕ} (hd : 3 ≤ d) (ε : Coeff) {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef) {lam : ℝ}
    (hlam : IsGreatest (spectrum ℝ Λ) lam) : ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l ≥ l₀,
      (multivariateGaussian 0 Λ⁻¹).map (fun x : E d => l • x) = multivariateGaussian 0 ((l ^ 2)⁻¹ • Λ)⁻¹ ∧
      ((l ^ 2)⁻¹ • Λ).PosDef ∧ IsGreatest (spectrum ℝ ((l ^ 2)⁻¹ • Λ)) ((l ^ 2)⁻¹ * lam) ∧
      ε.1 * ((l ^ 2)⁻¹ * lam) < 1 / √132 ∧ ExplicitRange d (ε.1 * ((l ^ 2)⁻¹ * lam)) := by sorry
end SGF
end
namespace SGF.Arr
-- N153, l. 7825
/-- **l. 7838–7839**: the exponential on a bounded complex set -/
theorem wave_bound (d : ℕ) (C M : ℝ) : ∃ C' : ℝ, ∀ a : ℝ, 0 < a → ∀ ξ : E d, ‖ξ‖ ≤ C / a → ∀ z : CE d, ‖z‖ ≤ M →
    ‖Complex.exp (Complex.I * ∑ i, (ξ i : ℂ) * z i)‖ ≤ Real.exp (C' / a) := by sorry
end SGF.Arr
section
open scoped ContDiff
namespace SGF.Arr
-- N138, l. 6368
/-- **l. 6301–6316**: the numbers `δ, θ₀, θ₁, θ₂`, then `B, L₁`, then `b` can be chosen; `αm = α_-` -/
theorem exists_parameters {n₀ αm Mg : ℝ} {J : ℕ} (hn : 0 ≤ n₀) (hα : 0 < αm) (hM : n₀ / αm ^ 2 < Mg) :
    ∃ δ θ₀ θ₁ θ₂ : ℝ, 0 < δ ∧ √n₀ / αm + δ < θ₀ ∧ θ₀ < θ₁ ∧ θ₁ < θ₂ ∧ θ₂ < √Mg ∧ ∀ B L₁ : ℝ, J + 2 < B → J + 2 < L₁ → ∃ b : ℝ, 0 < b ∧
      (B + 2 * L₁) * b < (θ₀ ^ 2 - (√n₀ / αm + δ) ^ 2) / 2 ∧ (J + 2 * L₁ + 1) * b < δ ^ 2 / 16 := by sorry
section
variable {d N : ℕ}
-- N139, l. 6370
/-- **l. 6400–6410**: the Gaussian tail with a shift `|η| ≤ K` -/
theorem high_tail {θ₀ θ₁ K : ℝ} (h0 : 0 < θ₀) (h1 : θ₀ < θ₁) (n : ℕ) : ∃ C C' : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ η : E d, ‖η‖ ≤ K →
    ∫ ξ in {ξ : E d | θ₁ / a ≤ ‖ξ‖}, (1 + ‖ξ‖) ^ n * Real.exp (-‖ξ + η‖ ^ 2 / 2) ≤
        C * ∫ v in {v : E d | (θ₁ + θ₀) / (2 * a) ≤ ‖v‖}, (1 + ‖v‖) ^ n * Real.exp (-‖v‖ ^ 2 / 2) ∧
      C * ∫ v in {v : E d | (θ₁ + θ₀) / (2 * a) ≤ ‖v‖}, (1 + ‖v‖) ^ n * Real.exp (-‖v‖ ^ 2 / 2) ≤ C' * Real.exp (-(θ₀ ^ 2 / (2 * a ^ 2))) := by sorry
end
section
variable {d : ℕ}
-- N143, l. 6632
theorem quotient_recursion {L L₀ : E d → ℝ} (hL : ContDiff ℝ ∞ L) (hL₀ : ContDiff ℝ ∞ L₀) (hpos : ∀ w, 0 < L₀ w) (k : ℕ) (w : E d) (m : Fin k → E d) :
    L₀ w * iteratedFDeriv ℝ k (fun w => L w / L₀ w - 1) w m = iteratedFDeriv ℝ k (fun w => L w - L₀ w) w m -
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter Finset.Nonempty, iteratedFDeriv ℝ S.card L₀ w (m ∘ S.orderEmbOfFin rfl) *
        iteratedFDeriv ℝ Sᶜ.card (fun w => L w / L₀ w - 1) w (m ∘ Sᶜ.orderEmbOfFin rfl) := by sorry
end
-- N143, l. 6632
theorem log_integral_ratio {α : Type*} [MeasurableSpace α] {μ : Measure α} (hμ : μ ≠ 0) {a₁ a₂ : α → ℝ} (h1 : ∀ x, 0 < a₁ x) (h2 : ∀ x, 0 < a₂ x)
    (i1 : Integrable a₁ μ) (i2 : Integrable a₂ μ) {η : ℝ} (h : ∀ x, |Real.log (a₁ x / a₂ x)| ≤ η) : |Real.log ((∫ x, a₁ x ∂μ) / ∫ x, a₂ x ∂μ)| ≤ η := by sorry
end SGF.Arr
namespace SGF.Lin
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
-- l. 5382–5406
/-- **l. 5392–5393**: the inverse maps `S δ` of `y ↦ y + δ J(y)` converge to the identity in `C²` and agree with it off the support of `J` -/
theorem inverse_displacement {J : V → V} (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ S : ℝ → V → V,
      (∀ δ : ℝ, |δ| < δ₀ → ContDiff ℝ ∞ (S δ) ∧ (∀ y, S δ (y + δ • J y) = y) ∧ (∀ z, S δ z + δ • J (S δ z) = z) ∧ ∀ z ∉ tsupport J, S δ z = z) ∧
      ∀ k ≤ 2, ∀ η : ℝ, 0 < η → ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, |δ| < δ₁ → ∀ z, ‖iteratedFDeriv ℝ k (fun z => S δ z - z) z‖ ≤ η := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- l. 5382–5406
/-- **l. 5382–5394**: the potential `Uδ` of the displaced second marginal, its formula, and the lower bound `m/2` of its Hessian -/
theorem displaced_curvature {p : PTwo V} {m L : ℝ} {U : V → ℝ} (hm : 0 < m) (hU : IsPotential m L p U) {J : V → V} (hJ : ContDiff ℝ ∞ J)
    (hJc : HasCompactSupport J) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, |δ| < δ₀ → ∀ ν : PTwo V, ν.meas = p.meas.map (fun y => y + δ • J y) →
      ∃ Uδ : V → ℝ, ContDiff ℝ ∞ Uδ ∧ ν.meas = volume.withDensity (fun z => ENNReal.ofReal (Real.exp (-Uδ z))) ∧
        (∀ y, 0 < LinearMap.det ((ContinuousLinearMap.id ℝ V + δ • fderiv ℝ J y : V →L[ℝ] V) : V →ₗ[ℝ] V) ∧
          Uδ (y + δ • J y) = U y + Real.log (LinearMap.det ((ContinuousLinearMap.id ℝ V + δ • fderiv ℝ J y : V →L[ℝ] V) : V →ₗ[ℝ] V))) ∧
        HessianGE (m / 2) Uδ := by sorry
-- l. 5382–5406
/-- **l. 5385 and 5393–5394**: the conditional laws given the first variable inherit the bound -/
theorem displaced_rows {p : PTwo V} {m L : ℝ} {U : V → ℝ} (hm : 0 < m) (hU : IsPotential m L p U) {J : V → V} (hJ : ContDiff ℝ ∞ J)
    (hJc : HasCompactSupport J) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, |δ| < δ₀ → ∀ ν : PTwo V, ν.meas = p.meas.map (fun y => y + δ • J y) →
      ∀ (ε : Coeff) (q : PTwo V) (f g : V → ℝ), IsDualPair ε q ν f g → ∀ x, ∃ W : V → ℝ, StrongConvexOn univ (m / 2) W ∧
        rowLaw ε ν g x = volume.tilted fun y => -W y := by sorry
end
end SGF.Lin
end

end

end
