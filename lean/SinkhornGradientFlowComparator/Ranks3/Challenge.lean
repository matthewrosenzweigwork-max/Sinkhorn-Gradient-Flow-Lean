module

public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Stability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry
public import Mathlib
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Particle steps up to one for the Sinkhorn divergence on the line, part 3 of 5

Statements from M. Rosenzweig, *Convergence and nonconvergence of the Wasserstein gradient flow of the Sinkhorn
divergence*, manuscript dated December 26, 2026. Theorem 2.10 is stated again as the result to which this part of the
paper leads: On the line, from the standard Gaussian initial law, for centered targets exp(-U) with 1/2 <= U'' <= 2
and 0 < eps <= min(1, Var(p)), the iteration with constant step 0 < h <= 1 stays within C sqrt(eps) in W_2 of the
unregularized iteration, uniformly in the iteration index and the step, with an absolute constant C:
deterministically for the population iteration, and with probability tending to one as N and M tend to infinity, at
each fixed admissible eps, for the empirical iteration.

The configuration states 40 steps of the text, the proofs and the appendices (l. 8460 to 14726 of the manuscript),
for example: the suprema and infima over steps and iterations are measurable, by continuity in the steps and the
samples; q = g_b b, the formula for g_b, and B(x) as a quotient of integrals against b; averaged self mean at far
positions is z+o(z); empirical tail bound beyond the largest observation; trimmed positions within C/L of x_*.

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
-- N005, l. 719
/-- `C_{m,L}` with `C^k` potentials; `k = ∞` is the class of (class) -/
def targetClass (k : ℕ∞) (m L : ℝ) : Set (PTwo V) :=
  {p | ∃ U, ContDiff ℝ k U ∧ HessianGE m U ∧ HessianLE L U ∧ HasPotential p U}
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
/-- the time `t_k = h_0 + ... + h_{k-1}` -/
def time (h : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, h j
/-- a compactly supported Lipschitz function with values in `[0,1]` -/
def IsCutoff (φ : V → ℝ) : Prop :=
  HasCompactSupport φ ∧ (∃ K : ℝ≥0, LipschitzWith K φ) ∧ ∀ x, 0 ≤ φ x ∧ φ x ≤ 1
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `σ_q = e^{(|x|²/2 - f)/ε} q`, with `f` the symmetric self potential -/
def selfFactor (ε : Coeff) (q : PTwo V) (f : V → ℝ) : Measure V :=
  q.meas.withDensity fun x => ENNReal.ofReal (Real.exp ((‖x‖ ^ 2 / 2 - f x) / ε.1))
end
end SGF
end
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N007, l. 737
theorem existsUnique_optimalPlan (ε : Coeff) (q ν : PTwo V) : ∃! π, IsOptimalPlan ε q ν π := by sorry
/-- the optimal plan `π_{q,ν}` of the entropic problem: the unique minimizer given by `existsUnique_optimalPlan` -/
def optimalPlan (ε : Coeff) (q ν : PTwo V) : Measure (V × V) :=
  (existsUnique_optimalPlan ε q ν).choose
end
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
end SGF
section
open scoped ContDiff
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- one step of (eq:iteration) on labelled positions -/
def particleStep (ε : Coeff) (p : PTwo V) (h : ℝ) {N : ℕ} [NeZero N] (x : Fin N → V) : Fin N → V :=
  fun i => x i + h • velocity ε (empirical x) p (x i)
set_option bootstrap.genMatcherCode false in
/-- labelled positions of (eq:iteration) after `k` steps -/
def particles (ε : Coeff) (p : PTwo V) (h : ℕ → ℝ) {N : ℕ} [NeZero N] (x : Fin N → V) : ℕ → Fin N → V
  | 0 => x
  | k + 1 => particleStep ε p (h k) (particles ε p h x k)
/-- `q_k^{N,M}` from the first `N` initial and the first `M` target samples -/
def particleLaw {Ω : Type*} (ε : Coeff) (h : ℕ → ℝ) (ξ ζ : ℕ → Ω → V) (N M : ℕ) [NeZero N] [NeZero M] (k : ℕ) (w : Ω) : PTwo V :=
  iterate ε (empirical fun j : Fin M => ζ j w) h (empirical fun i : Fin N => ξ i w) k
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `a X_q + (1-a) X_p` in quantiles -/
def quantileMix (a : ℝ) (q p : PTwo ℝ) : Measure ℝ :=
  (volume.restrict (Ioo (0 : ℝ) 1)).map fun u => a * (q.meas).quantile u + (1 - a) * (p.meas).quantile u
end SGF
end
section
open scoped ContDiff unitInterval
namespace SGF
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- regularization one -/
def unitCoeff : Coeff := ⟨1, one_pos⟩
end SGF
end
section
open scoped ContDiff
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- standing assumptions on the target in Appendix B -/
structure IsRankTarget (U : ℝ → ℝ) (p : PTwo ℝ) : Prop where
  contDiff : ContDiff ℝ 2 U
  ge : HessianGE (1 / 2) U
  le : HessianLE 2 U
  potential : HasPotential p U
  centered : ∫ x, x ∂p.meas = 0
/-- `P` is the image of `p` under `x ↦ x/τ` -/
def IsRescaled (τ : ℝ) (p P : PTwo ℝ) : Prop := P.meas = p.meas.map fun x => x / τ
/-- the density of `p ∝ e^{-U}` -/
def lineDensity (U : ℝ → ℝ) (x : ℝ) : ℝ := Real.exp (-U x) / ∫ y, Real.exp (-U y)
/-- `mean(s,t)`: average of the quantile function of `P` over the ranks `(s,t)` -/
def rankMean (P : Measure ℝ) (s t : ℝ) : ℝ := (t - s)⁻¹ * ∫ u in s..t, P.quantile u
/-- conditional mean of `p` on the interval between two extended reals -/
def cellMean (p : Measure ℝ) (a b : EReal) : ℝ :=
  (p.real {y : ℝ | a < y ∧ (y : EReal) < b})⁻¹ * ∫ y in {y : ℝ | a < y ∧ (y : EReal) < b}, y ∂p
/-- quadratic error of the cell between two extended reals -/
def cellError (p : Measure ℝ) (a b : EReal) : ℝ :=
  ∫ y in {y : ℝ | a < y ∧ (y : EReal) < b}, (y - cellMean p a b) ^ 2 ∂p
/-- `a = x_0 ≤ x_1 ≤ ⋯ ≤ x_N = b` -/
def IsPartition (a b : EReal) (N : ℕ) (x : ℕ → EReal) : Prop :=
  x 0 = a ∧ x N = b ∧ ∀ j < N, x j ≤ x (j + 1)
/-- a partition of `[a,b]` into `N` cells of least total quadratic error -/
def IsOptimalPartition (p : Measure ℝ) (a b : EReal) (N : ℕ) (x : ℕ → EReal) : Prop :=
  IsPartition a b N x ∧ ∀ y, IsPartition a b N y →
    ∑ j ∈ Finset.range N, cellError p (x j) (x (j + 1)) ≤ ∑ j ∈ Finset.range N, cellError p (y j) (y (j + 1))
/-- the residual inequalities `𝓡₁(a,b) ≥ 0`, `𝓡₂(a,b) ≤ 0` for the optimal partition `x` of `[a,b]` into
`n - 1` cells -/
def ResidualsHold (p : Measure ℝ) (n : ℕ) (a b : ℝ) (x : ℕ → EReal) : Prop :=
  IsOptimalPartition p a b (n - 1) x ∧ 0 ≤ cellMean p ⊥ a + cellMean p a (x 1) - 2 * a ∧
    cellMean p (x (n - 2)) b + cellMean p b ⊤ - 2 * b ≤ 0
/-- the rank coordinate `g : [0,1] → [0,n]`: an increasing homeomorphism with `g(Φ_p(x_j)) = j + θ` for the
cuts `x_0 = a < ⋯ < x_{n-1} = b(a)`, where `a < z_1`, `θ = Φ_p(a)/Φ_p(z_1)`, `z` is the optimal partition of
the line into `n` cells and `b(a) ≥ z_{n-1}` is least with `𝓡₁ ≥ 0 ≥ 𝓡₂` -/
structure IsRankCoordinate (p : Measure ℝ) (n : ℕ) (z : ℕ → EReal) (g : ℝ → ℝ) : Prop where
  cuts : IsOptimalPartition p ⊥ ⊤ n z
  continuousOn : ContinuousOn g (Icc 0 1)
  strictMonoOn : StrictMonoOn g (Icc 0 1)
  zero : g 0 = 0
  one : g 1 = n
  moving : ∀ (a b : ℝ) (x : ℕ → EReal), (a : EReal) < z 1 → z (n - 1) ≤ b → ResidualsHold p n a b x →
    (∀ b' x', z (n - 1) ≤ (b' : ℝ) → ResidualsHold p n a b' x' → b ≤ b') → ∀ j ≤ n - 1,
      g (p.real {y : ℝ | (y : EReal) ≤ x j}) = j + p.real (Iic a) / p.real {y : ℝ | (y : EReal) ≤ z 1}
/-- the data `(p, U, P, n, τ, z, g)` of Appendix B; `K = 1/(nτ)` -/
structure RankData where
  U : ℝ → ℝ
  p : PTwo ℝ
  P : PTwo ℝ
  n : ℕ
  τ : ℝ
  z : ℕ → EReal
  g : ℝ → ℝ
namespace RankData
variable (S : RankData)
-- N265, l. 12216
/-- `K = 1/(nτ)` -/
def K : ℝ := 1 / (S.n * S.τ)
/-- `g⁻¹` -/
def ginv : ℝ → ℝ := Function.invFunOn S.g (Icc 0 1)
/-- `F(s) = g⁻¹(min(n, g(s)+1))` -/
def F (s : ℝ) : ℝ := S.ginv (min S.n (S.g s + 1))
/-- `F_-(s) = g⁻¹(max(0, g(s)-1))` -/
def Fm (s : ℝ) : ℝ := S.ginv (max 0 (S.g s - 1))
/-- the integer cuts `s_j` -/
def cut (j : ℕ) : ℝ := S.ginv j
/-- `P̂(s) = P(Y(max(s_1, min(s, s_{n-1}))))`, with `P(y) = τ p(τ y)` -/
def density (s : ℝ) : ℝ :=
  S.τ * lineDensity S.U (S.τ * S.P.meas.quantile (max (S.cut 1) (min s (S.cut (S.n - 1)))))
-- N281, l. 12922
/-- `L(s) = K (P̂(s)/τ)^{-1/3}` -/
def L (s : ℝ) : ℝ := S.K * (S.density s / S.τ) ^ (-(1 / 3) : ℝ)
-- N281, l. 12922
/-- `μ(s) = P̂(s) L(s)` -/
def mu (s : ℝ) : ℝ := S.density s * S.L s
end RankData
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
end SGF
end
section
open scoped ContDiff
namespace SGF
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- image of laws under an affine isometry, as an isometry of the Wasserstein spaces -/
def PTwo.mapIso (T : V ≃ᵃⁱ[ℝ] W) : PTwo V ≃ᵢ PTwo W :=
  WassersteinSpace.mapIsometryEquiv T.toHomeomorph.toMeasurableEquiv T.isometry
end SGF
end
namespace SGF
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the functions `t ↦ ρ[t, ∞)` and `t ↦ ρ(-∞, t]` are log-concave -/
def LogConcaveTails (ρ : Measure ℝ) : Prop := ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ x y : ℝ,
  ρ.real (Ici x) ^ (1 - θ) * ρ.real (Ici y) ^ θ ≤ ρ.real (Ici ((1 - θ) * x + θ * y)) ∧
  ρ.real (Iic x) ^ (1 - θ) * ρ.real (Iic y) ^ θ ≤ ρ.real (Iic ((1 - θ) * x + θ * y))
section
variable {q ν : PTwo ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `σ(x)`, the standard deviation of the row at `x`, by its variance `B'(x)` -/
def rowSd (q ν : PTwo ℝ) (x : ℝ) : ℝ := √(deriv (condMean unitCoeff q ν) x)
end
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the open interval between two extended reals -/
def cell (a b : EReal) : Set ℝ := {y : ℝ | a < y ∧ (y : EReal) < b}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- **(sc:lloyd)**: every interior cut is the midpoint of the conditional means of its two cells -/
def IsLloyd (p : Measure ℝ) (a b : EReal) (N : ℕ) (x : ℕ → EReal) : Prop :=
  x 0 = a ∧ x N = b ∧ (∀ j < N, x j < x (j + 1)) ∧
    ∀ j, j + 1 < N → x (j + 1) = (((cellMean p (x j) (x (j + 1)) + cellMean p (x (j + 1)) (x (j + 2))) / 2 : ℝ) : EReal)
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- a choice of the optimal partition of `[a,b]` into `N` cells -/
@[no_expose] def optCuts (p : Measure ℝ) (N : ℕ) (a b : EReal) : ℕ → EReal :=
  open scoped Classical in if h : ∃ x, IsOptimalPartition p a b N x then h.choose else fun _ => a
/-- `𝓡₁(a,b)` -/
def resid1 (p : Measure ℝ) (N : ℕ) (a : ℝ) (b : EReal) : ℝ := cellMean p ⊥ a + cellMean p a (optCuts p N a b 1) - 2 * a
/-- `𝓡₂(a,b)` -/
def resid2 (p : Measure ℝ) (N : ℕ) (a : EReal) (b : ℝ) : ℝ := cellMean p (optCuts p N a b (N - 1)) b + cellMean p b ⊤ - 2 * b
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the rank of a position in `[-∞,∞]` -/
def rankOf (p : Measure ℝ) (x : EReal) : ℝ := p.real {y : ℝ | (y : EReal) ≤ x}
variable {p : PTwo ℝ} {U : ℝ → ℝ} (hp : HasPotential p U) (hU : StrictConvexOn ℝ univ U) {N : ℕ}
include hp
include hU
/-- `min(𝓡₁, -𝓡₂)` -/
def residMin (p : Measure ℝ) (N : ℕ) (a b : ℝ) : ℝ := min (resid1 p N a b) (-(resid2 p N a b))
end SGF
namespace SGF.StepText
-- l. 8535–8561
/-- **l. 8535–8561**: the plan between two centred Gaussian laws, both conditional means, and one step as a convex combination -/
theorem gaussian_pair (ε : Coeff) {s b : ℝ≥0} (hs : 0 < s) (hb : 0 < b) {q p : PTwo ℝ} (hq : q.meas = gaussianReal 0 (s ^ 2)) (hp : p.meas = gaussianReal 0 (b ^ 2))
    {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    let c : ℝ → ℝ := fun w => (√(ε.1 ^ 2 + 4 * w ^ 2) - ε.1) / 2
    let s' : ℝ := s + h / s * (c (s * b) - c (s ^ 2))
    IsGaussian (optimalPlan ε q p) ∧ ∫ z, z.1 * z.2 ∂optimalPlan ε q p = c (s * b) ∧ c (s * b) / ((s : ℝ) ^ 2 * b ^ 2 - c (s * b) ^ 2) = 1 / ε.1 ∧
      (∀ x, condMean ε q p x = c (s * b) / s ^ 2 * x) ∧ (∀ x, condMean ε q q x = c (s ^ 2) / s ^ 2 * x) ∧
      (∀ w : ℝ, 0 < w → HasDerivAt c (2 * w / √(ε.1 ^ 2 + 4 * w ^ 2)) w ∧ 0 < 2 * w / √(ε.1 ^ 2 + 4 * w ^ 2) ∧ 2 * w / √(ε.1 ^ 2 + 4 * w ^ 2) < 1) ∧
      0 < s' ∧ (step ε p h q).meas = gaussianReal 0 (s' ^ 2).toNNReal ∧
      ∃ x ∈ uIcc ((s : ℝ) ^ 2) (s * b), s' = (1 - h * deriv c x) * s + h * deriv c x * b := by sorry
end SGF.StepText
section
open scoped ContDiff
namespace SGF
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the mode of the target -/
def mode (U : ℝ → ℝ) : ℝ := open scoped Classical in if h : ∃ y, deriv U y = 0 then h.choose else 0
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the finite cuts of a partition of the line, as real numbers -/
def realCut (z : ℕ → EReal) (j : ℕ) : ℝ := (z j).toReal
end SGF
end
namespace SGF
section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the Gaussian weight `e^{-(x-z)²/2}` -/
def wt (x z : ℝ) : ℝ := Real.exp (-(x - z) ^ 2 / 2)
-- N335, l. 14366
/-- the self factor `b` of the law `q` -/
def rowFactor (q : PTwo ℝ) : Measure ℝ := selfFactor unitCoeff q (exists_isDualPair_self unitCoeff q).choose
-- N262, l. 12178
/-- `g_b(x) = ∫ e^{-(x-z)²/2} b(dz)` -/
def factorSum (q : PTwo ℝ) (x : ℝ) : ℝ := ∫ z, wt x z ∂rowFactor q
-- N262, l. 12178
/-- the self displacement `B(x) = x - S(x)` -/
def selfDisp (q : PTwo ℝ) (x : ℝ) : ℝ := x - condMean unitCoeff q q x
variable (q : PTwo ℝ)
-- N262, l. 12178
/-- `q = g_b b` -/
theorem eq_withDensity_factor : q.meas = (rowFactor q).withDensity fun z => ENNReal.ofReal (factorSum q z) := by sorry
-- N262, l. 12178
/-- the formula for `B` in (sc:physical) -/
theorem selfDisp_eq (x : ℝ) : Integrable (fun z => (x - z) * wt x z) (rowFactor q) ∧
    selfDisp q x = (∫ z, (x - z) * wt x z ∂rowFactor q) / factorSum q x := by sorry
end
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N298, l. 13401
/-- `s` is a rank of `x`: `Φ_q(x-) ≤ s ≤ Φ_q(x)` -/
def IsRank (q : Measure ℝ) (x s : ℝ) : Prop := q.real (Iio x) ≤ s ∧ s ≤ q.real (Iic x)
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the map `x ↦ -x` -/
def negIso : ℝ ≃ᵃⁱ[ℝ] ℝ := (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv
/-- the image of a law under `x ↦ -x` -/
def negLaw (q : PTwo ℝ) : PTwo ℝ := PTwo.mapIso negIso q
namespace RankData
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N310, l. 13828
/-- (sc:dense): enough mass within distance `R` of `x` -/
def DenseAt (S : RankData) (q : PTwo ℝ) (R κ x s : ℝ) : Prop := κ * S.mu s ≤ q.meas.real (Icc (x - R) (x + R))
end RankData
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N261, l. 12166
/-- `H(x) = (1-h) x + h 𝖢(x)`, with `𝖢 = B_{q,ν}` -/
def mapH (q ν : PTwo ℝ) (h x : ℝ) : ℝ := (1 - h) * x + h * condMean unitCoeff q ν x
-- N261, l. 12166
/-- `T(x) = H(x) + h B(x)`, the map of the update -/
def mapT (q ν : PTwo ℝ) (h x : ℝ) : ℝ := mapH q ν h x + h * selfDisp q x
namespace RankData
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the laws at the times `j` for a constant step -/
def orbit (ν q₀ : PTwo ℝ) (h : ℝ) (j : ℕ) : PTwo ℝ := iterate unitCoeff ν (fun _ => h) q₀ j
-- N334, l. 14344
/-- the intervals `I_j = [a_j, b_j]` and ranks `(u_j, v_j)` of (sc:repeated) for `k - J ≤ j ≤ k+1`, in a form that is preserved by reflection, l. 14664–14691.
`m`, `L` are the scales, `cs` is `c_*`, `ss` is `s_*`. The field `near` is (sc:nearunit) -/
structure Chain (S : RankData) (A c₀ : ℝ) (Q : ℕ → PTwo ℝ) (ν : PTwo ℝ) (h : ℝ) (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ) : Prop where
  steps : (1 / 2 : ℝ) ^ J ≤ L ^ (-10 : ℤ) ∧ (J : ℝ) ≤ 20 * Real.logb 2 L
  mem : ∀ j ≤ k + 1, k ≤ j + J → 0 ≤ uj j ∧ vj j ≤ 1
  scales : ∀ j ≤ k + 1, k ≤ j + J → ∀ t, t = uj j ∨ t = vj j → A⁻¹ * m ≤ S.mu t ∧ S.mu t ≤ A * m ∧ A⁻¹ * L ≤ S.L t ∧ S.L t ≤ A * L
  near : ∀ j ≤ k + 1, k ≤ j + J → |S.F (uj j) - vj j| + |S.Fm (vj j) - uj j| ≤ A * m * L ^ (-60 : ℤ)
  mean : ∀ j ≤ k + 1, k ≤ j + J → |rankMean S.P.meas (uj j) (vj j) - cs| ≤ A * L ^ (-20 : ℤ)
  stay : ∀ i ≤ k + 1, k ≤ i + J → ∀ j ≤ k + 1, k ≤ j + J → |uj i - uj j| + |vj i - vj j| ≤ A * m * Real.exp (-(c₀ * L ^ 2))
  mid : ∀ j ≤ k + 1, k ≤ j + J → uj j + A⁻¹ * m ≤ ss ∧ ss ≤ vj j - A⁻¹ * m
  le : ∀ j ≤ k + 1, k ≤ j + J → aj j ≤ bj j
  ranks : ∀ j ≤ k + 1, k ≤ j + J → (Q j).meas.real (Iio (aj j)) ≤ uj j ∧ vj j ≤ (Q j).meas.real (Iic (bj j))
  image : ∀ j ≤ k, k ≤ j + J → mapT (Q j) ν h '' Icc (aj j) (bj j) = Icc (aj (j + 1)) (bj (j + 1))
  width : ∀ j ≤ k, k ≤ j + J → bj j - aj j ≤ A * L ^ (-3 : ℤ)
  last : bj (k + 1) - aj (k + 1) ≤ A * L⁻¹
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the trimmed ranks `E = [u' + α m, v' - α m]`, l. 13962 -/
def trimmed (S : RankData) (α u u' v' : ℝ) : Set ℝ := Icc (u' + α * S.mu u) (v' - α * S.mu u)
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N321, l. 14099
/-- the conclusions of l. 14092–14156 for one step: `x` is the position `x_*`, `J' = [a', b']` the inverse interval of `[a, b]` on the branch, `m = μ(u)`,
`L = L(u)` -/
structure Branch (S : RankData) (α c C R₀ : ℝ) (q ν : PTwo ℝ) (h u u' v' a b x a' b' : ℝ) : Prop where
  /-- l. 14092: `x_* ∈ X(E)` with a large variance -/
  mem : ∃ s ∈ trimmed S α u u' v', q.meas.quantile s = x
  sd : c * S.L u ≤ rowSd q S.P x
  /-- (sc:trimcompressed) -/
  near : ∀ s ∈ trimmed S α u u' v', |q.meas.quantile s - x| ≤ C * (R₀ + (S.L u)⁻¹) / S.L u
  /-- l. 14102: (sc:dense) at `x_*` -/
  dense : ∀ s, IsRank q.meas x s → S.DenseAt q C c x s
  /-- (sc:mainbranch), with l. 14103 and (sc:denseS) -/
  slope : ∀ z, |z - x| ≤ (S.L u)⁻¹ → c * S.L u ^ 2 ≤ deriv (mapT q ν h) z ∧ c * S.L u ≤ rowSd q S.P z ∧ |selfDisp q z| ≤ C
  /-- l. 14122–14127 -/
  le : a' ≤ b'
  half : x - (2 * S.L u)⁻¹ ≤ a' ∧ b' ≤ x + (2 * S.L u)⁻¹
  image : mapT q ν h a' = a ∧ mapT q ν h b' = b
  width : b' - a' ≤ (b - a) / (c * S.L u ^ 2)
  /-- l. 14129–14130 -/
  scales : ∀ t, IsRank q.meas (x + (S.L u)⁻¹) t ∨ IsRank q.meas (x - (S.L u)⁻¹) t → S.mu t ≤ C * S.mu u ∧ S.mu u ≤ C * S.mu t
  /-- l. 14132–14135 -/
  ends : c * S.L u ≤ mapH q ν h (x + (S.L u)⁻¹) - b ∧ c * S.L u ≤ a - mapH q ν h (x - (S.L u)⁻¹)
  /-- l. 14136–14140 -/
  other : q.meas.real {z | z < x - (S.L u)⁻¹ ∧ a ≤ mapT q ν h z} + q.meas.real {z | x + (S.L u)⁻¹ < z ∧ mapT q ν h z ≤ b} ≤
    C * S.mu u * Real.exp (-(c * S.L u ^ 2))
  /-- (sc:errors), first line: the ranks in `(u' + e, v' - e)` belong to `J'` -/
  lower : q.meas.real (Iio a') ≤ u' + C * S.mu u * Real.exp (-(c * S.L u ^ 2))
  upper : v' - C * S.mu u * Real.exp (-(c * S.L u ^ 2)) ≤ q.meas.real (Iic b')
  /-- (sc:errors), second and third line -/
  right : ∀ y, x + (S.L u)⁻¹ ≤ y → c * S.L u ≤ condMean unitCoeff q ν y - condMean unitCoeff q ν x
  left : ∀ y, y ≤ x - (S.L u)⁻¹ → c * S.L u ≤ condMean unitCoeff q ν x - condMean unitCoeff q ν y
-- N330, l. 14334
/-- **l. 14331–14332**: `x_j ∈ I_j`, also for `j = k + 1` -/
theorem x_mem {S : RankData} {A c₀ h m L cs ss : ℝ} (hA : 0 < A) (hm : 0 < m) {q₀ ν : PTwo ℝ} {k J : ℕ} {uj vj aj bj : ℕ → ℝ}
    (hc : Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj) : ∀ j ≤ k + 1, k ≤ j + J → (orbit ν q₀ h j).meas.quantile ss ∈ Icc (aj j) (bj j) := by sorry
-- N344, l. 14726; N346, l. 14732
/-- **l. 14722–14728, (sc:signed)**, for every law -/
theorem signed (q : PTwo ℝ) (y l : ℝ) : l ≤ -selfDisp q y ↔
    ∫ z in Iio (y + l), (l - (z - y)) * wt y z ∂rowFactor q ≤ ∫ z in Ioi (y + l), (z - y - l) * wt y z ∂rowFactor q := by sorry
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the conclusions of l. 12243–12247 and 12302–12313 for one sample: `b = b_*` is the largest rescaled target observation, `ν` has at least the mass `1/M` there,
and (sc:sample-tail) holds up to `(1-ξ₀) b_*`. The left side is this structure for the reflected laws -/
structure TailEvent (c C z₀ ξ₀ τ : ℝ) (P q₀ ν : PTwo ℝ) (M : ℕ) (b : ℝ) : Prop where
  source : GaussianMomentLE (c * τ ^ 2) C q₀.meas
  target : GaussianMomentLE (c * τ ^ 2) C ν.meas
  top : 0 < M ∧ ν.meas (Ioi b) = 0 ∧ 1 / (M : ℝ) ≤ ν.meas.real {b}
  size : 1 / τ ^ 30 ≤ b ∧ Real.log M ≤ C * (τ * b) ^ 2
  tail : ∀ z, z₀ ≤ τ * z → z ≤ (1 - ξ₀) * b →
    P.meas.real (Ici z) / 2 ≤ ν.meas.real (Ici z) ∧ ∫ t, max (t - z) 0 ∂ν.meas ≤ C * P.meas.real (Ici z) / τ
/-- `J_τ = ⌈τ^{-2}⌉` -/
def firstTime (τ : ℝ) : ℕ := ⌈1 / τ ^ 2⌉₊
/-- the assertion of (sc:barrierS) at one time, on both sides -/
def Barrier (τ H₀ : ℝ) (P₀ : ℕ) (q ν : PTwo ℝ) (h : ℝ) : Prop := ∀ A₀ : ℝ, |A₀| ≤ H₀ / τ ^ 3 →
  (τ ^ P₀ ≤ q.meas.real (Ici A₀) → ∀ y : ℝ, 1 / τ ^ 10 ≤ y → A₀ < mapT q ν h y) ∧
  (τ ^ P₀ ≤ q.meas.real (Iic A₀) → ∀ y : ℝ, y ≤ -(1 / τ ^ 10) → mapT q ν h y < A₀)
end RankData
end SGF
namespace SGF.IterationText
-- N258, l. 12072
/-- **l. 12063–12068**: the self plan: `E e^{(X-X')²/(4ε)} ≤ √2` and `‖X - X'‖_j ≤ C √(ε j)` for `j ≥ 2`, for every law -/
theorem self_plan_moments : ∃ C : ℝ, ∀ (ε : Coeff) (q : PTwo ℝ),
    ∫⁻ z, ENNReal.ofReal (Real.exp ((z.1 - z.2) ^ 2 / (4 * ε.1))) ∂optimalPlan ε q q ≤ ENNReal.ofReal √2 ∧
    ∀ j : ℝ, 2 ≤ j → eLpNorm (fun z : ℝ × ℝ => z.1 - z.2) (ENNReal.ofReal j) (optimalPlan ε q q) ≤
      ENNReal.ofReal (C * √(ε.1 * j)) := by sorry
end SGF.IterationText
namespace SGF
namespace RankData
-- N272, l. 12419
/-- **l. 12400–12421, (sc:empOuter)**, for every step in `[1/2, 1]` and every target law that lies below `b ≥ 0`. `H = H_* = C_*/τ` -/
theorem emp_outer {c C : ℝ} (hc : 0 < c) : ∃ Cs C' : ℝ, 0 < Cs ∧ 0 < C' ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ (q₀ ν : PTwo ℝ) (b : ℝ),
    GaussianMomentLE (c * τ ^ 2) C q₀.meas → HasGaussianMoment ν.meas → 0 ≤ b → ν.meas (Ioi b) = 0 → ∀ h ∈ Icc (1 / 2 : ℝ) 1, ∀ j : ℕ, firstTime τ ≤ j →
      Cs / τ * (1 - h) ^ j ≤ (1 - h) / 16 ∧ ∀ t : ℝ, 4 ≤ t →
        (orbit ν q₀ h j).meas.real (Ici (b + t)) ≤ C' * Real.exp (-((1 - Cs / τ * (1 - h) ^ j) ^ 2 * t ^ 2)) ∧
        rowFactor (orbit ν q₀ h j) (Ici (b + t)) ≤ ENNReal.ofReal (C' * Real.exp (-((1 - Cs / τ * (1 - h) ^ j) ^ 2 * t ^ 2 / 2))) := by sorry
-- N271, l. 12397
/-- **l. 12393–12435, (sc:crossfar)**, with the first claim of its proof, l. 12400 -/
theorem cross_far {c C z₀ ξ₀ : ℝ} (hc : 0 < c) (hC : 0 < C) : ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ (P q₀ ν : PTwo ℝ) (M : ℕ) (b : ℝ),
    TailEvent c C z₀ ξ₀ τ P q₀ ν M b → ∀ h ∈ Icc (1 / 2 : ℝ) 1, ∀ j : ℕ, firstTime τ ≤ j →
      (orbit ν q₀ h j).meas.real (Ioi (2 * b)) < 1 / (2 * M) ∧
      ∀ y : ℝ, 4 * b ≤ y → b - b ^ 2 / (32 * y) ≤ condMean unitCoeff (orbit ν q₀ h j) ν y := by sorry
-- N270, l. 12381
/-- **l. 12437–12473**: the positions `y ≥ b_*/2` at which the inequality (sc:crossfar) holds -/
theorem barrier_far {c C z₀ ξ₀ H₀ : ℝ} (hc : 0 < c) (hC : 0 < C) (hH : 0 < H₀) (P₀ : ℕ) : ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ (P q₀ ν : PTwo ℝ) (M : ℕ) (b : ℝ),
    TailEvent c C z₀ ξ₀ τ P q₀ ν M b → ∀ h ∈ Icc (1 / 2 : ℝ) 1, ∀ j : ℕ, firstTime τ ≤ j → ∀ A₀ : ℝ, |A₀| ≤ H₀ / τ ^ 3 →
      τ ^ P₀ ≤ (orbit ν q₀ h j).meas.real (Ici A₀) → ∀ y : ℝ, b / 2 ≤ y → b - b ^ 2 / (32 * y) ≤ condMean unitCoeff (orbit ν q₀ h j) ν y →
        A₀ < mapT (orbit ν q₀ h j) ν h y := by sorry
-- N270, l. 12381; N273, l. 12480
/-- **l. 12475–12507, (sc:sampleavg)**: `E` is any event of probability `u = P_+(z)/4` for a random position with law `q_j`. The first clause is for every time, the
second one for `j ≥ J_τ` -/
theorem sample_average {c C z₀ ξ₀ : ℝ} (hc : 0 < c) (hC : 0 < C) (hz : 0 < z₀) (hξ : 0 < ξ₀) : ∃ C' : ℝ, 1 ≤ C' ∧ ∀ δ > 0, ∀ κ > 0, ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ →
    τ ≤ τ₀ → ∀ (U : ℝ → ℝ) (p P q₀ ν : PTwo ℝ) (M : ℕ) (b : ℝ), IsRankTarget U p → IsRescaled τ p P → TailEvent c C z₀ ξ₀ τ P q₀ ν M b →
      ∀ h ∈ Icc (1 / 2 : ℝ) 1, ∀ (j : ℕ) (z : ℝ), z₀ ≤ τ * z → z ≤ (1 - ξ₀) * b → ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] (Z : Ω → ℝ),
        HasLaw Z (orbit ν q₀ h j).meas Pr → ∀ E : Set Ω, MeasurableSet E → Pr.real E = P.meas.real (Ici z) / 4 →
          (Pr.real E)⁻¹ * ∫ w in E, Z w ∂Pr ≤ z + C' / τ + C' * (1 + (1 - h) ^ j / τ) * √(Real.log (C' / Pr.real E)) ∧
          (firstTime τ ≤ j → κ / τ ^ 10 ≤ z → (Pr.real E)⁻¹ * ∫ w in E, Z w ∂Pr ≤ (1 + δ) * z) := by sorry
-- N270, l. 12381; N273, l. 12480
/-- **l. 12509–12523**: the mass beyond `y/2` and the lower bound of the cross mean, for `R_τ ≤ y ≤ 4 b_*` -/
theorem cross_tail {c C z₀ ξ₀ : ℝ} (hc : 0 < c) (hC : 0 < C) (hz : 0 < z₀) (hξ : 0 < ξ₀) (hξ1 : ξ₀ ≤ 1 / 1000) : ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∀ (U : ℝ → ℝ) (p P q₀ ν : PTwo ℝ) (M : ℕ) (b : ℝ), IsRankTarget U p → IsRescaled τ p P → TailEvent c C z₀ ξ₀ τ P q₀ ν M b → ∀ h ∈ Icc (1 / 2 : ℝ) 1, ∀ j : ℕ,
      firstTime τ ≤ j → ∀ y : ℝ, 1 / τ ^ 10 ≤ y → y ≤ 4 * b →
        (orbit ν q₀ h j).meas.real (Ioi (y / 2)) < P.meas.real (Ici (y / 8)) / 4 ∧ y / 9 ≤ condMean unitCoeff (orbit ν q₀ h j) ν y := by sorry
-- N270, l. 12381; N273, l. 12480
/-- **l. 12524–12543**: if `T(y) ≤ A₀`, then the self mean lies far to the right of `y`, and there is a gap around `y`. `l = 𝖢(y) - A₀` -/
theorem tail_gap {c C z₀ ξ₀ H₀ : ℝ} (hc : 0 < c) (hC : 0 < C) (hz : 0 < z₀) (hξ : 0 < ξ₀) (hξ1 : ξ₀ ≤ 1 / 1000) (hH : 0 < H₀) : ∃ C' τ₀ : ℝ, 0 < C' ∧ 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ →
    τ ≤ τ₀ → ∀ (U : ℝ → ℝ) (p P q₀ ν : PTwo ℝ) (M : ℕ) (b : ℝ), IsRankTarget U p → IsRescaled τ p P → TailEvent c C z₀ ξ₀ τ P q₀ ν M b → ∀ h ∈ Icc (1 / 2 : ℝ) 1,
      ∀ j : ℕ, firstTime τ ≤ j → ∀ y : ℝ, 1 / τ ^ 10 ≤ y → y ≤ 4 * b → ∀ A₀ : ℝ, |A₀| ≤ H₀ / τ ^ 3 → mapT (orbit ν q₀ h j) ν h y ≤ A₀ →
        let q := orbit ν q₀ h j; let l := condMean unitCoeff q ν y - A₀
        y / 10 ≤ l ∧ l ≤ -selfDisp q y ∧ factorSum q y ≤ Real.exp (-l ^ 2 / 2) ∧ l ≤ y + C' / τ ∧
        q.meas.real (Icc (y - l / 2) (y + l / 2)) ≤ Real.exp (-(3 * l ^ 2 / 8)) := by sorry
-- N270, l. 12381; N273, l. 12480
/-- **l. 12544–12569**: the mass to the right of the gap; `t = 𝖢(y)`, `z = t + ζ y`, `ζ = 1/1000`. Only (gibbs) is used, with a discrete target law -/
theorem mass_beyond {c C z₀ ξ₀ H₀ : ℝ} (hc : 0 < c) (hC : 0 < C) (hz : 0 < z₀) (hξ : 0 < ξ₀) (hξ1 : ξ₀ ≤ 1 / 1000) (hH : 0 < H₀) : ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∀ (U : ℝ → ℝ) (p P q₀ ν : PTwo ℝ) (M : ℕ) (b : ℝ), IsRankTarget U p → IsRescaled τ p P → TailEvent c C z₀ ξ₀ τ P q₀ ν M b → ∀ h ∈ Icc (1 / 2 : ℝ) 1, ∀ j : ℕ,
      firstTime τ ≤ j → ∀ y : ℝ, 1 / τ ^ 10 ≤ y → y ≤ 4 * b → (y < b / 2 ∨ condMean unitCoeff (orbit ν q₀ h j) ν y < b - b ^ 2 / (32 * y)) →
        ∀ A₀ : ℝ, |A₀| ≤ H₀ / τ ^ 3 → mapT (orbit ν q₀ h j) ν h y ≤ A₀ → let q := orbit ν q₀ h j; let t := condMean unitCoeff q ν y
          t + y / 1000 ≤ (1 - ξ₀) * b ∧ P.meas.real (Ici (t + y / 1000)) / 4 ≤ q.meas.real (Ici (y + (t - A₀) / 2)) := by sorry
-- N270, l. 12381; N273, l. 12480
/-- **l. 12377–12391 and 12475–12575, (sc:barrierS)**: the event is assumed for the laws and for their reflections. The bound `τ₀` depends on `P₀` and `H₀`, neither on the
target nor on the sample sizes -/
theorem barrier {c C z₀ ξ₀ H₀ : ℝ} (hc : 0 < c) (hC : 0 < C) (hz : 0 < z₀) (hξ : 0 < ξ₀) (hξ1 : ξ₀ ≤ 1 / 1000) (hH : 0 < H₀) (P₀ : ℕ) : ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∀ (U : ℝ → ℝ) (p P q₀ ν : PTwo ℝ) (M : ℕ) (b b' : ℝ), IsRankTarget U p → IsRescaled τ p P → TailEvent c C z₀ ξ₀ τ P q₀ ν M b →
      TailEvent c C z₀ ξ₀ τ (negLaw P) (negLaw q₀) (negLaw ν) M b' → ∀ h ∈ Icc (1 / 2 : ℝ) 1, ∀ j : ℕ, firstTime τ ≤ j → Barrier τ H₀ P₀ (orbit ν q₀ h j) ν h := by sorry
end RankData
end SGF
namespace SGF.LimitText
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the class of l. 13488–13492 with the normalizations of l. 13488 and 13512: `U = -log p` is `C¹` with difference quotients of `U'` in `[1/2, 2]`, `p` is centered -/
structure IsLoose (U : ℝ → ℝ) (p : PTwo ℝ) : Prop where
  contDiff : ContDiff ℝ 1 U
  slope : ∀ x y : ℝ, x < y → (deriv U y - deriv U x) / (y - x) ∈ Icc (1 / 2 : ℝ) 2
  potential : HasPotential p U
  mass : ∫ x, Real.exp (-U x) = 1
  centered : ∫ x, x ∂p.meas = 0
-- N300, l. 13487
/-- **l. 13488–13493**: the class contains the normalized targets of Appendix B -/
theorem loose_of_target {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsRankTarget U p) :
    IsLoose (fun x => U x + Real.log (∫ y, Real.exp (-U y))) p ∧ ∀ x, lineDensity (fun x => U x + Real.log (∫ y, Real.exp (-U y))) x = lineDensity U x := by sorry
-- N300, l. 13487
/-- **l. 13494–13497** -/
theorem loose_taylor {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsLoose U p) (x t : ℝ) :
    t ^ 2 / 4 ≤ U (x + t) - U x - t * deriv U x ∧ U (x + t) - U x - t * deriv U x ≤ t ^ 2 := by sorry
-- N300, l. 13487
/-- **l. 13501–13506**: the bounds at the mode -/
theorem loose_bounds : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsLoose U p →
    |U 0| + |deriv U 0| ≤ C ∧ LipschitzWith 2 (deriv U) ∧ ∀ x, Real.exp (-U x) ≤ C * Real.exp (-(c * x ^ 2)) := by sorry
-- N300, l. 13487; l. 13493
/-- **l. 13507–13513**: compactness of the class -/
theorem loose_compact {τ : ℝ} (U : ℕ → ℝ → ℝ) (p : ℕ → PTwo ℝ) (h : ∀ i, IsLoose (U i) (p i)) (hv : ∀ i, τ ^ 2 ≤ totalVar (p i)) :
    ∃ (φ : ℕ → ℕ) (U₀ : ℝ → ℝ) (p₀ : PTwo ℝ), StrictMono φ ∧ IsLoose U₀ p₀ ∧ τ ^ 2 ≤ totalVar p₀ ∧
      TendstoLocallyUniformly (fun i => U (φ i)) U₀ atTop ∧ TendstoLocallyUniformly (fun i => deriv (U (φ i))) (deriv U₀) atTop ∧
      Tendsto (fun i => ∫⁻ x, ENNReal.ofReal ((1 + |x| ^ 4) * |Real.exp (-U (φ i) x) - Real.exp (-U₀ x)|)) atTop (𝓝 0) ∧
      Tendsto (fun i => wassersteinEDist 4 (p (φ i)).meas p₀.meas) atTop (𝓝 0) := by sorry
end SGF.LimitText
namespace SGF
namespace RankData
-- N270, l. 12381
/-- **l. 12243–12247, 12302–12314 and 12377–12391 for the samples**: at fixed `τ` the event has probability close to one, for sample sizes above a threshold that does not
depend on the target -/
theorem barrier_event {H₀ : ℝ} (hH : 0 < H₀) (P₀ : ℕ) : ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ δ > 0, ∃ n₀ : ℕ, ∀ (U : ℝ → ℝ) (p γ : PTwo ℝ),
    IsRankTarget U p → γ.meas = gaussianReal 0 1 → ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] (ξ ζ : ℕ → Ω → ℝ),
      IsSampling Pr γ p ξ ζ → ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
        Pr {w | ¬ ∀ h ∈ Icc (1 / 2 : ℝ) 1, ∀ j : ℕ, firstTime τ ≤ j →
          Barrier τ H₀ P₀ (orbit (empirical fun i : Fin M => ζ i w / τ) (empirical fun i : Fin N => ξ i w / τ) h j) (empirical fun i : Fin M => ζ i w / τ) h} ≤
            ENNReal.ofReal δ := by sorry
end RankData
end SGF
namespace SGF.StepText
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the event of (eq:uniform-prefix): `∫ φ d(q_k^{N,M} - p) ≥ 1 - η` for all coefficients within `δ` of `εs`, all sample sizes `N, M ≥ N₀`, all steps in
`(0, hs]` and all iterations -/
def prefixEvent (φ : V → ℝ) (p : PTwo V) (εs : Coeff) (δ hs η : ℝ) (N₀ : ℕ) : Set ((ℕ → V) × (ℕ → V)) :=
  {s | ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ (M : ℕ) [NeZero M], N₀ ≤ M → ∀ ε : Coeff, |ε.1 - εs.1| < δ → ∀ h : ℕ → ℝ, (∀ j, 0 < h j ∧ h j ≤ hs) → ∀ k,
    1 - η ≤ gap φ (iterate ε (empirical fun j : Fin M => s.2 j) h (empirical fun i : Fin N => s.1 i) k) p}
/-- the event of Theorem 5.2 as proved here: the same estimate, and for every `N` a set of at least `(1 - η) N` particles in `n` groups that contract
exponentially, with the same groups for all other parameters -/
def transferEvent (φ : V → ℝ) (p : PTwo V) (εs : Coeff) (δ hs η : ℝ) (N₀ n : ℕ) (c C : ℝ) : Set ((ℕ → V) × (ℕ → V)) :=
  {s | ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∃ (S : Finset (Fin N)) (grp : Fin N → Fin n),
    (1 - η) * N ≤ S.card ∧ ∀ (M : ℕ) [NeZero M], N₀ ≤ M → ∀ ε : Coeff, |ε.1 - εs.1| < δ → ∀ h : ℕ → ℝ, (∀ j, 0 < h j ∧ h j ≤ hs) → ∀ k,
      1 - η ≤ gap φ (iterate ε (empirical fun j : Fin M => s.2 j) h (empirical fun i : Fin N => s.1 i) k) p ∧
      ∀ i ∈ S, ∀ j ∈ S, grp i = grp j →
        dist (particles ε (empirical fun l : Fin M => s.2 l) h (fun l : Fin N => s.1 l) k i)
          (particles ε (empirical fun l : Fin M => s.2 l) h (fun l : Fin N => s.1 l) k j) ≤ C * Real.exp (-c * time h k)}
-- N169, l. 8460
/-- **l. 5925–5929**: the event of (eq:uniform-prefix), and the event of Theorem 5.2 as proved here, are measurable: as sets of sample sequences, for measurable
samples, and up to null sets for the samples of `IsSampling`, whose variables are measurable almost everywhere only -/
theorem uniform_prefix_measurable {φ : V → ℝ} (hφ : IsCutoff φ) (p : PTwo V) (εs : Coeff) (δ hs η : ℝ) (N₀ n : ℕ) (c C : ℝ) :
    MeasurableSet (prefixEvent φ p εs δ hs η N₀) ∧ MeasurableSet (transferEvent φ p εs δ hs η N₀ n c C) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (ξ ζ : ℕ → Ω → V),
      let E₁ : Set Ω := {w | ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ (M : ℕ) [NeZero M], N₀ ≤ M → ∀ ε : Coeff, |ε.1 - εs.1| < δ →
        ∀ h : ℕ → ℝ, (∀ j, 0 < h j ∧ h j ≤ hs) → ∀ k, 1 - η ≤ gap φ (particleLaw ε h ξ ζ N M k w) p}
      let E₂ : Set Ω := {w | ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∃ (S : Finset (Fin N)) (grp : Fin N → Fin n),
        (1 - η) * N ≤ S.card ∧ ∀ (M : ℕ) [NeZero M], N₀ ≤ M → ∀ ε : Coeff, |ε.1 - εs.1| < δ →
        ∀ h : ℕ → ℝ, (∀ j, 0 < h j ∧ h j ≤ hs) → ∀ k,
          1 - η ≤ gap φ (particleLaw ε h ξ ζ N M k w) p ∧
          ∀ i ∈ S, ∀ j ∈ S, grp i = grp j →
            dist (particles ε (empirical fun l : Fin M => ζ l w) h (fun l : Fin N => ξ l w) k i)
              (particles ε (empirical fun l : Fin M => ζ l w) h (fun l : Fin N => ξ l w) k j) ≤
              C * Real.exp (-c * time h k)}
      ((∀ i, Measurable (ξ i)) → (∀ i, Measurable (ζ i)) → MeasurableSet E₁ ∧ MeasurableSet E₂) ∧
      ∀ (P : Measure Ω) (q₀ : PTwo V), IsSampling P q₀ p ξ ζ → NullMeasurableSet E₁ P ∧ NullMeasurableSet E₂ P := by sorry
end SGF.StepText
section
open scoped ContDiff
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- Theorem 2.10, l. 1865–1879
theorem unit_step_line : ∃ C : ℝ, ∀ (γ p : PTwo ℝ), γ.meas = gaussianReal 0 1 →
    p ∈ targetClass 2 (1 / 2) 2 → ∫ x, x ∂p.meas = 0 → ∀ ε : Coeff, ε.1 ≤ min 1 (totalVar p) →
    (∀ (h : ℝ) (Qbar : ℕ → PTwo ℝ), 0 < h → h ≤ 1 →
      (∀ k, (Qbar k).meas = quantileMix ((1 - h) ^ k) γ p) → ∀ k,
      dist (iterate ε p (fun _ => h) γ k) (Qbar k) ≤ C * √ε.1 ∧
      dist (iterate ε p (fun _ => h) γ k) p ≤ (1 - h) ^ k * dist γ p + C * √ε.1) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ξ ζ : ℕ → Ω → ℝ),
      IsSampling P γ p ξ ζ → ∀ δ > 0, ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M],
      n₀ ≤ N → n₀ ≤ M → P {w | ¬ ∀ (h : ℝ) (Qbar : ℕ → PTwo ℝ), 0 < h → h ≤ 1 →
        (∀ k, (Qbar k).meas = quantileMix ((1 - h) ^ k) γ p) → ∀ k,
        dist (particleLaw ε (fun _ => h) ξ ζ N M k w) (Qbar k) ≤ C * √ε.1 ∧
        dist (particleLaw ε (fun _ => h) ξ ζ N M k w) p ≤ (1 - h) ^ k * dist γ p + C * √ε.1}
        ≤ ENNReal.ofReal δ := by sorry
end SGF
end
namespace SGF.LimitText
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- convergence of targets in the class, as obtained in `loose_compact` -/
structure Conv (U : ℕ → ℝ → ℝ) (p : ℕ → PTwo ℝ) (U₀ : ℝ → ℝ) (p₀ : PTwo ℝ) : Prop where
  loose : ∀ i, IsLoose (U i) (p i)
  limit : IsLoose U₀ p₀
  potential : TendstoLocallyUniformly U U₀ atTop
  law : Tendsto (fun i => wassersteinEDist 4 (p i).meas p₀.meas) atTop (𝓝 0)
section
open SGF.RankData
-- N300, l. 13487
/-- **l. 13515–13521**: the cuts and their ranks -/
theorem cuts_converge {U : ℕ → ℝ → ℝ} {p : ℕ → PTwo ℝ} {U₀ : ℝ → ℝ} {p₀ : PTwo ℝ} (h : Conv U p U₀ p₀) {n : ℕ} (hn : 3 ≤ n) {z : ℕ → ℕ → EReal} {z₀ : ℕ → EReal}
    (hz : ∀ i, IsOptimalPartition (p i).meas ⊥ ⊤ n (z i)) (hz₀ : IsOptimalPartition p₀.meas ⊥ ⊤ n z₀) : ∀ j ≤ n,
      Tendsto (fun i => z i j) atTop (𝓝 (z₀ j)) ∧ Tendsto (fun i => rankOf (p i).meas (z i j)) atTop (𝓝 (rankOf p₀.meas (z₀ j))) := by sorry
-- N300, l. 13487
/-- **l. 13522–13530**: `b(a)` is the zero of `min(𝓡₁(a,·), -𝓡₂(a,·))`, with the strict signs on both sides, and depends continuously on the target -/
theorem second_end_converge {U : ℕ → ℝ → ℝ} {p : ℕ → PTwo ℝ} {U₀ : ℝ → ℝ} {p₀ : PTwo ℝ} (h : Conv U p U₀ p₀) {n : ℕ} (hn : 3 ≤ n) {z : ℕ → ℕ → EReal} {z₀ : ℕ → EReal}
    (hz : ∀ i, IsOptimalPartition (p i).meas ⊥ ⊤ n (z i)) (hz₀ : IsOptimalPartition p₀.meas ⊥ ⊤ n z₀) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {a b : ℕ → ℝ} {a₀ b₀ : ℝ}
    (ha : ∀ i, a i = (p i).meas.quantile (θ * rankOf (p i).meas (z i 1))) (ha₀ : a₀ = p₀.meas.quantile (θ * rankOf p₀.meas (z₀ 1)))
    (hb : ∀ i, IsLeast {b' : ℝ | z i (n - 1) ≤ b' ∧ ∃ x, ResidualsHold (p i).meas n (a i) b' x} (b i))
    (hb₀ : IsLeast {b' : ℝ | z₀ (n - 1) ≤ b' ∧ ∃ x, ResidualsHold p₀.meas n a₀ b' x} b₀) :
    Tendsto a atTop (𝓝 a₀) ∧
    (∀ b' : ℝ, z₀ (n - 1) < b' → b' < b₀ → residMin p₀.meas (n - 1) a₀ b' < 0) ∧ (∀ b' : ℝ, b₀ < b' → 0 < residMin p₀.meas (n - 1) a₀ b') ∧
    Tendsto b atTop (𝓝 b₀) := by sorry
-- N300, l. 13487
/-- **l. 13531–13551**: with `τ` and `n` fixed, the coordinate, the shifts and the scales converge uniformly. The data `D i`, `D₀` need not have a `C²` potential -/
theorem data_converge {D : ℕ → RankData} {D₀ : RankData} (hU : Conv (fun i => (D i).U) (fun i => (D i).p) D₀.U D₀.p) (hn : 3 ≤ D₀.n) (hτ : 0 < D₀.τ)
    (hs : ∀ i, (D i).n = D₀.n ∧ (D i).τ = D₀.τ) (hP : ∀ i, IsRescaled (D i).τ (D i).p (D i).P) (hP₀ : IsRescaled D₀.τ D₀.p D₀.P)
    (hg : ∀ i, IsRankCoordinate (D i).p.meas (D i).n (D i).z (D i).g) (hg₀ : IsRankCoordinate D₀.p.meas D₀.n D₀.z D₀.g) :
    TendstoUniformlyOn (fun i => (D i).ginv) D₀.ginv atTop (Icc 0 D₀.n) ∧ TendstoUniformlyOn (fun i => (D i).g) D₀.g atTop (Icc 0 1) ∧
    TendstoUniformlyOn (fun i => (D i).F) D₀.F atTop (Icc 0 1) ∧ TendstoUniformlyOn (fun i => (D i).Fm) D₀.Fm atTop (Icc 0 1) ∧
    TendstoUniformly (fun i s => (D i).P.meas.quantile (max ((D i).cut 1) (min s ((D i).cut ((D i).n - 1)))))
      (fun s => D₀.P.meas.quantile (max (D₀.cut 1) (min s (D₀.cut (D₀.n - 1))))) atTop ∧
    TendstoUniformly (fun i => (D i).L) D₀.L atTop ∧ TendstoUniformly (fun i => (D i).mu) D₀.mu atTop := by sorry
-- N300, l. 13487; l. 13493
/-- **l. 12050–12062**: the quadratic bounds at the mode, the mode itself, and the Gaussian bound of the density -/
theorem loose_mode : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsLoose U p → ∃ m : ℝ, deriv U m = 0 ∧ |m| ≤ C ∧
    c ≤ Real.exp (-U m) ∧ Real.exp (-U m) ≤ C ∧
    ∀ y, 1 / 4 * |y - m| ^ 2 ≤ U y - U m ∧ U y - U m ≤ |y - m| ^ 2 ∧ Real.exp (-U y) ≤ C * Real.exp (-(c * y ^ 2)) := by sorry
-- N300, l. 13487; l. 13493
/-- **l. 12185–12200, (sc:mills)**; for the targets of the text: `mills` -/
theorem loose_mills (j : ℕ) {α : ℝ} (hα : 0 < α) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsLoose U p →
    ∃ m : ℝ, deriv U m = 0 ∧ (∀ y, 1 / 2 * |y - m| ≤ |deriv U y| ∧ |deriv U y| ≤ 2 * |y - m|) ∧
      (∀ y ≥ m + 1, c * (lineDensity U y ^ α / deriv U y ^ (j + 1)) ≤ ∫ z in Ioi y, (z - y) ^ j * lineDensity U z ^ α ∧
        ∫ z in Ioi y, (z - y) ^ j * lineDensity U z ^ α ≤ C * (lineDensity U y ^ α / deriv U y ^ (j + 1))) ∧
      ∀ y ≤ m - 1, c * (lineDensity U y ^ α / |deriv U y| ^ (j + 1)) ≤
          ∫ z in Iio y, (y - z) ^ j * lineDensity U z ^ α ∧
        ∫ z in Iio y, (y - z) ^ j * lineDensity U z ^ α ≤ C * (lineDensity U y ^ α / |deriv U y| ^ (j + 1)) := by sorry
-- N300, l. 13487; l. 13493
/-- **l. 12200–12209**; for the targets of the text: `quantile_orders` -/
theorem loose_quantile_orders : (∃ s₀ c C : ℝ, 0 < s₀ ∧ s₀ < 1 / 2 ∧ 0 < c ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsLoose U p →
      ∀ s, 0 < s → s < s₀ → ∀ x, x = p.meas.quantile s ∨ x = p.meas.quantile (1 - s) →
        c * (lineDensity U x / |deriv U x|) ≤ s ∧ s ≤ C * (lineDensity U x / |deriv U x|) ∧
        c * |deriv U x| ^ 2 ≤ Real.log (1 / s) ∧ Real.log (1 / s) ≤ C * |deriv U x| ^ 2 ∧
        c * (s * √(Real.log (1 / s))) ≤ lineDensity U x ∧ lineDensity U x ≤ C * (s * √(Real.log (1 / s)))) ∧
    ∀ s₀, 0 < s₀ → s₀ < 1 / 2 → ∃ c C : ℝ, 0 < c ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsLoose U p →
      ∀ s ∈ Icc s₀ (1 - s₀), c ≤ lineDensity U (p.meas.quantile s) ∧ lineDensity U (p.meas.quantile s) ≤ C := by sorry
-- N300, l. 13487; l. 13493
/-- **l. 12209–12213, (sc:gausslip)**; for the targets of the text: `quantile_derivatives` -/
theorem loose_quantile_derivatives : ∃ c C : ℝ, 0 < c ∧ ∀ (U : ℝ → ℝ) (p P γ : PTwo ℝ) (τ : ℝ), IsLoose U p → 0 < τ →
    IsRescaled τ p P → γ.meas = gaussianReal 0 1 → ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun u => P.meas.quantile u) (τ * lineDensity U (p.meas.quantile s))⁻¹ s ∧
      ∃ a : ℝ, HasDerivAt (fun u => τ⁻¹ * γ.meas.quantile u) a s ∧
        c * (τ * lineDensity U (p.meas.quantile s))⁻¹ ≤ a ∧ a ≤ C * (τ * lineDensity U (p.meas.quantile s))⁻¹ := by sorry
-- N300, l. 13487; l. 13493
/-- **l. 12651–12659**; for the targets of the text: `translation_derivative` -/
theorem loose_translation {p : PTwo ℝ} {U : ℝ → ℝ} (hp : IsLoose U p) {a b : EReal} (hab : a < b) :
    HasDerivAt (fun t : ℝ => cellMean p.meas (a + t) (b + t))
      (1 - cov[fun y => y, deriv U; ProbabilityTheory.cond p.meas (cell a b)]) 0 ∧
    0 < cov[fun y => y, deriv U; ProbabilityTheory.cond p.meas (cell a b)] := by sorry
-- N300, l. 13487; l. 13493
/-- **l. 13181–13182**: the covariance through an independent copy, and the variance bound -/
theorem loose_covariance {p : PTwo ℝ} {U : ℝ → ℝ} (hp : IsLoose U p) {a b : EReal} (hab : a < b) :
    cov[fun y => y, deriv U; ProbabilityTheory.cond p.meas (cell a b)] =
      1 / 2 * ∫ z, (z.1 - z.2) * (deriv U z.1 - deriv U z.2) ∂((ProbabilityTheory.cond p.meas (cell a b)).prod (ProbabilityTheory.cond p.meas (cell a b))) ∧
    1 / 2 * Var[fun y => y; ProbabilityTheory.cond p.meas (cell a b)] ≤ cov[fun y => y, deriv U; ProbabilityTheory.cond p.meas (cell a b)] := by sorry
-- N300, l. 13487; l. 13493
/-- **l. 12819–12826, (sc:cellosc)**; for the targets of the text: `exists_cellosc` -/
theorem loose_cellosc {η : ℝ} (hη : 0 < η) : ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsLoose U p → ∀ n ≥ N₀, ∀ z : ℕ → EReal,
    IsLloyd p.meas ⊥ ⊤ n z → realCut z 1 ≤ mode U - 4 ∧ mode U + 4 ≤ realCut z (n - 1) ∧
    ∀ j, 0 < j → j + 1 < n → realCut z j < realCut z (j + 1) ∧ realCut z (j + 1) - realCut z j ≤ η ∧
      ∀ y ∈ Icc (realCut z j) (realCut z (j + 1)), (1 + |deriv U y|) * (realCut z (j + 1) - realCut z j) ≤ 50 := by sorry
-- N300, l. 13487; l. 13493
/-- **l. 12789–12792, (sc:thirds)**; for the targets of the text: `thirds` -/
theorem loose_thirds : ∃ C : ℝ, 1 ≤ C ∧ ∃ N₀ : ℕ, ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsLoose U p → ∀ n ≥ N₀, ∀ z : ℕ → EReal,
    IsOptimalPartition p.meas ⊥ ⊤ n z → ∀ j < n, C⁻¹ / n ≤ ∫ y in cell (z j) (z (j + 1)), lineDensity U y ^ (1 / 3 : ℝ) ∧
      ∫ y in cell (z j) (z (j + 1)), lineDensity U y ^ (1 / 3 : ℝ) ≤ C / n := by sorry
-- N300, l. 13487; l. 13493
/-- **l. 12913–12918, (sc:endorders)**; for the targets of the text: `end_orders` -/
theorem loose_end_orders : ∃ C : ℝ, 1 ≤ C ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsLoose U p → ∀ n ≥ N₀, ∀ z : ℕ → EReal,
    IsOptimalPartition p.meas ⊥ ⊤ n z → ∀ y m : ℝ, (y = realCut z (n - 1) ∧ m = p.meas.real (Ioi y)) ∨ (y = realCut z 1 ∧ m = p.meas.real (Iio y)) →
      C⁻¹ * √(Real.log n) ≤ |deriv U y| ∧ |deriv U y| ≤ C * √(Real.log n) ∧
      C⁻¹ * (Real.log n ^ (3 / 2 : ℝ) / n ^ 3) ≤ lineDensity U y ∧ lineDensity U y ≤ C * (Real.log n ^ (3 / 2 : ℝ) / n ^ 3) ∧
      C⁻¹ * (Real.log n / n ^ 3) ≤ m ∧ m ≤ C * (Real.log n / n ^ 3) := by sorry
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `RankData.Valid` with a target of the wider class -/
structure LooseValid (S : RankData) : Prop where
  target : IsLoose S.U S.p
  three_le : 3 ≤ S.n
  tau_pos : 0 < S.τ
  tau_le : S.τ ^ 2 ≤ min 1 (totalVar S.p)
  rescaled : IsRescaled S.τ S.p S.P
  coordinate : IsRankCoordinate S.p.meas S.n S.z S.g
-- N300, l. 13487; l. 13493
/-- **l. 12960–12980, (sc:localder)**; for the targets of the text: `local_derivatives` -/
theorem loose_local_derivatives : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ S : RankData, LooseValid S → N₀ ≤ S.n →
    (∀ s, S.τ * S.L s ≤ C * (√(Real.log S.n))⁻¹) ∧
    (∀ s, S.τ * |deriv S.U (S.τ * S.P.meas.quantile (max (S.cut 1) (min s (S.cut (S.n - 1)))))| ≤ C * (S.L s)⁻¹) ∧
    (∀ s t, |S.mu s - S.mu t| ≤ C * |s - t|) ∧
    ∀ s, s = 0 ∨ s = 1 → C⁻¹ * (S.K * S.n / √(Real.log S.n)) ≤ S.L s ∧ S.L s ≤ C * (S.K * S.n / √(Real.log S.n)) := by sorry
end
section
variable {q P p : PTwo ℝ} {f g U W : ℝ → ℝ} {τ : ℝ}
-- N300, l. 13487; l. 13493
/-- **l. 13225–13246 and 13268–13271**: the target has a Gaussian moment, every row has a log-concave density and a positive variance, with the consequences
of l. 13258–13267 and **(sc:halfmass)**; for the targets of the text: `IsDualPair.row_logConcave`, `exists_halfmass` -/
theorem loose_row : ∃ c₀ c C : ℝ, 0 < c₀ ∧ 0 < c ∧ 0 < C ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsLoose U p → ∀ τ : ℝ, 0 < τ → ∀ P : PTwo ℝ, IsRescaled τ p P →
    HasGaussianMoment P.meas ∧ ∀ (q : PTwo ℝ) (f g : ℝ → ℝ), IsDualPair unitCoeff q P f g → ∀ x,
      let lam := rowLaw unitCoeff P g x
      let b := condMean unitCoeff q P x
      let σ := √(variance id lam)
      (∃ w : ℝ → ℝ, ConvexOn ℝ univ w ∧ Integrable (fun y => Real.exp (-w y)) ∧ lam = volume.tilted fun y => -w y) ∧ LogConcaveTails lam ∧ 0 < σ ∧
        (∀ t : ℝ, 0 ≤ t → lam.real {y | t * σ ≤ |y - b|} ≤ C * Real.exp (-(c * t))) ∧
        Integrable (fun y => |y - b| ^ 3) lam ∧ ∫ y, |y - b| ^ 3 ∂lam ≤ C * σ ^ 3 ∧ c₀ ≤ lam.real (Iic b) ∧ c₀ ≤ lam.real (Ici b) := by sorry
end
-- N300, l. 13487; l. 13493
/-- **l. 13248 and (sc:secant)**, l. 13272–13284; for the targets of the text: `exists_secant` -/
theorem loose_secant : ∃ C : ℝ, 0 < C ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsLoose U p → ∀ τ : ℝ, 0 < τ → ∀ q P : PTwo ℝ, IsRescaled τ p P →
    (∀ x, 0 < rowSd q P x ∧ HasDerivAt (condMean unitCoeff q P) (rowSd q P x ^ 2) x) ∧
    (∀ x, ∃ D, HasDerivAt (fun x => (rowSd q P x)⁻¹) D x ∧ |D| ≤ C) ∧
    (∀ x z, |(rowSd q P z)⁻¹ - (rowSd q P x)⁻¹| ≤ C * |z - x|) ∧
    ∀ x z, rowSd q P x ^ 2 * |z - x| / (1 + C * rowSd q P x * |z - x|) ≤ |condMean unitCoeff q P z - condMean unitCoeff q P x| := by sorry
section
variable {q P : PTwo ℝ} {f g : ℝ → ℝ}
-- N300, l. 13487; l. 13493
/-- **Lemma (sc:crosslemma)**, l. 13286–13300, with (sc:halfmass) for the same constant; for the targets of the text: `cross_mean_bound` -/
theorem loose_cross_mean_bound : ∃ c₀ > 0, ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsLoose U p →
    ∀ τ : ℝ, 0 < τ → τ ^ 2 ≤ min 1 (totalVar p) → ∀ P q : PTwo ℝ, IsRescaled τ p P →
    (∀ f g, IsDualPair unitCoeff q P f g → ∀ x,
      c₀ ≤ (rowLaw unitCoeff P g x).real (Iic (condMean unitCoeff q P x)) ∧
      c₀ ≤ (rowLaw unitCoeff P g x).real (Ici (condMean unitCoeff q P x))) ∧
    ∀ x s Δ m : ℝ, q.meas.real (Iio x) ≤ s → s ≤ q.meas.real (Iic x) → 0 < Δ → 0 < m → m ≤ 1 - s →
      q.meas.real (Iic (x + Δ)) - s ≤ m →
      let a := rankMean P.meas s (s + m)
      let J (δ t : ℝ) : ℝ := ∫ u in Ici t, Real.exp (-δ * (u - t)) ∂P.meas
      (m = 1 - s → condMean unitCoeff q P x ≤ a) ∧
      (m < 1 - s → a < condMean unitCoeff q P x →
        c₀ ^ 2 * m ≤ J Δ a ∨
        ∃ t ∈ Icc a (P.meas.quantile (s + m)),
          condMean unitCoeff q P x - a ≤ 8 / Δ * √(J (Δ / 2) t / m)) := by sorry
end
end SGF.LimitText

end

end
