module

public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Stability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry
public import Mathlib

/-!
# Particle steps up to one for the Sinkhorn divergence on the line, part 5 of 5

Statements from M. Rosenzweig, *Convergence and nonconvergence of the Wasserstein gradient flow of the Sinkhorn
divergence*, manuscript dated December 26, 2026. Theorem 2.10 is stated again as the result to which this part of the
paper leads: On the line, from the standard Gaussian initial law, for centered targets exp(-U) with 1/2 <= U'' <= 2
and 0 < eps <= min(1, Var(p)), the iteration with constant step 0 < h <= 1 stays within C sqrt(eps) in W_2 of the
unregularized iteration, uniformly in the iteration index and the step, with an absolute constant C:
deterministically for the population iteration, and with probability tending to one as N and M tend to infinity, at
each fixed admissible eps, for the empirical iteration.

The configuration states 29 steps of the text, the proofs and the appendices (l. 13034 to 15148 of the manuscript),
for example: integration in ranks gives sc:row-error, including large eps; intervals and ranks obtained by inverting
backwards; distant preimage at distance ell; local scales at t change by e^{o(ell^2)} only; logarithmic shortfall
contradicting the forward bound.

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
/-- the variance `∫ |x - mean|² dq` -/
def totalVar (q : PTwo V) : ℝ := ∫ x, ‖x - ∫ y, y ∂q.meas‖ ^ 2 ∂q.meas
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `σ_q = e^{(|x|²/2 - f)/ε} q`, with `f` the symmetric self potential -/
def selfFactor (ε : Coeff) (q : PTwo V) (f : V → ℝ) : Measure V :=
  q.meas.withDensity fun x => ENNReal.ofReal (Real.exp ((‖x‖ ^ 2 / 2 - f x) / ε.1))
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
/-- the data are those of Appendix B: `p` is a target of the class, `n ≥ 3`, `0 < τ` with `τ² ≤ min(1, Var p)`, `P` is `p` rescaled by `τ`, and `z`, `g` are the cuts and the rank coordinate -/
structure Valid : Prop where
  target : IsRankTarget S.U S.p
  three_le : 3 ≤ S.n
  tau_pos : 0 < S.τ
  tau_le : S.τ ^ 2 ≤ min 1 (totalVar S.p)
  rescaled : IsRescaled S.τ S.p S.P
  coordinate : IsRankCoordinate S.p.meas S.n S.z S.g
/-- `g⁻¹` -/
def ginv : ℝ → ℝ := Function.invFunOn S.g (Icc 0 1)
/-- `F(s) = g⁻¹(min(n, g(s)+1))` -/
def F (s : ℝ) : ℝ := S.ginv (min S.n (S.g s + 1))
/-- `F_-(s) = g⁻¹(max(0, g(s)-1))` -/
def Fm (s : ℝ) : ℝ := S.ginv (max 0 (S.g s - 1))
/-- the mean `A(s)` of `P` over the ranks from `s` to `F(s)` -/
def A (s : ℝ) : ℝ := rankMean S.P.meas s (S.F s)
/-- the mean `A_-(s)` of `P` over the ranks from `F_-(s)` to `s` -/
def Am (s : ℝ) : ℝ := rankMean S.P.meas (S.Fm s) s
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
-- N298, l. 13401
/-- (sc:test) and its reflection. `w` is the essential diameter of `X_q` on `(u,v)`, which for the
left-continuous quantile is the diameter of its image. `high` selects the second line -/
def ShortIntervals (high : Prop) (b₀ R₀ : ℝ) (P₂ : ℕ) (q : Measure ℝ) : Prop :=
  ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∀ w : ℝ, 0 ≤ w → Metric.ediam (q.quantile '' Ioo u v) = ENNReal.ofReal w →
    (¬ high → w ≤ b₀ → v ≤ S.F u ∧ S.Fm v ≤ u) ∧
    (high → (w ≤ R₀ * S.L u → v ≤ S.F u + S.mu u * S.L u ^ (-(P₂ : ℤ)) * w) ∧
      (w ≤ R₀ * S.L v → S.Fm v - S.mu v * S.L v ^ (-(P₂ : ℤ)) * w ≤ u))
/-- the simultaneous inequalities (sc:terminal-ranks) fail, and so do the reflected ones -/
def TerminalRanks (bₑ κ₀ : ℝ) (H₁ : ℕ) (q : Measure ℝ) : Prop :=
  (let sₑ := S.cut (S.n - 1); let Lₑ := S.L 1; let η := (1 - sₑ) * Lₑ ^ (-(H₁ : ℤ))
   ¬ (Metric.ediam (q.quantile '' Ioo sₑ (1 - 4 * η)) ≤ ENNReal.ofReal (bₑ / Lₑ) ∧
      q.quantile (1 - η) ≤ S.A sₑ + bₑ * κ₀ * Lₑ)) ∧
  (let s₁ := S.cut 1; let L₁ := S.L 0; let η := s₁ * L₁ ^ (-(H₁ : ℤ))
   ¬ (Metric.ediam (q.quantile '' Ioo (4 * η) s₁) ≤ ENNReal.ofReal (bₑ / L₁) ∧
      S.Am s₁ - bₑ * κ₀ * L₁ ≤ q.upperQuantile η))
-- N299, l. 13420
/-- admissible laws for the population, at step `h`; both regimes are required at `h = 1/2` -/
def AdmissiblePop (ρ κ₀ : ℝ) (H₁ P₁ : ℕ) (h : ℝ) (q : Measure ℝ) : Prop :=
  (h ≤ 1 / 2 → S.ShortIntervals False 1 ρ (P₁ + 1) q) ∧
  (1 / 2 ≤ h → S.ShortIntervals True 1 ρ (P₁ + 1) q ∧ S.TerminalRanks 2 κ₀ H₁ q)
-- N299, l. 13420
/-- admissible laws for the samples, at step `h` -/
def AdmissibleEmp (ρ κ₀ : ℝ) (H₁ P₁ : ℕ) (h : ℝ) (q : Measure ℝ) : Prop :=
  (h ≤ 1 / 2 → S.ShortIntervals False (1 / 2) (ρ / 2) P₁ q) ∧
  (1 / 2 < h → S.ShortIntervals True (1 / 2) (ρ / 2) P₁ q ∧ S.TerminalRanks 1 κ₀ H₁ q)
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
namespace SGF
section
variable {q ν : PTwo ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `σ(x)`, the standard deviation of the row at `x`, by its variance `B'(x)` -/
def rowSd (q ν : PTwo ℝ) (x : ℝ) : ℝ := √(deriv (condMean unitCoeff q ν) x)
end
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the Gaussian weight `e^{-(x-z)²/2}` -/
def wt (x z : ℝ) : ℝ := Real.exp (-(x - z) ^ 2 / 2)
-- N335, l. 14366
/-- the self factor `b` of the law `q` -/
def rowFactor (q : PTwo ℝ) : Measure ℝ := selfFactor unitCoeff q (exists_isDualPair_self unitCoeff q).choose
-- N262, l. 12178
/-- the self displacement `B(x) = x - S(x)` -/
def selfDisp (q : PTwo ℝ) (x : ℝ) : ℝ := x - condMean unitCoeff q q x
namespace RankData
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N265, l. 12216
/-- the filter of valid data with `n` and `K` large -/
def big : Filter RankData := ⨅ K₀ : ℝ, 𝓟 {S | S.Valid ∧ K₀ ≤ S.n ∧ K₀ ≤ S.K}
end RankData
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N298, l. 13401
/-- `s` is a rank of `x`: `Φ_q(x-) ≤ s ≤ Φ_q(x)` -/
def IsRank (q : Measure ℝ) (x s : ℝ) : Prop := q.real (Iio x) ≤ s ∧ s ≤ q.real (Iic x)
section
variable {q : Measure ℝ} [IsProbabilityMeasure q]
namespace RankData
variable {S : RankData} {b₀ R₀ : ℝ} {P₂ : ℕ} {a b u v : ℝ}
-- N298, l. 13401
/-- the second line of (sc:test) and its reflection, for ranks of positions in `[a, b]` -/
def TestHigh (S : RankData) (R₀ : ℝ) (P₂ : ℕ) (q : Measure ℝ) : Prop := ∀ a b u v : ℝ, q.real (Iio a) ≤ u → u < v →
  v ≤ q.real (Iic b) → a ≤ b →
    (b - a ≤ R₀ * S.L u → v ≤ S.F u + S.mu u * S.L u ^ (-(P₂ : ℤ)) * (b - a)) ∧
    (b - a ≤ R₀ * S.L v → S.Fm v - S.mu v * S.L v ^ (-(P₂ : ℤ)) * (b - a) ≤ u)
end RankData
end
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
/-- the two cases of l. 12152 for `𝖢 = B_{q,ν}`: the population, `ν = P`; the particles, on the event (sc:approxC), for an input `q` with the
Gaussian moment bound of l. 12246. `R_τ = τ^{-10}` -/
def CloseCross (S : RankData) (a₀ C₀ : ℝ) (q ν : PTwo ℝ) : Prop :=
  ν = S.P ∨ HasGaussianMoment ν.meas ∧ GaussianMomentLE (a₀ * S.τ ^ 2) C₀ q.meas ∧
    ∀ x ∈ Icc (-(1 / S.τ ^ 10)) (1 / S.τ ^ 10), ∀ y ∈ Icc (-(1 / S.τ ^ 10)) (1 / S.τ ^ 10),
    |condMean unitCoeff q ν x - condMean unitCoeff q S.P x| + |deriv (condMean unitCoeff q ν) y - deriv (condMean unitCoeff q S.P) y| ≤
      Real.exp (-(1 / S.τ ^ 40))
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the laws at the times `j` for a constant step -/
def orbit (ν q₀ : PTwo ℝ) (h : ℝ) (j : ℕ) : PTwo ℝ := iterate unitCoeff ν (fun _ => h) q₀ j
/-- the two cases of l. 12152, for `1/2 ≤ h ≤ 1`: the population, started from the rescaled Gaussian law `Γ`; the particles on the event (sc:approxC),
(sc:sample-tolerance). `CloseCross` contains the Gaussian moments of the iterates. The quantile bound is for both one-sided quantiles, on the ranks
`[τ^5, 1 - τ^5]`: in this form it is preserved by reflection, see `data_neg`, and it follows from (sc:sample-tolerance), see `data_of_tolerance` -/
structure Data (S : RankData) (a₀ C₀ : ℝ) (Γ q₀ ν : PTwo ℝ) (h : ℝ) : Prop where
  gauss : Γ.meas = (gaussianReal 0 1).map fun x => x / S.τ
  step : h ∈ Icc (1 / 2 : ℝ) 1
  laws : (q₀ = Γ ∧ ν = S.P) ∨ (HasGaussianMoment ν.meas ∧ (∀ j, CloseCross S a₀ C₀ (orbit ν q₀ h j) ν) ∧
    wassersteinEDist 4 q₀.meas Γ.meas + wassersteinEDist 4 ν.meas S.P.meas ≤ ENNReal.ofReal (Real.exp (-(1 / S.τ ^ 40))) ∧
    ∀ s ∈ Icc (S.τ ^ 5) (1 - S.τ ^ 5), |q₀.meas.quantile s - Γ.meas.quantile s| ≤ Real.exp (-(1 / S.τ ^ 40)) ∧
      |q₀.meas.upperQuantile s - Γ.meas.quantile s| ≤ Real.exp (-(1 / S.τ ^ 40)))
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
end RankData
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the output law `q⁺ = T_# q` -/
def out (q ν : PTwo ℝ) (h : ℝ) : Measure ℝ := (step unitCoeff ν h q).meas
namespace RankData
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `(u', v')` are ranks of positions in `I' = [a, b]` for the law `μ'`, and they differ from `u`, `F(u)` by at most `ϑ μ(u)`, where
`u ≤ s_e`: the ordinary violation, the terminal one, where `u = s_e`, `F(u) = 1`, and the perturbed ranks of l. 13955–13959 -/
structure Packet (S : RankData) (ϑ : ℝ) (μ' : Measure ℝ) (u u' v' a b : ℝ) : Prop where
  rank : u ∈ Icc 0 (S.cut (S.n - 1))
  left : |u' - u| ≤ ϑ * S.mu u
  right : |v' - S.F u| ≤ ϑ * S.mu u
  le : a ≤ b
  lower : μ'.real (Iio a) ≤ u'
  upper : v' ≤ μ'.real (Iic b)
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
-- N321, l. 14099; N322, l. 14105; N323, l. 14150
/-- **lines 14082–14157, (sc:trimcompressed), (sc:mainbranch), (sc:errors)**: the constants `c`, `C` are fixed before `ρ₀`, l. 13469 -/
theorem main_branch : ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ → ∃ ϑ c C ρ₀ : ℝ, 0 < ϑ ∧ 0 < c ∧ 1 ≤ C ∧ 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧
    ∀ R₀ : ℝ, 0 < R₀ → R₀ ≤ ρ₀ → ∀ P₂ : ℕ, 5 ≤ P₂ → ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ q ν : PTwo ℝ, S.TestHigh R₀ P₂ q.meas →
      CloseCross S a₀ C₀ q ν → ∀ h ∈ Icc (1 / 2 : ℝ) 1, ∀ u u' v' a b : ℝ, Packet S ϑ (out q ν h) u u' v' a b → b - a ≤ R₀ * S.L u →
        ∃ x a' b' : ℝ, Branch S α c C R₀ q ν h u u' v' a b x a' b' := by sorry
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N314, l. 13935
/-- the violations for `h > 1/2`: (sc:first) for the ordinary case, and l. 13943–13947 for the terminal case. `[a,b]` is the interval `I` -/
def Violation (S : RankData) (R₀ bₑ κ₀ : ℝ) (P₂ H₁ : ℕ) (μ' : Measure ℝ) (u v a b : ℝ) : Prop :=
  a ≤ b ∧ μ'.real (Iio a) ≤ u ∧ v ≤ μ'.real (Iic b) ∧
  ((0 ≤ u ∧ u < S.cut (S.n - 1) ∧ b - a ≤ R₀ * S.L u ∧ S.mu u * S.L u ^ (-(P₂ : ℤ)) * (b - a) < v - S.F u ∧
      v - S.F u ≤ 2 * S.mu u * S.L u ^ (1 - (P₂ : ℤ))) ∨
    (u = S.cut (S.n - 1) ∧ v = 1 - 4 * ((1 - u) * S.L 1 ^ (-(H₁ : ℤ))) ∧ b - a ≤ bₑ / S.L 1 ∧
      μ'.quantile (1 - (1 - u) * S.L 1 ^ (-(H₁ : ℤ))) ≤ S.A u + bₑ * κ₀ * S.L 1))
/-- `J = ⌈10 log₂ L⌉`, l. 14180 -/
def backSteps (S : RankData) (u : ℝ) : ℕ := ⌈10 * Real.logb 2 (S.L u)⌉₊
-- N325, l. 14191
/-- **lines 14180–14199, (sc:repeated)**: the interval pulled back along the increasing branches from time `k + 1` to the times `j` with `j ≥ k - J` -/
theorem backward : ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ → ∃ c C ρ₀ : ℝ, 0 < c ∧ 1 ≤ C ∧ 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ ∀ R₀ : ℝ, 0 < R₀ → R₀ ≤ ρ₀ →
    ∀ P₂ H₁ : ℕ, 5 ≤ P₂ → 1 ≤ H₁ → ∀ bₑ κ₀ a₀ C₀ : ℝ, 0 < bₑ → bₑ ≤ 2 → 0 < a₀ → ∀ᶠ S in big, ∀ (q₀ ν : PTwo ℝ) (h : ℝ) (k : ℕ), h ∈ Icc (1 / 2 : ℝ) 1 →
      let Q : ℕ → PTwo ℝ := iterate unitCoeff ν (fun _ => h) q₀
      (∀ j ≤ k, S.TestHigh R₀ P₂ (Q j).meas ∧ CloseCross S a₀ C₀ (Q j) ν) → ∀ u v a b : ℝ, Violation S R₀ bₑ κ₀ P₂ H₁ (Q (k + 1)).meas u v a b →
        ∃ uj vj aj bj xj : ℕ → ℝ, uj (k + 1) = u ∧ vj (k + 1) = v ∧ aj (k + 1) = a ∧ bj (k + 1) = b ∧
          ∀ j ≤ k, k ≤ j + backSteps S u →
            Branch S α c C R₀ (Q j) ν h u (uj (j + 1)) (vj (j + 1)) (aj (j + 1)) (bj (j + 1)) (xj j) (aj j) (bj j) ∧
            StrictMonoOn (mapT (Q j) ν h) (Icc (aj j) (bj j)) ∧ mapT (Q j) ν h '' Icc (aj j) (bj j) = Icc (aj (j + 1)) (bj (j + 1)) ∧
            bj j - aj j ≤ (C / S.L u ^ 2) ^ (k + 1 - j) * (b - a) ∧ bj j - aj j ≤ C * S.L u ^ (-3 : ℤ) ∧
            |uj j - u| + |vj j - v| ≤ C * S.mu u * Real.exp (-(c * S.L u ^ 2)) ∧
            (Q j).meas.real (Iio (aj j)) ≤ uj j ∧ vj j ≤ (Q j).meas.real (Iic (bj j)) ∧ (Q j).meas.quantile (vj j) ∈ Icc (aj j) (bj j) := by sorry
-- N330, l. 14334; N334, l. 14344
/-- **l. 14343–14349, (sc:nearunit), with l. 14180–14199**: a violation at time `k+1` after admissible laws gives a chain, with `m = μ(u)`, `L = L(u)`, `c_* = A(u)`,
`s_* = (u+v)/2`, and the increasing branch at each step. The exponents are those of l. 13387 with `D = 8`, `β = 1/4` -/
theorem chain : ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ → ∃ c C A c₀ ρ₀ : ℝ, 0 < c ∧ 1 ≤ C ∧ 1 ≤ A ∧ 0 < c₀ ∧ 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ ∀ R₀ : ℝ, 0 < R₀ → R₀ ≤ ρ₀ →
    ∀ P₂ H₁ : ℕ, 43200 < H₁ → H₁ + 100 < P₂ → ∀ bₑ κ₀ a₀ C₀ : ℝ, 0 < bₑ → bₑ ≤ 2 → 0 < a₀ → ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h →
      ∀ k : ℕ, (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → ∀ u v a b : ℝ, Violation S R₀ bₑ κ₀ P₂ H₁ (orbit ν q₀ h (k + 1)).meas u v a b →
        ∃ uj vj aj bj xj : ℕ → ℝ, uj (k + 1) = u ∧ vj (k + 1) = v ∧ aj (k + 1) = a ∧ bj (k + 1) = b ∧
          Chain S A c₀ (orbit ν q₀ h) ν h k (backSteps S u) (S.mu u) (S.L u) (S.A u) ((u + v) / 2) uj vj aj bj ∧
          ∀ j ≤ k, k ≤ j + backSteps S u →
            Branch S α c C R₀ (orbit ν q₀ h j) ν h u (uj (j + 1)) (vj (j + 1)) (aj (j + 1)) (bj (j + 1)) (xj j) (aj j) (bj j) := by sorry
-- N342, l. 14607
/-- **l. 14597–14610, (sc:otherside)**: the ranks below `v_j`, for `k - J ≤ j < k` -/
theorem other_side {A c₀ R R₀ : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 1 ≤ R) (hR₀ : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ),
      (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj → ∀ j < k, k ≤ j + J →
        ∀ s : ℝ, vj k ≤ s → s < 1 → |S.P.meas.quantile s - cs| ≤ R * L →
          volume.real {t ∈ Ioo 0 (vj j) | (orbit ν q₀ h (j + 1)).meas.quantile ss + h * (S.P.meas.quantile s - cs) <
            mapT (orbit ν q₀ h j) ν h ((orbit ν q₀ h j).meas.quantile t)} ≤ C * m * Real.exp (-(c * L ^ 2)) := by sorry
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the increasing branch at time `k`, centred at `x = x_*`, in a form that is preserved by reflection: l. 14092–14157 and (sc:trim). `[a,b]` is the
interval `I`, `[a',b']` its inverse `I_k` on the branch, `x ± 1/L` are `x_±` -/
structure Centre (c C : ℝ) (q ν : PTwo ℝ) (h m L a b a' b' x : ℝ) : Prop where
  half : x - (2 * L)⁻¹ ≤ a' ∧ a' ≤ b' ∧ b' ≤ x + (2 * L)⁻¹
  image : mapT q ν h a' = a ∧ mapT q ν h b' = b
  slope : ∀ z, |z - x| ≤ L⁻¹ → c * L ^ 2 ≤ deriv (mapT q ν h) z ∧ |selfDisp q z| ≤ C
  trim : a - C ≤ mapH q ν h x ∧ mapH q ν h x ≤ b + C
  ends : c * L ≤ mapH q ν h (x + L⁻¹) - b ∧ c * L ≤ a - mapH q ν h (x - L⁻¹)
  right : ∀ y, x + L⁻¹ ≤ y → c * L ≤ condMean unitCoeff q ν y - condMean unitCoeff q ν x
  left : ∀ y, y ≤ x - L⁻¹ → c * L ≤ condMean unitCoeff q ν x - condMean unitCoeff q ν y
  other : q.meas.real {z | z < x - L⁻¹ ∧ a ≤ mapT q ν h z} + q.meas.real {z | x + L⁻¹ < z ∧ mapT q ν h z ≤ b} ≤ C * m * Real.exp (-(c * L ^ 2))
/-- the data of Subsections `sc:twoquant` and `sc:remote`: `m`, `L` the scales, `cs = c_*`, `ss = s_*`, `x = x_*`; `(u_j, v_j)`, `[a_j, b_j]` the ranks and the
intervals of (sc:repeated) -/
structure Cfg where
  (S : RankData) (Γ q₀ ν : PTwo ℝ) (h : ℝ) (k J : ℕ) (m L cs ss x : ℝ) (uj vj aj bj : ℕ → ℝ)
namespace Cfg
variable (w : Cfg)
/-- the law `q = q_k` -/
def q : PTwo ℝ := orbit w.ν w.q₀ w.h w.k
/-- the position `x_k = X_k(s_*)`, which is called `x` in Subsection `sc:remote` -/
def xk : ℝ := w.q.meas.quantile w.ss
/-- `T = T_k` -/
def T (y : ℝ) : ℝ := mapT w.q w.ν w.h y
/-- `t = 𝖢°(y)`, l. 14695 -/
def t (y : ℝ) : ℝ := condMean unitCoeff w.q w.S.P y
/-- `r = Φ_q(y)` -/
def r (y : ℝ) : ℝ := w.q.meas.real (Iic y)
/-- `Φ = Φ_P` -/
def Phi (z : ℝ) : ℝ := w.S.P.meas.real (Iic z)
/-- the density `P(z)` of the rescaled target -/
def dens (z : ℝ) : ℝ := w.S.τ * lineDensity w.S.U (w.S.τ * z)
/-- the range of `y`: all positions for the population, `|y| ≤ R_τ` for the samples, l. 14658 -/
def Range (y : ℝ) : Prop := (w.q₀ = w.Γ ∧ w.ν = w.S.P) ∨ |y| ≤ 1 / w.S.τ ^ 10
/-- the assumptions: (sc:test) up to time `k`, the chain of intervals from the violation at time `k + 1`, `k ≥ J`, `k ≥ J_τ` for the samples, and the increasing
branch at time `k` -/
structure Ok (A c₀ c C R₀ : ℝ) (P₂ : ℕ) (a₀ C₀ : ℝ) : Prop where
  data : Data w.S a₀ C₀ w.Γ w.q₀ w.ν w.h
  test : ∀ j ≤ w.k, w.S.TestHigh R₀ P₂ (orbit w.ν w.q₀ w.h j).meas
  chain : Chain w.S A c₀ (orbit w.ν w.q₀ w.h) w.ν w.h w.k w.J w.m w.L w.cs w.ss w.uj w.vj w.aj w.bj
  enough : w.J ≤ w.k
  late : (w.q₀ = w.Γ ∧ w.ν = w.S.P) ∨ ⌈1 / w.S.τ ^ 2⌉₊ ≤ w.k
  centre : Centre c C w.q w.ν w.h w.m w.L (w.aj (w.k + 1)) (w.bj (w.k + 1)) (w.aj w.k) (w.bj w.k) w.x
/-- the position `y` to the right of the branch, with `t = c_* + ℓ + O(1/L)`, `ℓ ≥ c₁ L` and `𝖲(y) - y ≥ θ ℓ` -/
structure Long (c₁ C₁ θ y l : ℝ) : Prop where
  right : w.x + w.L⁻¹ ≤ y
  range : w.Range y
  large : c₁ * w.L ≤ l
  target : |w.t y - w.cs - l| ≤ C₁ * w.L⁻¹
  self : θ * l ≤ -selfDisp w.q y
end Cfg
/-- the terminal violation, l. 13943–13947: `u = s_e`, `v = 1 - 4 η_e`, `c_* = a_e`, and the bounds of (sc:terminal-ranks) at time `k + 1` -/
structure Cfg.Terminal (w : Cfg) (bₑ κ₀ : ℝ) (H₁ : ℕ) : Prop where
  rank : w.uj (w.k + 1) = w.S.cut (w.S.n - 1) ∧
    w.vj (w.k + 1) = 1 - 4 * ((1 - w.S.cut (w.S.n - 1)) * w.S.L 1 ^ (-(H₁ : ℤ)))
  scales : w.m = w.S.mu (w.S.cut (w.S.n - 1)) ∧ w.L = w.S.L (w.S.cut (w.S.n - 1)) ∧ w.cs = w.S.A (w.S.cut (w.S.n - 1))
  width : w.bj (w.k + 1) - w.aj (w.k + 1) ≤ bₑ / w.S.L 1
  high : (orbit w.ν w.q₀ w.h (w.k + 1)).meas.quantile (1 - (1 - w.S.cut (w.S.n - 1)) * w.S.L 1 ^ (-(H₁ : ℤ))) ≤
    w.S.A (w.S.cut (w.S.n - 1)) + bₑ * κ₀ * w.S.L 1
/-- `A₀ = a_e + b_e κ₀ L_e`, l. 14997 -/
def Cfg.top (w : Cfg) (bₑ κ₀ : ℝ) : ℝ := w.S.A (w.S.cut (w.S.n - 1)) + bₑ * κ₀ * w.S.L 1
-- N343, l. 14713
/-- **l. 14092–14157, 14693–14698 and (sc:trim)**: the branch at time `k` gives `Centre` -/
theorem centre : ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ → ∀ c C : ℝ, 0 < c → 1 ≤ C → ∃ ϑ C' : ℝ, 0 < ϑ ∧ 1 ≤ C' ∧ ∀ R₀ : ℝ, 0 < R₀ → R₀ ≤ 1 → ∀ P₂ : ℕ, 5 ≤ P₂ →
    ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ q ν : PTwo ℝ, S.TestHigh R₀ P₂ q.meas → CloseCross S a₀ C₀ q ν → ∀ h ∈ Icc (1 / 2 : ℝ) 1,
      ∀ u u' v' a b x a' b' : ℝ, Packet S ϑ (out q ν h) u u' v' a b → Branch S α c C R₀ q ν h u u' v' a b x a' b' →
        Centre c C' q ν h (S.mu u) (S.L u) a b a' b' x := by sorry
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the density of the rescaled target -/
def rdens (S : RankData) (z : ℝ) : ℝ := S.τ * lineDensity S.U (S.τ * z)
-- N349, l. 14777; N350, l. 14785
/-- (sc:scoret), (sc:stats) with small constants, for `|t - c_*| ≤ D ℓ`, `ℓ ≥ c₁ L` -/
theorem far_stats {A c₁ D : ℝ} (hA : 1 ≤ A) (h₁ : 0 < c₁) (hD : 0 < D) : ∀ ε > 0, ∀ᶠ S in big, ∀ {c₀ h m L cs ss : ℝ} {Q : ℕ → PTwo ℝ} {ν : PTwo ℝ} {k J : ℕ}
    {uj vj aj bj : ℕ → ℝ}, Chain S A c₀ Q ν h k J m L cs ss uj vj aj bj → ∀ t l : ℝ, c₁ * L ≤ l → |t - cs| ≤ D * l →
      S.Valid ∧ 0 < m ∧ ε⁻¹ ≤ L ∧ ε⁻¹ ≤ l ∧ S.τ ≤ ε ∧ S.τ * |deriv S.U (S.τ * t)| ≤ ε * l ∧ m / L * Real.exp (-(ε * l ^ 2)) ≤ S.rdens t ∧
        S.rdens t ≤ m / L * Real.exp (ε * l ^ 2) ∧ S.mu (S.P.meas.real (Iic t)) ≤ m * Real.exp (ε * l ^ 2) := by sorry
-- N343, l. 14713
/-- **l. 14693–14718, (sc:ell)**: a second preimage to the right. `c₁` depends neither on `R₀` nor on `κ₀`, l. 15016 -/
theorem ell {A c₀ c C : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 1 ≤ C) : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ R₀ : ℝ, 0 < R₀ → ∀ P₂ : ℕ, 43300 < P₂ →
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ → ∀ y, w.x + w.L⁻¹ ≤ y → w.Range y →
      c₁ * w.L ≤ w.t y - w.cs - C₁ * w.L⁻¹ ∧ w.vj w.k ≤ w.r y ∧
      (w.T y ∈ Icc (w.aj (w.k + 1)) (w.bj (w.k + 1)) → w.Long c₁ C₁ 1 y (w.t y - w.cs - C₁ * w.L⁻¹)) := by sorry
-- N347, l. 14755; N348, l. 14757; N351, l. 14804
/-- **l. 14752–14827, (sc:rt), (sc:ys)**, with (sc:murupper); for `θ = 1` the text, for smaller `θ` l. 15017–15023 and l. 15030–15035 -/
theorem target_rank {A c₀ c C R₀ c₁ C₁ θ : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 1 ≤ C) (hR : 0 < R₀) (h₁ : 0 < c₁) (hC₁ : 0 < C₁) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    {P₂ : ℕ} (hP : 43300 < P₂) : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ δ > 0, ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ →
      ∀ y l, w.Long c₁ C₁ θ y l → let t := w.t y; let r := w.r y; let s := r + w.dens t / l
        |r - w.Phi t| ≤ C₂ * w.dens t / l ∧ 0 < r ∧ s < 1 ∧
        |S.P.meas.quantile r - t| + |S.P.meas.quantile s - t| ≤ C₂ / l ∧ y + θ * l / 2 < w.q.meas.quantile s ∧
        S.mu r ≤ w.m * Real.exp (δ * l ^ 2) ∧ S.mu r * Real.exp (-(δ * l ^ 2)) ≤ δ * (w.dens t / l) := by sorry
-- N352, l. 14832
/-- **l. 14829–14840, (sc:Drough)**, from `𝖲(y) - y ≥ θ ℓ` -/
theorem rough_distance {A c₀ c C R₀ c₁ C₁ θ : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 1 ≤ C) (hR : 0 < R₀) (h₁ : 0 < c₁) (hC₁ : 0 < C₁) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    {P₂ : ℕ} (hP : 43300 < P₂) : ∀ δ > 0, ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ →
      ∀ y l, w.Long c₁ C₁ θ y l → (θ - δ) * l ≤ y - w.xk := by sorry
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `J_τ = ⌈τ^{-2}⌉` -/
def firstTime (τ : ℝ) : ℕ := ⌈1 / τ ^ 2⌉₊
/-- the assertion of (sc:barrierS) at one time, on both sides -/
def Barrier (τ H₀ : ℝ) (P₀ : ℕ) (q ν : PTwo ℝ) (h : ℝ) : Prop := ∀ A₀ : ℝ, |A₀| ≤ H₀ / τ ^ 3 →
  (τ ^ P₀ ≤ q.meas.real (Ici A₀) → ∀ y : ℝ, 1 / τ ^ 10 ≤ y → A₀ < mapT q ν h y) ∧
  (τ ^ P₀ ≤ q.meas.real (Iic A₀) → ∀ y : ℝ, y ≤ -(1 / τ ^ 10) → mapT q ν h y < A₀)
end RankData
end SGF
namespace SGF.StepText
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- Lebesgue measure on the ranks `(0,1)` -/
def ranks : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
/-- `‖B_{q,ν}(X_q) - X_p‖` in `L²(0,1)`, l. 1892 and 8446 -/
def rankError (ε : Coeff) (p q ν : PTwo ℝ) : ℝ≥0∞ := eLpNorm (fun u => condMean ε q ν (q.meas.quantile u) - p.meas.quantile u) 2 ranks
end SGF.StepText
namespace SGF
namespace RankData
-- N353, l. 14844
/-- **l. 14844–14913**: the forward bound for long distances: if `ℓ ≥ R L` and `Y(s) - c_* ≤ ℓ + C₂`, then `X_k(s) - x_k ≤ (1+δ) ℓ`. For the samples the rank must
not be extreme -/
theorem long_forward {A c₀ c C R₀ C₂ : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 1 ≤ C) (hR : 0 < R₀) (hC₂ : 0 < C₂) {P₂ : ℕ} (hP : 43300 < P₂) :
    ∀ δ > 0, ∃ R : ℝ, 1 ≤ R ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ → ∀ l s : ℝ, R * w.L ≤ l → w.vj w.k ≤ s → s < 1 →
      S.P.meas.quantile s - w.cs ≤ l + C₂ → (w.q₀ = w.Γ ∧ w.ν = S.P) ∨ Real.exp (-(1 / S.τ ^ 30)) ≤ 1 - s →
        S.L s ≤ δ * l ∧ w.q.meas.quantile s - w.xk ≤ (1 + δ) * l := by sorry
-- N353, l. 14844
/-- the bound for the rank at a time `k ≥ J_τ` -/
theorem late_rank {A c₀ c C R₀ : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hR : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) :
    ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ → ⌈1 / S.τ ^ 2⌉₊ ≤ w.k → ∀ y, |y| ≤ 1 / S.τ ^ 10 →
      ∀ s ∈ Ioo (0 : ℝ) 1, |S.P.meas.quantile s - w.t y| ≤ 1 → Real.exp (-(1 / S.τ ^ 30)) ≤ 1 - s := by sorry
-- N353, l. 14844
/-- **l. 14842–14844 and 14913–14918**: `ℓ ≤ R L`. The contradiction needs `𝖲(y) - y ≥ θ ℓ` with some `θ > 2/3` only, which is used at l. 15030–15036 -/
theorem comparable {A c₀ c C R₀ c₁ C₁ θ : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 1 ≤ C) (hR : 0 < R₀) (h₁ : 0 < c₁) (hC₁ : 0 < C₁) (hθ : 2 / 3 < θ) (hθ1 : θ ≤ 1)
    {P₂ : ℕ} (hP : 43300 < P₂) : ∃ R : ℝ, 1 ≤ R ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ →
      ∀ y l, w.Long c₁ C₁ θ y l → l ≤ R * w.L := by sorry
-- N354, l. 14924
/-- **l. 14922–14928, (sc:twol)** -/
theorem two_ell {A c₀ c C R₀ c₁ C₁ R : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 1 ≤ C) (hR₀ : 0 < R₀) (h₁ : 0 < c₁) (hC₁ : 0 < C₁) (hR : 1 ≤ R)
    {P₂ : ℕ} (hP : 43300 < P₂) : ∃ C₂ : ℝ, 1 ≤ C₂ ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ →
      ∀ y l, w.Long c₁ C₁ 1 y l → l ≤ R * w.L → let s := w.r y + w.dens (w.t y) / l
        w.q.meas.quantile s - w.xk ≤ 2 * l + C₂ / l ∧ y - w.xk ≤ 3 * l ∧ C₂⁻¹ * (w.m / w.L) ≤ w.dens (w.t y) ∧ w.dens (w.t y) ≤ C₂ * (w.m / w.L) ∧
        C₂⁻¹ * w.m ≤ S.mu (w.r y) ∧ S.mu (w.r y) ≤ C₂ * w.m := by sorry
-- N355, l. 14929
/-- **l. 14928–14944, (sc:fineplus)** -/
theorem fine_plus {A c₀ c C R₀ c₁ C₁ R : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 1 ≤ C) (hR₀ : 0 < R₀) (h₁ : 0 < c₁) (hC₁ : 0 < C₁) (hR : 1 ≤ R)
    {P₂ : ℕ} (hP : 43300 < P₂) : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ →
      ∀ y l, w.Long c₁ C₁ 1 y l → l ≤ R * w.L →
        ∫ z in Ioi (y + l), (z - y - l) * wt y z ∂rowFactor w.q ≤ C₂ * √w.m * Real.exp (-l ^ 2 / 2) / l := by sorry
-- N356, l. 14967
/-- **l. 14951–14969, (sc:shortfall)**, with the lower bound of l. 14963 for the distance -/
theorem shortfall {A c₀ c C R₀ c₁ C₁ R : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 1 ≤ C) (hR₀ : 0 < R₀) (h₁ : 0 < c₁) (hC₁ : 0 < C₁) (hR : 1 ≤ R)
    {P₂ : ℕ} (hP : 43300 < P₂) : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ →
      ∀ y l, w.Long c₁ C₁ 1 y l → l ≤ R * w.L → let s := w.r y + w.dens (w.t y) / l
        l + (2 * Real.log l - C₂) / l ≤ y - w.xk ∧ 0 < w.q.meas.quantile s - y ∧ w.q.meas.quantile s - y ≤ l - (2 * Real.log l - C₂) / l := by sorry
-- N356, l. 14967
/-- **l. 14970–14992**: the mass between `y` and `X(s)` makes the left side of (sc:signed) larger than (sc:fineplus) allows -/
theorem signed_lower {A c₀ c C R₀ c₁ C₁ R : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 1 ≤ C) (hR₀ : 0 < R₀) (h₁ : 0 < c₁) (hC₁ : 0 < C₁) (hR : 1 ≤ R)
    {P₂ : ℕ} (hP : 43300 < P₂) : ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ →
      ∀ y l, w.Long c₁ C₁ 1 y l → l ≤ R * w.L →
        c₂ * √w.m * (Real.log l / l) * Real.exp (-l ^ 2 / 2) ≤ ∫ z in Iio (y + l), (l - (z - y)) * wt y z ∂rowFactor w.q := by sorry
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N356, l. 14967
/-- **l. 14654–14663 and 14992–14993**: no second preimage of `I` in the range of `y`, on either side; and by continuity `T` lies on the right side of `I` there -/
theorem no_second_preimage {A c₀ c C R₀ : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 1 ≤ C) (hR : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) :
    ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ → ∀ y, w.Range y →
      (w.T y ∈ Icc (w.aj (w.k + 1)) (w.bj (w.k + 1)) → w.x - w.L⁻¹ < y ∧ y < w.x + w.L⁻¹) ∧
      (w.x + w.L⁻¹ ≤ y → w.bj (w.k + 1) < w.T y) ∧ (y ≤ w.x - w.L⁻¹ → w.T y < w.aj (w.k + 1)) := by sorry
-- N357, l. 15001
/-- **l. 14995–15037, (sc:wedgeref)**: the bound `κ₁` for `κ₀` is fixed before `R₀`, l. 13476 and l. 15016 -/
theorem wedge {A c₀ c C : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 1 ≤ C) : ∃ κ₁ c₂ : ℝ, 0 < κ₁ ∧ 0 < c₂ ∧ ∀ κ₀ : ℝ, 0 < κ₀ → κ₀ ≤ κ₁ → ∀ bₑ : ℝ, 0 < bₑ → bₑ ≤ 2 →
    ∀ R₀ : ℝ, 0 < R₀ → ∀ P₂ H₁ : ℕ, 43200 < H₁ → H₁ + 100 < P₂ → ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ →
      w.Terminal bₑ κ₀ H₁ → c₂ * w.L ≤ w.T (w.x + w.L⁻¹) - w.top bₑ κ₀ ∧ ∀ y, w.x + w.L⁻¹ ≤ y → w.Range y → w.top bₑ κ₀ < w.T y := by sorry
-- N358, l. 15042
/-- **l. 15039–15051**: the inverse `J⁺ = [a_k, b⁺]` of `[inf I, A₀]` on the increasing branch, and the ranks of `[inf I, A₀]` for the output -/
theorem long_inverse {A c₀ c C : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 1 ≤ C) : ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ κ₀ : ℝ, 0 < κ₀ → κ₀ ≤ κ₁ → ∀ bₑ : ℝ, 0 < bₑ → bₑ ≤ 2 →
    ∀ R₀ : ℝ, 0 < R₀ → ∀ P₂ H₁ : ℕ, 43200 < H₁ → H₁ + 100 < P₂ → ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ →
      w.Terminal bₑ κ₀ H₁ → ∃ b' : ℝ, w.bj w.k ≤ b' ∧ b' < w.x + w.L⁻¹ ∧ StrictMonoOn w.T (Icc (w.x - w.L⁻¹) (w.x + w.L⁻¹)) ∧
        w.T '' Icc (w.aj w.k) b' = Icc (w.aj (w.k + 1)) (w.top bₑ κ₀) ∧ b' - w.aj w.k ≤ 1 / S.L 1 ∧
        (orbit w.ν w.q₀ w.h (w.k + 1)).meas.real (Iio (w.aj (w.k + 1))) ≤ S.cut (S.n - 1) ∧
        1 - (1 - S.cut (S.n - 1)) * S.L 1 ^ (-(H₁ : ℤ)) ≤ (orbit w.ν w.q₀ w.h (w.k + 1)).meas.real (Iic (w.top bₑ κ₀)) := by sorry
-- N360, l. 15148
/-- **l. 15148–15162**: an ordinary violation is impossible if no position returns to `I` from outside the branch -/
theorem ordinary_excluded {A c₀ c C R₀ : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 1 ≤ C) (hR : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) :
    ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ → ∀ u v : ℝ, w.uj (w.k + 1) = u → w.vj (w.k + 1) = v →
      w.m = S.mu u → w.L = S.L u → 0 ≤ u → u < S.cut (S.n - 1) →
      S.mu u * S.L u ^ (-(P₂ : ℤ)) * (w.bj (w.k + 1) - w.aj (w.k + 1)) < v - S.F u →
      ¬ ((∀ y ≤ w.x - w.L⁻¹, w.T y < w.aj (w.k + 1)) ∧ ∀ y, w.x + w.L⁻¹ ≤ y → w.bj (w.k + 1) < w.T y) := by sorry
-- N360, l. 15148
/-- **l. 15164–15177**: a terminal violation at time `k + 1` gives both inequalities of (sc:terminal-ranks) at time `k` -/
theorem terminal_excluded {A c₀ c C : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 1 ≤ C) : ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ κ₀ : ℝ, 0 < κ₀ → κ₀ ≤ κ₁ → ∀ bₑ : ℝ, 1 ≤ bₑ → bₑ ≤ 2 →
    ∀ R₀ : ℝ, 0 < R₀ → ∀ P₂ H₁ : ℕ, 43200 < H₁ → H₁ + 100 < P₂ → ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ →
      w.Terminal bₑ κ₀ H₁ → (∀ y ≤ w.x - w.L⁻¹, w.T y < w.aj (w.k + 1)) → (∀ y, w.x + w.L⁻¹ ≤ y → w.top bₑ κ₀ < w.T y) →
        ¬ S.TerminalRanks bₑ κ₀ H₁ w.q.meas := by sorry
-- N341, l. 14588
/-- N341: (sc:sumtwo) with the exceptional mass `C_R m e^{-c_R L²}`, `C_R`, `c_R` depending on `R` only; `C'` is the constant of `O_{R,ρ}(1/L)` -/
theorem sum_two_mass {A c₀ R : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 1 ≤ R) : ∃ κ c C : ℝ, 0 < κ ∧ 0 < c ∧ 0 < C ∧ ∀ R₀ : ℝ, 0 < R₀ → ∀ P₂ : ℕ, 43300 < P₂ →
    ∃ C' : ℝ, 0 < C' ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h →
      ∀ (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ),
      (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj → ∀ j ≤ k, k ≤ j + J →
        ∀ s s' : ℝ, vj k ≤ s → s < 1 → |S.P.meas.quantile s - cs| ≤ R * L → |s' - s| ≤ κ * m →
          volume.real {t ∈ Icc (vj j) s' | 2 * S.P.meas.quantile t - cs + C' * L⁻¹ <
            condMean unitCoeff (orbit ν q₀ h j) ν ((orbit ν q₀ h j).meas.quantile t) + selfDisp (orbit ν q₀ h j) ((orbit ν q₀ h j).meas.quantile t)} ≤
              C * m * Real.exp (-(c * L ^ 2)) := by sorry
-- N342, l. 14607
/-- N342: (sc:otherside) with `C_R`, `c_R` depending on `R` only -/
theorem other_side_mass {A c₀ R : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 1 ≤ R) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ R₀ : ℝ, 0 < R₀ → ∀ P₂ : ℕ, 43300 < P₂ →
    ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ),
      (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj → ∀ j < k, k ≤ j + J →
        ∀ s : ℝ, vj k ≤ s → s < 1 → |S.P.meas.quantile s - cs| ≤ R * L →
          volume.real {t ∈ Ioo 0 (vj j) | (orbit ν q₀ h (j + 1)).meas.quantile ss + h * (S.P.meas.quantile s - cs) <
            mapT (orbit ν q₀ h j) ν h ((orbit ν q₀ h j).meas.quantile t)} ≤ C * m * Real.exp (-(c * L ^ 2)) := by sorry
-- N350, l. 14785
/-- N350, l. 14784-14788, (sc:stats): both logarithms at `t`, on both sides, with `m`, `L`, `c_*` of the chain, and the bound `o(ℓ²)` for
`ℓ ≥ c₁ L`, `|t - c_*| ≤ D ℓ` -/
theorem chain_stats {A : ℝ} (hA : 1 ≤ A) : ∃ C : ℝ, 0 < C ∧
    (∀ᶠ S in big, ∀ {c₀ h m L cs ss : ℝ} {Q : ℕ → PTwo ℝ} {ν : PTwo ℝ} {k J : ℕ} {uj vj aj bj : ℕ → ℝ}, Chain S A c₀ Q ν h k J m L cs ss uj vj aj bj →
      ∀ t : ℝ, |Real.log (S.τ * lineDensity S.U (S.τ * t) / (m / L))| + |Real.log (S.mu (S.P.meas.real (Iic t)) / m)| ≤
        C * (1 + |t - cs| / L + S.τ ^ 2 * (t - cs) ^ 2)) ∧
    ∀ c₁ D : ℝ, 0 < c₁ → 0 < D → ∀ ε > 0, ∀ᶠ S in big, ∀ {c₀ h m L cs ss : ℝ} {Q : ℕ → PTwo ℝ} {ν : PTwo ℝ} {k J : ℕ} {uj vj aj bj : ℕ → ℝ},
      Chain S A c₀ Q ν h k J m L cs ss uj vj aj bj → ∀ t l : ℝ, c₁ * L ≤ l → |t - cs| ≤ D * l →
        C * (1 + |t - cs| / L + S.τ ^ 2 * (t - cs) ^ 2) ≤ ε * l ^ 2 := by sorry
end RankData
end SGF
namespace SGF.EndText
open SGF.RankData SGF.StepText
-- N361, l. 13034–13041, 15203–15280; N361, l. 15203
/-- **l. 15258–15262, in rescaled units**: `‖𝖢(X) - Y‖₂ ≤ C K` for the admissible laws of the population and of the samples. The constant is absolute; `ρ`, `κ₀`, `H₁`,
`P₁`, `a₀`, `C₀` enter only the threshold -/
theorem admissible_error : ∃ C : ℝ, 0 < C ∧ ∀ (ρ κ₀ : ℝ) (H₁ P₁ : ℕ), 0 < ρ → 5 ≤ P₁ → ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ h : ℝ,
    (∀ q : PTwo ℝ, S.AdmissiblePop ρ κ₀ H₁ P₁ h q.meas → rankError unitCoeff S.P q S.P ≤ ENNReal.ofReal (C * S.K)) ∧
    ∀ q ν : PTwo ℝ, S.AdmissibleEmp ρ κ₀ H₁ P₁ h q.meas → CloseCross S a₀ C₀ q ν → GaussianMomentLE (a₀ * S.τ ^ 2) C₀ q.meas →
      GaussianMomentLE (a₀ * S.τ ^ 2) C₀ ν.meas → rankError unitCoeff S.P q ν ≤ ENNReal.ofReal (C * S.K) := by sorry
end SGF.EndText
namespace SGF
namespace RankData
-- N359, l. 15053
/-- **l. 15053–15146, the ordinary case**: `P₀ = 2 H₁ + 100`. Admissibility at time `k` is used through (sc:terminal-ranks) -/
theorem far_ordinary {A c₀ c C R₀ κ₀ bₑ : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 1 ≤ C) (hR : 0 < R₀) (hκ : 0 < κ₀) (hb : 0 < bₑ) (hb2 : bₑ ≤ 2) {P₂ H₁ : ℕ}
    (hH : 43200 < H₁) (hP : H₁ + 100 < P₂) : ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ → firstTime S.τ ≤ w.k →
      w.m = S.mu (w.uj (w.k + 1)) → w.L = S.L (w.uj (w.k + 1)) → w.cs = S.A (w.uj (w.k + 1)) → w.uj (w.k + 1) < S.cut (S.n - 1) →
      0 < w.vj (w.k + 1) - S.F (w.uj (w.k + 1)) → w.vj (w.k + 1) - S.F (w.uj (w.k + 1)) ≤ A * w.m * Real.exp (-(c₀ * w.L ^ 2)) →
      S.TerminalRanks bₑ κ₀ H₁ w.q.meas → Barrier S.τ 1 (2 * H₁ + 100) w.q w.ν w.h → ∀ y : ℝ,
        (1 / S.τ ^ 10 ≤ y → w.bj (w.k + 1) < w.T y) ∧ (y ≤ -(1 / S.τ ^ 10) → w.T y < w.aj (w.k + 1)) := by sorry
-- N359, l. 15053
/-- **l. 15082–15084 and 15099–15134, the terminal case**: on the right up to the level `A₀ = a_e + b_e κ₀ L_e` -/
theorem far_terminal {A c₀ c C : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 1 ≤ C) : ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ κ₀ : ℝ, 0 < κ₀ → κ₀ ≤ κ₁ → ∀ bₑ : ℝ, 1 ≤ bₑ → bₑ ≤ 2 →
    ∀ R₀ : ℝ, 0 < R₀ → ∀ P₂ H₁ : ℕ, 43200 < H₁ → H₁ + 100 < P₂ → ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ → firstTime S.τ ≤ w.k →
      w.Terminal bₑ κ₀ H₁ → S.TerminalRanks bₑ κ₀ H₁ w.q.meas → Barrier S.τ 1 (2 * H₁ + 100) w.q w.ν w.h → ∀ y : ℝ,
        (1 / S.τ ^ 10 ≤ y → w.top bₑ κ₀ < w.T y) ∧ (y ≤ -(1 / S.τ ^ 10) → w.T y < w.aj (w.k + 1)) := by sorry
-- N359, l. 15053; N360, l. 15148
/-- **l. 15187–15197, second line**: the step of the induction for the samples, `1/2 ≤ h ≤ 1`, `k ≥ J_τ` -/
theorem sample_step (H₁ P₁ : ℕ) (hH : 43200 < H₁) (hP : H₁ + 100 < P₁) : ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ κ₀ : ℝ, 0 < κ₀ → κ₀ ≤ κ₁ → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ →
    ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ) (k : ℕ), Data S a₀ C₀ Γ q₀ ν h → firstTime S.τ ≤ k →
      (∀ j ≤ k, S.AdmissibleEmp ρ κ₀ H₁ P₁ h (orbit ν q₀ h j).meas) → Barrier S.τ 1 (2 * H₁ + 100) (orbit ν q₀ h k) ν h →
        S.AdmissibleEmp ρ κ₀ H₁ P₁ h (orbit ν q₀ h (k + 1)).meas := by sorry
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
end SGF.LimitText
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
open SGF.RankData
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
/-- **l. 12993–13014, (sc:localp), (sc:logp)**; for the targets of the text: `local_density` -/
theorem loose_local_density {R : ℝ} (hR : 1 ≤ R) : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ S : RankData, LooseValid S → N₀ ≤ S.n → 1 ≤ S.K →
    ∀ s z : ℝ, |z - S.P.meas.quantile (max (S.cut 1) (min s (S.cut (S.n - 1))))| ≤ R * S.L s →
      S.τ * lineDensity S.U (S.τ * z) ≤ C * S.density s ∧ S.density s ≤ C * (S.τ * lineDensity S.U (S.τ * z)) ∧
      S.τ * |deriv S.U (S.τ * z)| ≤ C / S.L s ∧ S.τ * |z| ≤ C * √(Real.log (2 + S.L s)) ∧
      ∀ t, |Real.log (S.τ * lineDensity S.U (S.τ * (z + t)) / (S.τ * lineDensity S.U (S.τ * z)))| ≤ C * (|t| / S.L s + S.τ ^ 2 * t ^ 2) := by sorry
end SGF.LimitText

end

end
