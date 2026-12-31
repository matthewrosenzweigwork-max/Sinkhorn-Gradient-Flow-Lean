module

public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Stability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry
public import Mathlib
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Particle steps up to one for the Sinkhorn divergence on the line, part 4 of 5

Statements from M. Rosenzweig, *Convergence and nonconvergence of the Wasserstein gradient flow of the Sinkhorn
divergence*, manuscript dated December 26, 2026. Theorem 2.10 is stated again as the result to which this part of the
paper leads: On the line, from the standard Gaussian initial law, for centered targets exp(-U) with 1/2 <= U'' <= 2
and 0 < eps <= min(1, Var(p)), the iteration with constant step 0 < h <= 1 stays within C sqrt(eps) in W_2 of the
unregularized iteration, uniformly in the iteration index and the step, with an absolute constant C:
deterministically for the population iteration, and with probability tending to one as N and M tend to infinity, at
each fixed admissible eps, for the empirical iteration.

The configuration states 47 steps of the text, the proofs and the appendices (l. 13034 to 14732 of the manuscript),
for example: integration in ranks gives sc:row-error, including large eps; |B(z)| <= |z-x| + C near a dense interval;
h <= 1/2 excluded; no returns from |y| > R_tau for samples; sharp quantile bound to the right.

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
section
variable {q ν : PTwo ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `σ(x)`, the standard deviation of the row at `x`, by its variance `B'(x)` -/
def rowSd (q ν : PTwo ℝ) (x : ℝ) : ℝ := √(deriv (condMean unitCoeff q ν) x)
end
section
variable {q P : PTwo ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `J_δ(t) = ∫_t^∞ e^{-δ(u-t)} P(du)` -/
def expTail (P : Measure ℝ) (δ t : ℝ) : ℝ := ∫ u in Ici t, Real.exp (-δ * (u - t)) ∂P
end
namespace RankData
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the data of the reflected target -/
def IsReflection (S S' : RankData) : Prop :=
  S'.n = S.n ∧ S'.τ = S.τ ∧ S'.p.meas = S.p.meas.map Neg.neg ∧ S'.P.meas = S.P.meas.map Neg.neg ∧ ∀ x, S'.U x = S.U (-x)
end RankData
end SGF
section
open scoped ContDiff
namespace SGF
namespace RankData
section
variable (S : RankData)
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the rank `s` moved into `[s_1, s_{n-1}]` -/
def clip (s : ℝ) : ℝ := max (S.cut 1) (min s (S.cut (S.n - 1)))
/-- the clipped position `τ Y_cl(s)` in the original units -/
def pos (s : ℝ) : ℝ := S.p.meas.quantile (S.clip s)
/-- `p(τ Y_cl(s))^{1/3}` -/
def third (s : ℝ) : ℝ := lineDensity S.U (S.pos s) ^ (1 / 3 : ℝ)
end
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `s` lies in the closed ordinary cell `j` -/
def InCell (S : RankData) (j : ℕ) (s : ℝ) : Prop := j < S.n ∧ s ∈ Icc (S.cut j) (S.cut (j + 1))
/-- `1/(n q(s)) = τ L(s)` -/
def len (S : RankData) (s : ℝ) : ℝ := (S.n * S.third s)⁻¹
/-- the ordinary cells of `s` and `t` have at most `k` steps between them -/
def Near (S : RankData) (k : ℕ) (s t : ℝ) : Prop := ∃ i j, S.InCell i s ∧ S.InCell j t ∧ i ≤ j + k ∧ j ≤ i + k
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- (sc:interior), line 13016: `s` is interior at level `α` -/
def Interior (S : RankData) (α s : ℝ) : Prop := α * S.mu s ≤ min s (1 - s)
end RankData
end SGF
end
namespace SGF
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
variable {q : Measure ℝ} [IsProbabilityMeasure q] {x y s t : ℝ}
namespace RankData
variable {S : RankData} {b₀ R₀ : ℝ} {P₂ : ℕ} {a b u v : ℝ}
-- N298, l. 13401
/-- the first line of (sc:test) and its reflection, for ranks of positions in `[a, b]` -/
def TestLow (S : RankData) (b₀ : ℝ) (q : Measure ℝ) : Prop := ∀ a b u v : ℝ, q.real (Iio a) ≤ u → u < v → v ≤ q.real (Iic b) →
  a ≤ b → b - a ≤ b₀ → v ≤ S.F u ∧ S.Fm v ≤ u
-- N298, l. 13401
/-- the second line of (sc:test) and its reflection, for ranks of positions in `[a, b]` -/
def TestHigh (S : RankData) (R₀ : ℝ) (P₂ : ℕ) (q : Measure ℝ) : Prop := ∀ a b u v : ℝ, q.real (Iio a) ≤ u → u < v →
  v ≤ q.real (Iic b) → a ≤ b →
    (b - a ≤ R₀ * S.L u → v ≤ S.F u + S.mu u * S.L u ^ (-(P₂ : ℤ)) * (b - a)) ∧
    (b - a ≤ R₀ * S.L v → S.Fm v - S.mu v * S.L v ^ (-(P₂ : ℤ)) * (b - a) ≤ u)
-- N302, l. 13640
/-- positions at distance at most one have ranks at most `k` cells apart -/
def Spread (S : RankData) (q : Measure ℝ) (k : ℕ) : Prop :=
  ∀ x y s t, IsRank q x s → IsRank q y t → |x - y| ≤ 1 → S.Near k s t
end RankData
end
namespace RankData
-- N303, l. 13644
/-- **(sc:localb)** for the masses, the self factor and the sums `g_b` -/
theorem local_factor : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ S in big, ∀ q : PTwo ℝ, S.Spread q.meas 3 → ∀ x s, IsRank q.meas x s →
    (∀ j : ℤ, q.meas.real (Icc (x + j) (x + j + 1)) ≤ C * S.mu s * C ^ j.natAbs) ∧
    (∀ j : ℤ, rowFactor q (Icc (x + j) (x + j + 1)) ≤ ENNReal.ofReal (C * √(S.mu s) * C ^ j.natAbs)) ∧
    factorSum q x ≤ C * √(S.mu s) ∧
    ∫⁻ z, ENNReal.ofReal ((1 + |x - z|) ^ 2 * Real.exp (-(x - z) ^ 2 / 4)) ∂rowFactor q ≤ ENNReal.ofReal (C * √(S.mu s)) := by sorry
end RankData
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the map `x ↦ -x` -/
def negIso : ℝ ≃ᵃⁱ[ℝ] ℝ := (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv
/-- the image of a law under `x ↦ -x` -/
def negLaw (q : PTwo ℝ) : PTwo ℝ := PTwo.mapIso negIso q
section
variable (q : PTwo ℝ)
namespace RankData
-- N309, l. 13794
/-- **(sc:selftail)**, also for `s = 0` and `t = 1` -/
theorem self_tail : ∃ C : ℝ, 0 < C ∧ ∀ᶠ S in big, ∀ q : PTwo ℝ, S.Spread q.meas 3 → ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 →
    ∫⁻ u in Ioo s t, ENNReal.ofReal (Real.exp (selfDisp q (q.meas.quantile u) ^ 2 / 4)) ≤ ENNReal.ofReal (C * (t - s + S.mu s + S.mu t)) := by sorry
-- N309, l. 13794
/-- the ranks between `s` and `t` at which the self displacement is at least `D` -/
theorem self_exceptions : ∃ C : ℝ, 0 < C ∧ ∀ᶠ S in big, ∀ q : PTwo ℝ, S.Spread q.meas 3 → ∀ s t D : ℝ, 0 ≤ s → s < t → t ≤ 1 → 0 ≤ D →
    volume.real {u ∈ Ioo s t | D ≤ |selfDisp q (q.meas.quantile u)|} ≤ C * (t - s + S.mu s + S.mu t) * Real.exp (-D ^ 2 / 4) := by sorry
end RankData
end
namespace RankData
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N310, l. 13828
/-- (sc:dense): enough mass within distance `R` of `x` -/
def DenseAt (S : RankData) (q : PTwo ℝ) (R κ x s : ℝ) : Prop := κ * S.mu s ≤ q.meas.real (Icc (x - R) (x + R))
-- N335, l. 14366
/-- the self factor of a dense interval -/
theorem dense_lower (R : ℝ) {κ : ℝ} (hκ : 0 < κ) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ S in big, ∀ q : PTwo ℝ, S.Spread q.meas 3 → ∀ x s, IsRank q.meas x s →
    S.DenseAt q R κ x s → ∀ z, c * √(S.mu s) * Real.exp (-(|z - x| + R) ^ 2 / 2) ≤ factorSum q z := by sorry
-- N311, l. 13833; N312, l. 13835
/-- **(sc:denseB)** and **(sc:denseS)** -/
theorem dense_bounds {R κ : ℝ} (hR : 1 ≤ R) (hκ : 0 < κ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ S in big, ∀ q : PTwo ℝ, S.Spread q.meas 3 → ∀ x s, IsRank q.meas x s →
    S.DenseAt q R κ x s →
    (∀ z, |selfDisp q z| ≤ |z - x| + C) ∧
    ∀ z, |z - x| ≤ 2 * R + 10 → |selfDisp q z| + deriv (condMean unitCoeff q q) z ≤ C ∧ 0 ≤ deriv (condMean unitCoeff q q) z := by sorry
-- N304, l. 13663
/-- **(sc:wideb)**, with the ranks and the masses at the distance `R L(s)` -/
theorem wide {R₀ : ℝ} (hR₀ : 0 < R₀) {P₂ : ℕ} (hP : 2 ≤ P₂) {R : ℝ} (hR : 0 ≤ R) : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ S in big,
    ∀ q : PTwo ℝ, S.TestHigh R₀ P₂ q.meas → ∀ x z s, IsRank q.meas x s → |z - x| ≤ R * S.L s →
      (∀ t, IsRank q.meas z t → S.mu t ≤ C * S.mu s) ∧ factorSum q z ≤ C * √(S.mu s) ∧
      rowFactor q (Icc z (z + 1)) ≤ ENNReal.ofReal (C * √(S.mu s)) := by sorry
-- N306, l. 13724
theorem abs_pos_sub_mean_le (k : ℕ) {c : ℝ} (hc0 : 0 < c) : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ S in big, ∀ s m : ℝ, S.Near k s (s + m) → c * S.mu s ≤ m → s + m ≤ 1 →
    |rankMean S.p.meas s (s + m) - S.pos s| ≤ C * S.len s := by sorry
-- N306, l. 13724
/-- **(sc:Jbound)**, lines 13722–13733, for every `δ ≥ C / L(s)` and all positions up to a rank in a nearby cell -/
theorem exists_Jbound (k : ℕ) {R : ℝ} (hR : 0 ≤ R) : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ S in big, ∀ s r t δ : ℝ, S.Near k s r → r ∈ Ioo (0 : ℝ) 1 →
    S.pos s - R * S.len s ≤ S.τ * t → S.τ * t ≤ S.p.meas.quantile r → C ≤ δ * S.L s → expTail S.P.meas δ t ≤ C * S.density s / δ := by sorry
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
/-- the range of (sc:approxC): no restriction for the population, l. 13789 -/
def InRange (S : RankData) (ν : PTwo ℝ) (x : ℝ) : Prop := ν = S.P ∨ |x| ≤ 1 / S.τ ^ 10
-- N305, l. 13696
/-- lines 13780–13782: the error in passing from `𝖢°` to `𝖢` is below every power of `1/L(s)` -/
theorem cross_transfer (a₀ C₀ : ℝ) (m : ℕ) : ∀ᶠ S in big, ∀ q ν : PTwo ℝ, CloseCross S a₀ C₀ q ν → ∀ x, InRange S ν x → ∀ s : ℝ,
    |condMean unitCoeff q ν x - condMean unitCoeff q S.P x| ≤ (S.L s ^ m)⁻¹ := by sorry
-- N305, l. 13696
/-- **(sc:crossbound)** for `h ≤ 1/2` and the cross mean of the update -/
theorem cross_bound_low : ∃ C : ℝ, 0 < C ∧ ∀ a₀ C₀ : ℝ, ∀ᶠ S in big, ∀ (q ν : PTwo ℝ) (b₀ : ℝ), 1 / 2 ≤ b₀ →
    S.TestLow b₀ q.meas → CloseCross S a₀ C₀ q ν → ∀ x s, IsRank q.meas x s → InRange S ν x →
    (s < 1 → condMean unitCoeff q ν x ≤ S.A s + C / √(S.L s)) ∧ (0 < s → S.Am s - C / √(S.L s) ≤ condMean unitCoeff q ν x) := by sorry
-- N305, l. 13696
/-- **(sc:crossbound)** for `h > 1/2` and the cross mean of the update -/
theorem cross_bound_high {R₀ : ℝ} (hR : 0 < R₀) {P₂ : ℕ} (hP : 5 ≤ P₂) : ∃ C : ℝ, 0 < C ∧ ∀ a₀ C₀ : ℝ, ∀ᶠ S in big, ∀ q ν : PTwo ℝ,
    S.TestHigh R₀ P₂ q.meas → CloseCross S a₀ C₀ q ν → ∀ x s, IsRank q.meas x s → InRange S ν x →
    (s < 1 → condMean unitCoeff q ν x ≤ S.A s + C / S.L s) ∧ (0 < s → S.Am s - C / S.L s ≤ condMean unitCoeff q ν x) := by sorry
-- N307, l. 13747
/-- **(sc:denseright)** with its reflection, for the cross mean of the update -/
theorem dense_right {α : ℝ} (hα : 0 < α) : ∃ η κ D₀ : ℝ, 0 < η ∧ 0 < κ ∧ 0 < D₀ ∧ ∀ a₀ C₀ : ℝ, ∀ᶠ S in big, ∀ q ν : PTwo ℝ,
    CloseCross S a₀ C₀ q ν → ∀ x s, IsRank q.meas x s → S.Interior α s → InRange S ν x →
    (S.A s - η * S.L s ≤ condMean unitCoeff q ν x → κ * S.mu s ≤ q.meas.real (Iic (x + D₀ / S.L s)) - s) ∧
    (condMean unitCoeff q ν x ≤ S.Am s + η * S.L s → κ * S.mu s ≤ s - q.meas.real (Iio (x - D₀ / S.L s))) := by sorry
-- N313, l. 13872
/-- lines 13889–13909: the separation of the cross means of positions whose ranks lie at least six cells apart -/
theorem cross_separation : ∃ c : ℝ, 0 < c ∧ ∀ a₀ C₀ R₀ : ℝ, 0 < a₀ → 0 < R₀ → ∀ P₂ : ℕ, 5 ≤ P₂ → ∀ᶠ S in big,
    ∀ (q ν : PTwo ℝ) (b₀ : ℝ), 1 / 2 ≤ b₀ → S.TestLow b₀ q.meas ∨ S.TestHigh R₀ P₂ q.meas → CloseCross S a₀ C₀ q ν →
    ∀ (x z s t : ℝ) (i j : ℕ), IsRank q.meas x s → IsRank q.meas z t → S.InCell i s → S.InCell (i + j) t → 6 ≤ j →
      condMean unitCoeff q ν x ≤ S.P.meas.quantile (S.cut (i + 2)) + 1 ∧
      S.P.meas.quantile (S.cut (i + j - 1)) - 1 ≤ condMean unitCoeff q ν z ∧
      c * (j - 4) * S.K ≤ condMean unitCoeff q ν z - condMean unitCoeff q ν x := by sorry
-- N313, l. 13872
/-- **(sc:spill)**, lines 13864–13919 -/
theorem spill : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a₀ C₀ R₀ : ℝ, 0 < a₀ → 0 < R₀ → ∀ P₂ : ℕ, 5 ≤ P₂ → ∀ᶠ S in big,
    ∀ (q ν : PTwo ℝ) (b₀ : ℝ), 1 / 2 ≤ b₀ → S.TestLow b₀ q.meas ∨ S.TestHigh R₀ P₂ q.meas → CloseCross S a₀ C₀ q ν →
    ∀ h ∈ Ioc (0 : ℝ) 1, ∀ x s D : ℝ, IsRank q.meas x s → 0 ≤ D →
      volume.real {t ∈ Ioo 0 s | mapH q ν h x + h * D ≤ mapT q ν h (q.meas.quantile t)} +
        volume.real {t ∈ Ioo s 1 | mapT q ν h (q.meas.quantile t) ≤ mapH q ν h x - h * D} ≤ C * S.mu s * Real.exp (-c * D ^ 2) := by sorry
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
/-- `X̄_j(s) = λ_j X_G(s) + (1 - λ_j) Y(s)`, `λ_j = (1-h)^j`, l. 14214–14217 -/
def barX (S : RankData) (Γ : PTwo ℝ) (h : ℝ) (j : ℕ) (s : ℝ) : ℝ :=
  (1 - h) ^ j * Γ.meas.quantile s + (1 - (1 - h) ^ j) * S.P.meas.quantile s
/-- the upper average `(1-s)⁻¹ ∫_s^1 f`, l. 14224 -/
def upAvg (f : ℝ → ℝ) (s : ℝ) : ℝ := (1 - s)⁻¹ * ∫ t in s..1, f t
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
-- N315, l. 13967
/-- **lines 13966–13977, (sc:trim)**: `dist(H(X(s)), I') ≤ h D_tr` on the trimmed ranks -/
theorem trim : ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ → ∃ ϑ D : ℝ, 0 < ϑ ∧ 0 < D ∧ ∀ a₀ C₀ R₀ : ℝ, 0 < a₀ → 0 < R₀ → ∀ P₂ : ℕ, 5 ≤ P₂ →
    ∀ᶠ S in big, ∀ (q ν : PTwo ℝ) (b₀ : ℝ), 1 / 2 ≤ b₀ → S.TestLow b₀ q.meas ∨ S.TestHigh R₀ P₂ q.meas → CloseCross S a₀ C₀ q ν →
    ∀ h ∈ Ioc (0 : ℝ) 1, ∀ u u' v' a b : ℝ, Packet S ϑ (out q ν h) u u' v' a b → ∀ s ∈ trimmed S α u u' v',
      a - h * D ≤ mapH q ν h (q.meas.quantile s) ∧ mapH q ν h (q.meas.quantile s) ≤ b + h * D := by sorry
-- N316, l. 13978
/-- **lines 13977–13982, (sc:trimtarget)**: `c_* = mean(u, F(u)) = A(u)` -/
theorem trim_target : ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ → ∃ ϑ C : ℝ, 0 < ϑ ∧ 0 < C ∧ ∀ a₀ C₀ R₀ : ℝ, 0 < a₀ → 0 < R₀ → ∀ P₂ : ℕ, 5 ≤ P₂ →
    ∀ᶠ S in big, ∀ (q ν : PTwo ℝ) (b₀ : ℝ), 1 / 2 ≤ b₀ → S.TestLow b₀ q.meas ∨ S.TestHigh R₀ P₂ q.meas → CloseCross S a₀ C₀ q ν →
    ∀ u u' v' : ℝ, u ∈ Icc 0 (S.cut (S.n - 1)) → 0 ≤ u' → v' ≤ 1 → |u' - u| ≤ ϑ * S.mu u → |v' - S.F u| ≤ ϑ * S.mu u →
      ∀ s ∈ trimmed S α u u' v', |condMean unitCoeff q ν (q.meas.quantile s) - S.A u| ≤ C * S.L u := by sorry
-- N317, l. 13985
/-- **lines 13984–14007, (sc:largevariance)** -/
theorem large_variance : ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ → ∃ ϑ θ : ℝ, 0 < ϑ ∧ 0 < θ ∧ ∀ a₀ C₀ R₀ : ℝ, 0 < a₀ → 0 < R₀ → ∀ P₂ : ℕ, 5 ≤ P₂ →
    ∀ᶠ S in big, ∀ (q ν : PTwo ℝ) (b₀ : ℝ), 1 / 2 ≤ b₀ → S.TestLow b₀ q.meas ∨ S.TestHigh R₀ P₂ q.meas → CloseCross S a₀ C₀ q ν →
    ∀ u u' v' : ℝ, u ∈ Icc 0 (S.cut (S.n - 1)) → 0 ≤ u' → v' ≤ 1 → |u' - u| ≤ ϑ * S.mu u → |v' - S.F u| ≤ ϑ * S.mu u →
      (∀ s ∈ trimmed S α u u' v', ∀ t ∈ trimmed S α u u' v',
        |condMean unitCoeff q ν (q.meas.quantile s) - condMean unitCoeff q ν (q.meas.quantile t)| ≤ θ * S.L u) →
      ∃ s ∈ trimmed S α u u' v', θ * S.L u ≤ rowSd q S.P (q.meas.quantile s) := by sorry
-- N319, l. 14029
/-- **lines 14028–14040, (sc:coarse)** -/
theorem coarse : ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ → ∃ ϑ h₀ : ℝ, 0 < ϑ ∧ 0 < h₀ ∧ h₀ ≤ 1 / 2 ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ →
    ∀ᶠ S in big, ∀ (q ν : PTwo ℝ) (b₀ : ℝ), 1 / 2 ≤ b₀ → S.TestLow b₀ q.meas → CloseCross S a₀ C₀ q ν →
    ∀ h ∈ Ioc (0 : ℝ) h₀, ∀ u u' v' a b : ℝ, Packet S ϑ (out q ν h) u u' v' a b → b - a ≤ 1 → ∀ s ∈ trimmed S α u u' v', ∀ z : ℝ,
      (q.meas.quantile s ≤ z → (z - q.meas.quantile s) / 2 ≤ mapT q ν h z - mapT q ν h (q.meas.quantile s)) ∧
      (z ≤ q.meas.quantile s → (q.meas.quantile s - z) / 2 ≤ mapT q ν h (q.meas.quantile s) - mapT q ν h z) := by sorry
-- N314, l. 13935
/-- **lines 13931–13943, (sc:first)**, for `h ≤ 1/2` -/
theorem first_low {S : RankData} (hS : S.Valid) {b₀ : ℝ} {q : PTwo ℝ} (h : ¬ S.TestLow b₀ q.meas) :
    ∃ (S' : RankData) (q' : PTwo ℝ), S'.Valid ∧ ((S' = S ∧ q' = q) ∨ (S.IsReflection S' ∧ q' = negLaw q)) ∧
      ∃ a b u v : ℝ, a ≤ b ∧ b - a ≤ b₀ ∧ q'.meas.real (Iio a) ≤ u ∧ v ≤ q'.meas.real (Iic b) ∧ 0 ≤ u ∧ u < S'.cut (S'.n - 1) ∧
        0 < v - S'.F u ∧ v - S'.F u ≤ S'.mu u * S'.L u ^ (-10 : ℤ) := by sorry
-- N314, l. 13935
/-- **lines 13931–13943, (sc:first)**, for `h > 1/2` -/
theorem first_high {S : RankData} (hS : S.Valid) {R₀ : ℝ} (_hR : 0 < R₀) (hR1 : R₀ ≤ 1) {P₂ : ℕ} {q : PTwo ℝ} (h : ¬ S.TestHigh R₀ P₂ q.meas) :
    ∃ (S' : RankData) (q' : PTwo ℝ), S'.Valid ∧ ((S' = S ∧ q' = q) ∨ (S.IsReflection S' ∧ q' = negLaw q)) ∧
      ∃ a b u v : ℝ, a ≤ b ∧ b - a ≤ R₀ * S'.L u ∧ q'.meas.real (Iio a) ≤ u ∧ v ≤ q'.meas.real (Iic b) ∧ 0 ≤ u ∧ u < S'.cut (S'.n - 1) ∧
        S'.mu u * S'.L u ^ (-(P₂ : ℤ)) * (b - a) < v - S'.F u ∧ v - S'.F u ≤ 2 * S'.mu u * S'.L u ^ (1 - (P₂ : ℤ)) := by sorry
-- N318, l. 14019
/-- **lines 14019–14080, (sc:small-step)**: one step with `h ≤ 1/2` preserves the first line of (sc:test), with the same `b₀` -/
theorem step_low (a₀ C₀ : ℝ) (ha : 0 < a₀) : ∀ᶠ S in big, ∀ (q ν : PTwo ℝ) (b₀ : ℝ), 1 / 2 ≤ b₀ → b₀ ≤ 1 → S.TestLow b₀ q.meas →
    HasGaussianMoment q.meas → CloseCross S a₀ C₀ q ν → ∀ h ∈ Icc (0 : ℝ) (1 / 2), S.TestLow b₀ (out q ν h) := by sorry
-- N324, l. 14174
/-- **lines 14159–14177, (sc:tinywidth)** -/
theorem tiny_width : ∃ c C ρ₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ ∀ R₀ : ℝ, 0 < R₀ → R₀ ≤ ρ₀ → ∀ P₂ : ℕ, 5 ≤ P₂ → ∀ a₀ C₀ : ℝ, 0 < a₀ →
    ∀ᶠ S in big, ∀ q ν : PTwo ℝ, S.TestHigh R₀ P₂ q.meas → CloseCross S a₀ C₀ q ν → ∀ h ∈ Icc (1 / 2 : ℝ) 1, ∀ u v a b : ℝ,
      0 ≤ u → u < S.cut (S.n - 1) → a ≤ b → b - a ≤ R₀ * S.L u → (out q ν h).real (Iio a) ≤ u → v ≤ (out q ν h).real (Iic b) →
      S.mu u * S.L u ^ (-(P₂ : ℤ)) * (b - a) < v - S.F u → v - S.F u ≤ 2 * S.mu u * S.L u ^ (1 - (P₂ : ℤ)) →
        b - a ≤ C * Real.exp (-(c * S.L u ^ 2)) ∧ 0 < v - S.F u ∧ v - S.F u ≤ C * S.mu u * Real.exp (-(c * S.L u ^ 2)) := by sorry
-- N330, l. 14334
/-- **l. 14331–14342 and 14350–14361, (sc:buffer)**: few ranks outside `(u_j, v_j)` have positions within `ρ₁ L` of `x_j = X_j(s_*)`. `ρ₁` depends on `R₀` -/
theorem buffer {A c₀ R₀ : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ ρ₁ C : ℝ, 0 < ρ₁ ∧ 0 < C ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ →
    ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ),
      (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj → ∀ j ≤ k, k ≤ j + J →
        volume.real {t ∈ Ioo 0 1 | t ∉ Ioo (uj j) (vj j) ∧ |(orbit ν q₀ h j).meas.quantile t - (orbit ν q₀ h j).meas.quantile ss| ≤ ρ₁ * L} ≤
          C * m * L ^ (-20 : ℤ) := by sorry
-- N330, l. 14334; N334, l. 14344; N359, l. 15053
/-- **l. 14339–14341**, the addition to (sc:buffer): for an ordinary violation the bound is `C m L^{1-P₂}`. The hypothesis on `u_{k+1}`, `v_{k+1}` is (sc:tinywidth) -/
theorem buffer_ordinary {A c₀ R₀ : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ ρ₁ C : ℝ, 0 < ρ₁ ∧ 0 < C ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ →
    ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ),
      (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj →
      uj (k + 1) < S.cut (S.n - 1) → |vj (k + 1) - S.F (uj (k + 1))| ≤ A * m * Real.exp (-(c₀ * L ^ 2)) → ∀ j ≤ k, k ≤ j + J →
        volume.real {t ∈ Ioo 0 1 | t ∉ Ioo (uj j) (vj j) ∧ |(orbit ν q₀ h j).meas.quantile t - (orbit ν q₀ h j).meas.quantile ss| ≤ ρ₁ * L} ≤
          C * m * L ^ (1 - (P₂ : ℤ)) := by sorry
-- N335, l. 14366
/-- lines 14363–14367: the factor on a short interval of positions, from its mass -/
theorem factor_packet : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ S in big, ∀ q : PTwo ℝ, S.Spread q.meas 3 → ∀ x s, IsRank q.meas x s → ∀ a b κ : ℝ, x ∈ Icc a b → b - a ≤ 1 → 0 ≤ κ →
    κ * S.mu s ≤ q.meas.real (Icc a b) → ENNReal.ofReal (κ / C * √(S.mu s)) ≤ rowFactor q (Icc a b) ∧ ∀ z ∈ Icc a b, κ / C * √(S.mu s) ≤ factorSum q z := by sorry
-- N331, l. 14335; N332, l. 14336; N335, l. 14366
/-- **l. 14362–14404, (sc:packetB), (sc:packetC), and l. 14365–14367**: on `I_j` the self factor is at least `c √m`, the self displacement is `O(L^{-3})` and the cross mean is
`c_* + O(1/L)` -/
theorem packet_bounds {A c₀ R₀ : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ →
    ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ),
      (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj → ∀ j ≤ k, k ≤ j + J →
        c * m ≤ (orbit ν q₀ h j).meas.real (Icc (aj j) (bj j)) ∧ ENNReal.ofReal (c * √m) ≤ rowFactor (orbit ν q₀ h j) (Icc (aj j) (bj j)) ∧
        ∀ z ∈ Icc (aj j) (bj j), c * √m ≤ factorSum (orbit ν q₀ h j) z ∧ |selfDisp (orbit ν q₀ h j) z| ≤ C * L ^ (-3 : ℤ) ∧
          |condMean unitCoeff (orbit ν q₀ h j) ν z - cs| ≤ C * L⁻¹ := by sorry
-- N333, l. 14337
/-- **l. 14405–14410, (sc:recurrence)**, for `k - J ≤ j ≤ k` -/
theorem recurrence {A c₀ R₀ : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ C : ℝ, 0 < C ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ →
    ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ),
      (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj → ∀ j ≤ k, k ≤ j + J →
        |(orbit ν q₀ h (j + 1)).meas.quantile ss - (1 - h) * (orbit ν q₀ h j).meas.quantile ss - h * cs| ≤ C * L⁻¹ := by sorry
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N339, l. 14457
/-- **l. 14455–14482, (sc:goodranks)**, with the perturbation of the ranks by a small multiple of `m`, and l. 14520–14521 -/
theorem good_ranks {A c₀ R : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 1 ≤ R) : ∃ κ C : ℝ, 0 < κ ∧ 1 ≤ C ∧
    ∀ᶠ S in big, ∀ (Q : ℕ → PTwo ℝ) (ν : PTwo ℝ) (h : ℝ) (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ),
      Chain S A c₀ Q ν h k J m L cs ss uj vj aj bj → ∀ j ≤ k, k ≤ j + J → ∀ s, vj k ≤ s → s < 1 → |S.P.meas.quantile s - cs| ≤ R * L →
        ∀ t t' : ℝ, t = s ∨ t ∈ Icc (vj j) s → |t' - t| ≤ κ * m →
          t' ∈ Ioo (0 : ℝ) 1 ∧ C⁻¹ * m ≤ S.mu t' ∧ S.mu t' ≤ C * m ∧ C⁻¹ * L ≤ S.L t' ∧ S.L t' ≤ C * L ∧ C⁻¹ * m ≤ min t' (1 - t') ∧
          C⁻¹ * L ≤ S.P.meas.quantile t' - cs ∧ S.P.meas.quantile t' - cs ≤ C * L ∧ t' - vj j ≤ C * m := by sorry
-- N340, l. 14486
/-- lines 14486–14542, second line of (sc:minuslinear), for every chain with (sc:test) -/
theorem minus_linear_means {A c₀ R R₀ : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 1 ≤ R) (hR₀ : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ κ κR C : ℝ, 0 < κ ∧ 0 < κR ∧ 0 < C ∧
    ∀ᶠ S in big, ∀ {h m L cs ss : ℝ} {Q : ℕ → PTwo ℝ} {ν : PTwo ℝ} {k J : ℕ} {uj vj aj bj : ℕ → ℝ}, (∀ j ≤ k, S.TestHigh R₀ P₂ (Q j).meas) →
      Chain S A c₀ Q ν h k J m L cs ss uj vj aj bj → ∀ j ≤ k, k ≤ j + J → ∀ s s' : ℝ, vj k ≤ s → s < 1 → |S.P.meas.quantile s - cs| ≤ R * L → |s' - s| ≤ κ * m →
        ∀ t ∈ Icc (vj j) s', S.A t ≤ 2 * S.P.meas.quantile t - cs - κR * L * ((t - vj j) / m) + C * L⁻¹ := by sorry
-- N340, l. 14486
/-- **l. 14484–14542, (sc:minuslinear)**, both lines, for `v_j ≤ t ≤ s'` with `s'` a perturbation of `s` -/
theorem minus_linear {A c₀ R R₀ : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 1 ≤ R) (hR₀ : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ κ κR C : ℝ, 0 < κ ∧ 0 < κR ∧ 0 < C ∧
    ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ),
      (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj → ∀ j ≤ k, k ≤ j + J →
        ∀ s s' : ℝ, vj k ≤ s → s < 1 → |S.P.meas.quantile s - cs| ≤ R * L → |s' - s| ≤ κ * m → ∀ t ∈ Icc (vj j) s',
          condMean unitCoeff (orbit ν q₀ h j) ν ((orbit ν q₀ h j).meas.quantile t) ≤ S.A t + C * L⁻¹ ∧
          S.A t ≤ 2 * S.P.meas.quantile t - cs - κR * L * ((t - vj j) / m) + C * L⁻¹ := by sorry
-- N341, l. 14588
/-- **l. 14549–14578**: at the ranks where the cross mean is nearly as large as `A(t)`, the position is beyond `x_j + ρ₁ L / 2` and the positive part of the self
displacement is at most `C √((t - v_j)/m)` up to an exponentially small error -/
theorem self_plus {A c₀ R R₀ : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 1 ≤ R) (hR₀ : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ κ η ρ₁ c C : ℝ, 0 < κ ∧ 0 < η ∧ 0 < ρ₁ ∧ 0 < c ∧
    0 < C ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ),
      (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj → ∀ j ≤ k, k ≤ j + J →
        ∀ s s' : ℝ, vj k ≤ s → s < 1 → |S.P.meas.quantile s - cs| ≤ R * L → |s' - s| ≤ κ * m → ∀ t ∈ Icc (vj j) s',
          S.A t - η * S.L t ≤ condMean unitCoeff (orbit ν q₀ h j) ν ((orbit ν q₀ h j).meas.quantile t) →
            (orbit ν q₀ h j).meas.quantile ss + ρ₁ * L / 2 < (orbit ν q₀ h j).meas.quantile t ∧
            selfDisp (orbit ν q₀ h j) ((orbit ν q₀ h j).meas.quantile t) ≤ C * √((t - vj j) / m) + C * Real.exp (-(c * L ^ 2)) := by sorry
-- N341, l. 14588
/-- **l. 14579–14595, (sc:sumtwo)**, with its exceptional ranks -/
theorem sum_two {A c₀ R R₀ : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 1 ≤ R) (hR₀ : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ κ c C : ℝ, 0 < κ ∧ 0 < c ∧ 0 < C ∧
    ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ),
      (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj → ∀ j ≤ k, k ≤ j + J →
        ∀ s s' : ℝ, vj k ≤ s → s < 1 → |S.P.meas.quantile s - cs| ≤ R * L → |s' - s| ≤ κ * m →
          volume.real {t ∈ Icc (vj j) s' | 2 * S.P.meas.quantile t - cs + C * L⁻¹ <
            condMean unitCoeff (orbit ν q₀ h j) ν ((orbit ν q₀ h j).meas.quantile t) + selfDisp (orbit ν q₀ h j) ((orbit ν q₀ h j).meas.quantile t)} ≤
              C * m * Real.exp (-(c * L ^ 2)) := by sorry
-- N338, l. 14437
/-- **l. 14612–14631**: one step for the rearranged quantiles, at the ranks `s₀ = s + i δ`, `δ = m e^{-c' L²}`, `0 ≤ i < J` -/
theorem rearranged_step {A c₀ R R₀ : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 1 ≤ R) (hR₀ : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ c' C : ℝ, 0 < c' ∧ 0 < C ∧
    ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ),
      (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj → ∀ j < k, k ≤ j + J →
        ∀ s : ℝ, vj k ≤ s → s < 1 → |S.P.meas.quantile s - cs| ≤ R * L → ∀ i < J, let δ := m * Real.exp (-(c' * L ^ 2)); let s₀ := s + i * δ
          (orbit ν q₀ h (j + 1)).meas.quantile s₀ - (orbit ν q₀ h (j + 1)).meas.quantile ss ≤
            (1 - h) * ((orbit ν q₀ h j).meas.quantile (s₀ + δ) - (orbit ν q₀ h j).meas.quantile ss) + 2 * h * (S.P.meas.quantile s - cs) + C * L⁻¹ := by sorry
-- N345, l. 14731; N346, l. 14732
/-- **l. 14729–14741, (sc:roughplus)** -/
theorem rough_plus : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ S in big, ∀ q : PTwo ℝ, S.Spread q.meas 3 → ∀ y r, IsRank q.meas y r → ∀ l : ℝ, 1 ≤ l →
    ∫ z in Ioi (y + l), (z - y - l) * wt y z ∂rowFactor q ≤ C * √(S.mu r) * Real.exp (-l ^ 2 / 2 + C * l) / l := by sorry
-- N346, l. 14732; N349, l. 14777; N350, l. 14785
/-- **l. 14777–14791, (sc:scoret), (sc:stats)**: the density at a position `t` in terms of the scales at a rank `s₀`, if `c'` is within `R L(s₀)` of the clipped
position of `s₀` -/
theorem target_stats {R : ℝ} (hR : 0 ≤ R) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ S in big, ∀ s₀ ∈ Icc (0 : ℝ) 1, ∀ c' : ℝ, |S.τ * c' - S.pos s₀| ≤ R * S.len s₀ → ∀ t : ℝ,
    S.τ * |deriv S.U (S.τ * t)| ≤ C / S.L s₀ + 2 * S.τ ^ 2 * |t - c'| ∧
    |Real.log (S.τ * lineDensity S.U (S.τ * t) / (S.mu s₀ / S.L s₀))| + |Real.log (S.mu (S.P.meas.real (Iic t)) / S.mu s₀)| ≤
      C * (1 + |t - c'| / S.L s₀ + S.τ ^ 2 * (t - c') ^ 2) := by sorry
end RankData
end SGF
namespace SGF.QuantileText
open SGF.RankData
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N328, l. 14221; N329, l. 14225
/-- **l. 14258–14267**: the averages of the empirical quantiles, by `W₂` on the line; the second bound of the display -/
theorem average_errors (a₀ C₀ : ℝ) : ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ s ∈ Ioo (0 : ℝ) 1,
    Real.exp (-(1 / S.τ ^ 30)) ≤ 1 - s →
      |upAvg q₀.meas.quantile s - upAvg Γ.meas.quantile s| + |upAvg ν.meas.quantile s - upAvg S.P.meas.quantile s| ≤
        Real.exp (-(1 / (2 * S.τ ^ 40))) := by sorry
-- N328, l. 14221; N329, l. 14225
/-- **l. 12249–12258, (sc:sample-tolerance)**: the event of the text gives `Data` -/
theorem data_of_tolerance (a₀ C₀ : ℝ) : ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Γ.meas = (gaussianReal 0 1).map (fun x => x / S.τ) → h ∈ Icc (1 / 2 : ℝ) 1 →
    HasGaussianMoment ν.meas → (∀ j, CloseCross S a₀ C₀ (orbit ν q₀ h j) ν) →
    wassersteinEDist 4 q₀.meas Γ.meas + wassersteinEDist 4 ν.meas S.P.meas +
      (⨆ s ∈ Icc (S.τ ^ 10) (1 - S.τ ^ 10), ENNReal.ofReal |q₀.meas.quantile s - Γ.meas.quantile s|) ≤ ENNReal.ofReal (Real.exp (-(1 / S.τ ^ 40))) →
    Data S a₀ C₀ Γ q₀ ν h := by sorry
-- N328, l. 14221; N329, l. 14225
/-- the data and the bounds are preserved by reflection -/
theorem data_neg {S S' : RankData} (hS : S.Valid) (hS' : S'.Valid) (hr : S.IsReflection S') {a₀ C₀ h : ℝ} {Γ q₀ ν : PTwo ℝ} (hd : Data S a₀ C₀ Γ q₀ ν h) :
    Data S' a₀ C₀ Γ (negLaw q₀) (negLaw ν) h := by sorry
-- N328, l. 14221
/-- **l. 14282–14303**: the recursion for the quantiles, away from the top ranks -/
theorem coarse_step : ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ → ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 < C ∧ ∀ a₀ C₀ R₀ : ℝ, 0 < a₀ → 0 < R₀ → ∀ P₂ : ℕ, 5 ≤ P₂ →
    ∀ᶠ S in big, ∀ q ν : PTwo ℝ, S.TestHigh R₀ P₂ q.meas → CloseCross S a₀ C₀ q ν → ∀ h ∈ Icc (1 / 2 : ℝ) 1, ∀ s : ℝ, S.Interior α s →
      2 * α * S.mu 1 < 1 - s → let s' := s + S.mu s * Real.exp (-(c₁ * S.L s ^ 2))
        S.Interior α s' ∧ (out q ν h).quantile s ≤ (1 - h) * q.meas.quantile s' + h * S.P.meas.quantile s + C * S.L s := by sorry
-- N328, l. 14221
/-- **l. 14218–14223 and 14269–14327, (sc:coarsequant)**: for every rank interior at level `α`. The bound at time `j` needs (sc:test) at the times before `j`
only. The constant depends on `α`, not on `R₀` -/
theorem coarse_quant : ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ → ∃ C : ℝ, 0 < C ∧ ∀ a₀ C₀ R₀ : ℝ, 0 < a₀ → 0 < R₀ → ∀ P₂ : ℕ, 5 ≤ P₂ →
    ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ j : ℕ, (∀ i < j, S.TestHigh R₀ P₂ (orbit ν q₀ h i).meas) →
      ∀ s, S.Interior α s → |(orbit ν q₀ h j).meas.quantile s - barX S Γ h j s| ≤ C * S.L s := by sorry
end SGF.QuantileText
namespace SGF.StepText
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- Lebesgue measure on the ranks `(0,1)` -/
def ranks : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
end SGF.StepText
namespace SGF
namespace RankData
-- N336, l. 14411
/-- **l. 14410–14422, (sc:xposition)**, for `k ≥ J` -/
theorem x_position {A c₀ R₀ : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ C : ℝ, 0 < C ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ →
    ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ), J ≤ k →
      (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj →
        |(orbit ν q₀ h k).meas.quantile ss - (1 - h) ^ k * Γ.meas.quantile ss - (1 - (1 - h) ^ k) * cs| ≤ C * L⁻¹ := by sorry
-- N337, l. 14425
/-- **l. 14423–14432**: `x_k = c_* + O(1/L)` for `k ≥ J_τ`, which is the case of the samples, and for a violation in the first or last cell -/
theorem x_late {A c₀ R₀ : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ C : ℝ, 0 < C ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ →
    ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ), J ≤ k →
      (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj →
        ⌈1 / S.τ ^ 2⌉₊ ≤ k ∨ S.cut (S.n - 1) ≤ ss ∨ ss ≤ S.cut 1 → |(orbit ν q₀ h k).meas.quantile ss - cs| ≤ C * L⁻¹ := by sorry
-- N338, l. 14437
/-- **l. 14434–14439 and 14632–14650, (sc:sharpquant)**: the error is `O_{R,ρ}(1/L)`, without a logarithm -/
theorem sharp_quant {A c₀ R R₀ : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 1 ≤ R) (hR₀ : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ C : ℝ, 0 < C ∧
    ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ), J ≤ k →
      (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj →
        ∀ s : ℝ, vj k ≤ s → s < 1 → |S.P.meas.quantile s - cs| ≤ R * L →
          (orbit ν q₀ h k).meas.quantile s - (orbit ν q₀ h k).meas.quantile ss ≤ 2 * (S.P.meas.quantile s - cs) + C * L⁻¹ := by sorry
-- N334, l. 14344
/-- N334, l. 14344-14349 and 14360-14361: in the ordinary case both differences of (sc:nearunit) are exponentially small. The hypothesis on
`u_{k+1}`, `v_{k+1}` is (sc:tinywidth), as in `buffer_ordinary` -/
theorem near_ordinary {A c₀ : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) : ∃ c' C : ℝ, 0 < c' ∧ 0 < C ∧ ∀ᶠ S in big, ∀ {h m L cs ss : ℝ} {Q : ℕ → PTwo ℝ} {ν : PTwo ℝ}
    {k J : ℕ} {uj vj aj bj : ℕ → ℝ}, Chain S A c₀ Q ν h k J m L cs ss uj vj aj bj → uj (k + 1) < S.cut (S.n - 1) →
      |vj (k + 1) - S.F (uj (k + 1))| ≤ A * m * Real.exp (-(c₀ * L ^ 2)) → ∀ j ≤ k + 1, k ≤ j + J →
        |S.F (uj j) - vj j| + |S.Fm (vj j) - uj j| ≤ C * m * Real.exp (-(c' * L ^ 2)) := by sorry
-- N330, l. 14334
/-- N330: (sc:buffer) with `C` independent of `R₀` -/
theorem buffer_abs {A c₀ : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ C : ℝ, 0 < C ∧ ∀ R₀ : ℝ, 0 < R₀ → R₀ ≤ 1 → ∃ ρ₁ : ℝ, 0 < ρ₁ ∧
    ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ (k J : ℕ) (m L cs ss : ℝ) (uj vj aj bj : ℕ → ℝ),
      (∀ j ≤ k, S.TestHigh R₀ P₂ (orbit ν q₀ h j).meas) → Chain S A c₀ (orbit ν q₀ h) ν h k J m L cs ss uj vj aj bj → ∀ j ≤ k, k ≤ j + J →
        volume.real {t ∈ Ioo 0 1 | t ∉ Ioo (uj j) (vj j) ∧ |(orbit ν q₀ h j).meas.quantile t - (orbit ν q₀ h j).meas.quantile ss| ≤ ρ₁ * L} ≤
          C * m * L ^ (-20 : ℤ) ∧
        (uj (k + 1) < S.cut (S.n - 1) → |vj (k + 1) - S.F (uj (k + 1))| ≤ A * m * Real.exp (-(c₀ * L ^ 2)) →
          volume.real {t ∈ Ioo 0 1 | t ∉ Ioo (uj j) (vj j) ∧ |(orbit ν q₀ h j).meas.quantile t - (orbit ν q₀ h j).meas.quantile ss| ≤ ρ₁ * L} ≤
            C * m * L ^ (1 - (P₂ : ℤ))) := by sorry
-- N340, l. 14486
/-- N340, second line of (sc:minuslinear): `κ_R` and `O_R(1/L)` depend on `R` only -/
theorem minus_linear_second {A c₀ R : ℝ} (hA : 1 ≤ A) (hc : 0 < c₀) (hR : 1 ≤ R) : ∃ κ κR C : ℝ, 0 < κ ∧ 0 < κR ∧ 0 < C ∧ ∀ R₀ : ℝ, 0 < R₀ →
    ∀ P₂ : ℕ, 43300 < P₂ → ∀ᶠ S in big, ∀ {h m L cs ss : ℝ} {Q : ℕ → PTwo ℝ} {ν : PTwo ℝ} {k J : ℕ} {uj vj aj bj : ℕ → ℝ},
      (∀ j ≤ k, S.TestHigh R₀ P₂ (Q j).meas) → Chain S A c₀ Q ν h k J m L cs ss uj vj aj bj → ∀ j ≤ k, k ≤ j + J →
        ∀ s s' : ℝ, vj k ≤ s → s < 1 → |S.P.meas.quantile s - cs| ≤ R * L → |s' - s| ≤ κ * m →
          ∀ t ∈ Icc (vj j) s', S.A t ≤ 2 * S.P.meas.quantile t - cs - κR * L * ((t - vj j) / m) + C * L⁻¹ := by sorry
end RankData
end SGF
namespace SGF.EndText
open SGF.RankData SGF.StepText
-- N361, l. 13034–13041, 15203–15280; N361, l. 15203
/-- **l. 15240–15256**: the passage from `𝖢°` to `𝖢` in `L²`, for every law with the Gaussian moments of l. 12246 -/
theorem sample_cross {a₀ C₀ : ℝ} (ha : 0 < a₀) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ S : RankData, S.Valid → ∀ q ν : PTwo ℝ, GaussianMomentLE (a₀ * S.τ ^ 2) C₀ q.meas →
    GaussianMomentLE (a₀ * S.τ ^ 2) C₀ ν.meas →
      volume.real {s ∈ Ioo (0 : ℝ) 1 | 1 / S.τ ^ 10 < |q.meas.quantile s|} ≤ C * Real.exp (-c * S.τ ^ 2 * (1 / S.τ ^ 10) ^ 2) ∧
      eLpNorm (fun s => condMean unitCoeff q ν (q.meas.quantile s)) 4 ranks ≤ ENNReal.ofReal (C / S.τ) ∧
      eLpNorm (fun s => condMean unitCoeff q S.P (q.meas.quantile s)) 4 ranks ≤ ENNReal.ofReal (C / S.τ) ∧
      (CloseCross S a₀ C₀ q ν → eLpNorm (fun s => condMean unitCoeff q ν (q.meas.quantile s) - condMean unitCoeff q S.P (q.meas.quantile s)) 2 ranks ≤
        ENNReal.ofReal (Real.exp (-(1 / S.τ ^ 40)) + C / S.τ * Real.exp (-c * S.τ ^ 2 * (1 / S.τ ^ 10) ^ 2))) := by sorry
end SGF.EndText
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

end

end
