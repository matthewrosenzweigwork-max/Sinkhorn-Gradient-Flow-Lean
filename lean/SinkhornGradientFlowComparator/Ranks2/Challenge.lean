module

public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Stability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry
public import Mathlib

/-!
# Particle steps up to one for the Sinkhorn divergence on the line, part 2 of 5

Statements from M. Rosenzweig, *Convergence and nonconvergence of the Wasserstein gradient flow of the Sinkhorn
divergence*, manuscript dated December 26, 2026. Proposition B.2: Admissibility, the two-sided estimate on ranks,
propagates along the iteration for every constant step up to one, for the population and with high probability for
the samples.

It also states 71 further claims of the text, the proofs and the appendices (l. 12138 to 15148 of the manuscript),
for example: tau = sqrt(eps); each cell carries comparable integral of p^{1/3}; Y and the density at interior ranks
compared with their clipped versions; modulus of A at the left end; first violation selected.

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
/-- (sc:modulus) with exponents `D`, `β` and constants `C`, `δ₀` -/
def HasModulus (D β C δ₀ : ℝ) : Prop := ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
  |t - s| ≤ δ * S.mu s → |S.F t - S.F s| + |S.Fm t - S.Fm s| ≤ C * S.L s ^ D * S.mu s * δ ^ β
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
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the open interval between two extended reals -/
def cell (a b : EReal) : Set ℝ := {y : ℝ | a < y ∧ (y : EReal) < b}
section
variable {p : PTwo ℝ} {U : ℝ → ℝ} (hp : HasPotential p U)
include hp
-- N274, l. 12577
/-- **l. 12612–12617**: the minimum over ordered partitions is attained -/
theorem HasPotential.exists_isOptimalPartition {a b : EReal} (hab : a ≤ b) {N : ℕ} (hN : 1 ≤ N) : ∃ x, IsOptimalPartition p.meas a b N x := by sorry
end
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- **(sc:lloyd)**: every interior cut is the midpoint of the conditional means of its two cells -/
def IsLloyd (p : Measure ℝ) (a b : EReal) (N : ℕ) (x : ℕ → EReal) : Prop :=
  x 0 = a ∧ x N = b ∧ (∀ j < N, x j < x (j + 1)) ∧
    ∀ j, j + 1 < N → x (j + 1) = (((cellMean p (x j) (x (j + 1)) + cellMean p (x (j + 1)) (x (j + 2))) / 2 : ℝ) : EReal)
variable {p : PTwo ℝ} {U : ℝ → ℝ} (hp : HasPotential p U)
include hp
-- N274, l. 12577
/-- no cell of an optimal partition is empty -/
theorem HasPotential.optimal_strict {a b : EReal} (hab : a < b) {N : ℕ} {x : ℕ → EReal} (h : IsOptimalPartition p.meas a b N x) :
    ∀ j < N, x j < x (j + 1) := by sorry
-- N274, l. 12577; N277, l. 12645
/-- **l. 12629–12636**: an optimal partition satisfies the midpoint equations -/
theorem HasPotential.optimal_isLloyd {a b : EReal} (hab : a < b) {N : ℕ} {x : ℕ → EReal} (h : IsOptimalPartition p.meas a b N x) :
    IsLloyd p.meas a b N x := by sorry
-- N277, l. 12645
/-- **l. 12660–12690**: comparison of two solutions of the midpoint equations whose endpoints differ by at most `t` -/
theorem HasPotential.lloyd_le_add (hU : StrictConvexOn ℝ univ U) {a b a' b' : EReal} {N : ℕ} {x x' : ℕ → EReal} (h : IsLloyd p.meas a b N x)
    (h' : IsLloyd p.meas a' b' N x') {t : ℝ} (ht : 0 ≤ t) (ha : a ≤ a' + t) (hb : b ≤ b' + t) : ∀ j ≤ N, x j ≤ x' j + t := by sorry
-- N277, l. 12645
/-- comparison with ordered endpoints -/
theorem HasPotential.lloyd_mono (hU : StrictConvexOn ℝ univ U) {a b a' b' : EReal} {N : ℕ} {x x' : ℕ → EReal} (h : IsLloyd p.meas a b N x)
    (h' : IsLloyd p.meas a' b' N x') (ha : a ≤ a') (hb : b ≤ b') : ∀ j ≤ N, x j ≤ x' j := by sorry
-- N277, l. 12645
/-- **uniqueness** of the solution of the midpoint equations -/
theorem HasPotential.lloyd_unique (hU : StrictConvexOn ℝ univ U) {a b : EReal} {N : ℕ} {x x' : ℕ → EReal} (h : IsLloyd p.meas a b N x)
    (h' : IsLloyd p.meas a b N x') : ∀ j ≤ N, x j = x' j := by sorry
-- N277, l. 12645
/-- the interior cuts increase strictly when one endpoint does -/
theorem HasPotential.lloyd_lt (hU : StrictConvexOn ℝ univ U) {a b a' b' : EReal} {N : ℕ} {x x' : ℕ → EReal} (h : IsLloyd p.meas a b N x)
    (h' : IsLloyd p.meas a' b' N x') (ha : a ≤ a') (hb : b ≤ b') (hne : a < a' ∨ b < b') {j : ℕ} (h0 : 0 < j) (hj : j < N) : x j < x' j := by sorry
-- N277, l. 12645
/-- a solution of the midpoint equations is the optimal partition -/
theorem HasPotential.isLloyd_iff (hU : StrictConvexOn ℝ univ U) {a b : EReal} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) {x : ℕ → EReal} :
    IsLloyd p.meas a b N x ↔ IsOptimalPartition p.meas a b N x := by sorry
end
section
variable {p : PTwo ℝ} {U : ℝ → ℝ} (hp : HasPotential p U) (hU : StrictConvexOn ℝ univ U)
include hp hU
-- N275, l. 12589
/-- **the coordinate `g` exists** for every target with a strictly convex potential -/
theorem HasPotential.exists_isRankCoordinate {n : ℕ} (hn : 3 ≤ n) : ∃ z g, IsRankCoordinate p.meas n z g := by sorry
end
namespace RankData
section
variable {S : RankData} (hS : S.Valid)
include hS
namespace Valid
-- N276, l. 12597
/-- **(sc:balanced)** -/
theorem balanced :
    (∀ s, S.cut 1 ≤ s → s ≤ S.cut (S.n - 1) → S.A s + S.Am s = 2 * S.P.meas.quantile s) ∧
    (∀ s, 0 < s → s < S.cut 1 → 2 * S.P.meas.quantile s ≤ S.A s + S.Am s) ∧
    ∀ s, S.cut (S.n - 1) < s → s < 1 → S.A s + S.Am s ≤ 2 * S.P.meas.quantile s := by sorry
end Valid
end
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the data of the reflected target -/
def IsReflection (S S' : RankData) : Prop :=
  S'.n = S.n ∧ S'.τ = S.τ ∧ S'.p.meas = S.p.meas.map Neg.neg ∧ S'.P.meas = S.P.meas.map Neg.neg ∧ ∀ x, S'.U x = S.U (-x)
namespace Valid
variable {S S' : RankData} (hS : S.Valid) (hS' : S'.Valid) (h : S.IsReflection S')
include hS hS' h
-- N298, l. 13401
theorem quantile_neg {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : S'.p.meas.quantile s = -S.p.meas.quantile (1 - s) := by sorry
end Valid
end RankData
end SGF
section
open scoped ContDiff
namespace SGF
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the mode of the target -/
def mode (U : ℝ → ℝ) : ℝ := open scoped Classical in if h : ∃ y, deriv U y = 0 then h.choose else 0
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the finite cuts of a partition of the line, as real numbers -/
def realCut (z : ℕ → EReal) (j : ℕ) : ℝ := (z j).toReal
-- N279, l. 12824; N280, l. 12913
/-- **(sc:cellosc)**, line 12824, with an explicit constant and with small lengths: for all large `n`, uniformly in the target -/
theorem exists_cellosc {η : ℝ} (hη : 0 < η) : ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsRankTarget U p → ∀ n ≥ N₀, ∀ z : ℕ → EReal,
    IsLloyd p.meas ⊥ ⊤ n z → realCut z 1 ≤ mode U - 4 ∧ mode U + 4 ≤ realCut z (n - 1) ∧
    ∀ j, 0 < j → j + 1 < n → realCut z j < realCut z (j + 1) ∧ realCut z (j + 1) - realCut z j ≤ η ∧
      ∀ y ∈ Icc (realCut z j) (realCut z (j + 1)), (1 + |deriv U y|) * (realCut z (j + 1) - realCut z j) ≤ 50 := by sorry
-- N278, l. 12789
/-- **(sc:thirds)**, line 12789: for all large `n`, uniformly in the target, every cell of the optimal partition of the line
carries a share of `∫ p^{1/3}` of the order of `1/n` -/
theorem thirds : ∃ C : ℝ, 1 ≤ C ∧ ∃ N₀ : ℕ, ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsRankTarget U p → ∀ n ≥ N₀, ∀ z : ℕ → EReal,
    IsOptimalPartition p.meas ⊥ ⊤ n z → ∀ j < n, C⁻¹ / n ≤ ∫ y in cell (z j) (z (j + 1)), lineDensity U y ^ (1 / 3 : ℝ) ∧
      ∫ y in cell (z j) (z (j + 1)), lineDensity U y ^ (1 / 3 : ℝ) ≤ C / n := by sorry
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N280, l. 12913
/-- **(sc:endorders)**, line 12913, at the last cut and, by reflection, at the first one -/
theorem end_orders : ∃ C : ℝ, 1 ≤ C ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsRankTarget U p → ∀ n ≥ N₀, ∀ z : ℕ → EReal,
    IsOptimalPartition p.meas ⊥ ⊤ n z → ∀ y m : ℝ, (y = realCut z (n - 1) ∧ m = p.meas.real (Ioi y)) ∨ (y = realCut z 1 ∧ m = p.meas.real (Iio y)) →
      C⁻¹ * √(Real.log n) ≤ |deriv U y| ∧ |deriv U y| ≤ C * √(Real.log n) ∧
      C⁻¹ * (Real.log n ^ (3 / 2 : ℝ) / n ^ 3) ≤ lineDensity U y ∧ lineDensity U y ≤ C * (Real.log n ^ (3 / 2 : ℝ) / n ^ 3) ∧
      C⁻¹ * (Real.log n / n ^ 3) ≤ m ∧ m ≤ C * (Real.log n / n ^ 3) := by sorry
namespace RankData
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `s` lies in the closed ordinary cell `j` -/
def InCell (S : RankData) (j : ℕ) (s : ℝ) : Prop := j < S.n ∧ s ∈ Icc (S.cut j) (S.cut (j + 1))
/-- the ordinary cells of `s` and `t` have at most `k` steps between them -/
def Near (S : RankData) (k : ℕ) (s t : ℝ) : Prop := ∃ i j, S.InCell i s ∧ S.InCell j t ∧ i ≤ j + k ∧ j ≤ i + k
end RankData
-- N282, l. 12963
/-- **(sc:localder)**, lines 12960–12980: `τ L ≲ (log n)^{-1/2}`, `τ |U'(τ Y_cl)| ≲ 1/L`, `Lip μ ≲ 1`, `L(0), L(1) ≍ K n/√(log n)` -/
theorem local_derivatives : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ S : RankData, S.Valid → N₀ ≤ S.n →
    (∀ s, S.τ * S.L s ≤ C * (√(Real.log S.n))⁻¹) ∧
    (∀ s, S.τ * |deriv S.U (S.τ * S.P.meas.quantile (max (S.cut 1) (min s (S.cut (S.n - 1)))))| ≤ C * (S.L s)⁻¹) ∧
    (∀ s t, |S.mu s - S.mu t| ≤ C * |s - t|) ∧
    ∀ s, s = 0 ∨ s = 1 → C⁻¹ * (S.K * S.n / √(Real.log S.n)) ≤ S.L s ∧ S.L s ≤ C * (S.K * S.n / √(Real.log S.n)) := by sorry
-- N283, l. 12995; N284, l. 12998
/-- **(sc:localp), (sc:logp)**, lines 12993–13014 -/
theorem local_density {R : ℝ} (hR : 1 ≤ R) : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ S : RankData, S.Valid → N₀ ≤ S.n → 1 ≤ S.K →
    ∀ s z : ℝ, |z - S.P.meas.quantile (max (S.cut 1) (min s (S.cut (S.n - 1))))| ≤ R * S.L s →
      S.τ * lineDensity S.U (S.τ * z) ≤ C * S.density s ∧ S.density s ≤ C * (S.τ * lineDensity S.U (S.τ * z)) ∧
      S.τ * |deriv S.U (S.τ * z)| ≤ C / S.L s ∧ S.τ * |z| ≤ C * √(Real.log (2 + S.L s)) ∧
      ∀ t, |Real.log (S.τ * lineDensity S.U (S.τ * (z + t)) / (S.τ * lineDensity S.U (S.τ * z)))| ≤ C * (|t| / S.L s + S.τ ^ 2 * t ^ 2) := by sorry
namespace RankData
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- (sc:interior), line 13016: `s` is interior at level `α` -/
def Interior (S : RankData) (α s : ℝ) : Prop := α * S.mu s ≤ min s (1 - s)
end RankData
-- N285, l. 13016; N286, l. 13020
/-- **(sc:interior), (sc:level)**, lines 13015–13034: the interior ranks form an interval, and there `Y - Y_cl = O(L)`, `P(Y) ≍ P̂` -/
theorem interior_ranks : (∃ α₀ : ℝ, 0 < α₀ ∧ ∃ N₀ : ℕ, ∀ S : RankData, S.Valid → N₀ ≤ S.n → ∀ α, 0 < α → α ≤ α₀ → ∀ s,
      α * S.mu s ≤ min s (1 - s) ↔ s ∈ Icc (α * S.mu 0) (1 - α * S.mu 1)) ∧
    ∀ α, 0 < α → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ S : RankData, S.Valid → N₀ ≤ S.n → ∀ s, α * S.mu s ≤ min s (1 - s) →
      |S.P.meas.quantile s - S.P.meas.quantile (max (S.cut 1) (min s (S.cut (S.n - 1))))| ≤ C * S.L s ∧
      S.τ * lineDensity S.U (S.τ * S.P.meas.quantile s) ≤ C * S.density s ∧
      S.density s ≤ C * (S.τ * lineDensity S.U (S.τ * S.P.meas.quantile s)) := by sorry
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N281, l. 12922
/-- **(sc:LM)**, lines 12920–12932: `μ = P̂ L = n⁻¹ (P̂/τ)^{2/3}`, `μ L² = K²/n`, `L ≥ K` (hence `≳ K`), `μ ≤ 1/n` -/
theorem local_scale_identities (S : RankData) (hS : S.Valid) (s : ℝ) :
    S.mu s = (S.n : ℝ)⁻¹ * (S.density s / S.τ) ^ (2 / 3 : ℝ) ∧ S.mu s * S.L s ^ 2 = S.K ^ 2 / S.n ∧ S.K ≤ S.L s ∧ S.mu s ≤ (S.n : ℝ)⁻¹ := by sorry
-- N287, l. 13036
/-- **(sc:moving)**, line 13036, for `s ≤ s_{n-1}`; `Y(0) = -∞` and `Y(1) = +∞` in the text -/
theorem rank_shift_orders : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ S : RankData, S.Valid → N₀ ≤ S.n → ∀ s, 0 ≤ s → s ≤ S.cut (S.n - 1) →
    (C⁻¹ * S.mu s ≤ S.F s - s ∧ S.F s - s ≤ C * S.mu s) ∧
    |S.A s - S.P.meas.quantile (max (S.cut 1) (min s (S.cut (S.n - 1))))| ≤ C * S.L s ∧
    (0 < s → C⁻¹ * S.L s ≤ S.A s - S.P.meas.quantile s) ∧
    (S.F s < 1 → C⁻¹ * S.L s ≤ S.P.meas.quantile (S.F s) - S.A s) := by sorry
-- N288, l. 13089
/-- **(sc:changes-of-mean)**, line 13089: `J = [s_i, s_j]` is a union of at most `k` consecutive cells containing `s`, and `I = [u,v]`,
`I' = [u',v']` are intervals in `J` with lengths at least `c μ(s)` whose endpoints differ by at most `δ μ(s)` -/
theorem changes_of_mean (k : ℕ) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ S : RankData, S.Valid → N₀ ≤ S.n →
    ∀ i j : ℕ, i < j → j ≤ i + k → j ≤ S.n → ∀ s u v u' v' δ : ℝ, s ∈ Icc (S.cut i) (S.cut j) → S.cut i ≤ u → v ≤ S.cut j →
      S.cut i ≤ u' → v' ≤ S.cut j → c * S.mu s ≤ v - u → c * S.mu s ≤ v' - u' → |u - u'| ≤ δ * S.mu s → |v - v'| ≤ δ * S.mu s →
      |rankMean S.P.meas u v - rankMean S.P.meas u' v'| ≤ C * (√δ + δ) * S.L s := by sorry
-- N289, l. 13096
/-- **(sc:levelmeans)**, line 13096, at the ranks that satisfy (sc:interior) -/
theorem interior_means {α : ℝ} (hα : 0 < α) : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ S : RankData, S.Valid → N₀ ≤ S.n → ∀ s, α * S.mu s ≤ min s (1 - s) →
    (C⁻¹ * S.L s ≤ S.A s - S.P.meas.quantile s ∧ S.A s - S.P.meas.quantile s ≤ C * S.L s) ∧
    C⁻¹ * S.L s ≤ S.P.meas.quantile s - S.Am s ∧ S.P.meas.quantile s - S.Am s ≤ C * S.L s := by sorry
-- N292, l. 13131
/-- **(sc:endpointmax)**, line 13131: for `0 < s < s_1` and `a = X_p(s)`, with `w` the optimal partition of `[a, ∞)` into `n` cells -/
theorem end_mean_formula {S : RankData} (hS : S.Valid) {s : ℝ} (h0 : 0 < s) (h1 : s < S.cut 1) {w : ℕ → EReal}
    (hw : IsOptimalPartition S.p.meas (S.p.meas.quantile s) ⊤ S.n w) :
    S.τ * S.A s = max (2 * S.p.meas.quantile s - cellMean S.p.meas ⊥ (S.p.meas.quantile s)) (cellMean S.p.meas (S.p.meas.quantile s) (w 1)) := by sorry
-- N293, l. 13148
/-- **(sc:endmod)**, line 13148 -/
theorem end_mean_modulus : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ S : RankData, S.Valid → N₀ ≤ S.n → ∀ s, 0 < s → s ≤ S.cut 1 →
    S.τ * (S.A s - S.A 0) ≤ C * S.n ^ 6 * √s := by sorry
-- N291, l. 13120
/-- **(sc:Amod)**, line 13120, for `s < t ≤ s_{n-1}` with `t - s ≤ δ₀ μ(s)` -/
theorem rank_increment : ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧ ∃ N₀ : ℕ, ∀ S : RankData, S.Valid → N₀ ≤ S.n → ∀ s t, 0 ≤ s → s < t → t ≤ S.cut (S.n - 1) →
    t - s ≤ δ₀ * S.mu s → S.F t - S.F s ≤ C * (S.mu s / S.L s) * (S.A t - S.A s) := by sorry
-- N290, l. 13105
/-- **(sc:modulus)**, line 13105, with `D = 8` and `β = 1/4` -/
theorem modulus : ∃ C δ₀ K₁ : ℝ, 0 < δ₀ ∧ ∀ S : RankData, S.Valid → K₁ ≤ S.n → K₁ ≤ S.K → S.HasModulus 8 (1 / 4) C δ₀ := by sorry
end SGF
end
namespace SGF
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
-- N298, l. 13401
theorem shortIntervals_low_iff : S.ShortIntervals False b₀ R₀ P₂ q ↔ S.TestLow b₀ q := by sorry
-- N298, l. 13401
theorem shortIntervals_high_iff (hS : S.Valid) : S.ShortIntervals True b₀ R₀ P₂ q ↔ S.TestHigh R₀ P₂ q := by sorry
-- N302, l. 13640
/-- positions at distance at most one have ranks at most `k` cells apart -/
def Spread (S : RankData) (q : Measure ℝ) (k : ℕ) : Prop :=
  ∀ x y s t, IsRank q x s → IsRank q y t → |x - y| ≤ 1 → S.Near k s t
-- N302, l. 13640; N303, l. 13644
/-- lines 13626–13641 for `h ≤ 1/2` -/
theorem spread_low : ∀ S : RankData, S.Valid → ∀ (q : Measure ℝ) [IsProbabilityMeasure q] {b₀ : ℝ}, 1 / 2 ≤ b₀ →
    S.TestLow b₀ q → S.Spread q 3 := by sorry
-- N302, l. 13640; N303, l. 13644
theorem spread_high {R₀ : ℝ} (hR : 0 < R₀) {P₂ : ℕ} (hP : 2 ≤ P₂) : ∀ᶠ S in big, ∀ (q : Measure ℝ) [IsProbabilityMeasure q],
    S.TestHigh R₀ P₂ q → S.Spread q 3 := by sorry
end RankData
end
namespace RankData
-- N302, l. 13640
/-- the scales at positions at distance at most `j`, and the mass of the unit intervals -/
theorem exists_unit_masses : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ S in big, ∀ (q : Measure ℝ) [IsProbabilityMeasure q], S.Spread q 3 → ∀ x s, IsRank q x s →
    (∀ (j : ℕ) y t, IsRank q y t → |x - y| ≤ j → S.mu t ≤ C * C ^ j * S.mu s) ∧
    (∀ y t, IsRank q y t → |x - y| ≤ 1 → |t - s| ≤ C * S.mu s) ∧
    ∀ j : ℤ, q.real (Icc (x + j) (x + j + 1)) ≤ C * C ^ j.natAbs * S.mu s := by sorry
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N310, l. 13828
/-- (sc:dense): enough mass within distance `R` of `x` -/
def DenseAt (S : RankData) (q : PTwo ℝ) (R κ x s : ℝ) : Prop := κ * S.mu s ≤ q.meas.real (Icc (x - R) (x + R))
-- N305, l. 13696
/-- **(sc:crossbound)** for `h ≤ 1/2` -/
theorem crossbound_low : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ S in big, ∀ (q : PTwo ℝ) (b₀ : ℝ), 1 / 2 ≤ b₀ → S.TestLow b₀ q.meas → ∀ x s, IsRank q.meas x s →
    (s < 1 → condMean unitCoeff q S.P x ≤ S.A s + C / √(S.L s)) ∧ (0 < s → S.Am s - C / √(S.L s) ≤ condMean unitCoeff q S.P x) := by sorry
-- N305, l. 13696
/-- **(sc:crossbound)** for `h > 1/2` -/
theorem crossbound_high {R₀ : ℝ} (hR : 0 < R₀) {P₂ : ℕ} (hP : 5 ≤ P₂) : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ S in big, ∀ q : PTwo ℝ, S.TestHigh R₀ P₂ q.meas →
    ∀ x s, IsRank q.meas x s →
    (s < 1 → condMean unitCoeff q S.P x ≤ S.A s + C / S.L s) ∧ (0 < s → S.Am s - C / S.L s ≤ condMean unitCoeff q S.P x) := by sorry
-- N308, l. 13784
/-- **(sc:interior-tail)**, lines 13782–13788: the ranks of the positions beyond `R_τ/2`, `R_τ = τ^{-10}`, and the ranks interior at level `α` -/
theorem interior_tail {a₀ : ℝ} (ha : 0 < a₀) (C₀ : ℝ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    (∀ ϑ > 0, ∀ᶠ S in big, ∀ q : PTwo ℝ, GaussianMomentLE (a₀ * S.τ ^ 2) C₀ q.meas → ∀ x s, IsRank q.meas x s → 1 / S.τ ^ 10 / 2 ≤ |x| →
      min s (1 - s) ≤ q.meas.real {z | 1 / S.τ ^ 10 / 2 ≤ |z|} ∧
      q.meas.real {z | 1 / S.τ ^ 10 / 2 ≤ |z|} ≤ C * Real.exp (-c * S.τ ^ 2 * (1 / S.τ ^ 10) ^ 2) ∧
      C * Real.exp (-c * S.τ ^ 2 * (1 / S.τ ^ 10) ^ 2) ≤ ϑ * S.τ ^ 3 ∧
      c * (S.n : ℝ) ^ (-3 : ℤ) ≤ S.mu s ∧ S.τ ^ 3 ≤ (S.n : ℝ) ^ (-3 : ℤ)) ∧
    ∀ α > 0, ∀ᶠ S in big, ∀ q : PTwo ℝ, GaussianMomentLE (a₀ * S.τ ^ 2) C₀ q.meas → ∀ x s, IsRank q.meas x s → S.Interior α s →
      |x| < 1 / S.τ ^ 10 / 2 := by sorry
end RankData
-- N260, N261, l. 12138–12183, 13425–13453; N260, l. 12138; N261, l. 12166
/-- lines 12140–12158 -/
theorem RankData.rescaled_iterates {S : RankData} (hS : S.Valid) (ε : Coeff) (hε : ε.1 = S.τ ^ 2) (h : ℕ → ℝ) (k : ℕ) :
    (∀ γ Γ : PTwo ℝ, Γ.meas = γ.meas.map (fun x => x / S.τ) →
      (iterate ε S.p h γ k).meas.map (fun x => x / S.τ) = (iterate unitCoeff S.P h Γ k).meas) ∧
    ∀ (Ω : Type) (ξ ζ : ℕ → Ω → ℝ) (N M : ℕ) [NeZero N] [NeZero M] (w : Ω),
      (particleLaw ε h ξ ζ N M k w).meas.map (fun x => x / S.τ) =
        (iterate unitCoeff (empirical fun j : Fin M => ζ j w / S.τ) h (empirical fun i : Fin N => ξ i w / S.τ) k).meas := by sorry
namespace RankData
-- N260, N261, l. 12138–12183, 13425–13453; N299, l. 13420
/-- lines 13441–13453: the displayed estimates for the rescaled Gaussian law, with the reflected ones -/
theorem gaussian_widths : ∃ c : ℝ, 0 < c ∧ ∀ H₁ : ℕ, 1 ≤ H₁ → ∀ᶠ S in big, ∀ Γ : PTwo ℝ, Γ.meas = (gaussianReal 0 1).map (fun x => x / S.τ) →
    (∀ u ∈ Ioo 0 (S.cut (S.n - 1)), c * S.L u ≤ Γ.meas.quantile (S.F u) - Γ.meas.quantile u) ∧
    (∀ u ∈ Ioo (S.cut 1) 1, c * S.L u ≤ Γ.meas.quantile u - Γ.meas.quantile (S.Fm u)) ∧
    ENNReal.ofReal (c * S.L 1) ≤
      Metric.ediam (Γ.meas.quantile '' Ioo (S.cut (S.n - 1)) (1 - 4 * ((1 - S.cut (S.n - 1)) * S.L 1 ^ (-(H₁ : ℤ))))) ∧
    ENNReal.ofReal (c * S.L 0) ≤ Metric.ediam (Γ.meas.quantile '' Ioo (4 * (S.cut 1 * S.L 0 ^ (-(H₁ : ℤ)))) (S.cut 1)) := by sorry
-- N260, N261, l. 12138–12183, 13425–13453; N299, l. 13420
/-- **lines 13441–13453**: the initial Gaussian law is admissible at every step -/
theorem gaussian_admissible : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (ρ κ₀ : ℝ) (H₁ P₁ : ℕ), 0 < ρ → ρ ≤ ρ₀ → 1 ≤ H₁ → ∀ᶠ S in big, ∀ Γ : PTwo ℝ,
    Γ.meas = (gaussianReal 0 1).map (fun x => x / S.τ) → ∀ h : ℝ, S.AdmissiblePop ρ κ₀ H₁ P₁ h Γ.meas := by sorry
-- N260, N261, l. 12138–12183, 13425–13453; N299, l. 13420
/-- lines 13425–13427: if nearly the whole last cell is compressed, the terminal condition leaves at least `η_e` of the mass above `a_e + b_e κ₀ L_e` -/
theorem terminal_mass {S : RankData} {bₑ κ₀ : ℝ} {H₁ : ℕ} (q : PTwo ℝ) (hq : S.TerminalRanks bₑ κ₀ H₁ q.meas) :
    let η := (1 - S.cut (S.n - 1)) * S.L 1 ^ (-(H₁ : ℤ))
    0 < η → η < 1 → Metric.ediam (q.meas.quantile '' Ioo (S.cut (S.n - 1)) (1 - 4 * η)) ≤ ENNReal.ofReal (bₑ / S.L 1) →
      η < q.meas.real (Ioi (S.A (S.cut (S.n - 1)) + bₑ * κ₀ * S.L 1)) := by sorry
-- N260, N261, l. 12138–12183, 13425–13453; N299, l. 13420
/-- lines 13430–13438: the two estimates which explain the order of `H₁` and `P₁`. `D`, `β` are those of (sc:modulus) -/
theorem exponent_orders {D β C δ₀ : ℝ} (hD : 0 ≤ D) (hβ : 0 < β) (hδ : 0 < δ₀) {H₁ P₁ P₂ : ℕ} (hH : 100 * (D + 100) / β < H₁) (hP : H₁ + 100 < P₁)
    (hP₂ : P₁ ≤ P₂) {ϑ : ℝ} (hϑ : 0 < ϑ) : ∀ᶠ S in big, S.HasModulus D β C δ₀ →
    let m := 1 - S.cut (S.n - 1)
    let η := m * S.L 1 ^ (-(H₁ : ℤ))
    S.Fm 1 - S.Fm (1 - 4 * η) ≤ ϑ * (m * S.L 1 ^ (-60 : ℤ)) ∧
    ∀ u ∈ Icc (S.cut (S.n - 1)) 1, ∀ R₀ ∈ Icc (0 : ℝ) 1, R₀ * S.mu u * S.L u ^ (1 - (P₂ : ℤ)) ≤ ϑ * η := by sorry
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the laws at the times `j` for a constant step -/
def orbit (ν q₀ : PTwo ℝ) (h : ℝ) (j : ℕ) : PTwo ℝ := iterate unitCoeff ν (fun _ => h) q₀ j
/-- the upper average `(1-s)⁻¹ ∫_s^1 f`, l. 14224 -/
def upAvg (f : ℝ → ℝ) (s : ℝ) : ℝ := (1 - s)⁻¹ * ∫ t in s..1, f t
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the trimmed ranks `E = [u' + α m, v' - α m]`, l. 13962 -/
def trimmed (S : RankData) (α u u' v' : ℝ) : Set ℝ := Icc (u' + α * S.mu u) (v' - α * S.mu u)
-- N315, l. 13967
/-- **lines 13960–13966**: the trimmed ranks have mass comparable to `m`, contain `s_* = (u+v)/2`, are interior at a fixed level, and have the
scales of `u` -/
theorem middle_ranks : ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ → ∃ ϑ C : ℝ, 0 < ϑ ∧ 1 ≤ C ∧ ∀ᶠ S in big,
    ∀ u u' v' : ℝ, u ∈ Icc 0 (S.cut (S.n - 1)) → 0 ≤ u' → v' ≤ 1 → |u' - u| ≤ ϑ * S.mu u → |v' - S.F u| ≤ ϑ * S.mu u →
      C⁻¹ * S.mu u ≤ (v' - α * S.mu u) - (u' + α * S.mu u) ∧ v' - u' ≤ C * S.mu u ∧
      (∀ v, |v - S.F u| ≤ ϑ * S.mu u → (u + v) / 2 ∈ trimmed S α u u' v') ∧
      ∀ s ∈ trimmed S α u u' v', s ∈ Ioo (0 : ℝ) 1 ∧ S.Interior (α / C) s ∧ S.mu s ≤ C * S.mu u ∧ S.mu u ≤ C * S.mu s ∧
        S.L s ≤ C * S.L u ∧ S.L u ≤ C * S.L s := by sorry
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
-- N326, l. 14200
/-- **l. 14200–14208**: `k > J`, for the population started from the Gaussian law -/
theorem backward_time : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ ∀ R₀ : ℝ, 0 < R₀ → R₀ ≤ ρ₀ → ∀ P₂ H₁ : ℕ, 5 ≤ P₂ → 1 ≤ H₁ → ∀ bₑ κ₀ : ℝ, 0 < bₑ → bₑ ≤ 2 →
    ∀ᶠ S in big, ∀ (Γ : PTwo ℝ) (h : ℝ) (k : ℕ), Γ.meas = (gaussianReal 0 1).map (fun x => x / S.τ) → h ∈ Icc (1 / 2 : ℝ) 1 →
      let Q : ℕ → PTwo ℝ := iterate unitCoeff S.P (fun _ => h) Γ
      (∀ j ≤ k, S.TestHigh R₀ P₂ (Q j).meas) → ∀ u v a b : ℝ, Violation S R₀ bₑ κ₀ P₂ H₁ (Q (k + 1)).meas u v a b → backSteps S u < k := by sorry
-- N326, l. 14200
/-- **l. 14207–14208**: for the samples, `J < J_τ = ⌈τ^{-2}⌉`, and more -/
theorem backSteps_lt : ∃ C : ℝ, 0 < C ∧ ∀ᶠ S in big, ∀ u : ℝ, (backSteps S u : ℝ) ≤ C * Real.log (1 / S.τ) ∧ backSteps S u < ⌈1 / S.τ ^ 2⌉₊ := by sorry
-- N346, l. 14732; N347, l. 14755
/-- **l. 14759–14776**: the comparison of `r = Φ_q(y)` with `Φ(t)` for `t = 𝖢°(y)`, for every source law: the swaps with separation `Δ` across a gap. The two
integrals are over the target -/
theorem rank_swap : ∃ C : ℝ, 0 < C ∧ ∀ᶠ S in big, ∀ (q : PTwo ℝ) (y Δ : ℝ), 0 < Δ → let t := condMean unitCoeff q S.P y
    |q.meas.real (Iic y) - S.P.meas.real (Iic t)| ≤ q.meas.real (Ioo (y - Δ) (y + Δ)) +
      C * (∫ z in Iic t, Real.exp (-(Δ * (t - z))) ∂S.P.meas + ∫ z in Ici t, Real.exp (-(Δ * (z - t))) ∂S.P.meas) := by sorry
-- N346, l. 14732; N353, l. 14844
/-- **l. 14872–14894**: for `|y| ≤ R_τ` the cross mean is at most `C τ^{-12}`, and a rank whose target position is near it is not extreme. `M` bounds the second
moment of the source in the original units -/
theorem tail_rank (M : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ S in big, ∀ q : PTwo ℝ, ∫ x, (S.τ * x) ^ 2 ∂q.meas ≤ M → ∀ y, |y| ≤ 1 / S.τ ^ 10 →
    |condMean unitCoeff q S.P y| ≤ C / S.τ ^ 12 ∧
    ∀ s ∈ Ioo (0 : ℝ) 1, |S.P.meas.quantile s - condMean unitCoeff q S.P y| ≤ 1 → Real.exp (-(1 / S.τ ^ 30)) ≤ 1 - s := by sorry
end RankData
end SGF
namespace SGF.QuantileText
open SGF.RankData
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N328, l. 14221
/-- **l. 14269–14280**: the ranks with `α μ(1) ≤ 1 - s ≤ 2 α μ(1)`: they lie in the last cell, and the upper averages exceed the quantiles by at most
`C L(1)`. `C₁` is the constant of (sc:globalupper) -/
theorem last_ranks : ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ → ∀ C₁ : ℝ, 1 ≤ C₁ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ S in big, ∀ Γ : PTwo ℝ,
    Γ.meas = (gaussianReal 0 1).map (fun x => x / S.τ) → ∀ s : ℝ, α * S.mu 1 ≤ 1 - s → 1 - s ≤ 2 * α * S.mu 1 →
      S.cut (S.n - 1) ≤ s ∧ upAvg Γ.meas.quantile s - Γ.meas.quantile s ≤ C * (upAvg S.P.meas.quantile s - S.P.meas.quantile s) ∧
      upAvg S.P.meas.quantile s - S.P.meas.quantile s ≤ C * S.L 1 ∧ √(Real.log (C₁ / (1 - s))) ≤ C * S.L 1 ∧
      S.L 1 ≤ C * S.L s ∧ Real.exp (-(1 / S.τ ^ 30)) ≤ 1 - s := by sorry
-- N328, l. 14221
/-- **l. 14304–14311**: the change of the two quantile functions between `s` and `s' = s + μ(s) e^{-c₁ L(s)²}` -/
theorem shift_small {c₁ : ℝ} (hc : 0 < c₁) : ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ S in big, ∀ Γ : PTwo ℝ,
    Γ.meas = (gaussianReal 0 1).map (fun x => x / S.τ) → ∀ s : ℝ, S.Interior α s → 2 * α * S.mu 1 < 1 - s →
      let s' := s + S.mu s * Real.exp (-(c₁ * S.L s ^ 2))
      Γ.meas.quantile s' - Γ.meas.quantile s ≤ C * (S.P.meas.quantile s' - S.P.meas.quantile s) ∧
        S.P.meas.quantile s' - S.P.meas.quantile s ≤ C * S.L s * Real.exp (-(c₁ * S.L s ^ 2)) := by sorry
end SGF.QuantileText
namespace SGF
namespace RankData
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `J_τ = ⌈τ^{-2}⌉` -/
def firstTime (τ : ℝ) : ℕ := ⌈1 / τ ^ 2⌉₊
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
-- N360, l. 15148
/-- **l. 15148–15177 for the population**: the step of the induction for `1/2 ≤ h ≤ 1` -/
theorem population_step (H₁ P₁ : ℕ) (hH : 43200 < H₁) (hP : H₁ + 100 < P₁) : ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ κ₀ : ℝ, 0 < κ₀ → κ₀ ≤ κ₁ → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ →
    ∀ᶠ S in big, ∀ (Γ : PTwo ℝ) (h : ℝ) (k : ℕ), Γ.meas = (gaussianReal 0 1).map (fun x => x / S.τ) → h ∈ Icc (1 / 2 : ℝ) 1 →
      (∀ j ≤ k, S.AdmissiblePop ρ κ₀ H₁ P₁ h (orbit S.P Γ h j).meas) → S.AdmissiblePop ρ κ₀ H₁ P₁ h (orbit S.P Γ h (k + 1)).meas := by sorry
-- N360, l. 15148
/-- **l. 15179–15186**: the population iterates are admissible at all times, with one threshold for `n` and `K`, uniform in the target, the step and the time -/
theorem population_admissible (H₁ P₁ : ℕ) (hH : 43200 < H₁) (hP : H₁ + 100 < P₁) : ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ κ₀ : ℝ, 0 < κ₀ → κ₀ ≤ κ₁ → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ →
    ρ ≤ ρ₀ → ∀ᶠ S in big, ∀ Γ : PTwo ℝ, Γ.meas = (gaussianReal 0 1).map (fun x => x / S.τ) → ∀ h ∈ Ioc (0 : ℝ) 1, ∀ k : ℕ,
      S.AdmissiblePop ρ κ₀ H₁ P₁ h (orbit S.P Γ h k).meas := by sorry
end RankData
end SGF
namespace SGF.ScaleText
-- N361, l. 13034–13041, 15203–15280; N287, l. 13036; N361, l. 15203
/-- **l. 13034–13041**, reflected; used in l. 15219 and 15231: (sc:moving) for `F_-` and `A_-` at the ranks `s ≥ s_1` -/
theorem rank_shift_reflected : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ S : RankData, S.Valid → N₀ ≤ S.n → ∀ s, S.cut 1 ≤ s → s ≤ 1 →
    (C⁻¹ * S.mu s ≤ s - S.Fm s ∧ s - S.Fm s ≤ C * S.mu s) ∧
    |S.Am s - S.P.meas.quantile (max (S.cut 1) (min s (S.cut (S.n - 1))))| ≤ C * S.L s ∧
    (s < 1 → C⁻¹ * S.L s ≤ S.P.meas.quantile s - S.Am s) ∧
    (0 < S.Fm s → C⁻¹ * S.L s ≤ S.Am s - S.P.meas.quantile (S.Fm s)) := by sorry
end SGF.ScaleText
namespace SGF.EndText
section
open SGF.RankData
-- N361, l. 13034–13041, 15203–15280; N361, l. 15203
/-- **l. 15212–15218**: `∫₀¹ L² ≤ K² ∫ p^{1/3} ≤ C K²` -/
theorem length_square : ∃ C : ℝ, 0 < C ∧ ∀ᶠ S in big,
    (∀ s ∈ Ioo (0 : ℝ) 1, S.τ * lineDensity S.U (S.τ * S.P.meas.quantile s) ≤ S.density s) ∧
    IntervalIntegrable (fun s => S.L s ^ 2) volume 0 1 ∧ Integrable (fun z => lineDensity S.U z ^ (1 / 3 : ℝ)) ∧
    ∫ s in (0 : ℝ)..1, S.L s ^ 2 ≤ S.K ^ 2 * ∫ z, lineDensity S.U z ^ (1 / 3 : ℝ) ∧ ∫ z, lineDensity S.U z ^ (1 / 3 : ℝ) ≤ C := by sorry
-- N361, l. 13034–13041, 15203–15280; N361, l. 15203
/-- **l. 15219–15220**: the ranks in `[s₁, s_{n-1}]`. The constant does not depend on `R₀`, `P₂` -/
theorem middle_ranks : ∃ C : ℝ, 0 < C ∧ ∀ (R₀ : ℝ) (P₂ : ℕ), 0 < R₀ → 5 ≤ P₂ → ∀ᶠ S in big, ∀ (q : PTwo ℝ) (b₀ : ℝ), 1 / 2 ≤ b₀ →
    S.TestLow b₀ q.meas ∨ S.TestHigh R₀ P₂ q.meas → ∀ s ∈ Icc (S.cut 1) (S.cut (S.n - 1)),
      |condMean unitCoeff q S.P (q.meas.quantile s) - S.P.meas.quantile s| ≤ C * S.L s := by sorry
-- N361, l. 13034–13041, 15203–15280; N361, l. 15203
/-- **l. 15221–15229**: for `s ≥ s_{n-1}` the average `A(s)` is the upper tail mean; `Z = τ Y(s_{n-1})` -/
theorem upper_mean : ∃ C : ℝ, 0 < C ∧ ∀ᶠ S in big, ∀ s ∈ Ico (S.cut (S.n - 1)) 1, S.F s = 1 ∧
    S.A s - S.P.meas.quantile s = (∫ y in Ioi (S.τ * S.P.meas.quantile s), (y - S.τ * S.P.meas.quantile s) * lineDensity S.U y) /
      (S.τ * ∫ y in Ioi (S.τ * S.P.meas.quantile s), lineDensity S.U y) ∧
    0 ≤ S.A s - S.P.meas.quantile s ∧ 0 < deriv S.U (S.τ * S.P.meas.quantile (S.cut (S.n - 1))) ∧
    S.A s - S.P.meas.quantile s ≤ C / (S.τ * deriv S.U (S.τ * S.P.meas.quantile (S.cut (S.n - 1)))) ∧
    1 / (S.τ * deriv S.U (S.τ * S.P.meas.quantile (S.cut (S.n - 1)))) ≤ C * S.L 1 := by sorry
-- N361, l. 13034–13041, 15203–15280; N361, l. 15203
/-- **l. 15230–15231**: the lower average in the last cell -/
theorem lower_mean : ∃ C : ℝ, 0 < C ∧ ∀ᶠ S in big, ∀ s ∈ Icc (S.cut (S.n - 1)) 1, |S.Am s - S.P.meas.quantile (S.cut (S.n - 1))| ≤ C * S.L 1 := by sorry
-- N361, l. 13034–13041, 15203–15280; N361, l. 15203
/-- **l. 15232–15237**: the last cell, pointwise and integrated -/
theorem last_ranks : ∃ C : ℝ, 0 < C ∧ ∀ (R₀ : ℝ) (P₂ : ℕ), 0 < R₀ → 5 ≤ P₂ → ∀ᶠ S in big, ∀ (q : PTwo ℝ) (b₀ : ℝ), 1 / 2 ≤ b₀ →
    S.TestLow b₀ q.meas ∨ S.TestHigh R₀ P₂ q.meas →
      (∀ s ∈ Ico (S.cut (S.n - 1)) 1, |condMean unitCoeff q S.P (q.meas.quantile s) - S.P.meas.quantile s| ≤
        C * (S.L 1 + |S.P.meas.quantile s - S.P.meas.quantile (S.cut (S.n - 1))|)) ∧
      ∫⁻ s in Ioo (S.cut (S.n - 1)) 1, ENNReal.ofReal (|condMean unitCoeff q S.P (q.meas.quantile s) - S.P.meas.quantile s| ^ 2) ≤
        ENNReal.ofReal (C * ((1 - S.cut (S.n - 1)) * S.L 1 ^ 2)) ∧
      (1 - S.cut (S.n - 1)) * S.L 1 ^ 2 = ∫ s in S.cut (S.n - 1)..1, S.L s ^ 2 := by sorry
end
section
open SGF.RankData SGF.StepText
-- N361, l. 13034–13041, 15203–15280; N361, l. 15203
/-- **l. 15237–15238**: `‖𝖢°(X) - Y‖₂ ≤ C K` for a law that satisfies one of the two tests -/
theorem target_error : ∃ C : ℝ, 0 < C ∧ ∀ (R₀ : ℝ) (P₂ : ℕ), 0 < R₀ → 5 ≤ P₂ → ∀ᶠ S in big, ∀ (q : PTwo ℝ) (b₀ : ℝ), 1 / 2 ≤ b₀ →
    S.TestLow b₀ q.meas ∨ S.TestHigh R₀ P₂ q.meas → rankError unitCoeff S.P q S.P ≤ ENNReal.ofReal (C * S.K) := by sorry
end
end SGF.EndText
namespace SGF
section
variable {U : ℝ → ℝ} {p : PTwo ℝ}
-- N280, l. 12913
/-- **l. 12901–12904, 12918**: the integral of `p^{1/3}` over the last cell, and the two orders that give (sc:endorders);
the same at the first cut -/
theorem terminal_thirds : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsRankTarget U p → ∀ n ≥ N₀,
    ∀ z : ℕ → EReal, IsOptimalPartition p.meas ⊥ ⊤ n z →
      deriv U (realCut z 1) < 0 ∧ 0 < deriv U (realCut z (n - 1)) ∧
      ∀ y I J : ℝ, (y = realCut z (n - 1) ∧ I = (∫ x in Ioi y, lineDensity U x ^ (1 / 3 : ℝ)) ∧
          J = ∫ x in Ioo (realCut z (n - 2)) y, lineDensity U x ^ (1 / 3 : ℝ)) ∨
        (y = realCut z 1 ∧ I = (∫ x in Iio y, lineDensity U x ^ (1 / 3 : ℝ)) ∧
          J = ∫ x in Ioo y (realCut z 2), lineDensity U x ^ (1 / 3 : ℝ)) →
      C⁻¹ * (lineDensity U y ^ (1 / 3 : ℝ) / |deriv U y|) ≤ I ∧ I ≤ C * (lineDensity U y ^ (1 / 3 : ℝ) / |deriv U y|) ∧
      C⁻¹ * I ≤ J ∧ J ≤ C * I ∧
      C⁻¹ * (|deriv U y| / n) ≤ lineDensity U y ^ (1 / 3 : ℝ) ∧ lineDensity U y ^ (1 / 3 : ℝ) ≤ C * (|deriv U y| / n) ∧
      C⁻¹ * |deriv U y| ^ 2 ≤ -Real.log (lineDensity U y) ∧ -Real.log (lineDensity U y) ≤ C * |deriv U y| ^ 2 := by sorry
end
namespace RankData
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the conclusion of l. 13636–13641 -/
def UnitRanks (S : RankData) (q : Measure ℝ) (C : ℝ) : Prop := ∀ x y s t, IsRank q x s → IsRank q y t → |x - y| ≤ 1 →
  |S.g t - S.g s| ≤ C ∧ S.mu t ≤ C * S.mu s ∧ S.mu s ≤ C * S.mu t ∧ |t - s| ≤ C * S.mu s
-- N302, l. 13640
/-- **l. 13626–13641**: one absolute constant for both lines of (sc:test); for the second line `K` is large depending on `R₀` -/
theorem unit_ranks : ∃ C : ℝ, 0 < C ∧
    (∀ᶠ S in big, ∀ (q : PTwo ℝ) (b₀ : ℝ), 1 / 2 ≤ b₀ → S.TestLow b₀ q.meas → UnitRanks S q.meas C) ∧
    ∀ R₀ : ℝ, 0 < R₀ → ∀ P₂ : ℕ, 2 ≤ P₂ → ∀ᶠ S in big, ∀ q : PTwo ℝ, S.TestHigh R₀ P₂ q.meas → UnitRanks S q.meas C := by sorry
end RankData
end SGF
namespace SGF.SampleText
open SGF.RankData
-- N301, l. 13553
/-- **l. 13553–13623**: admissibility up to time `J_τ` from the population assertion at the same `τ` and `n`. The tolerance `η` depends on `τ`, `n` and the constants, not on
the target, the laws or the step. The population bound is assumed for all targets with these `τ`, `n`, and no limit targets occur -/
theorem initial_steps : ∃ N₀ : ℝ, ∀ (τ : ℝ) (n : ℕ) (ρ κ₀ : ℝ) (H₁ P₁ : ℕ), 0 < τ → N₀ ≤ n → N₀ ≤ 1 / (n * τ) → 0 < ρ → ρ ≤ 1 → 0 < κ₀ → 1 ≤ H₁ → 1 ≤ P₁ →
    (∀ S : RankData, S.Valid → S.τ = τ → S.n = n → ∀ Γ : PTwo ℝ, Γ.meas = (gaussianReal 0 1).map (fun x => x / τ) → ∀ h ∈ Ioc (0 : ℝ) 1, ∀ j ≤ firstTime τ,
      S.AdmissiblePop ρ κ₀ H₁ P₁ h (orbit S.P Γ h j).meas) →
    ∀ a C : ℝ, 0 < a → ∃ η : ℝ, 0 < η ∧ ∀ S : RankData, S.Valid → S.τ = τ → S.n = n → ∀ Γ q₀ ν : PTwo ℝ, Γ.meas = (gaussianReal 0 1).map (fun x => x / τ) →
      GaussianMomentLE a C q₀.meas → GaussianMomentLE a C ν.meas → wassersteinEDist 4 q₀.meas Γ.meas + wassersteinEDist 4 ν.meas S.P.meas ≤ ENNReal.ofReal η →
        ∀ h ∈ Ioc (0 : ℝ) 1, ∀ j ≤ firstTime τ, S.AdmissibleEmp ρ κ₀ H₁ P₁ h (orbit ν q₀ h j).meas := by sorry
end SGF.SampleText
namespace SGF
namespace RankData
-- N360, l. 15148
/-- **l. 15187–15201, uniform in the target**: the particles are admissible at all times and for all steps with probability close to one. The threshold for the sample sizes
depends on `τ` and `δ`, not on the target or on `n`; the laws are in the rescaled positions -/
theorem sample_admissible (H₁ P₁ : ℕ) (hH : 43200 < H₁) (hP : H₁ + 100 < P₁) : ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ κ₀ : ℝ, 0 < κ₀ → κ₀ ≤ κ₁ → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ →
    ∃ K₀ : ℝ, ∀ τ : ℝ, 0 < τ → ∀ δ > 0, ∃ n₀ : ℕ, ∀ S : RankData, S.Valid → S.τ = τ → K₀ ≤ S.n → K₀ ≤ S.K → ∀ γ : PTwo ℝ, γ.meas = gaussianReal 0 1 →
      ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] (ξ ζ : ℕ → Ω → ℝ), IsSampling Pr γ S.p ξ ζ →
        ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
          Pr {w | ¬ ∀ h ∈ Ioc (0 : ℝ) 1, ∀ k : ℕ, S.AdmissibleEmp ρ κ₀ H₁ P₁ h
            (orbit (empirical fun i : Fin M => ζ i w / τ) (empirical fun i : Fin N => ξ i w / τ) h k).meas} ≤ ENNReal.ofReal δ := by sorry
end RankData
end SGF
section
open scoped ContDiff
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- N360, l. 15148
/-- **Proposition B.2** with one threshold for the sample sizes for all targets at the same scale `τ` -/
theorem ranks_propagate_uniform :
    (∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsRankTarget U p → ∀ n ≥ 3, ∃ z g, IsRankCoordinate p.meas n z g) ∧
    ∃ D β : ℝ, 0 < β ∧ (∃ C δ₀ K₁ : ℝ, 0 < δ₀ ∧ ∀ S : RankData, S.Valid → K₁ ≤ S.n → K₁ ≤ S.K →
      S.HasModulus D β C δ₀) ∧
    ∀ H₁ P₁ : ℕ, 100 * (D + 100) / β < H₁ → H₁ + 100 < P₁ → ∃ ρ > 0,
      ∃ κ₀ > 0, ∃ K₀ : ℝ,
      (∀ S : RankData, S.Valid → K₀ ≤ S.n → K₀ ≤ S.K → ∀ (γ : PTwo ℝ) (ε : Coeff),
        γ.meas = gaussianReal 0 1 → ε.1 = S.τ ^ 2 →
        ∀ h, 0 < h → h ≤ 1 → ∀ k, S.AdmissiblePop ρ κ₀ H₁ P₁ h
          ((iterate ε S.p (fun _ => h) γ k).meas.map fun x => x / S.τ)) ∧
      ∀ τ > 0, ∀ δ > 0, ∃ n₀ : ℕ, ∀ S : RankData, S.Valid → S.τ = τ → K₀ ≤ S.n → K₀ ≤ S.K →
        ∀ (γ : PTwo ℝ) (ε : Coeff), γ.meas = gaussianReal 0 1 → ε.1 = τ ^ 2 →
        ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] (ξ ζ : ℕ → Ω → ℝ),
          IsSampling Pr γ S.p ξ ζ → ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
          Pr {w | ¬ ∀ h, 0 < h → h ≤ 1 → ∀ k, S.AdmissibleEmp ρ κ₀ H₁ P₁ h
            ((particleLaw ε (fun _ => h) ξ ζ N M k w).meas.map fun x => x / S.τ)} ≤ ENNReal.ofReal δ := by sorry
-- Proposition B.2, l. 13457–13464; N360, l. 15148
theorem ranks_propagate :
    (∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsRankTarget U p → ∀ n ≥ 3, ∃ z g, IsRankCoordinate p.meas n z g) ∧
    ∃ D β : ℝ, 0 < β ∧ (∃ C δ₀ K₁ : ℝ, 0 < δ₀ ∧ ∀ S : RankData, S.Valid → K₁ ≤ S.n → K₁ ≤ S.K →
      S.HasModulus D β C δ₀) ∧
    ∀ H₁ P₁ : ℕ, 100 * (D + 100) / β < H₁ → H₁ + 100 < P₁ → ∃ ρ > 0,
      ∃ κ₀ > 0, ∃ K₀ : ℝ, ∀ S : RankData, S.Valid → K₀ ≤ S.n → K₀ ≤ S.K → ∀ (γ : PTwo ℝ) (ε : Coeff),
      γ.meas = gaussianReal 0 1 → ε.1 = S.τ ^ 2 →
      (∀ h, 0 < h → h ≤ 1 → ∀ k, S.AdmissiblePop ρ κ₀ H₁ P₁ h
        ((iterate ε S.p (fun _ => h) γ k).meas.map fun x => x / S.τ)) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] (ξ ζ : ℕ → Ω → ℝ),
        IsSampling Pr γ S.p ξ ζ → ∀ δ > 0, ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
          Pr {w | ¬ ∀ h, 0 < h → h ≤ 1 → ∀ k, S.AdmissibleEmp ρ κ₀ H₁ P₁ h
            ((particleLaw ε (fun _ => h) ξ ζ N M k w).meas.map fun x => x / S.τ)} ≤ ENNReal.ofReal δ := by sorry
end SGF
end

end

end
