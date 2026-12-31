module

public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Stability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry
public import Mathlib
public import TauCeti.Probability.BrownianMotion.Bridge.Standard

/-!
# The Sinkhorn gradient flow on the line, part 2 of 2

Statements from M. Rosenzweig, *Convergence and nonconvergence of the Wasserstein gradient flow of the Sinkhorn
divergence*, manuscript dated December 26, 2026. Theorem 2.9: On the line, for the targets of Theorem 2.8 and
finitely supported p_M that converge to the target in W_2 with a uniform Gaussian moment, N particles from distinct
starting points converge for every constant step 0 < h < 1/(5+4 log(2N)), and their terminal empirical laws tend to
the target in W_2 as N and M tend to infinity, uniformly in the starting points and the step; the same holds in
continuous time. Remark 6.2: The self-consistent cross term need not be real analytic in the positions: for a
Gaussian target its Taylor series can have radius zero. Lemma A.2: A comparison of determinants of Schroedinger heat
kernels under insertion or change of an entry, with a lower bound.

It also states 38 further claims of the text, the proofs and the appendices (l. 8144 to 11600 of the manuscript), for
example: if a density orbit does not converge, its limit set is connected and not a singleton; gradient of E; descent
for constant steps; distinct labels stay ordered, factor 1 - h L_N; terminal laws converge to p; corollary for i.i.d.
samples.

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
/-- `L_N = 5 + 4 log(2N)` -/
def descentConst (N : ℕ) : ℝ := 5 + 4 * Real.log (2 * N)
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `σ_q = e^{(|x|²/2 - f)/ε} q`, with `f` the symmetric self potential -/
def selfFactor (ε : Coeff) (q : PTwo V) (f : V → ℝ) : Measure V :=
  q.meas.withDensity fun x => ENNReal.ofReal (Real.exp ((‖x‖ ^ 2 / 2 - f x) / ε.1))
/-- `A(q,ν)` of (s2:payoff) -/
def payoff (ε : Coeff) (q ν : PTwo V) : ℝ :=
  (∫ x, ‖x‖ ^ 2 ∂q.meas) / 2 + (∫ x, ‖x‖ ^ 2 ∂ν.meas) / 2 - entropicCost ε q ν
end
end SGF
end
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N007, l. 737
theorem existsUnique_optimalPlan (ε : Coeff) (q ν : PTwo V) : ∃! π, IsOptimalPlan ε q ν π := by sorry
/-- the optimal plan `π_{q,ν}` of the entropic problem: the unique minimizer given by `existsUnique_optimalPlan` -/
def optimalPlan (ε : Coeff) (q ν : PTwo V) : Measure (V × V) :=
  (existsUnique_optimalPlan ε q ν).choose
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
section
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
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- one step of (eq:iteration) on labelled positions -/
def particleStep (ε : Coeff) (p : PTwo V) (h : ℝ) {N : ℕ} [NeZero N] (x : Fin N → V) : Fin N → V :=
  fun i => x i + h • velocity ε (empirical x) p (x i)
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {N : ℕ} [NeZero N]
-- N160, l. 8204
/-- the diagonal table: `A(q_X,q_X) ≥ ‖X‖₂² - ε log N` -/
theorem average_sq_sub_le_payoff_self (ε : Coeff) (X : Fin N → V) :
    (N : ℝ)⁻¹ * ∑ i, ‖X i‖ ^ 2 - ε.1 * Real.log N ≤ payoff ε (empirical X) (empirical X) := by sorry
-- N160, l. 8204
/-- the energy tends to infinity with the positions, for every target -/
theorem tendsto_sinkhornDiv_empirical (ε : Coeff) (ν : PTwo V) :
    Tendsto (fun X : Fin N → V => sinkhornDiv ε (empirical X) ν) (Bornology.cobounded (Fin N → V)) atTop := by sorry
end
end SGF
end
section
open scoped ContDiff unitInterval
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- centred Gaussian density of variance `τ` -/
def heatKernel (τ x : ℝ) : ℝ := (√(2 * Real.pi * τ))⁻¹ * Real.exp (-x ^ 2 / (2 * τ))
-- N241, l. 11129
/-- (sc:D) and the bounds before it: `D` is continuous on `[0,1] × ℝ`, bounded above by `C`,
`D_τ(x) ≥ -C min{1 + x², 1/τ}` with `1/0 = ∞`, and has integrated variation at most `C L` on `[-L,L]` -/
structure IsBridgePotential (C : ℝ) (D : ℝ → ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn (Function.uncurry D) (Icc 0 1 ×ˢ univ)
  le : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, D τ x ≤ C
  ge_sq : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, -(C * (1 + x ^ 2)) ≤ D τ x
  ge_inv : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ x, -(C / τ) ≤ D τ x
  variation : ∀ L ≥ (1 : ℝ), ∫⁻ τ in Icc (0 : ℝ) 1, eVariationOn (D τ) (Icc (-L) L) ≤ ENNReal.ofReal (C * L)
/-- `K^D(x,y) = g₁(x-y) E_{y→x} exp(∫₀¹ D_τ(ω_τ) dτ)`; the bridge from `y` to `x` is
`(1-τ) y + τ x + w_τ` with `w` a standard bridge from `0` to `0` -/
def bridgeKernel (D : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  heatKernel 1 (x - y) * ∫ w : C(I, ℝ),
    Real.exp (∫ τ : I, D τ ((1 - (τ : ℝ)) * y + τ * x + w τ)) ∂standardBrownianBridgeMeasure
/-- `∂_x^r ∂_y^c K` -/
def mixedDeriv (K : ℝ → ℝ → ℝ) (r c : ℕ) (x y : ℝ) : ℝ :=
  iteratedDeriv r (fun x' => iteratedDeriv c (K x') y) x
/-- the derivatives `∂_x^{r'} ∂_y^{c'} K`, `r' ≤ r`, `c' ≤ c`, exist and are continuous near `(x,y)` -/
def HasMixedDerivs (K : ℝ → ℝ → ℝ) (r c : ℕ) (x y : ℝ) : Prop :=
  ∀ᶠ z in 𝓝 (x, y), (∀ c' < c, DifferentiableAt ℝ (iteratedDeriv c' (K z.1)) z.2) ∧
    (∀ c' ≤ c, ∀ r' < r, DifferentiableAt ℝ (fun x' => mixedDeriv K r' c' x' z.2) z.1) ∧
    ∀ c' ≤ c, ∀ r' ≤ r, ContinuousAt (Function.uncurry (mixedDeriv K r' c')) z
open Classical in

/-- position of the `i`-th entry within its run of equal entries of an ordered list -/
def runIndex (X : List ℝ) (i : ℕ) : ℕ := (X.take i).count (X.getD i 0)
/-- the matrix `K(X,Y)`, with successive derivatives in runs of equal arguments -/
def listKernel (K : ℝ → ℝ → ℝ) (X Y : List ℝ) : Matrix (Fin X.length) (Fin X.length) ℝ :=
  .of fun i j => mixedDeriv K (runIndex X i) (runIndex Y j) (X.getD i 0) (Y.getD j 0)
/-- two increasing lists of equal length at which the matrix `K(X,Y)` is defined -/
def IsListPair (K : ℝ → ℝ → ℝ) (X Y : List ℝ) : Prop :=
  X.length = Y.length ∧ X.Pairwise (· ≤ ·) ∧ Y.Pairwise (· ≤ ·) ∧
    ∀ i < X.length, ∀ j < Y.length, HasMixedDerivs K (runIndex X i) (runIndex Y j) (X.getD i 0) (Y.getD j 0)
/-- `Z_D(X,Y)` -/
def detRatio (D : ℝ → ℝ → ℝ) (X Y : List ℝ) : ℝ :=
  (listKernel (bridgeKernel D) X Y).det / (listKernel (fun x y => heatKernel 1 (x - y)) X Y).det
/-- the second pair arises by inserting one entry into each list, or by changing one entry of one list -/
def IsOneStep (X Y X' Y' : List ℝ) : Prop :=
  (∃ a b, X'.Perm (a :: X) ∧ Y'.Perm (b :: Y)) ∨
    (∃ l a a', X.Perm (a :: l) ∧ X'.Perm (a' :: l) ∧ Y' = Y) ∨
    ∃ l b b', Y.Perm (b :: l) ∧ Y'.Perm (b' :: l) ∧ X' = X
end SGF
end
section
open scoped ContDiff
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {p s : PTwo V} {q : ℝ → PTwo V}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N068, l. 3346; N157, l. 8144
/-- the set `Ω` of `W₂` limits of `q_t` as `t → ∞` (line 3346) -/
def limitSet (q : ℝ → PTwo V) : Set (PTwo V) :=
  {s | ∃ τ : ℕ → ℝ, Tendsto τ atTop atTop ∧ Tendsto (fun j => q (τ j)) atTop (𝓝 s)}
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- N158a, l. 8190–8202
theorem cross_table (ε : Coeff) (N J : ℕ) [NeZero N] (b : Fin J → ℝ) (hb : ∀ j, 0 < b j) (hb1 : ∑ j, b j = 1) :
    ∃ T : (Fin N → V) × (Fin J → V) → Fin N → Fin J → ℝ,
    (∀ i j, AnalyticOnNhd ℝ (fun z => T z i j) univ) ∧ ∀ (X : Fin N → V) (y : Fin J → V),
      (∀ i j, 0 < T (X, y) i j) ∧ (∀ i, ∑ j, T (X, y) i j = (N : ℝ)⁻¹) ∧ (∀ j, ∑ i, T (X, y) i j = b j) ∧
      (∀ ν : PTwo V, ν.meas = ∑ j, ENNReal.ofReal (b j) • Measure.dirac (y j) →
        optimalPlan ε (empirical X) ν = ∑ i, ∑ j, ENNReal.ofReal (T (X, y) i j) • Measure.dirac (X i, y j) ∧
        payoff ε (empirical X) ν = ∑ i, ∑ j, T (X, y) i j * (⟪X i, y j⟫ - ε.1 * Real.log (N * T (X, y) i j / b j))) ∧
      ∀ R : Fin N → Fin J → ℝ, (∀ i j, 0 ≤ R i j) → (∀ i, ∑ j, R i j = (N : ℝ)⁻¹) → (∀ j, ∑ i, R i j = b j) →
        ∑ i, ∑ j, R i j * (⟪X i, y j⟫ - ε.1 * Real.log (N * R i j / b j)) ≤
          ∑ i, ∑ j, T (X, y) i j * (⟪X i, y j⟫ - ε.1 * Real.log (N * T (X, y) i j / b j)) ∧
        (∑ i, ∑ j, R i j * (⟪X i, y j⟫ - ε.1 * Real.log (N * R i j / b j)) =
          ∑ i, ∑ j, T (X, y) i j * (⟪X i, y j⟫ - ε.1 * Real.log (N * T (X, y) i j / b j)) → R = T (X, y)) := by sorry
-- N158, l. 8167; N159, l. 8178
theorem particle_energy (ε : Coeff) (N : ℕ) [NeZero N] {ν : PTwo V} (hν : ν.meas.support.Finite) :
    let F : (Fin N → V) → ℝ := fun X => sinkhornDiv ε (empirical X) ν
    AnalyticOnNhd ℝ F univ ∧ Tendsto F (Bornology.cobounded (Fin N → V)) atTop ∧
    ∀ X H, fderiv ℝ F X H = (N : ℝ)⁻¹ * ∑ i, ⟪H i, -velocity ε (empirical X) ν (X i)⟫ := by sorry
-- Remark 6.2, l. 8217–8247
theorem cross_payoff_not_analytic (ε : Coeff) {γ : PTwo ℝ} (hγ : γ.meas = gaussianReal 0 1) :
    let A (x : ℝ) : ℝ := payoff ε (empirical ![x, -x]) γ
    (∀ x, A x = ε.1 * ∫ y, Real.log (Real.cosh (x * y / ε.1)) ∂γ.meas) ∧ ContDiff ℝ ∞ A ∧
      (∀ r > 0, ¬ Summable fun n : ℕ => |iteratedDeriv n A 0 / n.factorial| * r ^ n) ∧ ¬ AnalyticAt ℝ A 0 := by sorry
end
end SGF
end
namespace SGF
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `N log(2 + N + L)` -/
noncomputable def logSize (N : ℕ) (L : ℝ) : ℝ := N * Real.log (2 + N + L)
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the radius of the truncation -/
noncomputable def truncRadius (C κ : ℝ) (N : ℕ) (L : ℝ) : ℝ :=
  2 * (L + 1) + 4 * √((C + κ + 6) * logSize N L)
section
variable {C κ : ℝ} (hC : 1 ≤ C) (hκ0 : 0 ≤ κ) (hκ : 3 * C * (3 + Real.log (27 + 4 * C + 4 * κ)) ≤ κ) {D : ℝ → ℝ → ℝ} (hD : IsBridgePotential C D)
include hC hκ0 hκ hD
-- N248, l. 11600
/-- **one step between two pairs** -/
theorem abs_log_oneStep_le {n : ℕ} {L : ℝ} (hL : 2 ≤ L) {X Y X' Y' : List ℝ} (h : IsListPair (bridgeKernel D) X Y)
    (h' : IsListPair (bridgeKernel D) X' Y') (hb : ∀ x ∈ X ++ Y ++ X' ++ Y', x ∈ Icc (-L) L) (hn : X.length ≤ n)
    (hs : IsOneStep X Y X' Y') :
    |Real.log (detRatio D X' Y') - Real.log (detRatio D X Y)| ≤ 2 * (513 * C + 9 * (C * truncRadius C κ (n + 1) (L + 1))) := by sorry
end
end SGF
section
open scoped ContDiff unitInterval
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- Lemma A.2, l. 11152–11167
/-- **Lemma A.2**: comparison of the determinants of the bridge kernel with those of the heat kernel -/
theorem determinant_comparison (C : ℝ) : ∃ C' : ℝ, ∀ D : ℝ → ℝ → ℝ, IsBridgePotential C D →
    (∀ X Y, IsListPair (bridgeKernel D) X Y →
      0 < (listKernel (bridgeKernel D) X Y).det ∧
      0 < (listKernel (fun x y => heatKernel 1 (x - y)) X Y).det) ∧
    ∀ (L : ℝ) (n : ℕ), 2 ≤ L →
      (∀ X Y X' Y', IsListPair (bridgeKernel D) X Y → IsListPair (bridgeKernel D) X' Y' →
        (∀ x ∈ X ++ Y ++ X' ++ Y', x ∈ Icc (-L) L) → X.length ≤ n → X'.length ≤ n → IsOneStep X Y X' Y' →
        |Real.log (detRatio D X' Y') - Real.log (detRatio D X Y)| ≤ C' * (L + √(n * Real.log (2 + n + L)))) ∧
      ∀ X Y, IsListPair (bridgeKernel D) X Y → (∀ x ∈ X ++ Y, x ∈ Icc (-L) L) → X.length ≤ n →
        Real.exp (-(C' * n * Real.log (2 + n + L))) ≤ detRatio D X Y := by sorry
end SGF
end
namespace SGF
-- N157, l. 8144
/-- if `q₀` has no atoms and `q_t` does not converge to `p`, the set of limits is `⋂_n` of the closed tails, is nonempty, compact and connected,
and contains more than one measure; every limit is stationary, with the same positive energy `lim S_ε(q_t, p) = inf S_ε(q_t, p)` -/
theorem line_limitSet (ε : Coeff) {m L : ℝ} (hm : 0 < m) {p : PTwo ℝ} (hp : p ∈ targetClass 2 m L) {q : ℝ → PTwo ℝ}
    (hq : IsFlow (fun _ => ε) p q) (h0 : ∀ x, (q 0).meas {x} = 0) (hlim : ¬Tendsto q atTop (𝓝 p)) :
    limitSet q = ⋂ n : ℕ, closure (q '' Ici (n : ℝ)) ∧ IsCompact (limitSet q) ∧ IsConnected (limitSet q) ∧ (limitSet q).Nontrivial ∧
      ∀ s ∈ limitSet q, IsStationary ε s p ∧ 0 < sinkhornDiv ε s p ∧ Tendsto (fun t => sinkhornDiv ε (q t) p) atTop (𝓝 (sinkhornDiv ε s p)) ∧
        sinkhornDiv ε s p = ⨅ t : Ici (0 : ℝ), sinkhornDiv ε (q t) p := by sorry
end SGF
section
open scoped ContDiff Gradient
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {N : ℕ} [NeZero N]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N160, l. 8204; N161, l. 8255; N162, l. 8270
/-- the norm `‖X‖₂` with `‖X‖₂² = N⁻¹ ∑ |X_i|²` -/
def avgNorm (X : Fin N → V) : ℝ := √((N : ℝ)⁻¹ * ∑ i, ‖X i‖ ^ 2)
-- N160, l. 8204; N161, l. 8255; N162, l. 8270
/-- the velocities of the positions, minus the gradient of the energy -/
def posVelocity (ε : Coeff) (ν : PTwo V) (X : Fin N → V) : Fin N → V := fun i => velocity ε (empirical X) ν (X i)
/-- the coordinates `X/√N` -/
def scaled : (Fin N → V) →L[ℝ] PiLp 2 fun _ : Fin N => V :=
  (√(N : ℝ))⁻¹ • ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin N => V).symm : (Fin N → V) →L[ℝ] PiLp 2 fun _ : Fin N => V)
/-- the positions of given coordinates -/
def unscaled : (PiLp 2 fun _ : Fin N => V) →L[ℝ] (Fin N → V) :=
  √(N : ℝ) • ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin N => V) : (PiLp 2 fun _ : Fin N => V) →L[ℝ] (Fin N → V))
/-- the energy in the coordinates `X/√N` -/
def scaledEnergy (ε : Coeff) (ν : PTwo V) (Z : PiLp 2 fun _ : Fin N => V) : ℝ := sinkhornDiv ε (empirical (unscaled Z)) ν
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {N : ℕ} [NeZero N]
variable (ε : Coeff) {ν : PTwo V}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N161, l. 8255; N162, l. 8270
/-- **(sc:descent)**, discrete time: for `0 < h < L_N⁻¹` the energy decreases by at least
`h/2 ‖∇E(X)‖₂² = ½ ‖∇E(X)‖₂ ‖X⁺ - X‖₂` in one step -/
theorem energy_descent_step (ν : PTwo V) {h : ℝ} (hh : 0 < h) (hh' : h < (descentConst N)⁻¹) (X : Fin N → V) :
    h / 2 * avgNorm (posVelocity ε ν X) ^ 2 ≤
        sinkhornDiv ε (empirical X) ν - sinkhornDiv ε (empirical (particleStep ε ν h X)) ν ∧
      h / 2 * avgNorm (posVelocity ε ν X) ^ 2 =
        1 / 2 * avgNorm (posVelocity ε ν X) * avgNorm (particleStep ε ν h X - X) := by sorry
-- N161, l. 8255; N162, l. 8270
/-- **(sc:descent)**, continuous time: `-dE(X(t))/dt = ‖∇E(X(t))‖₂² = ‖∇E(X(t))‖₂ ‖X'(t)‖₂` -/
theorem energy_descent_flow (hν : ν.meas.support.Finite) {x : ℝ → Fin N → V} {v : Fin N → V} {t : ℝ} {s : Set ℝ}
    (hx : HasDerivWithinAt x v s t) (hv : v = posVelocity ε ν (x t)) :
    HasDerivWithinAt (fun t => sinkhornDiv ε (empirical (x t)) ν) (-avgNorm (posVelocity ε ν (x t)) ^ 2) s t ∧
      avgNorm (posVelocity ε ν (x t)) ^ 2 = avgNorm (posVelocity ε ν (x t)) * avgNorm v := by sorry
-- N161, l. 8255
/-- the iterates stay in a bounded set -/
theorem exists_norm_scaled_le_of_step (ν : PTwo V) {h : ℝ} (hh : 0 < h) (hh' : h < (descentConst N)⁻¹) {X : ℕ → Fin N → V}
    (hX : ∀ k, X (k + 1) = particleStep ε ν h (X k)) : ∃ R, ∀ k, ‖scaled (X k)‖ ≤ R := by sorry
-- N162, l. 8270
/-- **the iterates converge** -/
theorem exists_tendsto_of_step (hν : ν.meas.support.Finite) {h : ℝ} (hh : 0 < h) (hh' : h < (descentConst N)⁻¹)
    {X : ℕ → Fin N → V} (hX : ∀ k, X (k + 1) = particleStep ε ν h (X k)) : ∃ Y, Tendsto X atTop (𝓝 Y) := by sorry
-- N162, l. 8270
/-- the limit of the iterates is stationary -/
theorem posVelocity_eq_zero_of_step (hν : ν.meas.support.Finite) {h : ℝ} (hh : 0 < h)
    {X : ℕ → Fin N → V} (hX : ∀ k, X (k + 1) = particleStep ε ν h (X k)) {Y : Fin N → V} (hY : Tendsto X atTop (𝓝 Y)) :
    posVelocity ε ν Y = 0 := by sorry
-- N161, l. 8255
/-- **solutions in continuous time are global** -/
theorem exists_posVelocity_flow (hν : ν.meas.support.Finite) (x₀ : Fin N → V) :
    ∃ x : ℝ → Fin N → V, x 0 = x₀ ∧ ∀ t ≥ 0, HasDerivWithinAt x (posVelocity ε ν (x t)) (Ici 0) t := by sorry
-- N162, l. 8270
/-- **solutions in continuous time converge** -/
theorem exists_tendsto_of_flow (hν : ν.meas.support.Finite) {x : ℝ → Fin N → V}
    (hx : ∀ t ≥ 0, HasDerivWithinAt x (posVelocity ε ν (x t)) (Ici 0) t) : ∃ y, Tendsto x atTop (𝓝 y) := by sorry
-- N162, l. 8270
/-- the limit in continuous time is stationary -/
theorem posVelocity_eq_zero_of_flow (hν : ν.meas.support.Finite) {x : ℝ → Fin N → V}
    (hx : ∀ t ≥ 0, HasDerivWithinAt x (posVelocity ε ν (x t)) (Ici 0) t) {y : Fin N → V} (hy : Tendsto x atTop (𝓝 y)) :
    posVelocity ε ν y = 0 := by sorry
end
end SGF
end
section
open scoped ContDiff
namespace SGF
section
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {N : ℕ} [NeZero N]
-- N160, l. 8204; N163, l. 8310
/-- **(sc:hessian)**: `D²E(X)[H,H] ≤ ½ D²_X A(q_X,q_X)[H,H] ≤ L_N ‖H‖₂²` -/
theorem energy_hessian_le (ε : Coeff) {ν : PTwo V} (hν : ν.meas.support.Finite) (X H : Fin N → V) :
    iteratedFDeriv ℝ 2 (fun X : Fin N → V => sinkhornDiv ε (empirical X) ν) X ![H, H] ≤
        iteratedFDeriv ℝ 2 (fun X : Fin N → V => payoff ε (empirical X) (empirical X) / 2) X ![H, H] ∧
      iteratedFDeriv ℝ 2 (fun X : Fin N → V => payoff ε (empirical X) (empirical X) / 2) X ![H, H] ≤
        descentConst N * avgNorm H ^ 2 := by sorry
-- N163, l. 8310
theorem empirical_comp_perm (X : Fin N → V) (σ : Equiv.Perm (Fin N)) : (empirical fun k => X (σ k)) = empirical X := by sorry
-- N163, l. 8310
/-- the gradient inequality between a configuration and a transposition of two labels, l. 8312–8322; the target is
arbitrary -/
theorem neg_le_inner_posVelocity_sub (ε : Coeff) (ν : PTwo V) (X : Fin N → V) (i j : Fin N) :
    -(descentConst N * ‖X i - X j‖ ^ 2) ≤ ⟪X i - X j, posVelocity ε ν X i - posVelocity ε ν X j⟫ := by sorry
end
section
variable {N : ℕ} [NeZero N] (ε : Coeff) (ν : PTwo ℝ)
-- N160, l. 8204; N163, l. 8310
/-- one step keeps strict order, with the factor `1 - h L_N` (l. 8324) -/
theorem sub_le_particleStep_sub {h : ℝ} (hh : 0 ≤ h) (X : Fin N → ℝ) {i j : Fin N} (hij : X j < X i) :
    (1 - h * descentConst N) * (X i - X j) ≤ particleStep ε ν h X i - particleStep ε ν h X j := by sorry
-- N160, l. 8204; N163, l. 8310
/-- **distinct labels stay ordered**, discrete time (l. 8330): `X_i^k - X_j^k ≥ (1 - h L_N)^k (X_i^0 - X_j^0) > 0` -/
theorem order_step {h : ℝ} (hh : 0 < h) (hh' : h < (descentConst N)⁻¹) {X : ℕ → Fin N → ℝ}
    (hX : ∀ k, X (k + 1) = particleStep ε ν h (X k)) {i j : Fin N} (hij : X 0 j < X 0 i) (k : ℕ) :
    0 < (1 - h * descentConst N) ^ k * (X 0 i - X 0 j) ∧
      (1 - h * descentConst N) ^ k * (X 0 i - X 0 j) ≤ X k i - X k j := by sorry
-- N160, l. 8204; N163, l. 8310
/-- **distinct labels stay ordered**, continuous time (l. 8326 and 8331): `d(X_i - X_j)/dt ≥ -L_N (X_i - X_j)` and
`X_i(t) - X_j(t) ≥ e^{-L_N t} (X_i^0 - X_j^0) > 0` -/
theorem order_flow {x : ℝ → Fin N → ℝ} (hx : ∀ t ≥ 0, HasDerivWithinAt x (posVelocity ε ν (x t)) (Ici 0) t)
    {i j : Fin N} (hij : x 0 j < x 0 i) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => x t i - x t j) (posVelocity ε ν (x t) i - posVelocity ε ν (x t) j) (Ici 0) t ∧
      -(descentConst N * (x t i - x t j)) ≤ posVelocity ε ν (x t) i - posVelocity ε ν (x t) j ∧
      0 < Real.exp (-(descentConst N * t)) * (x 0 i - x 0 j) ∧
      Real.exp (-(descentConst N * t)) * (x 0 i - x 0 j) ≤ x t i - x t j := by sorry
-- N163, l. 8310
/-- the update is strictly increasing on the occupied sites -/
theorem strictMonoOn_step {h : ℝ} (hh : 0 < h) (hh' : h < (descentConst N)⁻¹) (X : Fin N → ℝ) :
    StrictMonoOn (fun y => y + h * velocity ε (empirical X) ν y) (empirical X).meas.support := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {N : ℕ} [NeZero N]
-- N162, l. 8270
/-- a configuration at rest has a stationary law -/
theorem isStationary_empirical {ε : Coeff} {ν : PTwo V} {y : Fin N → V}
    (h : posVelocity ε ν y = 0) : IsStationary ε (empirical y) ν := by sorry
end
variable {N : ℕ} [NeZero N] (ε : Coeff) {ν : PTwo ℝ}
-- N164, l. 8335; N165, l. 8339
/-- **(sc:one-label)**, discrete time: for distinct initial positions, `V'_{s,ν}(z) > 0` implies `s({z}) ≤ 1/N` for the law
`s` of the limiting positions -/
theorem one_label_step (hν : HasGaussianMoment ν.meas) {h : ℝ} (hh : 0 < h) (hh' : h < (descentConst N)⁻¹)
    {X : ℕ → Fin N → ℝ} (hX : ∀ k, X (k + 1) = particleStep ε ν h (X k)) (h0 : Function.Injective (X 0)) {Y : Fin N → ℝ}
    (hY : Tendsto X atTop (𝓝 Y)) {z : ℝ} (hz : 0 < deriv (velocity ε (empirical Y) ν) z) :
    (empirical Y).meas {z} ≤ (N : ℝ≥0∞)⁻¹ := by sorry
-- N164, l. 8335; N165, l. 8339
/-- **(sc:one-label)**, continuous time -/
theorem one_label_flow (hν : HasGaussianMoment ν.meas) {x : ℝ → Fin N → ℝ}
    (hx : ∀ t ≥ 0, HasDerivWithinAt x (posVelocity ε ν (x t)) (Ici 0) t) (h0 : Function.Injective (x 0)) {y : Fin N → ℝ}
    (hy : Tendsto x atTop (𝓝 y)) {z : ℝ} (hz : 0 < deriv (velocity ε (empirical y) ν) z) :
    (empirical y).meas {z} ≤ (N : ℝ≥0∞)⁻¹ := by sorry
end
-- N164, l. 8335; N165, l. 8339
/-- **one `n₀` for all terminal configurations** -/
theorem exists_forall_dist_empirical_le (ε : Coeff) {m L : ℝ} (hm : 0 < m) {p : PTwo ℝ} (hp : p ∈ targetClass 2 m L)
    {pM : ℕ → PTwo ℝ} (hlim : Tendsto pM atTop (𝓝 p))
    (hmom : ∃ a > 0, ∃ C : ℝ, ∀ M, Integrable (fun y => Real.exp (a * y ^ 2)) (pM M).meas ∧
      ∫ y, Real.exp (a * y ^ 2) ∂(pM M).meas ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N], n₀ ≤ N → n₀ ≤ M → ∀ y : Fin N → ℝ, IsStationary ε (empirical y) (pM M) →
      (∀ z, 0 < deriv (velocity ε (empirical y) (pM M)) z → (empirical y).meas {z} ≤ (N : ℝ≥0∞)⁻¹) →
        dist (empirical y) p ≤ δ := by sorry
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- Theorem 2.9, l. 1813–1827
/-- **Theorem 2.9** -/
theorem terminal_line (ε : Coeff) {m L : ℝ} (hm : 0 < m) {p : PTwo ℝ} (hp : p ∈ targetClass 2 m L)
    (pM : ℕ → PTwo ℝ) (hfin : ∀ M, (pM M).meas.support.Finite) (hlim : Tendsto pM atTop (𝓝 p))
    (hmom : ∃ a > 0, ∃ C : ℝ, ∀ M, Integrable (fun y => Real.exp (a * y ^ 2)) (pM M).meas ∧
      ∫ y, Real.exp (a * y ^ 2) ∂(pM M).meas ≤ C) :
    (∀ (N M : ℕ) [NeZero N] (x : Fin N → ℝ) (h : ℝ), Function.Injective x → 0 < h →
      h < (descentConst N)⁻¹ → ∃ y, Tendsto (fun k => (particleStep ε (pM M) h)^[k] x) atTop (𝓝 y)) ∧
    (∀ δ > 0, ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N], n₀ ≤ N → n₀ ≤ M → ∀ (x y : Fin N → ℝ) (h : ℝ),
      Function.Injective x → 0 < h → h < (descentConst N)⁻¹ →
      Tendsto (fun k => (particleStep ε (pM M) h)^[k] x) atTop (𝓝 y) → dist (empirical y) p ≤ δ) ∧
    (∀ (N M : ℕ) [NeZero N] (x₀ : Fin N → ℝ), Function.Injective x₀ → ∃ x : ℝ → Fin N → ℝ, x 0 = x₀ ∧
      ∀ t ≥ 0, HasDerivWithinAt x (fun i => velocity ε (empirical (x t)) (pM M) (x t i)) (Ici 0) t) ∧
    (∀ (N M : ℕ) [NeZero N] (x : ℝ → Fin N → ℝ), Function.Injective (x 0) →
      (∀ t ≥ 0, HasDerivWithinAt x (fun i => velocity ε (empirical (x t)) (pM M) (x t i)) (Ici 0) t) →
      ∃ y, Tendsto x atTop (𝓝 y)) ∧
    ∀ δ > 0, ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N], n₀ ≤ N → n₀ ≤ M → ∀ (x : ℝ → Fin N → ℝ) (y : Fin N → ℝ),
      Function.Injective (x 0) →
      (∀ t ≥ 0, HasDerivWithinAt x (fun i => velocity ε (empirical (x t)) (pM M) (x t i)) (Ici 0) t) →
      Tendsto x atTop (𝓝 y) → dist (empirical y) p ≤ δ := by sorry
end
end SGF
end
section
open scoped ContDiff Gradient
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {N : ℕ} [NeZero N] (ε : Coeff) {ν : PTwo V}
-- N161, l. 8255
theorem norm_gradient_scaled (hν : ν.meas.support.Finite) (X : Fin N → V) :
    ‖∇ (scaledEnergy ε ν) (scaled X)‖ = avgNorm (posVelocity ε ν X) := by sorry
-- N161, l. 8255; N162, l. 8270
/-- **(sc:loj) and finite length**, discrete time. With `E_*` the limiting energy and `e = E - E_*`: for all large `k`,
`‖∇E(X^k)‖₂ ≥ c e(X^k)^{1-θ}` and `∑_{j≥k} ‖X^{j+1} - X^j‖₂ ≤ 2 e(X^k)^θ / (cθ)` -/
theorem finite_length_step (hν : ν.meas.support.Finite) {h : ℝ} (hh : 0 < h) (hh' : h < (descentConst N)⁻¹)
    {X : ℕ → Fin N → V} (hX : ∀ k, X (k + 1) = particleStep ε ν h (X k)) :
    ∃ e₀ c θ : ℝ, 0 < c ∧ θ ∈ Ioo (0 : ℝ) 1 ∧
      Tendsto (fun k => sinkhornDiv ε (empirical (X k)) ν) atTop (𝓝 e₀) ∧
      (∀ k, e₀ ≤ sinkhornDiv ε (empirical (X k)) ν) ∧
      Summable (fun j => avgNorm (X (j + 1) - X j)) ∧
      ∀ᶠ k in atTop, c * (sinkhornDiv ε (empirical (X k)) ν - e₀) ^ (1 - θ) ≤ avgNorm (posVelocity ε ν (X k)) ∧
        ∑' j, avgNorm (X (k + j + 1) - X (k + j)) ≤ 2 * (sinkhornDiv ε (empirical (X k)) ν - e₀) ^ θ / (c * θ) := by sorry
-- N161, l. 8255; N162, l. 8270
/-- **(sc:loj) and finite length**, continuous time: for all large `T`, `‖∇E(X(T))‖₂ ≥ c e(X(T))^{1-θ}` and
`∫_T^∞ ‖X'(t)‖₂ dt ≤ e(X(T))^θ / (cθ)`; here `X' = V_{q_X,ν}(X)` -/
theorem finite_length_flow (hν : ν.meas.support.Finite) {x : ℝ → Fin N → V}
    (hx : ∀ t ≥ 0, HasDerivWithinAt x (posVelocity ε ν (x t)) (Ici 0) t) :
    ∃ e₀ c θ : ℝ, 0 < c ∧ θ ∈ Ioo (0 : ℝ) 1 ∧
      Tendsto (fun t => sinkhornDiv ε (empirical (x t)) ν) atTop (𝓝 e₀) ∧
      (∀ t ≥ 0, e₀ ≤ sinkhornDiv ε (empirical (x t)) ν) ∧
      ∀ᶠ T in atTop, c * (sinkhornDiv ε (empirical (x T)) ν - e₀) ^ (1 - θ) ≤ avgNorm (posVelocity ε ν (x T)) ∧
        IntegrableOn (fun t => avgNorm (posVelocity ε ν (x t))) (Ioi T) ∧
        ∫ t in Ioi T, avgNorm (posVelocity ε ν (x t)) ≤ (sinkhornDiv ε (empirical (x T)) ν - e₀) ^ θ / (c * θ) := by sorry
end SGF
end
section
open scoped ContDiff
namespace SGF
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
-- N165, l. 8339
/-- the empirical exponential moments converge almost surely -/
theorem ae_tendsto_exp_moment {p : PTwo ℝ} {a : ℝ} (ha : Integrable (fun y => Real.exp (a * y ^ 2)) p.meas) {ζ : ℕ → Ω → ℝ}
    (hζ : ∀ i, HasLaw (ζ i) p.meas P) (hi : iIndepFun ζ P) :
    ∀ᵐ w ∂P, Tendsto (fun M : ℕ => ∫ y, Real.exp (a * y ^ 2) ∂(empirical fun i : Fin (M + 1) => ζ i w).meas) atTop
      (𝓝 (∫ y, Real.exp (a * y ^ 2) ∂p.meas)) := by sorry
end SGF
end
section
open scoped ContDiff unitInterval
namespace SGF.BridgeText
variable {l k : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- position at time `t` of the `i`-th path, from `Y i` to `X i` -/
def pathAt (X Y : Fin l → ℝ) (w : Fin l → C(I, ℝ)) (t : I) (i : Fin l) : ℝ :=
  (1 - (t : ℝ)) * Y i + t * X i + w i t
/-- independent standard bridges from zero to zero -/
def freeLaw (l : ℕ) : Measure (Fin l → C(I, ℝ)) := .pi fun _ => standardBrownianBridgeMeasure
/-- the event `𝒪` -/
def ordered (X Y : Fin l → ℝ) : Set (Fin l → C(I, ℝ)) := {w | ∀ t, StrictMono (pathAt X Y w t)}
/-- `H` -/
def pathH (D : ℝ → ℝ → ℝ) (X Y : Fin l → ℝ) (w : Fin l → C(I, ℝ)) : ℝ := ∫ t : I, ∑ i, D t (pathAt X Y w t i)
/-- `P_0` -/
def orderedLaw (X Y : Fin l → ℝ) : Measure (Fin l → C(I, ℝ)) := ProbabilityTheory.cond (freeLaw l) (ordered X Y)
/-- `P_θ`, l. 11256 -/
def tiltedLaw (D : ℝ → ℝ → ℝ) (θ : ℝ) (X Y : Fin l → ℝ) : Measure (Fin l → C(I, ℝ)) :=
  (orderedLaw X Y).tilted fun w => θ * pathH D X Y w
-- N243, l. 11253
/-- the measure with distribution function `r ↦ E_θ N_τ(r)` -/
def countLaw (D : ℝ → ℝ → ℝ) (θ : ℝ) (X Y : Fin l → ℝ) (τ : I) : Measure ℝ :=
  ∑ i, (tiltedLaw D θ X Y).map fun w => pathAt X Y w τ i
/-- the potential `θ D` -/
def scaled (θ : ℝ) (D : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ := fun τ x => θ * D τ x
/-- the longer lists `X'`, `Y'` arise from `X`, `Y` by inserting one entry into each; the ranks of the two
inserted entries can differ -/
def IsInsertion (X Y : Fin l → ℝ) (X' Y' : Fin (l + 1) → ℝ) : Prop :=
  StrictMono X' ∧ StrictMono Y' ∧ (∃ i : Fin (l + 1), X = X' ∘ i.succAbove) ∧ ∃ j : Fin (l + 1), Y = Y' ∘ j.succAbove
/-- the positions of one path at the times `t_0, …, t_{k+2}`: endpoints `y`, `x`, interior positions `η` -/
def withEnds (y x : ℝ) (η : Fin (k + 1) → ℝ) : Fin (k + 3) → ℝ := Fin.cons y (Fin.snoc (α := fun _ => ℝ) η x)
/-- weight of one path, l. 11300; the mesh is `t` and `m = k + 2` -/
def pathWeight (D : ℝ → ℝ → ℝ) (θ : ℝ) (t : Fin (k + 3) → ℝ) (y x : ℝ) (η : Fin (k + 1) → ℝ) : ℝ :=
  ∏ j : Fin (k + 2), heatKernel (t j.succ - t j.castSucc) (withEnds y x η j.succ - withEnds y x η j.castSucc) *
    Real.exp (θ * (t j.succ - t j.castSucc) * D (t j.succ) (withEnds y x η j.succ))
/-- `w(ξ)` -/
def gridWeight (D : ℝ → ℝ → ℝ) (θ : ℝ) (t : Fin (k + 3) → ℝ) (X Y : Fin l → ℝ) (ξ : Fin l → Fin (k + 1) → ℝ) : ℝ :=
  ∏ i, pathWeight D θ t (Y i) (X i) (ξ i)
open Classical in
/-- the arrays with interior positions in the finite grid `G` that are strictly ordered at every interior time -/
def arrays (G : Finset ℝ) (l k : ℕ) : Finset (Fin l → Fin (k + 1) → ℝ) :=
  (Fintype.piFinset fun _ => Fintype.piFinset fun _ => G).filter fun ξ => ∀ j, StrictMono fun i => ξ i j
/-- `E_{X,Y}` -/
def gridMean (G : Finset ℝ) (D : ℝ → ℝ → ℝ) (θ : ℝ) (t : Fin (k + 3) → ℝ) (X Y : Fin l → ℝ)
    (f : (Fin l → Fin (k + 1) → ℝ) → ℝ) : ℝ :=
  (∑ ξ ∈ arrays G l k, gridWeight D θ t X Y ξ * f ξ) / ∑ ξ ∈ arrays G l k, gridWeight D θ t X Y ξ
/-- `Δ(z) = ∏_{i<j} (z_j - z_i)` -/
def vander (z : Fin l → ℝ) : ℝ := ∏ i, ∏ j ∈ Finset.Ioi i, (z j - z i)
/-- the law with density proportional to `Δ(w)² ∏ e^{-w_i²/2}` on `w_1 < ⋯ < w_l`, l. 11463 -/
def limitLaw (l : ℕ) : Measure (Fin l → ℝ) :=
  ProbabilityTheory.cond (volume.withDensity fun w => ENNReal.ofReal (vander w ^ 2 * ∏ i, Real.exp (-(w i) ^ 2 / 2)))
    {w | StrictMono w}
/-- `R_0 = C_0 (L + √(n log(2+n+L)))` -/
def tailRadius (C₀ L : ℝ) (n : ℕ) : ℝ := C₀ * (L + √(n * Real.log (2 + n + L)))
end SGF.BridgeText
end
section
open scoped unitInterval
namespace SGF.BridgeText
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the path with value `ζ` at `τ`, built from two paths `β₁`, `β₂` run at the speeds of the two pieces -/
def glue {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) (p : ℝ × C(I, ℝ) × C(I, ℝ)) : C(I, ℝ) where
  toFun t := if (t : ℝ) ≤ τ then
      (t : ℝ) / τ * p.1 + √τ * (p.2.1 (projIcc 0 1 zero_le_one ((t : ℝ) / τ)) -
        (t : ℝ) / τ * p.2.1 (projIcc 0 1 zero_le_one 1))
    else (1 - (t : ℝ)) / (1 - τ) * p.1 + √(1 - τ) * (p.2.2 (projIcc 0 1 zero_le_one (((t : ℝ) - τ) / (1 - τ))) -
        (1 - ((t : ℝ) - τ) / (1 - τ)) * p.2.2 (projIcc 0 1 zero_le_one 0))
  continuous_toFun := by
    have c1 := p.2.1.continuous
    have c2 := p.2.2.continuous
    have cp : Continuous (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_subtypeVal continuous_const fun t ht => ?_
    have h1 : τ / τ = 1 := div_self hτ.1.ne'
    have h2 : (1 - τ) / (1 - τ) = 1 := div_self (sub_pos.2 hτ.2).ne'
    rw [ht, h1, sub_self, zero_div, h2]
    ring
-- N242, l. 11190
/-- **The splitting at `τ`** -/
theorem map_glue {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    ((gaussianReal 0 (τ * (1 - τ)).toNNReal).prod
        (standardBrownianBridgeMeasure.prod standardBrownianBridgeMeasure)).map (glue hτ) =
      standardBrownianBridgeMeasure := by sorry
section
variable {l : ℕ}
-- N242, l. 11190
/-- **N242, (sc:KM), l. 11178-11251** -/
theorem karlin_mcgregor {C : ℝ} {D : ℝ → ℝ → ℝ} (hD : IsBridgePotential C D) {X Y : Fin l → ℝ} (hX : StrictMono X)
    (hY : StrictMono Y) : MeasurableSet (ordered X Y) ∧ 0 < freeLaw l (ordered X Y) ∧ ∀ θ ∈ Icc (0 : ℝ) 1,
      Matrix.det (.of fun i j => bridgeKernel (scaled θ D) (X i) (Y j)) =
        (∏ i, heatKernel 1 (X i - Y i)) * ∫ w in ordered X Y, Real.exp (θ * pathH D X Y w) ∂freeLaw l ∧
      0 < Matrix.det (.of fun i j => bridgeKernel (scaled θ D) (X i) (Y j)) ∧
      0 < Matrix.det (.of fun i j => heatKernel 1 (X i - Y j)) ∧
      detRatio (scaled θ D) (List.ofFn X) (List.ofFn Y) = ∫ w, Real.exp (θ * pathH D X Y w) ∂orderedLaw X Y := by sorry
-- N243, l. 11253
/-- **N243, l. 11253-11274**: the derivative in `θ` of the logarithm of the quotient, and its form with the
expected number of paths -/
theorem deriv_log_quotient {C : ℝ} {D : ℝ → ℝ → ℝ} (hD : IsBridgePotential C D) {X Y : Fin l → ℝ}
    {X' Y' : Fin (l + 1) → ℝ} (h : IsInsertion X Y X' Y') : ∀ θ ∈ Icc (0 : ℝ) 1,
      Integrable (pathH D X Y) (tiltedLaw D θ X Y) ∧ Integrable (pathH D X' Y') (tiltedLaw D θ X' Y') ∧
      HasDerivWithinAt (fun θ => Real.log (detRatio (scaled θ D) (List.ofFn X') (List.ofFn Y') /
          detRatio (scaled θ D) (List.ofFn X) (List.ofFn Y)))
        (∫ w, pathH D X' Y' w ∂tiltedLaw D θ X' Y' - ∫ w, pathH D X Y w ∂tiltedLaw D θ X Y) (Icc 0 1) θ ∧
      (∀ τ : I, Integrable (D τ) (countLaw D θ X Y τ) ∧ Integrable (D τ) (countLaw D θ X' Y' τ)) ∧
      ∫ w, pathH D X' Y' w ∂tiltedLaw D θ X' Y' - ∫ w, pathH D X Y w ∂tiltedLaw D θ X Y =
        ∫ τ : I, (∫ x, D τ x ∂countLaw D θ X' Y' τ - ∫ x, D τ x ∂countLaw D θ X Y τ) := by sorry
end
section
variable {l k : ℕ}
-- N245, l. 11328
/-- **l. 11306-11320**: the arrays form a lattice, the identity for the four weights, and the inequality
`E[f g] / E[g] ≥ E[f]` for increasing `f` and nonnegative increasing `g` of positive mean -/
theorem grid_lattice (G : Finset ℝ) (hG : l + 1 ≤ G.card) (D : ℝ → ℝ → ℝ) (θ : ℝ) {t : Fin (k + 3) → ℝ} (ht : StrictMono t)
    (h0 : t 0 = 0) (h1 : t (Fin.last _) = 1) (X Y : Fin l → ℝ) :
    (arrays G l k).Nonempty ∧ (∀ ξ, 0 < gridWeight D θ t X Y ξ) ∧
    (∀ ξ ∈ arrays G l k, ∀ ζ ∈ arrays G l k, ξ ⊓ ζ ∈ arrays G l k ∧ ξ ⊔ ζ ∈ arrays G l k ∧
      Real.log (gridWeight D θ t X Y (ξ ⊓ ζ) * gridWeight D θ t X Y (ξ ⊔ ζ) /
          (gridWeight D θ t X Y ξ * gridWeight D θ t X Y ζ)) =
        ∑ i, ∑ j : Fin (k + 2), (let a := withEnds (Y i) (X i) (ξ i) j.castSucc - withEnds (Y i) (X i) (ζ i) j.castSucc
          let b := withEnds (Y i) (X i) (ξ i) j.succ - withEnds (Y i) (X i) (ζ i) j.succ
          (|a| * |b| - a * b) / (2 * (t j.succ - t j.castSucc))) ∧
      gridWeight D θ t X Y ξ * gridWeight D θ t X Y ζ ≤ gridWeight D θ t X Y (ξ ⊓ ζ) * gridWeight D θ t X Y (ξ ⊔ ζ)) ∧
    ∀ f g : (Fin l → Fin (k + 1) → ℝ) → ℝ, MonotoneOn f (arrays G l k) → MonotoneOn g (arrays G l k) →
      (∀ ξ ∈ arrays G l k, 0 ≤ g ξ) → 0 < gridMean G D θ t X Y g →
      gridMean G D θ t X Y f ≤ gridMean G D θ t X Y (fun ξ => f ξ * g ξ) / gridMean G D θ t X Y g := by sorry
-- N245, l. 11328
/-- **N245, l. 11321-11328**: `E_{X,Y} f` is increasing in both lists -/
theorem gridMean_mono (G : Finset ℝ) (hG : l + 1 ≤ G.card) (D : ℝ → ℝ → ℝ) (θ : ℝ) {t : Fin (k + 3) → ℝ} (ht : StrictMono t)
    (h0 : t 0 = 0) (h1 : t (Fin.last _) = 1) {X Y X₂ Y₂ : Fin l → ℝ} (hX : X ≤ X₂) (hY : Y ≤ Y₂)
    {f : (Fin l → Fin (k + 1) → ℝ) → ℝ} (hf : MonotoneOn f (arrays G l k)) :
    gridMean G D θ t X Y f ≤ gridMean G D θ t X₂ Y₂ f := by sorry
-- N245, l. 11328
/-- **l. 11330-11361**: the comparison of the counts on the grid after an insertion -/
theorem grid_insertion (G : Finset ℝ) (hG : l + 2 ≤ G.card) (D : ℝ → ℝ → ℝ) (θ : ℝ) {t : Fin (k + 3) → ℝ} (ht : StrictMono t)
    (h0 : t 0 = 0) (h1 : t (Fin.last _) = 1) {X Y : Fin l → ℝ} {X' Y' : Fin (l + 1) → ℝ} (h : IsInsertion X Y X' Y')
    (j : Fin (k + 1)) (r : ℝ) :
    let N (ξ : Fin l → Fin (k + 1) → ℝ) : ℝ := ∑ i, if ξ i j ≤ r then 1 else 0
    let N' (ξ : Fin (l + 1) → Fin (k + 1) → ℝ) : ℝ := ∑ i, if ξ i j ≤ r then 1 else 0
    (∀ i, X' i.castSucc ≤ X i ∧ X i ≤ X' i.succ ∧ Y' i.castSucc ≤ Y i ∧ Y i ≤ Y' i.succ) ∧
    gridMean G D θ t X Y N ≤ gridMean G D θ t (X' ∘ Fin.castSucc) (Y' ∘ Fin.castSucc) N ∧
    gridMean G D θ t (X' ∘ Fin.castSucc) (Y' ∘ Fin.castSucc) N ≤ gridMean G D θ t X' Y' N' ∧
    gridMean G D θ t X' Y' N' - 1 ≤ gridMean G D θ t (X' ∘ Fin.succ) (Y' ∘ Fin.succ) N ∧
    gridMean G D θ t (X' ∘ Fin.succ) (Y' ∘ Fin.succ) N ≤ gridMean G D θ t X Y N := by sorry
end
section
variable {l : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the value of the paths at `τ` as a function of the Gaussian variables -/
def midPos (X Y : Fin l → ℝ) (τ : ℝ) (v : Fin l → ℝ) : Fin l → ℝ := fun i => (1 - τ) * Y i + τ * X i + v i
-- N242, l. 11190
/-- the event `𝒪` for the glued paths -/
theorem ordered_glue {τ : I} (hτ : (τ : ℝ) ∈ Ioo (0 : ℝ) 1) (X Y v : Fin l → ℝ) (β₁ β₂ : Fin l → C(I, ℝ))
    (h₁ : ∀ i, β₁ i 1 = 0) (h₂ : ∀ i, β₂ i 0 = 0) :
    (fun i => glue hτ (v i, β₁ i, β₂ i)) ∈ ordered X Y ↔
      β₁ ∈ ordered (fun i => midPos X Y τ v i / √(τ : ℝ)) (fun i => Y i / √(τ : ℝ)) ∧
        β₂ ∈ ordered (fun i => X i / √(1 - (τ : ℝ))) (fun i => midPos X Y τ v i / √(1 - (τ : ℝ))) := by sorry
end
end SGF.BridgeText
end
section
open Real
open scoped unitInterval
namespace SGF.BridgeText
variable {l : ℕ} {X Y : Fin l → ℝ} {L C : ℝ} {D : ℝ → ℝ → ℝ} {n : ℕ} {θ : ℝ}
-- N247, l. 11564
/-- **N247, l. 11539-11596**: the second moment, the lower bound of `Z_{θD}`, the tail of the tilted law, the error of
the truncation of `D`, and the bound of the derivative of the logarithm. All constants depend on `C` only -/
theorem tilted_tail {C : ℝ} (hC : 0 < C) : ∃ C₀ C' c' : ℝ, 4 ≤ C₀ ∧ 0 < C' ∧ 0 < c' ∧ ∀ D, IsBridgePotential C D →
    ∀ (n l : ℕ) (L : ℝ) (X Y : Fin l → ℝ), l ≤ n → 2 ≤ L → StrictMono X → StrictMono Y → (∀ i, |X i| ≤ L) → (∀ i, |Y i| ≤ L) →
    ∀ θ ∈ Icc (0 : ℝ) 1,
      (∀ τ : I, Integrable (fun w => (⨆ i, |pathAt X Y w τ i|) ^ 2) (orderedLaw X Y) ∧
        ∫ w, (⨆ i, |pathAt X Y w τ i|) ^ 2 ∂orderedLaw X Y ≤ C' * (1 + L ^ 2 + n)) ∧
      θ * ∫ w, pathH D X Y w ∂orderedLaw X Y ≤ Real.log (detRatio (scaled θ D) (List.ofFn X) (List.ofFn Y)) ∧
      -(C' * n * Real.log (2 + n + L)) ≤ θ * ∫ w, pathH D X Y w ∂orderedLaw X Y ∧
      (∀ τ : I, ∀ r ≥ tailRadius C₀ L n,
        tiltedLaw D θ X Y {w | ∃ i, r < |pathAt X Y w τ i|} ≤ ENNReal.ofReal (C' * Real.exp (-(c' * r ^ 2)))) ∧
      (∀ τ : I, (τ : ℝ) ∈ Ioo (0 : ℝ) 1 → ∫ w, ∑ i, |D τ (pathAt X Y w τ i) -
        D τ (max (-tailRadius C₀ L n) (min (tailRadius C₀ L n) (pathAt X Y w τ i)))| ∂tiltedLaw D θ X Y ≤ C') ∧
      ∀ X' Y' : Fin (l + 1) → ℝ, l + 1 ≤ n → IsInsertion X Y X' Y' → (∀ i, |X' i| ≤ L) → (∀ i, |Y' i| ≤ L) →
        ∫ τ : I, |∫ x, D τ x ∂countLaw D θ X' Y' τ - ∫ x, D τ x ∂countLaw D θ X Y τ| ≤ C' * tailRadius C₀ L n := by sorry
end SGF.BridgeText
end

end

end
