module

public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Stability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry
public import Mathlib
public import TauCeti.Probability.BrownianMotion.Bridge.Standard

/-!
# The Sinkhorn gradient flow on the line, part 1 of 2

Statements from M. Rosenzweig, *Convergence and nonconvergence of the Wasserstein gradient flow of the Sinkhorn
divergence*, manuscript dated December 26, 2026. Theorem 2.8: On the line, for targets exp(-U) with U in C^2 and 0 <
m <= U'' <= L, every stationary law different from the target has an atom at which the velocity has positive
derivative; consequently, if the full flow from an atomless initial law converges weakly, it converges to the target
in W_2. Lemma 6.1: If a transported curve of laws on the line converges weakly and the limit has an atom with
positive derivative of the velocity, then the atom comes from an atom of the initial law. Lemma A.1: Bounds for the
potential of the parabolic equation satisfied by the velocity on the line, uniformly down to time zero. Lemma A.3: A
bound for the velocity on an interval in which no site is expanding, independent of the minimum spacing of the sites.

It also states 56 further claims of the text, the proofs and the appendices (l. 8064 to 11945 of the manuscript), for
example: characteristics with ranks in J_x collapse to the atom; Gaussian moment of the self factor a; derivative of
the kernel in the initial point; 0 <= F_tau(r) <= 1 (comparison by FKG); some site has V' > 0 in the finite case.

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
end SGF
section
open scoped ContDiff
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {p : PTwo V}
-- N236, l. 10905
theorem differentiable_velocity (ε : Coeff) (q : PTwo V) (hp : HasGaussianMoment p.meas) :
    Differentiable ℝ (velocity ε q p) := by sorry
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- N160, l. 8204
/-- Cauchy–Schwarz: `A(q,ν) ≤ (∫ |x|² dq)^{1/2} (∫ |y|² dν)^{1/2}` -/
theorem payoff_le_sqrt_mul_sqrt (ε : Coeff) (q ν : PTwo V) :
    payoff ε q ν ≤ √(∫ x, ‖x‖ ^ 2 ∂q.meas) * √(∫ y, ‖y‖ ^ 2 ∂ν.meas) := by sorry
end
end SGF
end
namespace SGF
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
attribute [-instance] IsModuleTopology.toContinuousSMul LocallyConvexSpace.toPolynormableSpace InnerProductSpace.toNormedSpace in
/-- `G r s` is, near `(x₀, y₀)`, obtained from `G 0 0` by `s` derivatives in `y` followed by `r`
derivatives in `x`, and it is continuous at `(x₀, y₀)`. Only the derivatives that occur on this way
are required. -/
def MixedDerivAt (G : ℕ → ℕ → ℝ → ℝ → ℝ) (r s : ℕ) (x₀ y₀ : ℝ) : Prop :=
  (∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, y₀),
    (∀ j < s, HasDerivAt (fun y => G 0 j p.1 y) (G 0 (j + 1) p.1 p.2) p.2) ∧
      ∀ i < r, HasDerivAt (fun x => G i s x p.2) (G (i + 1) s p.1 p.2) p.1) ∧
    ContinuousAt (fun p : ℝ × ℝ => G r s p.1 p.2) (x₀, y₀)
end SGF
section
open scoped ContDiff unitInterval
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- regularization one -/
def unitCoeff : Coeff := ⟨1, one_pos⟩
/-- standing assumptions of Appendix A after the dilation to `ε = 1` -/
structure IsLineStationary (U : ℝ → ℝ) (s p : PTwo ℝ) : Prop where
  contDiff : ContDiff ℝ 2 U
  bounds : ∃ m L : ℝ, 0 < m ∧ HessianGE m U ∧ HessianLE L U
  potential : HasPotential p U
  stationary : IsStationary unitCoeff s p
  ne : s ≠ p
/-- centred Gaussian density of variance `τ` -/
def heatKernel (τ x : ℝ) : ℝ := (√(2 * Real.pi * τ))⁻¹ * Real.exp (-x ^ 2 / (2 * τ))
/-- `B(y) = e^{y²/2} β(y)`, where `p = A β` and `A(y) = ∫ e^{xy} dα(x)`, `α = e^{-f} s`; `f` is the first
potential of the cross plan -/
def crossB (U : ℝ → ℝ) (s : PTwo ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  Real.exp (y ^ 2 / 2) * (Real.exp (-U y) / ∫ x, Real.exp (-U x)) / ∫ x, Real.exp (x * y - f x) ∂s.meas
/-- `u_τ = g_τ * B`, `u_0 = B` -/
def heatU (U : ℝ → ℝ) (s : PTwo ℝ) (f : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  if τ = 0 then crossB U s f x else ∫ r, heatKernel τ (x - r) * crossB U s f r
/-- `b_τ = (log u_τ)'` -/
def heatB (U : ℝ → ℝ) (s : PTwo ℝ) (f : ℝ → ℝ) (τ : ℝ) : ℝ → ℝ :=
  deriv fun x => Real.log (heatU U s f τ x)
/-- `𝒱_τ = b_τ'` -/
def heatV (U : ℝ → ℝ) (s : PTwo ℝ) (f : ℝ → ℝ) (τ : ℝ) : ℝ → ℝ := deriv (heatB U s f τ)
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
/-- `a(dy) = e^{y²/2} σ(dy)`, with `σ = e^{-f} s` the factor of the self plan -/
def selfA (s : PTwo ℝ) (f : ℝ → ℝ) : Measure ℝ := selfFactor unitCoeff s f
/-- `v_1 = g_1 * a` -/
def heatOne (a : Measure ℝ) (x : ℝ) : ℝ := ∫ y, heatKernel 1 (x - y) ∂a
-- N237, l. 10919
/-- `z_1 = v_1' - b_1 v_1` -/
def heatZ (U : ℝ → ℝ) (s : PTwo ℝ) (f fs : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (heatOne (selfA s fs)) x - heatB U s f 1 x * heatOne (selfA s fs) x
end SGF
end
namespace SGF
section
variable {n : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- The number of earlier entries equal to the `i`-th one: the order of differentiation. -/
noncomputable def entryOrder (X : Fin n → ℝ) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun h => h < i ∧ X h = X i).card
/-- The product of the differences of the points `x` within the groups of equal entries of `X`. -/
noncomputable def groupDiff (X x : Fin n → ℝ) : ℝ :=
  ∏ i, ∏ h ∈ Finset.univ.filter (fun h => h < i ∧ X h = X i), (x i - x h)
/-- The points `x` are distinct within the groups of equal entries of `X`. -/
def GroupInjective (X x : Fin n → ℝ) : Prop := ∀ i j, i ≠ j → X i = X j → x i ≠ x j
end
variable {n : ℕ}
-- N248, l. 11600
/-- **Determinants with repeated arguments as limits.** The mixed derivatives are those of
`MixedDerivAt`: first in `y`, then in `x`. By `MixedDerivAt.eq_swap` the other order gives the same
limit when it is available. No order of the entries of `X` and `Y` is assumed. -/
theorem tendsto_det_div {α : Type*} {l : Filter α} {G : ℕ → ℕ → ℝ → ℝ → ℝ} {X Y : Fin n → ℝ}
    (hG : ∀ i j, MixedDerivAt G (entryOrder X i) (entryOrder Y j) (X i) (Y j))
    {x y : α → Fin n → ℝ} (hx : Tendsto x l (𝓝 X)) (hy : Tendsto y l (𝓝 Y))
    (hxi : ∀ᶠ a in l, GroupInjective X (x a)) (hyi : ∀ᶠ a in l, GroupInjective Y (y a)) :
    Tendsto (fun a => (Matrix.of fun i j => G 0 0 (x a i) (y a j)).det /
        (groupDiff X (x a) * groupDiff Y (y a))) l
      (𝓝 ((Matrix.of fun i j => G (entryOrder X i) (entryOrder Y j) (X i) (Y j)).det /
        ((∏ i, ((entryOrder X i).factorial : ℝ)) * ∏ j, ((entryOrder Y j).factorial : ℝ)))) := by sorry
end SGF
section
open Finset Polynomial
namespace SGF
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `1 + deg p`, or `0` for the zero polynomial. -/
noncomputable def polyWeight (p : ℝ[X]) : ℕ := if p = 0 then 0 else p.natDegree + 1
-- N248, l. 11600; N249, l. 11636
attribute [-instance] InnerProductSpace.toNormedSpace in
/-- **Zeros of exponential polynomials.** If the exponents are distinct, the total of `1 + deg p i`
over the nonzero coefficients is at most `d`, and the sum has zeros of total multiplicity `T ≥ d`,
then every coefficient is zero. The hypothesis on the degrees is stated through bounds `d i`. -/
theorem expPoly_eq_zero {ι : Type*} {s : Finset ι} {p : ι → ℝ[X]} {b : ι → ℝ}
    (hb : Set.InjOn b s) {d : ι → ℕ} (hp : ∀ i ∈ s, p i = 0 ∨ (p i).natDegree < d i)
    {Z : Finset ℝ} {μ : ℝ → ℕ} (hd : ∑ i ∈ s, d i ≤ ∑ x ∈ Z, μ x)
    (hzero : ∀ x ∈ Z, ∀ j < μ x,
      iteratedDeriv j (fun t => ∑ i ∈ s, (p i).eval t * Real.exp (b i * t)) x = 0) :
    ∀ i ∈ s, p i = 0 := by sorry
end SGF
end
namespace SGF
variable {n : ℕ}
-- N248, l. 11600
/-- **Positivity for the Gaussian kernel with repeated arguments.** -/
theorem det_mixedDeriv_gaussian_pos {X Y : Fin n → ℝ} (hX : Monotone X) (hY : Monotone Y)
    {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    0 < (Matrix.of fun i j => mixedDeriv (fun x y => c * Real.exp (-(x - y) ^ 2 / (2 * t)))
      (entryOrder X i) (entryOrder Y j) (X i) (Y j)).det := by sorry
end SGF
section
open scoped ContDiff unitInterval
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- Lemma A.1, l. 10929–10938
/-- **Lemma A.1**: bounds on the potential of the cross plan and on its heat evolution -/
theorem potential_bounds {U : ℝ → ℝ} {s p : PTwo ℝ} (h : IsLineStationary U s p) :
    ∃ C : ℝ, ∀ f g : ℝ → ℝ, IsDualPair unitCoeff s p f g →
      (∀ τ ∈ Icc (0 : ℝ) 1, (∀ x, 0 < heatU U s f τ x) ∧ ContDiff ℝ 2 (heatU U s f τ)) ∧
      (∀ τ ∈ Ioc (0 : ℝ) 1, ContDiff ℝ 1 (heatV U s f τ)) ∧
      ContinuousOn (Function.uncurry (heatV U s f)) (Icc 0 1 ×ˢ univ) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, |heatB U s f τ x| ≤ C * (1 + |x|) ∧
        -(C * (1 + x ^ 2)) ≤ heatV U s f τ x ∧ (0 < τ → -(1 / τ) ≤ heatV U s f τ x) ∧ heatV U s f τ x ≤ C) ∧
      ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ L ≥ (1 : ℝ),
        ∫ x in (-L)..L, |deriv (heatV U s f τ) x| ≤ C * L * τ ^ (-(3 / 4) : ℝ) := by sorry
end SGF
end
namespace SGF
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `g_t(x - y)` -/
noncomputable def heatPair (t x y : ℝ) : ℝ := heatKernel t (x - y)
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `N log(2 + N + L)` -/
noncomputable def logSize (N : ℕ) (L : ℝ) : ℝ := N * Real.log (2 + N + L)
section
variable {n : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `det K(X, Y)` -/
noncomputable def detAt (K : ℝ → ℝ → ℝ) (X Y : Fin n → ℝ) : ℝ := (Matrix.of fun i j => K (X i) (Y j)).det
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N248, l. 11600
theorem HasMixedDerivs.mixedDerivAt {K : ℝ → ℝ → ℝ} {r c : ℕ} {x y : ℝ} (h : HasMixedDerivs K r c x y) :
    MixedDerivAt (mixedDeriv K) r c x y := by sorry
/-- the determinant of the mixed derivatives at the entries -/
noncomputable def detMixed (K : ℝ → ℝ → ℝ) (X Y : Fin n → ℝ) : ℝ :=
  (Matrix.of fun i j => mixedDeriv K (entryOrder X i) (entryOrder Y j) (X i) (Y j)).det
/-- the nearby strictly increasing list -/
def spreadAt (X : Fin n → ℝ) (a : ℝ) : Fin n → ℝ := fun i => X i + a * 1 * (i : ℕ)
-- N248, l. 11600
/-- the determinant ratio as a limit -/
theorem tendsto_ratio {K : ℝ → ℝ → ℝ} {X Y : Fin n → ℝ} (hX : Monotone X) (hY : Monotone Y)
    (hK : ∀ i j, HasMixedDerivs K (entryOrder X i) (entryOrder Y j) (X i) (Y j)) :
    Tendsto (fun a => detAt K (spreadAt X a) (spreadAt Y a) / detAt (heatPair 1) (spreadAt X a) (spreadAt Y a)) (𝓝[>] 0)
      (𝓝 (detMixed K X Y / detMixed (heatPair 1) X Y)) := by sorry
section
variable {C κ : ℝ} (hC : 1 ≤ C) (hκ0 : 0 ≤ κ) (hκ : 3 * C * (3 + Real.log (27 + 4 * C + 4 * κ)) ≤ κ) {D : ℝ → ℝ → ℝ} (hD : IsBridgePotential C D)
include hC hκ0 hκ hD
-- N248, l. 11600
/-- the lower bound with repeated entries -/
theorem exp_le_ratioMixed (N : ℕ) {L : ℝ} (hL : 2 ≤ L) (hn : n ≤ N) {X Y : Fin n → ℝ} (hX : Monotone X) (hY : Monotone Y)
    (hK : ∀ i j, HasMixedDerivs (bridgeKernel D) (entryOrder X i) (entryOrder Y j) (X i) (Y j))
    (bX : ∀ i, |X i| ≤ L) (bY : ∀ i, |Y i| ≤ L) :
    Real.exp (-(κ * logSize N (L + 1))) ≤ detMixed (bridgeKernel D) X Y / detMixed (heatPair 1) X Y := by sorry
-- N248, l. 11600
theorem ratioMixed_pos {X Y : Fin n → ℝ} (hX : Monotone X) (hY : Monotone Y)
    (hK : ∀ i j, HasMixedDerivs (bridgeKernel D) (entryOrder X i) (entryOrder Y j) (X i) (Y j)) :
    0 < detMixed (bridgeKernel D) X Y / detMixed (heatPair 1) X Y := by sorry
end
end
section
variable {U f g : ℝ → ℝ} {s p : PTwo ℝ}
-- N238, l. 11025
/-- **(sc:kernel)**, for every `x` and `y`:
`K(x,y) = (u_1(x)/B(y)) ∂_x (∫_y^∞ g_1(x-r) B(r) dr / u_1(x))` -/
theorem bridgeKernel_heatV_eq (h : IsLineStationary U s p) (hd : IsDualPair unitCoeff s p f g) (x y : ℝ) :
    bridgeKernel (heatV U s f) x y = heatU U s f 1 x / crossB U s f y *
      deriv (fun x' => (∫ r in Ioi y, heatKernel 1 (x' - r) * crossB U s f r) / heatU U s f 1 x') x := by sorry
end
section
variable {s p : PTwo ℝ} {f g fs : ℝ → ℝ} {U : ℝ → ℝ}
-- N236, l. 10905
/-- **(sc:sign), first part**: `z_1 = -v_1 V` on the line -/
theorem heatZ_eq (h : IsLineStationary U s p) (hd : IsDualPair unitCoeff s p f g) (hs : IsDualPair unitCoeff s s fs fs) (x : ℝ) :
    heatZ U s f fs x = -(heatOne (selfA s fs) x * velocity unitCoeff s p x) := by sorry
-- N236, l. 10905
/-- **(sc:sign), second part**: `z_1' = -v_1 V'` on the support of `s` -/
theorem hasDerivAt_heatZ_of_mem_support (h : IsLineStationary U s p) (hd : IsDualPair unitCoeff s p f g)
    (hs : IsDualPair unitCoeff s s fs fs) {x : ℝ} (hx : x ∈ s.meas.support) :
    HasDerivAt (heatZ U s f fs) (-(heatOne (selfA s fs) x * deriv (velocity unitCoeff s p) x)) x := by sorry
-- N239, l. 11098
/-- **(sc:Ky)**: `(∂_y + b_0(y)) K(x,y) = (B_{s,p}(x) - y) g_1(x - y)`, for every `x` and `y` -/
theorem hasDerivAt_bridgeKernel_heatV (h : IsLineStationary U s p) (hd : IsDualPair unitCoeff s p f g) (x y : ℝ) :
    HasDerivAt (fun y => bridgeKernel (heatV U s f) x y)
      ((condMean unitCoeff s p x - y) * heatKernel 1 (x - y) - heatB U s f 0 y * bridgeKernel (heatV U s f) x y) y := by sorry
-- N239, l. 11098
/-- (sc:Ky) with the derivative written out, and its middle member -/
theorem deriv_bridgeKernel_add (h : IsLineStationary U s p) (hd : IsDualPair unitCoeff s p f g) (x y : ℝ) :
    deriv (fun y => bridgeKernel (heatV U s f) x y) y + heatB U s f 0 y * bridgeKernel (heatV U s f) x y =
        -(heatU U s f 1 x * deriv (fun x' => heatKernel 1 (x' - y) / heatU U s f 1 x') x) ∧
      deriv (fun y => bridgeKernel (heatV U s f) x y) y + heatB U s f 0 y * bridgeKernel (heatV U s f) x y =
        (condMean unitCoeff s p x - y) * heatKernel 1 (x - y) := by sorry
section
variable (h : IsLineStationary U s p) (hd : IsDualPair unitCoeff s p f g) (hs : IsDualPair unitCoeff s s fs fs)
include h hd hs
-- N240, l. 11106
/-- **(sc:column)**: the three forms of `z_1` -/
theorem heatZ_column (x : ℝ) :
    heatZ U s f fs x = ∫ y, (deriv (fun x' => heatKernel 1 (x' - y)) x - heatB U s f 1 x * heatKernel 1 (x - y)) ∂selfA s fs ∧
      heatZ U s f fs x = ∫ y, (y - condMean unitCoeff s p x) * heatKernel 1 (x - y) ∂selfA s fs ∧
      heatZ U s f fs x = -∫ y, (deriv (fun y => bridgeKernel (heatV U s f) x y) y +
        heatB U s f 0 y * bridgeKernel (heatV U s f) x y) ∂selfA s fs := by sorry
end
-- N235, l. 10857
/-- **(sc:count)**: the sites in `[-R,R]` are zeros of the velocity, and there are at most `C (1 + R²)` zeros -/
theorem site_count (h : IsLineStationary U s p) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ,
    s.meas.support ∩ Icc (-R) R ⊆ {x ∈ Icc (-R) R | velocity unitCoeff s p x = 0} ∧
      {x ∈ Icc (-R) R | velocity unitCoeff s p x = 0}.Finite ∧
      ((s.meas.support ∩ Icc (-R) R).ncard : ℝ) ≤ {x ∈ Icc (-R) R | velocity unitCoeff s p x = 0}.ncard ∧
      ({x ∈ Icc (-R) R | velocity unitCoeff s p x = 0}.ncard : ℝ) ≤ C * (1 + R ^ 2) := by sorry
-- N235, l. 10857
/-- every site is isolated and is an atom of `s` and of `a` -/
theorem site_isolated (h : IsLineStationary U s p) (hs : IsDualPair unitCoeff s s fs fs) {x : ℝ} (hx : x ∈ s.meas.support) :
    (∀ᶠ y in 𝓝[≠] x, y ∉ s.meas.support) ∧ 0 < s.meas {x} ∧ 0 < selfA s fs {x} := by sorry
end
section
variable {U : ℝ → ℝ} {s p : PTwo ℝ} {f g fs : ℝ → ℝ} (h : IsLineStationary U s p) (hd : IsDualPair unitCoeff s p f g) (hs : IsDualPair unitCoeff s s fs fs)
-- N240, l. 11106
include h hd hs in
/-- **(sc:column) and the sentence after it**: the integral converges locally uniformly in `x`, also after one derivative in `x` -/
theorem heatZ_column_uniform :
    TendstoLocallyUniformly (fun (N : ℝ) x => ∫ y in Icc (-N) N, (y - condMean unitCoeff s p x) * heatKernel 1 (x - y) ∂selfA s fs)
        (heatZ U s f fs) atTop ∧
      TendstoLocallyUniformly
        (fun (N : ℝ) x => ∫ y in Icc (-N) N, deriv (fun x' => (y - condMean unitCoeff s p x') * heatKernel 1 (x' - y)) x ∂selfA s fs)
        (deriv (heatZ U s f fs)) atTop ∧
      ∀ x, HasDerivAt (heatZ U s f fs) (∫ y, deriv (fun x' => (y - condMean unitCoeff s p x') * heatKernel 1 (x' - y)) x ∂selfA s fs) x := by sorry
end
-- l. 11095
/-- **manuscript line 11095**: `K` and `∂_y K` have continuous derivatives of every order in `x` -/
theorem bridgeKernel_smooth_left {U : ℝ → ℝ} {s p : PTwo ℝ} {f g : ℝ → ℝ} (h : IsLineStationary U s p) (hd : IsDualPair unitCoeff s p f g) (n : ℕ) :
    (∀ y, ContDiff ℝ n fun x => bridgeKernel (heatV U s f) x y) ∧
      (∀ x y, DifferentiableAt ℝ (fun y => bridgeKernel (heatV U s f) x y) y) ∧
      (∀ y, ContDiff ℝ n fun x => deriv (fun y => bridgeKernel (heatV U s f) x y) y) ∧
      (Continuous fun z : ℝ × ℝ => iteratedDeriv n (fun x => bridgeKernel (heatV U s f) x z.2) z.1) ∧
      Continuous fun z : ℝ × ℝ => iteratedDeriv n (fun x => deriv (fun y => bridgeKernel (heatV U s f) x y) z.2) z.1 := by sorry
section
variable {s p : PTwo ℝ} {fs : ℝ → ℝ}
-- N234, l. 10842
/-- `e^{-1/2} a(I_j)² ≤ s(I_j) ≤ e^{-b (|j|-1)₊²} E e^{bX²}` -/
theorem selfA_cell_le (hs : IsDualPair unitCoeff s s fs fs) {b : ℝ} (hb : 0 < b) (j : ℤ) :
    ENNReal.ofReal (Real.exp (-(1 / 2))) * selfA s fs (Ico (j : ℝ) (j + 1)) ^ 2 ≤ s.meas (Ico (j : ℝ) (j + 1)) ∧
      s.meas (Ico (j : ℝ) (j + 1)) ≤ ENNReal.ofReal (Real.exp (-(b * max (|(j : ℝ)| - 1) 0 ^ 2))) *
        ∫⁻ x, ENNReal.ofReal (Real.exp (b * x ^ 2)) ∂s.meas := by sorry
-- N234, l. 10842
/-- **(sc:atail)**: for `0 < c < b/2`, where `E e^{bX²} < ∞`, `X ∼ s` -/
theorem selfA_gaussian_tail (hs : IsDualPair unitCoeff s s fs fs) {b c : ℝ} (hb : Integrable (fun x => Real.exp (b * x ^ 2)) s.meas)
    (hc : 0 < c) (hcb : c < b / 2) :
    (∃ C : ℝ, ∫ y, Real.exp (c * y ^ 2) ∂selfA s fs ≤
      C * ∑' j : ℤ, Real.exp (c * (|(j : ℝ)| + 1) ^ 2 - b * max (|(j : ℝ)| - 1) 0 ^ 2 / 2)) ∧
    (Summable fun j : ℤ => Real.exp (c * (|(j : ℝ)| + 1) ^ 2 - b * max (|(j : ℝ)| - 1) 0 ^ 2 / 2)) ∧
    Integrable (fun y => Real.exp (c * y ^ 2)) (selfA s fs) := by sorry
end
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the lexicographic order -/
def LexLT (a b : ℝ × ℕ) : Prop := a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2
/-- `K(s, t)` for tuples of points and orders -/
noncomputable def tupMat {ι κ : Type*} (K : ℝ → ℝ → ℝ) (s : ι → ℝ × ℕ) (t : κ → ℝ × ℕ) : Matrix ι κ ℝ :=
  .of fun i j => mixedDeriv K (s i).2 (t j).2 (s i).1 (t j).1
end SGF
section
open Matrix
namespace SGF
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℝ → ℝ → ℝ) (t : ι → ℝ × ℕ)
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the column `K(X, y)` -/
def colAt (y : ℝ) : ι → ℝ := fun j => mixedDeriv K (t j).2 0 (t j).1 y
/-- the row `K(x, X)` -/
def rowAt (x : ℝ) : ι → ℝ := fun j => mixedDeriv K 0 (t j).2 x (t j).1
/-- `L(y) = M⁻¹ K(X, y)` -/
def interpL (y : ℝ) : ι → ℝ := (tupMat K t t)⁻¹ *ᵥ colAt K t y
/-- `P(x) = K(x, X) M⁻¹` -/
def interpP (x : ℝ) : ι → ℝ := rowAt K t x ᵥ* (tupMat K t t)⁻¹
/-- `H_x(y) = K(x, y) - K(x, X) M⁻¹ K(X, y)` -/
def interpH (x y : ℝ) : ℝ := K x y - rowAt K t x ⬝ᵥ interpL K t y
end
end SGF
end
section
open Polynomial
namespace SGF
-- N251, l. 11751; N252, l. 11757
/-- **(sc:eq:det-deriv)**: for `e^{y²/2} (H' + b H) = ∑ p_i(y) e^{λ_i y}` with `∑ (1 + deg p_i) ≤ n` and `|b(y)| ≤ K (1 + |y|)`,
`|(H' + b H)(y₀)| ≤ e (2 + 3 K) L n² sup_{|y - y₀| ≤ 1/L} |H|`, for `L ≥ 2`, `|y₀| ≤ L - 1` -/
theorem abs_deriv_add_le {ι : Type*} {s : Finset ι} {p : ι → ℝ[X]} {l : ι → ℝ} (hl : Set.InjOn l s) {d : ι → ℕ}
    (hp : ∀ i ∈ s, p i = 0 ∨ (p i).natDegree < d i) {n : ℕ} (hn : ∑ i ∈ s, d i ≤ n)
    {H H' b : ℝ → ℝ} (hH : ∀ y, HasDerivAt H (H' y) y) (hH' : Continuous H') (hb : Continuous b) {K : ℝ} (hK : ∀ y, |b y| ≤ K * (1 + |y|))
    (hP : ∀ y, Real.exp (y ^ 2 / 2) * (H' y + b y * H y) = ∑ i ∈ s, (p i).eval y * Real.exp (l i * y))
    {L : ℝ} (hL : 2 ≤ L) {y₀ : ℝ} (hy₀ : |y₀| ≤ L - 1) {S : ℝ} (hS : ∀ y, |y - y₀| ≤ 1 / L → |H y| ≤ S) :
    |H' y₀ + b y₀ * H y₀| ≤ Real.exp 1 * (2 + 3 * K) * L * n ^ 2 * S := by sorry
end SGF
end
section
open scoped ContDiff unitInterval
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- Lemma A.3, l. 11710–11719
/-- **Lemma A.3**: the estimate for a finite interval -/
theorem interval_estimate {U : ℝ → ℝ} {s p : PTwo ℝ} (h : IsLineStationary U s p) :
    ∃ C : ℝ, ∀ f g fs : ℝ → ℝ, IsDualPair unitCoeff s p f g → IsDualPair unitCoeff s s fs fs →
      ∀ R ≥ (2 : ℝ), (∀ x ∈ s.meas.support ∩ Icc (-R) R, deriv (velocity unitCoeff s p) x ≤ 0) →
        ∀ x ∈ Icc (-R) R, ENNReal.ofReal |heatZ U s f fs x| ≤
          ∫⁻ y in (Icc (-R) R)ᶜ, ENNReal.ofReal (Real.exp (C * (R + |y|) * √(Real.log (2 + R + |y|))))
            ∂(selfA s fs) := by sorry
end SGF
end
namespace SGF
-- N257, l. 11945
/-- **(sc:expanding)**: a stationary law `s ≠ p` has an atom at which the velocity is increasing -/
theorem IsLineStationary.exists_expanding {U : ℝ → ℝ} {s p : PTwo ℝ} (h : IsLineStationary U s p) :
    ∃ x ∈ s.meas.support, 0 < s.meas {x} ∧ 0 < deriv (velocity unitCoeff s p) x := by sorry
-- N257, l. 11945
/-- **(sc:expanding)** -/
theorem exists_expanding_atom (ε : Coeff) {U : ℝ → ℝ} {m L : ℝ} (hm : 0 < m) (hU : ContDiff ℝ 2 U) (hge : HessianGE m U) (hle : HessianLE L U)
    {s p : PTwo ℝ} (hp : HasPotential p U) (hs : IsStationary ε s p) (hne : s ≠ p) :
    ∃ x ∈ s.meas.support, 0 < s.meas {x} ∧ 0 < deriv (velocity ε s p) x := by sorry
end SGF
section
open Matrix
namespace SGF
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the list `(x₁, x₁, …, x_N, x_N)` of the points of `F`, as pairs (point, order) -/
def IsSiteTuple {m : ℕ} (F : Finset ℝ) (t : Fin (m + 1) → ℝ × ℕ) : Prop :=
  m + 1 = 2 * F.card ∧ (∀ i j, i < j → LexLT (t i) (t j)) ∧ (∀ a, (∃ k, t k = a) ↔ a.1 ∈ F ∧ a.2 ≤ 1) ∧ ∀ k, (t k).2 = 1 → Odd (k : ℕ)
-- N253, l. 11807; N254, l. 11895
/-- **(sc:eq:det-kernel)** -/
theorem det_kernel_le {U : ℝ → ℝ} {s p : PTwo ℝ} (h : IsLineStationary U s p) : ∃ C : ℝ, ∀ f g, IsDualPair unitCoeff s p f g →
    ∀ R ≥ (2 : ℝ), ∀ F : Finset ℝ, (∀ x ∈ F, x ∈ s.meas.support ∩ Icc (-R) R) → ∀ (m : ℕ) (t : Fin (m + 1) → ℝ × ℕ), IsSiteTuple F t →
      ∀ k, (t k).2 = 1 → 0 < (tupMat (bridgeKernel (heatV U s f)) t t)⁻¹ k k ∧ ∀ L ≥ R + 2, ∀ x y : ℝ, |x| ≤ L → |y| ≤ L →
        (|interpL (bridgeKernel (heatV U s f)) t y k| + |interpP (bridgeKernel (heatV U s f)) t x k|) /
            √((tupMat (bridgeKernel (heatV U s f)) t t)⁻¹ k k) + |interpH (bridgeKernel (heatV U s f)) t x y| ≤
          Real.exp (C * L * √(Real.log (2 + L))) := by sorry
-- N253, l. 11807; N254, l. 11895
/-- **(sc:eq:det-dkernel)**, `𝒟_y = ∂_y + b_0` -/
theorem det_dkernel_le {U : ℝ → ℝ} {s p : PTwo ℝ} (h : IsLineStationary U s p) : ∃ C : ℝ, ∀ f g, IsDualPair unitCoeff s p f g →
    ∀ R ≥ (2 : ℝ), ∀ F : Finset ℝ, (∀ x ∈ F, x ∈ s.meas.support ∩ Icc (-R) R) → ∀ (m : ℕ) (t : Fin (m + 1) → ℝ × ℕ), IsSiteTuple F t →
      ∀ k, (t k).2 = 1 → ∀ x y : ℝ, |x| ≤ R →
        |deriv (fun y => interpL (bridgeKernel (heatV U s f)) t y k) y + heatB U s f 0 y * interpL (bridgeKernel (heatV U s f)) t y k| /
            √((tupMat (bridgeKernel (heatV U s f)) t t)⁻¹ k k) +
          |deriv (fun y => interpH (bridgeKernel (heatV U s f)) t x y) y + heatB U s f 0 y * interpH (bridgeKernel (heatV U s f)) t x y| ≤
          Real.exp (C * (R + |y|) * √(Real.log (2 + R + |y|))) := by sorry
section
variable {U : ℝ → ℝ} {s p : PTwo ℝ}
-- N255, l. 11915; N256, l. 11940
/-- `0 ≤ √(d_i) z_1'(x_i) ≤ T_R`, where `x₁ < ⋯ < x_N` are the occupied sites in `[-R, R]` and `T_R` is the right-hand side
of (sc:eq:det-local) -/
theorem site_weight_le (h : IsLineStationary U s p) : ∃ C : ℝ, ∀ f g fs : ℝ → ℝ, IsDualPair unitCoeff s p f g → IsDualPair unitCoeff s s fs fs →
    ∀ R ≥ (2 : ℝ), (∀ x ∈ s.meas.support ∩ Icc (-R) R, deriv (velocity unitCoeff s p) x ≤ 0) →
      ∀ F : Finset ℝ, (F : Set ℝ) = s.meas.support ∩ Icc (-R) R → ∀ (m : ℕ) (t : Fin (m + 1) → ℝ × ℕ), IsSiteTuple F t →
        ∀ k, (t k).2 = 1 → 0 ≤ √((tupMat (bridgeKernel (heatV U s f)) t t)⁻¹ k k) * deriv (heatZ U s f fs) (t k).1 ∧
          ENNReal.ofReal (√((tupMat (bridgeKernel (heatV U s f)) t t)⁻¹ k k) * deriv (heatZ U s f fs) (t k).1) ≤
            ∫⁻ y in (Icc (-R) R)ᶜ, ENNReal.ofReal (Real.exp (C * (R + |y|) * √(Real.log (2 + R + |y|)))) ∂(selfA s fs) := by sorry
-- N255, l. 11915; N256, l. 11940
/-- the bound of Lemma A.3 for `|x| ≤ A R`, with a constant depending on `A` -/
theorem interval_estimate_dilate (h : IsLineStationary U s p) {A : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, ∀ f g fs : ℝ → ℝ, IsDualPair unitCoeff s p f g → IsDualPair unitCoeff s s fs fs →
      ∀ R ≥ (2 : ℝ), (∀ x ∈ s.meas.support ∩ Icc (-R) R, deriv (velocity unitCoeff s p) x ≤ 0) →
        ∀ x, |x| ≤ A * R → ENNReal.ofReal |heatZ U s f fs x| ≤
          ∫⁻ y in (Icc (-R) R)ᶜ, ENNReal.ofReal (Real.exp (C * (R + |y|) * √(Real.log (2 + R + |y|)))) ∂(selfA s fs) := by sorry
end
section
variable {U : ℝ → ℝ} {s p : PTwo ℝ} {f g fs : ℝ → ℝ}
-- N250, l. 11672
/-- `(M⁻¹)_{2i,2j} > 0` and `-a_i = ∑_j (M⁻¹)_{2i,2j} z_1'(x_j)`, if `x₁ < ⋯ < x_N` are all the occupied sites -/
theorem finite_sites_identity (h : IsLineStationary U s p) (hd : IsDualPair unitCoeff s p f g) (hs : IsDualPair unitCoeff s s fs fs)
    {F : Finset ℝ} (hF : (F : Set ℝ) = s.meas.support) {m : ℕ} {t : Fin (m + 1) → ℝ × ℕ} (ht : IsSiteTuple F t) {k : Fin (m + 1)} (hk : (t k).2 = 1) :
    (∀ l, (t l).2 = 1 → 0 < (tupMat (bridgeKernel (heatV U s f)) t t)⁻¹ k l) ∧
      ∑ j with (t j).2 = 1, (tupMat (bridgeKernel (heatV U s f)) t t)⁻¹ k j * deriv (heatZ U s f fs) (t j).1 = -(selfA s fs).real {(t k).1} := by sorry
-- N250, l. 11672
/-- some site has `V' > 0`, for a stationary law with finite support -/
theorem finite_support_expanding (h : IsLineStationary U s p) (hfin : s.meas.support.Finite) :
    ∃ x ∈ s.meas.support, 0 < s.meas {x} ∧ 0 < deriv (velocity unitCoeff s p) x := by sorry
end
end SGF
end
namespace SGF
-- N156, l. 8064
/-- **(sc:collision)**: if `r_i ⇀ s`, the quantiles of `r_i` with a rank inside the interval of ranks of the atom `x` converge to `x` -/
theorem tendsto_quantile_atom {ι : Type*} {l : Filter ι} {r : ι → ProbabilityMeasure ℝ} {s : ProbabilityMeasure ℝ} (hr : Tendsto r l (𝓝 s))
    {x u : ℝ} (hu : u ∈ Ioo ((s : Measure ℝ).real (Iio x)) ((s : Measure ℝ).real (Iic x))) :
    Tendsto (fun i => (r i : Measure ℝ).quantile u) l (𝓝 x) := by sorry
end SGF
section
open scoped ContDiff
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- Lemma 6.1, l. 8042–8054
/-- **Lemma 6.1** -/
theorem rank_atom (ε : Coeff) {ν : PTwo ℝ} (hν : HasGaussianMoment ν.meas) {s : PTwo ℝ} {x : ℝ}
    (hx : 0 < s.meas {x}) (hV : 0 < deriv (velocity ε s ν) x) :
    let Conclusion (r₀ : PTwo ℝ) : Prop :=
      (∃ c, ∀ u ∈ Ioo (s.meas.real (Iio x)) (s.meas.real (Iic x)), r₀.meas.quantile u = c) ∧
        s.meas {x} ≤ ⨆ y, r₀.meas {y}
    (∀ r : ℝ → PTwo ℝ, IsFlow (fun _ => ε) ν r →
      Tendsto (fun t => (r t : ProbabilityMeasure ℝ)) atTop (𝓝 s) → Conclusion (r 0)) ∧
    ∀ (h : ℝ) (r : ℕ → PTwo ℝ), 0 < h → (∀ k, r (k + 1) = step ε ν h (r k)) →
      (∀ k, StrictMonoOn (fun y => y + h * velocity ε (r k) ν y) (r k).meas.support) →
      Tendsto (fun k => (r k : ProbabilityMeasure ℝ)) atTop (𝓝 s) → Conclusion (r 0) := by sorry
-- Theorem 2.8, l. 1725–1734
/-- **Theorem 2.8** -/
theorem line_expanding_atom (ε : Coeff) {m L : ℝ} (hm : 0 < m) {p : PTwo ℝ}
    (hp : p ∈ targetClass 2 m L) :
    (∀ s : PTwo ℝ, IsStationary ε s p → s ≠ p →
      ∃ x, 0 < s.meas {x} ∧ 0 < deriv (velocity ε s p) x) ∧
    ∀ q, IsFlow (fun _ => ε) p q → (∀ x, (q 0).meas {x} = 0) →
      (∃ s : ProbabilityMeasure ℝ, Tendsto (fun t => (q t : ProbabilityMeasure ℝ)) atTop (𝓝 s)) →
      Tendsto q atTop (𝓝 p) := by sorry
end SGF
end
namespace SGF
-- N156, l. 8064
/-- **(sc:collision)**, l. 8064–8068, all three limits: `X_{r_t}(u), X_{r_t}(v) → x` and `D_t = X_{r_t}(v) - X_{r_t}(u) → 0` for ranks `u`, `v` in the
interval `J_x` of the atom `x`; the filter covers continuous and discrete time -/
theorem quantile_collision {ι : Type*} {l : Filter ι} {r : ι → ProbabilityMeasure ℝ} {s : ProbabilityMeasure ℝ} (hr : Tendsto r l (𝓝 s)) {x u v : ℝ}
    (hu : u ∈ Ioo ((s : Measure ℝ).real (Iio x)) ((s : Measure ℝ).real (Iic x))) (hv : v ∈ Ioo ((s : Measure ℝ).real (Iio x)) ((s : Measure ℝ).real (Iic x))) :
    Tendsto (fun i => (r i : Measure ℝ).quantile u) l (𝓝 x) ∧ Tendsto (fun i => (r i : Measure ℝ).quantile v) l (𝓝 x) ∧
      Tendsto (fun i => (r i : Measure ℝ).quantile v - (r i : Measure ℝ).quantile u) l (𝓝 0) := by sorry
end SGF
section
open scoped ContDiff Gradient
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {N : ℕ} [NeZero N]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N160, l. 8204; N161, l. 8255; N162, l. 8270
/-- the norm `‖X‖₂` with `‖X‖₂² = N⁻¹ ∑ |X_i|²` -/
def avgNorm (X : Fin N → V) : ℝ := √((N : ℝ)⁻¹ * ∑ i, ‖X i‖ ^ 2)
end SGF
end
section
open scoped ContDiff
namespace SGF
-- N165, l. 8339
/-- the bound of lines 8355–8364 on the line: if `4b ≤ a`, `8bε < 1` and `∫ e^{ay²} dν ≤ C`, then
`∫ e^{bx²} ds ≤ (1 - 8bε)^{-1/4} C^{1/2}` for every law `s` stationary for `ν` -/
theorem IsStationary.integral_exp_sq_le {ε : Coeff} {s ν : PTwo ℝ} (hs : IsStationary ε s ν) {a b C : ℝ} (hb : 0 < b)
    (hba : 4 * b ≤ a) (hb' : 8 * b * ε.1 < 1) (hi : Integrable (fun y => Real.exp (a * y ^ 2)) ν.meas)
    (hC : ∫ y, Real.exp (a * y ^ 2) ∂ν.meas ≤ C) :
    Integrable (fun x => Real.exp (b * x ^ 2)) s.meas ∧
      ∫ x, Real.exp (b * x ^ 2) ∂s.meas ≤ (1 - 8 * b * ε.1) ^ (-(1 / 4) : ℝ) * C ^ (1 / 2 : ℝ) := by sorry
-- N165, l. 8339
/-- on the line the derivatives of the velocities converge locally uniformly when the target varies as well -/
theorem tendsto_deriv_velocity_prod {ε : Coeff} {sn νn : ℕ → PTwo ℝ} {s ν : PTwo ℝ} (hs : Tendsto sn atTop (𝓝 s))
    (hν : Tendsto νn atTop (𝓝 ν)) (hG : HasGaussianMoment ν.meas) {a : ℝ} (ha : 0 < a) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (hmom : ∀ n, ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂(νn n).meas ≤ K) (x : ℝ) :
    Tendsto (fun z : ℕ × ℝ => velocity ε (sn z.1) (νn z.1) z.2) (atTop ×ˢ 𝓝 x) (𝓝 (velocity ε s ν x)) ∧
      Tendsto (fun z : ℕ × ℝ => deriv (velocity ε (sn z.1) (νn z.1)) z.2) (atTop ×ˢ 𝓝 x) (𝓝 (deriv (velocity ε s ν) x)) := by sorry
-- N165, l. 8339
/-- every point of the support of a weak limit is a limit of points of the supports -/
theorem exists_mem_support_tendsto {sn : ℕ → PTwo ℝ} {s : PTwo ℝ} (hs : Tendsto sn atTop (𝓝 s)) {x : ℝ}
    (hx : x ∈ s.meas.support) : ∃ xn : ℕ → ℝ, (∀ n, xn n ∈ (sn n).meas.support) ∧ Tendsto xn atTop (𝓝 x) := by sorry
-- N165, l. 8339
/-- **the limit of the terminal measures**: let `s_n` be stationary for `ν_n → p`, with atoms of mass at most `c_n → 0` at the
points with `V_{s_n,ν_n}' > 0`. Then `s_n → p` in `W₂`. -/
theorem tendsto_of_terminal (ε : Coeff) {m L : ℝ} (hm : 0 < m) {p : PTwo ℝ} (hp : p ∈ targetClass 2 m L)
    {sn νn : ℕ → PTwo ℝ} (hν : Tendsto νn atTop (𝓝 p)) {a C : ℝ} (ha : 0 < a)
    (hmom : ∀ n, Integrable (fun y => Real.exp (a * y ^ 2)) (νn n).meas ∧ ∫ y, Real.exp (a * y ^ 2) ∂(νn n).meas ≤ C)
    (hst : ∀ n, IsStationary ε (sn n) (νn n)) {c : ℕ → ℝ≥0∞} (hc : Tendsto c atTop (𝓝 0))
    (hatom : ∀ n z, 0 < deriv (velocity ε (sn n) (νn n)) z → (sn n).meas {z} ≤ c n) : Tendsto sn atTop (𝓝 p) := by sorry
end SGF
namespace SGF.BridgeText
-- N410, l. 10898–10903
/-- **l. 10898-10903**: the growth of `B` and its derivatives, and `u_τ → B` in `C²` on compact sets -/
theorem heat_start {U : ℝ → ℝ} {s p : PTwo ℝ} {f g : ℝ → ℝ} (h : IsLineStationary U s p)
    (hd : IsDualPair unitCoeff s p f g) :
    ContDiff ℝ 2 (crossB U s f) ∧
    (∀ m, 0 < m → HessianGE m U → ∃ C : ℝ, ∀ j ≤ 2, ∀ y,
      |iteratedDeriv j (crossB U s f) y| ≤ C * (1 + |y|) ^ j * Real.exp ((1 - m) * y ^ 2 / 2 + C * |y|)) ∧
    ∀ j ≤ 2, TendstoLocallyUniformly (fun τ => iteratedDeriv j (heatU U s f τ)) (iteratedDeriv j (crossB U s f))
      (𝓝[>] 0) := by sorry
-- N409, l. 10822–10828
/-- **l. 10822-10828**: the lower bound of the three transforms and the Gaussian moments of the factors
`σ = e^{-f_s} s`, `α = e^{-f} s`, `β = e^{-g} p` -/
theorem factor_moments {U : ℝ → ℝ} {s p : PTwo ℝ} {f g fs : ℝ → ℝ} (h : IsLineStationary U s p)
    (hd : IsDualPair unitCoeff s p f g) (hs : IsDualPair unitCoeff s s fs fs) :
    (∃ c C : ℝ, 0 < c ∧ ∀ x, c * Real.exp (-(C * |x|)) ≤ ∫ y, Real.exp (x * y - g y) ∂p.meas ∧
      c * Real.exp (-(C * |x|)) ≤ ∫ y, Real.exp (x * y - fs y) ∂s.meas ∧
      c * Real.exp (-(C * |x|)) ≤ ∫ y, Real.exp (x * y - f y) ∂s.meas) ∧
    ∃ δ > 0, Integrable (fun x => Real.exp (δ * x ^ 2 - fs x)) s.meas ∧
      Integrable (fun x => Real.exp (δ * x ^ 2 - f x)) s.meas ∧ Integrable (fun x => Real.exp (δ * x ^ 2 - g x)) p.meas := by sorry
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N237, l. 10919
/-- `v_τ = g_τ * a` -/
def factorHeat (a : Measure ℝ) (τ x : ℝ) : ℝ := ∫ y, heatKernel τ (x - y) ∂a
-- N237, l. 10919
/-- `z_τ = v_τ' - b_τ v_τ`; at `τ = 1` it is `heatZ` -/
def heatZt (U : ℝ → ℝ) (s : PTwo ℝ) (f fs : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  deriv (factorHeat (selfA s fs) τ) x - heatB U s f τ x * factorHeat (selfA s fs) τ x
-- N237, l. 10919
/-- **N237, (sc:PDE), l. 10908-10922**: the equation for `b_τ` and the linear equation for `z_τ` -/
theorem heat_equation {U : ℝ → ℝ} {s p : PTwo ℝ} {f g fs : ℝ → ℝ} (h : IsLineStationary U s p)
    (hd : IsDualPair unitCoeff s p f g) (hs : IsDualPair unitCoeff s s fs fs) :
    (∀ x, heatZt U s f fs 1 x = heatZ U s f fs x) ∧
    ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ x,
      HasDerivWithinAt (fun τ => heatB U s f τ x)
        (1 / 2 * deriv (fun x' => heatV U s f τ x' + heatB U s f τ x' ^ 2) x) (Iic 1) τ ∧
      HasDerivWithinAt (fun τ => heatZt U s f fs τ x)
        (1 / 2 * deriv (deriv (heatZt U s f fs τ)) x + heatV U s f τ x * heatZt U s f fs τ x) (Iic 1) τ := by sorry
end SGF.BridgeText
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
/-- the longer lists `X'`, `Y'` arise from `X`, `Y` by inserting one entry into each; the ranks of the two
inserted entries can differ -/
def IsInsertion (X Y : Fin l → ℝ) (X' Y' : Fin (l + 1) → ℝ) : Prop :=
  StrictMono X' ∧ StrictMono Y' ∧ (∃ i : Fin (l + 1), X = X' ∘ i.succAbove) ∧ ∃ j : Fin (l + 1), Y = Y' ∘ j.succAbove
/-- `Δ(z) = ∏_{i<j} (z_j - z_i)` -/
def vander (z : Fin l → ℝ) : ℝ := ∏ i, ∏ j ∈ Finset.Ioi i, (z j - z i)
/-- the law with density proportional to `Δ(w)² ∏ e^{-w_i²/2}` on `w_1 < ⋯ < w_l`, l. 11463 -/
def limitLaw (l : ℕ) : Measure (Fin l → ℝ) :=
  ProbabilityTheory.cond (volume.withDensity fun w => ENNReal.ofReal (vander w ^ 2 * ∏ i, Real.exp (-(w i) ^ 2 / 2)))
    {w | StrictMono w}
end SGF.BridgeText
end
section
open scoped unitInterval
namespace SGF.BridgeText
-- N242, l. 11190
/-- **l. 11235-11240**: the least gap of two bridges with initial and terminal gaps `a`, `b` -/
theorem gap_probability {a b r : ℝ} (ha : r < a) (hb : r < b) :
    (standardBrownianBridgeMeasure.prod standardBrownianBridgeMeasure)
      {w | ∀ t : I, r < (1 - (t : ℝ)) * a + t * b + (w.2 t - w.1 t)} =
      ENNReal.ofReal (1 - Real.exp (-((a - r) * (b - r)))) := by sorry
section
variable {l : ℕ}
-- N245, l. 11328
/-- **l. 11379-11400**: the passage from the mesh to the bridges, for a bounded function of the paths. `t n` is a
mesh of `[0,1]` with `m n` intervals; order is required at its times only -/
theorem mesh_limit {C : ℝ} {D : ℝ → ℝ → ℝ} (hD : IsBridgePotential C D) {X Y : Fin l → ℝ} (hX : StrictMono X)
    (hY : StrictMono Y) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {m : ℕ → ℕ} {t : ∀ n, Fin (m n + 1) → I} (ht : ∀ n, StrictMono (t n))
    (h0 : ∀ n, t n 0 = 0) (h1 : ∀ n, t n (Fin.last _) = 1)
    (hmesh : ∀ δ > 0, ∀ᶠ n in atTop, ∀ j : Fin (m n), (t n j.succ : ℝ) - t n j.castSucc ≤ δ)
    {f : (Fin l → C(I, ℝ)) → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ w, |f w| ≤ M) :
    let On (n : ℕ) : Set (Fin l → C(I, ℝ)) := {w | ∀ j, StrictMono (pathAt X Y w (t n j))}
    let Hn (n : ℕ) (w : Fin l → C(I, ℝ)) : ℝ :=
      ∑ j : Fin (m n), ((t n j.succ : ℝ) - t n j.castSucc) * ∑ i, D (t n j.succ) (pathAt X Y w (t n j.succ) i)
    Tendsto (fun n => (∫ w in On n, f w * Real.exp (θ * Hn n w) ∂freeLaw l) / ∫ w in On n, Real.exp (θ * Hn n w) ∂freeLaw l)
      atTop (𝓝 (∫ w, f w ∂tiltedLaw D θ X Y)) := by sorry
end
section
variable {l k : ℕ}
-- N245, l. 11328
open Classical in
/-- **N245 for the bridges, l. 11401-11402**: the comparison of the endpoints for the greatest and the least
position at one time -/
theorem endpoint_comparison {C : ℝ} {D : ℝ → ℝ → ℝ} (hD : IsBridgePotential C D) {X Y X₂ Y₂ : Fin l → ℝ} (hX : StrictMono X)
    (hY : StrictMono Y) (hX₂ : StrictMono X₂) (hY₂ : StrictMono Y₂) (hXX : X ≤ X₂) (hYY : Y ≤ Y₂) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (τ : I) (a : ℝ) :
    tiltedLaw D θ X Y {w | ∃ i, a < pathAt X Y w τ i} ≤ tiltedLaw D θ X₂ Y₂ {w | ∃ i, a < pathAt X₂ Y₂ w τ i} ∧
      tiltedLaw D θ X₂ Y₂ {w | ∃ i, pathAt X₂ Y₂ w τ i < a} ≤ tiltedLaw D θ X Y {w | ∃ i, pathAt X Y w τ i < a} := by sorry
-- N244, l. 11278
/-- **N244, (sc:CDF), l. 11276-11290**: `0 ≤ F_τ(r) ≤ 1` -/
theorem count_difference {C : ℝ} {D : ℝ → ℝ → ℝ} (hD : IsBridgePotential C D) {X Y : Fin l → ℝ}
    {X' Y' : Fin (l + 1) → ℝ} (h : IsInsertion X Y X' Y') {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (τ : I) (r : ℝ) :
    0 ≤ (countLaw D θ X' Y' τ).real (Iic r) - (countLaw D θ X Y τ).real (Iic r) ∧
      (countLaw D θ X' Y' τ).real (Iic r) - (countLaw D θ X Y τ).real (Iic r) ≤ 1 := by sorry
end
end SGF.BridgeText
end
section
open Real Polynomial
open scoped Nat
namespace SGF.BridgeText
-- N246, l. 11480
/-- **l. 11489-11529**: the one-point density of the limit law in Hermite functions and the exponential moment -/
theorem hermite_density (l : ℕ) :
    (∀ f : ℝ → ℝ≥0∞, Measurable f → ∫⁻ w, ∑ i, f (w i) ∂limitLaw l = ∑ j ∈ Finset.range l,
      ∫⁻ w, f w * ENNReal.ofReal ((Polynomial.aeval w (Polynomial.hermite j) : ℝ) ^ 2 / Nat.factorial j) ∂gaussianReal 0 1) ∧
    ∀ j : ℕ, Integrable (fun w => Real.exp (w ^ 2 / 4) * (Polynomial.aeval w (Polynomial.hermite j) : ℝ) ^ 2) (gaussianReal 0 1) ∧
      ∫ w, Real.exp (w ^ 2 / 4) * (Polynomial.aeval w (Polynomial.hermite j) : ℝ) ^ 2 ∂gaussianReal 0 1 ≤
        √2 * 4 ^ j * Nat.factorial j := by sorry
end SGF.BridgeText
end
section
open scoped unitInterval
namespace SGF.BridgeText
variable {l : ℕ}
-- N242, l. 11190
/-- the same for bridges of duration `τ` -/
theorem freeLaw_ordered_scaled {τ : ℝ} (hτ : 0 < τ) (U V : Fin l → ℝ) (h : StrictMono U ∧ StrictMono V) :
    freeLaw l (ordered (fun i => U i / √τ) (fun i => V i / √τ)) =
        ENNReal.ofReal (Matrix.det (.of fun i j => heatKernel τ (U i - V j)) / ∏ i, heatKernel τ (U i - V i)) ∧
      0 < Matrix.det (.of fun i j => heatKernel τ (U i - V j)) := by sorry
-- N246, l. 11480
/-- **l. 11413-11421**: the density at one time of the ordered bridges -/
theorem one_time_density {X Y : Fin l → ℝ} (hX : StrictMono X) (hY : StrictMono Y) {τ : I}
    (hτ : (τ : ℝ) ∈ Ioo (0 : ℝ) 1) :
    (orderedLaw X Y).map (fun w => pathAt X Y w τ) = (volume.restrict {z | StrictMono z}).withDensity fun z =>
      ENNReal.ofReal (Matrix.det (.of fun i j => heatKernel τ (z i - Y j)) *
        Matrix.det (.of fun i j => heatKernel (1 - τ) (z i - X j)) /
          Matrix.det (.of fun i j => heatKernel 1 (X i - Y j))) := by sorry
end SGF.BridgeText
end
section
open Real Polynomial
open scoped Nat unitInterval
namespace SGF.BridgeText
-- N246, l. 11480
/-- **l. 11445-11466**: the limit of one divided determinant, and the limit law of `(z_i - b)/√(τ(1-τ))` as both
lists tend to `(b, …, b)` -/
theorem coalescing_limit (l : ℕ) {τ : I} (hτ : (τ : ℝ) ∈ Ioo (0 : ℝ) 1) (b : ℝ) :
    let F : Filter (Fin l → ℝ) := 𝓝[{Y | StrictMono Y}] fun _ => b
    (∀ z : Fin l → ℝ, Tendsto (fun Y => Matrix.det (.of fun i j => heatKernel τ (z i - Y j)) / vander Y) F
      (𝓝 (vander z * (∏ i, heatKernel τ (z i - b)) / ∏ j : Fin l, ((Nat.factorial j : ℝ) * (τ : ℝ) ^ (j : ℕ))))) ∧
    IsProbabilityMeasure (limitLaw l) ∧
    ∀ A, MeasurableSet A → Tendsto (fun Z : (Fin l → ℝ) × (Fin l → ℝ) =>
      orderedLaw Z.1 Z.2 {w | (fun i => (pathAt Z.1 Z.2 w τ i - b) / √((τ : ℝ) * (1 - τ))) ∈ A}) (F ×ˢ F)
        (𝓝 (limitLaw l A)) := by sorry
section
variable {l : ℕ}
-- N246, l. 11480
/-- **N246, (sc:free), l. 11468-11487 and 11530-11537**, with the bound before the constants are absorbed -/
theorem free_tail : (∀ (l : ℕ) (X Y : Fin l → ℝ) (L : ℝ), 2 ≤ L → StrictMono X → StrictMono Y → (∀ i, |X i| ≤ L) → (∀ i, |Y i| ≤ L) →
      ∀ τ : I, (τ : ℝ) ∈ Ioo (0 : ℝ) 1 → ∀ r ≥ 0,
      orderedLaw X Y {w | ∃ i, L + 1 + r < |pathAt X Y w τ i|} ≤ ∑ i, limitLaw l {w | r < |w i|} ∧
      ∑ i, limitLaw l {w | r < |w i|} ≤ ENNReal.ofReal (√2 * Real.exp (-r ^ 2 / 4) * ∑ j ∈ Finset.range l, (4 : ℝ) ^ j)) ∧
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (n l : ℕ) (r : ℝ), l ≤ n → 0 ≤ r →
      √2 * Real.exp (-r ^ 2 / 4) * ∑ j ∈ Finset.range l, (4 : ℝ) ^ j ≤ C * Real.exp (C * n - c * r ^ 2) := by sorry
end
end SGF.BridgeText
end
section
open Real
open scoped unitInterval
namespace SGF.BridgeText
variable {l : ℕ} {X Y : Fin l → ℝ} {L C : ℝ} {n : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `(M_τ - L - 1)_+` -/
def excess (X Y : Fin l → ℝ) (L : ℝ) (τ : I) (w : Fin l → C(I, ℝ)) : ℝ := max ((⨆ i, |pathAt X Y w τ i|) - L - 1) 0
-- N246, l. 11480
/-- the tail of the largest point under the free law -/
theorem tail_excess (hln : l ≤ n) (hL : 2 ≤ L) (hX : StrictMono X) (hY : StrictMono Y) (bX : ∀ i, |X i| ≤ L)
    (bY : ∀ i, |Y i| ≤ L) (τ : I) {t : ℝ} (ht : 0 < t) :
    orderedLaw X Y {w | t < excess X Y L τ w} ≤ ENNReal.ofReal (2 * exp (2 * n - t ^ 2 / 4)) := by sorry
-- N246, l. 11480
/-- `E_0 exp((M_τ - L - 1)_+^2 / 8) ≤ 3 e^{2n}` -/
theorem lintegral_exp_excess (hln : l ≤ n) (hL : 2 ≤ L) (hX : StrictMono X) (hY : StrictMono Y)
    (bX : ∀ i, |X i| ≤ L) (bY : ∀ i, |Y i| ≤ L) (τ : I) :
    ∫⁻ w, ENNReal.ofReal (exp (excess X Y L τ w ^ 2 / 8)) ∂orderedLaw X Y ≤ ENNReal.ofReal (3 * exp (2 * n)) := by sorry
end SGF.BridgeText
end

end

end
