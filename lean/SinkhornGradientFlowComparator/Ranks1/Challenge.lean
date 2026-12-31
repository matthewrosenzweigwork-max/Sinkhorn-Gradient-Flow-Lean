module

public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Stability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry
public import Mathlib

/-!
# Particle steps up to one for the Sinkhorn divergence on the line, part 1 of 5

Statements from M. Rosenzweig, *Convergence and nonconvergence of the Wasserstein gradient flow of the Sinkhorn
divergence*, manuscript dated December 26, 2026. Theorem 2.10: On the line, from the standard Gaussian initial law,
for centered targets exp(-U) with 1/2 <= U'' <= 2 and 0 < eps <= min(1, Var(p)), the iteration with constant step 0 <
h <= 1 stays within C sqrt(eps) in W_2 of the unregularized iteration, uniformly in the iteration index and the step,
with an absolute constant C: deterministically for the population iteration, and with probability tending to one as N
and M tend to infinity, at each fixed admissible eps, for the empirical iteration. Remark 6.3: For a centered
Gaussian target on the line the population iteration from the standard Gaussian converges for every constant step up
to one. Lemma B.1: An alternative for a cross mean that exceeds the mean over an interval of ranks: one of two
exponential averages of the quantile function is large.

It also states 65 further claims of the text, the proofs and the appendices (l. 1848 to 14732 of the manuscript), for
example: terminal laws converge to p; corollary for i.i.d. samples; recursion and closed form of the unregularised
quantile iteration; tau = sqrt(eps); requirement: empirical cross mean within e^{-tau^{-40}} in C^1 on
[-R_tau,R_tau]; mass at least c_0 on both sides of the conditional mean.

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
/-- `L_N = 5 + 4 log(2N)` -/
def descentConst (N : ℕ) : ℝ := 5 + 4 * Real.log (2 * N)
end
/-- the Euclidean space `ℝ^d` -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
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
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- F10 (core fact)
theorem quantileMix_mem {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (q p : PTwo ℝ) : ∃ r : PTwo ℝ, r.meas = quantileMix a q p := by sorry
end
section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
-- N165, l. 1848–1850, 8387–8400; N164, l. 8335; N165, l. 8339
/-- **independent samples**: almost surely the initial positions are distinct, the hypotheses of Theorem 2.9 hold, and the
terminal laws converge to `p` as `min(N,M) → ∞`, uniformly in the step; the same in continuous time -/
theorem terminal_line_samples (ε : Coeff) {m L : ℝ} (hm : 0 < m) {p q₀ : PTwo ℝ} (hp : p ∈ targetClass 2 m L)
    (h0 : ∀ x, q₀.meas {x} = 0) {ξ ζ : ℕ → Ω → ℝ} (hs : IsSampling P q₀ p ξ ζ) :
    ∀ᵐ w ∂P, (∀ N : ℕ, Function.Injective fun i : Fin N => ξ i w) ∧
      Tendsto (fun M : ℕ => empirical fun i : Fin (M + 1) => ζ i w) atTop (𝓝 p) ∧
      (∃ a > 0, Integrable (fun y => Real.exp (a * y ^ 2)) p.meas ∧
        Tendsto (fun M : ℕ => ∫ y, Real.exp (a * y ^ 2) ∂(empirical fun i : Fin (M + 1) => ζ i w).meas) atTop
          (𝓝 (∫ y, Real.exp (a * y ^ 2) ∂p.meas))) ∧
      (∀ (N M : ℕ) [NeZero N] [NeZero M] (h : ℝ), 0 < h → h < (descentConst N)⁻¹ →
        ∃ y, Tendsto (fun k => (particleStep ε (empirical fun i : Fin M => ζ i w) h)^[k] fun i : Fin N => ξ i w) atTop (𝓝 y)) ∧
      (∀ δ > 0, ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ min N M → ∀ (h : ℝ) (y : Fin N → ℝ), 0 < h →
        h < (descentConst N)⁻¹ →
        Tendsto (fun k => (particleStep ε (empirical fun i : Fin M => ζ i w) h)^[k] fun i : Fin N => ξ i w) atTop (𝓝 y) →
        dist (empirical y) p ≤ δ) ∧
      (∀ (N M : ℕ) [NeZero N] [NeZero M], ∃ (x : ℝ → Fin N → ℝ) (y : Fin N → ℝ), x 0 = (fun i : Fin N => ξ i w) ∧
        (∀ t ≥ 0, HasDerivWithinAt x (fun i => velocity ε (empirical (x t)) (empirical fun i : Fin M => ζ i w) (x t i)) (Ici 0) t) ∧
        Tendsto x atTop (𝓝 y)) ∧
      ∀ δ > 0, ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ min N M → ∀ (x : ℝ → Fin N → ℝ) (y : Fin N → ℝ),
        x 0 = (fun i : Fin N => ξ i w) →
        (∀ t ≥ 0, HasDerivWithinAt x (fun i => velocity ε (empirical (x t)) (empirical fun i : Fin M => ζ i w) (x t i)) (Ici 0) t) →
        Tendsto x atTop (𝓝 y) → dist (empirical y) p ≤ δ := by sorry
end
end SGF
end
namespace SGF
variable {q ν : PTwo ℝ} {f g : ℝ → ℝ}
-- N295, l. 13236
/-- **(sc:swap)**: `λ_x(du) λ_{x'}(dv) = e^{-(x'-x)(u-v)} λ_x(dv) λ_{x'}(du)` -/
theorem IsDualPair.swap_rows (h : IsDualPair unitCoeff q ν f g) (hν : HasGaussianMoment ν.meas ∨ ν = q) (x x' : ℝ)
    {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u, ∫⁻ v, F (u, v) ∂rowLaw unitCoeff ν g x' ∂rowLaw unitCoeff ν g x =
      ∫⁻ u, ∫⁻ v, F (u, v) * ENNReal.ofReal (Real.exp (-(x' - x) * (u - v))) ∂rowLaw unitCoeff ν g x ∂rowLaw unitCoeff ν g x' := by sorry
-- N295, l. 13236
/-- the exchange for two separated sets of outputs, `x' ≥ x + Δ` -/
theorem IsDualPair.swap_sets (h : IsDualPair unitCoeff q ν f g) (hν : HasGaussianMoment ν.meas ∨ ν = q) {x x' Δ : ℝ}
    (hx : x + Δ ≤ x') {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) {b : ℝ} (hAb : A ⊆ Ici b) (hBb : B ⊆ Iic b) (hΔ : 0 ≤ Δ) :
    rowLaw unitCoeff ν g x A * rowLaw unitCoeff ν g x' B ≤
      ∫⁻ u in A, ENNReal.ofReal (Real.exp (-Δ * (u - b))) ∂rowLaw unitCoeff ν g x' := by sorry
-- N295, l. 13236
/-- the same exchange with the weight on the lower output -/
theorem IsDualPair.swap_sets_low (h : IsDualPair unitCoeff q ν f g) (hν : HasGaussianMoment ν.meas ∨ ν = q) {x x' Δ : ℝ}
    (hx : x + Δ ≤ x') {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) {b : ℝ} (hAb : A ⊆ Ici b) (hBb : B ⊆ Iic b) (hΔ : 0 ≤ Δ) :
    rowLaw unitCoeff ν g x A * rowLaw unitCoeff ν g x' B ≤
      ∫⁻ v in B, ENNReal.ofReal (Real.exp (-Δ * (b - v))) ∂rowLaw unitCoeff ν g x := by sorry
-- N294, l. 13223
/-- **l. 13230**: the rows increase in stochastic order -/
theorem IsDualPair.rowLaw_mono (h : IsDualPair unitCoeff q ν f g) (hν : HasGaussianMoment ν.meas ∨ ν = q) {x x' : ℝ} (hx : x ≤ x')
    {D : Set ℝ} (hD : IsUpperSet D) (hDm : MeasurableSet D) : rowLaw unitCoeff ν g x D ≤ rowLaw unitCoeff ν g x' D := by sorry
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N296, l. 13246
/-- **(sc:halfmass)** -/
theorem exists_halfmass : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {m : ℝ} {q P : PTwo ℝ} {f g : ℝ → ℝ}, 0 < m → IsStronglyLogConcave m P →
    IsDualPair unitCoeff q P f g → ∀ x, c₀ ≤ (rowLaw unitCoeff P g x).real (Iic (condMean unitCoeff q P x)) ∧
      c₀ ≤ (rowLaw unitCoeff P g x).real (Ici (condMean unitCoeff q P x)) := by sorry
/-- `σ(x)`, the standard deviation of the row at `x`, by its variance `B'(x)` -/
def rowSd (q ν : PTwo ℝ) (x : ℝ) : ℝ := √(deriv (condMean unitCoeff q ν) x)
-- N297, l. 13249
theorem IsDualPair.rowSd_eq (h : IsDualPair unitCoeff q ν f g) (hν : HasGaussianMoment ν.meas ∨ ν = q) (x : ℝ) :
    rowSd q ν x = √(variance id (rowLaw unitCoeff ν g x)) := by sorry
-- N297, l. 13249
/-- **l. 13248 and (sc:secant)**: `B' = σ²`, the bound on `(1/σ)'` and the lower bound for increments of `B` -/
theorem exists_secant : ∃ C : ℝ, 0 < C ∧ ∀ {m : ℝ} {q P : PTwo ℝ}, 0 < m → IsStronglyLogConcave m P →
    (∀ x, 0 < rowSd q P x ∧ HasDerivAt (condMean unitCoeff q P) (rowSd q P x ^ 2) x) ∧
    (∀ x, ∃ D, HasDerivAt (fun x => (rowSd q P x)⁻¹) D x ∧ |D| ≤ C) ∧
    (∀ x z, |(rowSd q P z)⁻¹ - (rowSd q P x)⁻¹| ≤ C * |z - x|) ∧
    ∀ x z, rowSd q P x ^ 2 * |z - x| / (1 + C * rowSd q P x * |z - x|) ≤ |condMean unitCoeff q P z - condMean unitCoeff q P x| := by sorry
end SGF
section
open scoped ContDiff
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- Lemma B.1, l. 13286–13299
theorem cross_mean_bound : ∃ c₀ > 0, ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsRankTarget U p →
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
end SGF
end
namespace SGF
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the open interval between two extended reals -/
def cell (a b : EReal) : Set ℝ := {y : ℝ | a < y ∧ (y : EReal) < b}
section
variable {q P : PTwo ℝ} {f g : ℝ → ℝ}
-- N295, l. 13220–13234; N294, l. 13223; N295, l. 13236
/-- **(sc:swap)**, the inequality for `x' ≥ x + Δ` and all pairs `u ≥ v` -/
theorem IsDualPair.swap_le (h : IsDualPair unitCoeff q P f g) (hP : HasGaussianMoment P.meas ∨ P = q) {x x' Δ : ℝ} (hx : x + Δ ≤ x')
    {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) (h0 : ∀ u v, u < v → F (u, v) = 0) :
    ∫⁻ u, ∫⁻ v, F (u, v) ∂rowLaw unitCoeff P g x' ∂rowLaw unitCoeff P g x ≤
      ∫⁻ u, ∫⁻ v, F (u, v) * ENNReal.ofReal (Real.exp (-Δ * (u - v))) ∂rowLaw unitCoeff P g x ∂rowLaw unitCoeff P g x' := by sorry
-- N295, l. 13220–13234; N294, l. 13223; N295, l. 13236
/-- **l. 13227–13234**: the density of `λ_{x'}` relative to `λ_x` is proportional to `e^{(x'-x)u}`, and the formula which gives
the stochastic order of the rows -/
theorem IsDualPair.row_tilt (h : IsDualPair unitCoeff q P f g) (hP : HasGaussianMoment P.meas ∨ P = q) {x x' : ℝ} (hx : x < x') :
    ∃ Z : ℝ, 0 < Z ∧
      let ρ : ℝ → ℝ := fun u => Real.exp ((x' - x) * u) / Z
      rowLaw unitCoeff P g x' = (rowLaw unitCoeff P g x).withDensity (fun u => ENNReal.ofReal (ρ u)) ∧
      ∀ t : ℝ, (rowLaw unitCoeff P g x').real (Ici t) - (rowLaw unitCoeff P g x).real (Ici t) =
          ∫ u in Ici t, (∫ v in Iio t, (ρ u - ρ v) ∂rowLaw unitCoeff P g x) ∂rowLaw unitCoeff P g x ∧
        0 ≤ ∫ u in Ici t, (∫ v in Iio t, (ρ u - ρ v) ∂rowLaw unitCoeff P g x) ∂rowLaw unitCoeff P g x := by sorry
end
end SGF
section
open scoped ContDiff
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- Remark 6.3, l. 8532–8571
theorem gaussian_target_iteration (ε : Coeff) {b : ℝ≥0} (hb : 0 < b) {γ p : PTwo ℝ}
    (hγ : γ.meas = gaussianReal 0 1) (hp : p.meas = gaussianReal 0 (b ^ 2)) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    let c (w : ℝ) : ℝ := (√(ε.1 ^ 2 + 4 * w ^ 2) - ε.1) / 2
    ∃ s : ℕ → ℝ≥0, s 0 = 1 ∧ (∀ k, 0 < s k) ∧
      (∀ k, (iterate ε p (fun _ => h) γ k).meas = gaussianReal 0 (s k ^ 2)) ∧
      (∀ k, (s (k + 1) : ℝ) = s k + h / s k * (c (s k * b) - c (s k ^ 2))) ∧
      (Monotone s ∨ Antitone s) ∧ (∀ k, dist (iterate ε p (fun _ => h) γ k) p = |(s k : ℝ) - b|) ∧
      Tendsto (iterate ε p (fun _ => h) γ) atTop (𝓝 p) := by sorry
end
-- N263, N264, N277, l. 12185–12213, 12653, 12741; N263, l. 12190; N264, l. 12211
/-- **lines 12185–12200, (sc:mills)**: the slope against the distance from the mode, and the tail integrals of `p^α`, with
constants that depend on `j` and `α` only; both tails -/
theorem mills (j : ℕ) {α : ℝ} (hα : 0 < α) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsRankTarget U p →
    ∃ m : ℝ, deriv U m = 0 ∧ (∀ y, 1 / 2 * |y - m| ≤ |deriv U y| ∧ |deriv U y| ≤ 2 * |y - m|) ∧
      (∀ y ≥ m + 1, c * (lineDensity U y ^ α / deriv U y ^ (j + 1)) ≤ ∫ z in Ioi y, (z - y) ^ j * lineDensity U z ^ α ∧
        ∫ z in Ioi y, (z - y) ^ j * lineDensity U z ^ α ≤ C * (lineDensity U y ^ α / deriv U y ^ (j + 1))) ∧
      ∀ y ≤ m - 1, c * (lineDensity U y ^ α / |deriv U y| ^ (j + 1)) ≤
          ∫ z in Iio y, (y - z) ^ j * lineDensity U z ^ α ∧
        ∫ z in Iio y, (y - z) ^ j * lineDensity U z ^ α ≤ C * (lineDensity U y ^ α / |deriv U y| ^ (j + 1)) := by sorry
-- N263, N264, N277, l. 12185–12213, 12653, 12741; N263, l. 12190; N264, l. 12211
/-- **lines 12200–12209**: the orders of the mass, of `log(1/s)` and of the density at the rank `s ↓ 0` and at `1 - s`, and
the bounds of the density at the ranks of a compact interval, all uniform over the targets -/
theorem quantile_orders : (∃ s₀ c C : ℝ, 0 < s₀ ∧ s₀ < 1 / 2 ∧ 0 < c ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsRankTarget U p →
      ∀ s, 0 < s → s < s₀ → ∀ x, x = p.meas.quantile s ∨ x = p.meas.quantile (1 - s) →
        c * (lineDensity U x / |deriv U x|) ≤ s ∧ s ≤ C * (lineDensity U x / |deriv U x|) ∧
        c * |deriv U x| ^ 2 ≤ Real.log (1 / s) ∧ Real.log (1 / s) ≤ C * |deriv U x| ^ 2 ∧
        c * (s * √(Real.log (1 / s))) ≤ lineDensity U x ∧ lineDensity U x ≤ C * (s * √(Real.log (1 / s)))) ∧
    ∀ s₀, 0 < s₀ → s₀ < 1 / 2 → ∃ c C : ℝ, 0 < c ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsRankTarget U p →
      ∀ s ∈ Icc s₀ (1 - s₀), c ≤ lineDensity U (p.meas.quantile s) ∧ lineDensity U (p.meas.quantile s) ≤ C := by sorry
-- N263, N264, N277, l. 12185–12213, 12653, 12741; N263, l. 12190; N264, l. 12211
/-- **lines 12210–12213, (sc:gausslip)**: `Y'(s) = 1/(τ p(X_p(s)))`, and the derivatives of `X_G = τ⁻¹ X_γ` and of `Y` are
comparable at every rank, uniformly over the targets and over `τ` -/
theorem quantile_derivatives : ∃ c C : ℝ, 0 < c ∧ ∀ (U : ℝ → ℝ) (p P γ : PTwo ℝ) (τ : ℝ), IsRankTarget U p → 0 < τ →
    IsRescaled τ p P → γ.meas = gaussianReal 0 1 → ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun u => P.meas.quantile u) (τ * lineDensity U (p.meas.quantile s))⁻¹ s ∧
      ∃ a : ℝ, HasDerivAt (fun u => τ⁻¹ * γ.meas.quantile u) a s ∧
        c * (τ * lineDensity U (p.meas.quantile s))⁻¹ ≤ a ∧ a ≤ C * (τ * lineDensity U (p.meas.quantile s))⁻¹ := by sorry
-- N263, N264, N277, l. 12185–12213, 12653, 12741
/-- **line 12741**: the distance of the mean of a tail from its endpoint -/
theorem tail_mean_orders : ∃ c C : ℝ, 0 < c ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsRankTarget U p → ∃ m : ℝ, deriv U m = 0 ∧
    (∀ y ≥ m + 1, c / deriv U y ≤ cellMean p.meas y ⊤ - y ∧ cellMean p.meas y ⊤ - y ≤ C / deriv U y) ∧
    ∀ y ≤ m - 1, c / |deriv U y| ≤ y - cellMean p.meas ⊥ y ∧ y - cellMean p.meas ⊥ y ≤ C / |deriv U y| := by sorry
-- N263, N264, N277, l. 12185–12213, 12653, 12741; N277, l. 12645
/-- **lines 12650–12658**, used again in lines 13181–13184: the derivative of the mean of a translated cell is
`1 - Cov(Z,U'(Z))`, where `Z` has law `p` conditioned on the cell, and the covariance is positive -/
theorem translation_derivative {p : PTwo ℝ} {U : ℝ → ℝ} (hp : IsRankTarget U p) {a b : EReal} (hab : a < b) :
    HasDerivAt (fun t : ℝ => cellMean p.meas (a + t) (b + t))
      (1 - cov[fun y => y, deriv U; ProbabilityTheory.cond p.meas (cell a b)]) 0 ∧
    0 < cov[fun y => y, deriv U; ProbabilityTheory.cond p.meas (cell a b)] := by sorry
end SGF
end
namespace SGF
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N262, l. 12178
/-- the self displacement `B(x) = x - S(x)` -/
def selfDisp (q : PTwo ℝ) (x : ℝ) : ℝ := x - condMean unitCoeff q q x
-- N269, l. 12353
/-- **(sc:exacttail)**: the Gaussian tail of the self displacement, for every law on the line with a second moment -/
theorem exact_tail : ∃ C : ℝ, 0 < C ∧ ∀ (q : PTwo ℝ) (t : ℝ), 0 ≤ t → q.meas.real {x | t ≤ |selfDisp q x|} ≤ C * Real.exp (-t ^ 2) := by sorry
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N298, l. 13401
/-- `s` is a rank of `x`: `Φ_q(x-) ≤ s ≤ Φ_q(x)` -/
def IsRank (q : Measure ℝ) (x s : ℝ) : Prop := q.real (Iio x) ≤ s ∧ s ≤ q.real (Iic x)
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N261, l. 12166
/-- `H(x) = (1-h) x + h 𝖢(x)`, with `𝖢 = B_{q,ν}` -/
def mapH (q ν : PTwo ℝ) (h x : ℝ) : ℝ := (1 - h) * x + h * condMean unitCoeff q ν x
-- N261, l. 12166
/-- `T(x) = H(x) + h B(x)`, the map of the update -/
def mapT (q ν : PTwo ℝ) (h x : ℝ) : ℝ := mapH q ν h x + h * selfDisp q x
-- N260, N261, l. 12138–12183, 13425–13453; N260, l. 12138; N261, l. 12166
/-- line 12166: `q_{j+1} = T_# q` -/
theorem step_eq_map (q ν : PTwo ℝ) (h : ℝ) : (step unitCoeff ν h q).meas = q.meas.map (mapT q ν h) := by sorry
-- N260, N261, l. 12138–12183, 13425–13453; N260, l. 12138; N261, l. 12166
/-- **(sc:rescaledT)**, lines 12165–12171 -/
theorem rescaled_map (q ν : PTwo ℝ) (h : ℝ) :
    (step unitCoeff ν h q).meas = q.meas.map (mapT q ν h) ∧
    (HasGaussianMoment ν.meas → h ∈ Icc (0 : ℝ) 1 → Monotone (mapH q ν h) ∧ (h < 1 → StrictMono (mapH q ν h)) ∧
      ((∀ y, ν.meas ≠ Measure.dirac y) → StrictMono (mapH q ν h))) := by sorry
namespace RankData
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the laws at the times `j` for a constant step -/
def orbit (ν q₀ : PTwo ℝ) (h : ℝ) (j : ℕ) : PTwo ℝ := iterate unitCoeff ν (fun _ => h) q₀ j
/-- the upper average `(1-s)⁻¹ ∫_s^1 f`, l. 14224 -/
def upAvg (f : ℝ → ℝ) (s : ℝ) : ℝ := (1 - s)⁻¹ * ∫ t in s..1, f t
end RankData
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the output law `q⁺ = T_# q` -/
def out (q ν : PTwo ℝ) (h : ℝ) : Measure ℝ := (step unitCoeff ν h q).meas
-- N320, l. 14045
/-- **lines 14040–14048, (sc:span)** -/
theorem span (q ν : PTwo ℝ) (hν : HasGaussianMoment ν.meas) (_hq : HasGaussianMoment q.meas) {h x a b : ℝ} (hab : a ≤ b)
    (hT : ∀ z, (x ≤ z → (z - x) / 2 ≤ mapT q ν h z - mapT q ν h x) ∧ (z ≤ x → (x - z) / 2 ≤ mapT q ν h x - mapT q ν h z)) :
    ∃ l r : ℝ, l ≤ r ∧ mapT q ν h l ∈ Icc a b ∧ mapT q ν h r ∈ Icc a b ∧ (∀ z < l, mapT q ν h z < a) ∧ (∀ z, r < z → b < mapT q ν h z) ∧
      q.meas.real (Iio l) ≤ (out q ν h).real (Iio a) ∧ (out q ν h).real (Iic b) ≤ q.meas.real (Iic r) := by sorry
namespace RankData
-- N346, l. 14732; N360, l. 15148
/-- **l. 15149–15157**: if the positions outside the branch map to the correct sides of `I`, the ranks of `I_k` for `q_k` are those of `I` for `q_{k+1}`. For every
law and every continuous map -/
theorem inverse_ranks (q ν : PTwo ℝ) (hν : HasGaussianMoment ν.meas) {h a b a' b' x₁ x₂ : ℝ} (h1 : x₁ < a') (h2 : a' ≤ b') (h3 : b' < x₂)
    (hm : StrictMonoOn (mapT q ν h) (Icc x₁ x₂)) (ha : mapT q ν h a' = a) (hb : mapT q ν h b' = b)
    (hl : ∀ y ≤ x₁, mapT q ν h y < a) (hr : ∀ y, x₂ ≤ y → b < mapT q ν h y) :
    q.meas.real (Iio a') = (out q ν h).real (Iio a) ∧ q.meas.real (Ioi b') = (out q ν h).real (Ioi b) ∧
      mapT q ν h ⁻¹' Icc a b = Icc a' b' := by sorry
end RankData
end SGF
namespace SGF.QuantileText
open SGF.RankData
-- N328, l. 14221; N329, l. 14225
/-- **l. 14229–14236**: the integral of `W` over an event of probability `1 - s` is at most the integral of its quantile function over the top ranks -/
theorem event_average {Ω : Type} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] {W : Ω → ℝ} (hW : Integrable W Pr)
    {E : Set Ω} (hE : MeasurableSet E) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hP : Pr.real E = 1 - s) :
    ∫ w in E, W w ∂Pr ≤ (1 - s) * (Pr.map W).quantile s + ∫ w, max (W w - (Pr.map W).quantile s) 0 ∂Pr ∧
    (1 - s) * (Pr.map W).quantile s + ∫ w, max (W w - (Pr.map W).quantile s) 0 ∂Pr = ∫ t in s..1, (Pr.map W).quantile t := by sorry
-- N328, l. 14221; N329, l. 14225
/-- **l. 14237–14244**: the second marginal condition for the cross mean of a random label -/
theorem cross_event {Ω : Type} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] (q ν : PTwo ℝ) (hν : HasGaussianMoment ν.meas) {Z : Ω → ℝ}
    (hZ : HasLaw Z q.meas Pr) {E : Set Ω} (hE : MeasurableSet E) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hP : Pr.real E = 1 - s) :
    ∫ w in E, condMean unitCoeff q ν (Z w) ∂Pr ≤ ∫ t in s..1, ν.meas.quantile t := by sorry
-- N328, l. 14221; N329, l. 14225
/-- **l. 14245–14249**: the self term, from (sc:exacttail) -/
theorem self_event : ∃ C : ℝ, 1 ≤ C ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] (q : PTwo ℝ) (Z : Ω → ℝ),
    HasLaw Z q.meas Pr → ∀ E : Set Ω, MeasurableSet E → ∀ s ∈ Ioo (0 : ℝ) 1, Pr.real E = 1 - s →
      ∫ w in E, |selfDisp q (Z w)| ∂Pr ≤ C * ((1 - s) * √(Real.log (C / (1 - s)))) := by sorry
-- N328, l. 14221; N329, l. 14225
/-- **l. 14224–14228 and 14250–14257, (sc:globalupper)**: at every rank and time, for every initial law, every target law with a Gaussian moment and every step in
`[0,1]`; admissibility is not used. The constant is absolute -/
theorem global_upper : ∃ C : ℝ, 1 ≤ C ∧ ∀ (q₀ ν : PTwo ℝ), HasGaussianMoment ν.meas → ∀ h ∈ Icc (0 : ℝ) 1, ∀ (j : ℕ), ∀ s ∈ Ioo (0 : ℝ) 1,
    (orbit ν q₀ h j).meas.quantile s ≤ (1 - h) ^ j * upAvg q₀.meas.quantile s + (1 - (1 - h) ^ j) * upAvg ν.meas.quantile s +
      C * √(Real.log (C / (1 - s))) := by sorry
end SGF.QuantileText
namespace SGF.StepText
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- Lebesgue measure on the ranks `(0,1)` -/
def ranks : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
/-- `‖B_{q,ν}(X_q) - X_p‖` in `L²(0,1)`, l. 1892 and 8446 -/
def rankError (ε : Coeff) (p q ν : PTwo ℝ) : ℝ≥0∞ := eLpNorm (fun u => condMean ε q ν (q.meas.quantile u) - p.meas.quantile u) 2 ranks
/-- the unregularized iteration of l. 1857 and 8437 -/
def IsPath (γ p : PTwo ℝ) (h : ℝ) (Qbar : ℕ → PTwo ℝ) : Prop := ∀ k, (Qbar k).meas = quantileMix ((1 - h) ^ k) γ p
-- N166, l. 8418
/-- **l. 8418–8427**: the variance of the target -/
theorem target_variance {U : ℝ → ℝ} (hU : ContDiff ℝ 2 U) (h1 : HessianGE (1 / 2) U) (h2 : HessianLE 2 U) {p : PTwo ℝ} (hp : HasPotential p U)
    (hc : ∫ y, y ∂p.meas = 0) :
    let W : ℝ := (∫ z, (z.1 - z.2) * (deriv U z.1 - deriv U z.2) ∂(p.meas.prod p.meas)) / 2
    totalVar p / 2 ≤ W ∧ W ≤ 2 * totalVar p ∧ W = ∫ y, y * deriv U y ∂p.meas ∧ W = 1 ∧ 1 / 2 ≤ totalVar p ∧ totalVar p ≤ 2 := by sorry
-- N167, l. 8437
/-- **l. 609–614, 1857–1862 and 8429–8440, (sc:unreg)**: the quantiles of the unregularized iteration, and the iteration through the optimal maps `T` from `Q̄_k` to `p` -/
theorem unregularized_iteration {γ p : PTwo ℝ} (hγ : γ.meas = gaussianReal 0 1) (hp : p ∈ targetClass 2 (1 / 2) 2) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    {Qbar : ℕ → PTwo ℝ} (hQ : IsPath γ p h Qbar) :
    Qbar 0 = γ ∧ ∀ k : ℕ, (∀ u ∈ Ioo (0 : ℝ) 1,
        (Qbar k).meas.quantile u = (1 - h) ^ k * γ.meas.quantile u + (1 - (1 - h) ^ k) * p.meas.quantile u ∧
        (Qbar (k + 1)).meas.quantile u = (1 - h) * (Qbar k).meas.quantile u + h * p.meas.quantile u ∧
        (Qbar k).meas.quantile u - p.meas.quantile u = (1 - h) ^ k * (γ.meas.quantile u - p.meas.quantile u)) ∧
      dist (Qbar k) p = (1 - h) ^ k * dist γ p ∧
      let T : ℝ → ℝ := fun x => p.meas.quantile (cdf (Qbar k).meas x)
      (∀ u ∈ Ioo (0 : ℝ) 1, T ((Qbar k).meas.quantile u) = p.meas.quantile u) ∧ (Qbar k).meas.map T = p.meas ∧
        dist (Qbar k) p ^ 2 = ∫ x, (x - T x) ^ 2 ∂(Qbar k).meas ∧ (Qbar (k + 1)).meas = (Qbar k).meas.map fun x => x + h * (T x - x) := by sorry
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- N169, l. 8460
/-- **l. 8460–8471, 5925–5929, 8748–8751**: at each fixed iteration the positions and both conditional means at the positions depend continuously on the
coefficient, the steps and both samples -/
theorem particles_continuous {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (N M : ℕ) [NeZero N] [NeZero M] (k : ℕ) :
    let X : Coeff × (ℕ → ℝ) × (Fin N → V) × (Fin M → V) → Fin N → V := fun z => particles z.1 (empirical z.2.2.2) z.2.1 z.2.2.1 k
    Continuous X ∧ ∀ i, Continuous (fun z => condMean z.1 (empirical (X z)) (empirical z.2.2.2) (X z i)) ∧
      Continuous fun z => condMean z.1 (empirical (X z)) (empirical (X z)) (X z i) := by sorry
-- N169, l. 8460; N171, l. 8744
/-- **l. 8460–8471 and 8748–8751**: the rank error is continuous in the step and the samples; the suprema over all steps and iterations are suprema over rational steps,
and the events of Theorem 2.10 and of Section 7.1 are measurable sets of samples -/
theorem suprema_measurable (ε : Coeff) (p : PTwo ℝ) (N M : ℕ) [NeZero N] [NeZero M] :
    let F : ℕ → ℝ × (Fin N → ℝ) × (Fin M → ℝ) → ℝ≥0∞ := fun k z => rankError ε p (iterate ε (empirical z.2.2) (fun _ => z.1) (empirical z.2.1) k) (empirical z.2.2)
    (∀ k, Continuous (F k)) ∧
    (∀ x y, ⨆ (h : ℝ) (_ : 0 < h ∧ h ≤ 1) (k : ℕ), F k (h, x, y) = ⨆ (h : ℚ) (_ : 0 < h ∧ h ≤ 1) (k : ℕ), F k ((h : ℝ), x, y)) ∧
    (Measurable fun s : (Fin N → ℝ) × (Fin M → ℝ) => ⨆ (h : ℝ) (_ : 0 < h ∧ h ≤ 1) (k : ℕ), F k (h, s)) ∧
    ∀ (d : ℕ) (φ : E d → ℝ), Continuous φ → (∃ K, ∀ x, |φ x| ≤ K) → ∀ (p' : PTwo (E d)) (h₀ c : ℝ), MeasurableSet
      {s : (Fin N → E d) × (Fin M → E d) | ∀ h : ℕ → ℝ, (∀ j, 0 < h j ∧ h j ≤ h₀) → ∀ k, c ≤ gap φ (iterate ε (empirical s.2) h (empirical s.1) k) p'} := by sorry
end
end SGF.StepText
namespace SGF.IterationText
-- N258, l. 12072
/-- **l. 12061 and l. 12263**: `p(y) ≤ C e^{-c y²}` with constants that do not depend on the target, and the common Gaussian moment
bound of all targets that l. 12263 uses -/
theorem target_gaussian : ∃ c C : ℝ, 0 < c ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsRankTarget U p →
    (∀ y, lineDensity U y ≤ C * Real.exp (-(c * y ^ 2))) ∧ GaussianMomentLE c C p.meas := by sorry
-- N258, l. 12072
/-- **l. 12071–12074, (sc:induct), and l. 12079–12080**: one update, and all updates with steps in `[0,1]`. The constant is
absolute: it depends neither on the laws, nor on `ε`, `j`, the steps or the index -/
theorem moment_induction : ∃ C : ℝ, ∀ (ε : Coeff) (q p : PTwo ℝ) (j : ℝ), 2 ≤ j →
    (∀ h ∈ Icc (0 : ℝ) 1, eLpNorm (fun x : ℝ => x) (ENNReal.ofReal j) (step ε p h q).meas ≤
      ENNReal.ofReal (1 - h) * eLpNorm (fun x : ℝ => x) (ENNReal.ofReal j) q.meas +
        ENNReal.ofReal h * (eLpNorm (fun x : ℝ => x) (ENNReal.ofReal j) p.meas + ENNReal.ofReal (C * √(ε.1 * j)))) ∧
    ∀ h : ℕ → ℝ, (∀ k, h k ∈ Icc (0 : ℝ) 1) → ∀ k : ℕ,
      eLpNorm (fun x : ℝ => x) (ENNReal.ofReal j) (iterate ε p h q k).meas ≤
        max (eLpNorm (fun x : ℝ => x) (ENNReal.ofReal j) q.meas)
          (eLpNorm (fun x : ℝ => x) (ENNReal.ofReal j) p.meas + ENNReal.ofReal (C * √(ε.1 * j))) := by sorry
-- N258, l. 12072
/-- **l. 12075–12083**: under a common Gaussian moment bound of the initial law and the target, the moments and the
Gaussian moment of every iterate are bounded uniformly in the step and the index. `C₁` depends on the bound and on an
upper bound `E` of `ε` only -/
theorem gaussian_moment_iterate (a C₀ E : ℝ) (ha : 0 < a) : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (ε : Coeff) (q p : PTwo ℝ), ε.1 ≤ E →
    GaussianMomentLE a C₀ q.meas → GaussianMomentLE a C₀ p.meas → ∀ h : ℕ → ℝ, (∀ k, h k ∈ Icc (0 : ℝ) 1) → ∀ k : ℕ,
      (∀ j : ℝ, 2 ≤ j → eLpNorm (fun x : ℝ => x) (ENNReal.ofReal j) (iterate ε p h q k).meas ≤ ENNReal.ofReal (C₁ * √j)) ∧
      ∀ c : ℝ, 0 < c → 2 * c * C₁ ^ 2 * Real.exp 1 < 1 →
        (Summable fun l : ℕ => (2 * c * C₁ ^ 2 * (l + 1 : ℕ)) ^ (l + 1) / (Nat.factorial (l + 1) : ℝ)) ∧
        GaussianMomentLE c (1 + ∑' l : ℕ, (2 * c * C₁ ^ 2 * (l + 1 : ℕ)) ^ (l + 1) / (Nat.factorial (l + 1) : ℝ))
          (iterate ε p h q k).meas := by sorry
section
variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {ξ : ℕ → Ω → ℝ}
-- N258, l. 12072
/-- **l. 12261–12266**: Chebyshev's inequality for the Gaussian moment of a sample of size `l` -/
theorem sample_moment {c C : ℝ} (hc : 0 < c) (r : PTwo ℝ) (hr : GaussianMomentLE (2 * c) C r.meas) (Ω : Type) [MeasurableSpace Ω]
    (Pr : Measure Ω) [IsProbabilityMeasure Pr] (ξ : ℕ → Ω → ℝ) (hξ : ∀ i, HasLaw (ξ i) r.meas Pr) (hi : iIndepFun ξ Pr)
    (l : ℕ) [NeZero l] :
    Pr {w | 2 * C < ∫ x, Real.exp (c * x ^ 2) ∂(empirical fun i : Fin l => ξ i w).meas} ≤ ENNReal.ofReal (1 / (C * l)) := by sorry
-- N258, l. 12072
/-- **l. 12243–12247**: the Gaussian moments of both samples in rescaled units, the first clause of `sampling_event`. The threshold depends on
`δ` only: not on `τ` or on the target -/
theorem sample_gaussian_moments : ∃ c C : ℝ, 0 < c ∧ ∀ δ > 0, ∃ n₀ : ℕ, ∀ τ : ℝ, 0 < τ → ∀ (U : ℝ → ℝ) (p γ : PTwo ℝ), IsRankTarget U p →
    γ.meas = gaussianReal 0 1 → ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] (ξ ζ : ℕ → Ω → ℝ),
      IsSampling Pr γ p ξ ζ → ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
        Pr {w | ¬ (∫ x, Real.exp (c * τ ^ 2 * x ^ 2) ∂(empirical fun i : Fin N => ξ i w / τ).meas +
          ∫ y, Real.exp (c * τ ^ 2 * y ^ 2) ∂(empirical fun j : Fin M => ζ j w / τ).meas ≤ C)} ≤ ENNReal.ofReal δ := by sorry
end
end SGF.IterationText
namespace SGF
namespace RankData
-- N272, l. 12419
/-- **l. 12406–12410**: the tail of a weighted average of self displacements -/
theorem average_tail : ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] (j : ℕ) (q : Fin j → PTwo ℝ) (Z : Fin j → Ω → ℝ)
    (a : Fin j → ℝ), (∀ i, HasLaw (Z i) (q i).meas Pr) → (∀ i, 0 ≤ a i) → ∑ i, a i = 1 → ∀ v : ℝ, 2 ≤ v →
      Pr.real {w | v ≤ ∑ i, a i * selfDisp (q i) (Z i w)} ≤ C * Real.exp (-v ^ 2) := by sorry
end RankData
end SGF
namespace SGF.EndText
section
open SGF.RankData
-- N361, l. 13034–13041, 15203–15280; N361, l. 15203
/-- **l. 15205–15210**: the choice of the number of cells -/
theorem cell_choice {K₀ τ : ℝ} (hK : 2 ≤ K₀) (hτ : 0 < τ) (h : τ ≤ (2 * K₀ ^ 2)⁻¹) :
    let n := ⌊1 / (K₀ * τ)⌋₊
    K₀ ≤ n ∧ K₀ ≤ 1 / (n * τ) ∧ 1 / (n * τ) ≤ 2 * K₀ := by sorry
end
section
open SGF.RankData SGF.StepText
-- N361, l. 13034–13041, 15203–15280; N361, l. 15203
/-- **l. 15258–15261**: the change of units, `‖B_{q,ν}(X_q) - X_p‖₂ = τ ‖𝖢(X) - Y‖₂` -/
theorem error_scale (ε : Coeff) {τ : ℝ} (hτ : 0 < τ) (hε : ε.1 = τ ^ 2) {p q ν P q' ν' : PTwo ℝ} (hν : HasGaussianMoment ν.meas)
    (hP : P.meas = p.meas.map fun x => x / τ) (hq : q'.meas = q.meas.map fun x => x / τ) (hν' : ν'.meas = ν.meas.map fun x => x / τ) :
    rankError ε p q ν = ENNReal.ofReal τ * rankError unitCoeff P q' ν' := by sorry
-- N361, l. 13034–13041, 15203–15280; N361, l. 15203
/-- **l. 15263–15269**: the only condition on the samples when `τ` is not small. The constant is common to all targets -/
theorem second_moment_event : ∃ C C₄ : ℝ, 0 < C ∧ 0 < C₄ ∧ ∀ p ∈ targetClass (V := ℝ) 2 (1 / 2) 2, ∫ x, x ∂p.meas = 0 →
    ∫ y, y ^ 2 ∂p.meas ≤ C ∧ ∫ y, y ^ 4 ∂p.meas ≤ C₄ ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] (ζ : ℕ → Ω → ℝ), (∀ j, HasLaw (ζ j) p.meas Pr) → iIndepFun ζ Pr →
      ∀ (M : ℕ) [NeZero M], Pr.real {w | 2 * C < ∫ y, y ^ 2 ∂(empirical fun j : Fin M => ζ j w).meas} ≤ (∫ y, y ^ 4 ∂p.meas) / (M * C ^ 2) := by sorry
-- N361, l. 13034–13041, 15203–15280; N361, l. 15203
/-- **l. 15270–15278**: Jensen's inequality, for every regularization, every law `q` and every `ν` -/
theorem error_large (ε : Coeff) (p q ν : PTwo ℝ) :
    rankError ε p q ν ≤ ENNReal.ofReal (√(∫ y, y ^ 2 ∂ν.meas) + √(∫ y, y ^ 2 ∂p.meas)) ∧
    ∀ C K₀ : ℝ, 0 < C → 2 ≤ K₀ → ∫ y, y ^ 2 ∂p.meas ≤ C → ∫ y, y ^ 2 ∂ν.meas ≤ 2 * C → (2 * K₀ ^ 2)⁻¹ < √ε.1 →
      rankError ε p q ν ≤ ENNReal.ofReal ((1 + √2) * √C) ∧ (1 + √2) * √C ≤ 2 * (1 + √2) * √C * K₀ ^ 2 * √ε.1 := by sorry
end
end SGF.EndText
namespace SGF.IterationText
-- N259, l. 12085
/-- **l. 12135–12136**, for every target with a Gaussian moment and full support: the update preserves full support and the absence of atoms; every population iterate from the
standard Gaussian law has both, and a Gaussian moment -/
theorem support_atoms (ε : Coeff) {p : PTwo ℝ} (hm : HasGaussianMoment p.meas) (hs : p.meas.IsOpenPosMeasure) :
    (∀ (q : PTwo ℝ) (h : ℝ), HasGaussianMoment q.meas → h ∈ Icc (0 : ℝ) 1 → q.meas.IsOpenPosMeasure → NoAtoms q.meas →
      (step ε p h q).meas.IsOpenPosMeasure ∧ NoAtoms (step ε p h q).meas) ∧
    ∀ (γ : PTwo ℝ) (h : ℕ → ℝ), γ.meas = gaussianReal 0 1 → (∀ k, h k ∈ Icc (0 : ℝ) 1) → ∀ k : ℕ,
      HasGaussianMoment (iterate ε p h γ k).meas ∧ (iterate ε p h γ k).meas.IsOpenPosMeasure ∧ NoAtoms (iterate ε p h γ k).meas := by sorry
section
variable {U : ℝ → ℝ} {p P : PTwo ℝ}
-- N268, l. 12310
theorem tail_levels : ∃ c C z₀ : ℝ, 0 < c ∧ 0 < z₀ ∧ (∀ (U : ℝ → ℝ) (p P : PTwo ℝ) (τ : ℝ), IsRankTarget U p → 0 < τ →
      IsRescaled τ p P → ∀ z s : ℝ, z₀ ≤ τ * z → 0 ≤ s →
        P.meas.real (Ici (z + s)) ≤ Real.exp (-(c * τ ^ 2 * z * s)) * P.meas.real (Ici z)) ∧
    ∀ ξ₀ : ℝ, 0 < ξ₀ → ξ₀ ≤ 1 → ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ M₀ : ℕ, ∀ (U : ℝ → ℝ) (p P : PTwo ℝ) (τ : ℝ), IsRankTarget U p → 0 < τ →
      IsRescaled τ p P → ∀ M : ℕ, M₀ ≤ M → ∀ bM : ℝ, P.meas.real (Ici bM) = 1 / M →
        c * √(Real.log M) ≤ τ * bM ∧ τ * bM ≤ C * √(Real.log M) ∧
        (M : ℝ) ^ c₁ ≤ M * P.meas.real (Ici ((1 - ξ₀ / 2) * bM)) ∧ M * P.meas.real (Ici ((1 + ξ₀ / 4) * bM)) ≤ (M : ℝ) ^ (-c₁) ∧
        (∀ z : ℝ, z₀ ≤ τ * z → z ≤ bM → ∃ D : ℝ, HasDerivAt (fun u : ℝ => Real.log (P.meas.real (Ici u))) (-D) z ∧
          D = τ * lineDensity U (τ * z) / P.meas.real (Ici z) ∧ D ≤ C * τ ^ 2 * bM) ∧
        ∀ z z' : ℝ, z₀ ≤ τ * z → z ≤ z' → z' ≤ bM → τ * (z' - z) ≤ 1 / (τ * bM) ^ 2 →
          P.meas.real (Ici z) ≤ Real.exp (C / (τ * bM)) * P.meas.real (Ici z') := by sorry
end
-- N268, l. 12310
theorem maximum_probability (P : PTwo ℝ) (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] (Z : ℕ → Ω → ℝ)
    (hZ : ∀ j, HasLaw (Z j) P.meas Pr) (hi : iIndepFun Z Pr) (M : ℕ) [NeZero M] (z : ℝ) :
    Pr {w | ⨆ j : Fin M, Z j w < z} ≤ ENNReal.ofReal (Real.exp (-(M * P.meas.real (Ici z)))) ∧
      Pr {w | z < ⨆ j : Fin M, Z j w} ≤ ENNReal.ofReal (M * P.meas.real (Ici z)) := by sorry
-- N268, l. 12310
theorem excess_moments : ∃ C z₀ : ℝ, 0 < z₀ ∧ ∀ (U : ℝ → ℝ) (p P : PTwo ℝ) (τ : ℝ), IsRankTarget U p → 0 < τ →
    IsRescaled τ p P → ∀ i : ℕ, i = 1 ∨ i = 2 → ∀ z : ℝ, z₀ ≤ τ * z →
      ∫ t, (τ * max (t - z) 0) ^ i ∂P.meas = i * τ ^ i * ∫ s in Ioi (0 : ℝ), s ^ (i - 1) * P.meas.real (Ici (z + s)) ∧
      ∫ t, (τ * max (t - z) 0) ^ i ∂P.meas ≤ C * (τ * z) ^ (-(i : ℤ)) * P.meas.real (Ici z) := by sorry
-- N268, l. 12310
theorem grid_errors : ∃ C z₀ : ℝ, 0 < z₀ ∧ ∀ ξ₀ : ℝ, 0 < ξ₀ → ξ₀ ≤ 1 → ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ M₀ : ℕ, ∀ (U : ℝ → ℝ) (p P : PTwo ℝ)
    (τ : ℝ), IsRankTarget U p → 0 < τ → IsRescaled τ p P → ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω)
      [IsProbabilityMeasure Pr] (Z : ℕ → Ω → ℝ), (∀ j, HasLaw (Z j) P.meas Pr) → iIndepFun Z Pr → ∀ (M : ℕ) [NeZero M],
      ∀ G : Finset ℝ, (∀ z ∈ G, z₀ ≤ τ * z) →
        Pr {w | ∃ z ∈ G, P.meas.real (Ici z) / 4 < |(empirical fun j : Fin M => Z j w).meas.real (Ici z) - P.meas.real (Ici z)| ∨
            P.meas.real (Ici z) / 4 < |∫ t, τ * max (t - z) 0 ∂(empirical fun j : Fin M => Z j w).meas -
              ∫ t, τ * max (t - z) 0 ∂P.meas|} ≤ ENNReal.ofReal (C * ∑ z ∈ G, 1 / (M * P.meas.real (Ici z))) ∧
        ∀ bM A : ℝ, M₀ ≤ M → P.meas.real (Ici bM) = 1 / M → (∀ z ∈ G, z ≤ (1 - ξ₀ / 2) * bM) → (G.card : ℝ) ≤ A * (τ * bM) ^ 3 →
          ∑ z ∈ G, 1 / (M * P.meas.real (Ici z)) ≤ A * (τ * bM) ^ 3 * (M : ℝ) ^ (-c₁) := by sorry
-- N268, l. 12310
theorem sample_tail : ∃ c C z₀ : ℝ, 0 < c ∧ ∀ ξ₀ : ℝ, 0 < ξ₀ → ξ₀ ≤ 1 → ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ δ > 0,
    ∃ n₀ : ℕ, ∀ (U : ℝ → ℝ) (p P : PTwo ℝ), IsRankTarget U p → IsRescaled τ p P →
      ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] (ζ : ℕ → Ω → ℝ),
        (∀ j, HasLaw (ζ j) p.meas Pr) → iIndepFun ζ Pr → ∀ (M : ℕ) [NeZero M], n₀ ≤ M →
          Pr {w | ¬ ((1 / τ ^ 30 ≤ ⨆ j : Fin M, ζ j w / τ) ∧
                (c * √(Real.log M) ≤ τ * ⨆ j : Fin M, ζ j w / τ) ∧ (τ * (⨆ j : Fin M, ζ j w / τ) ≤ C * √(Real.log M)) ∧
                (∀ z : ℝ, z₀ ≤ τ * z → z ≤ (1 - ξ₀) * ⨆ j : Fin M, ζ j w / τ →
                  P.meas.real (Ici z) / 2 ≤ (empirical fun j : Fin M => ζ j w / τ).meas.real (Ici z) ∧
                  (∫ t, max (t - z) 0 ∂(empirical fun j : Fin M => ζ j w / τ).meas) ≤ C * P.meas.real (Ici z) / τ) ∧
                ((⨅ j : Fin M, ζ j w / τ) ≤ -(1 / τ ^ 30)) ∧
                (c * √(Real.log M) ≤ -(τ * ⨅ j : Fin M, ζ j w / τ)) ∧ (-(τ * ⨅ j : Fin M, ζ j w / τ) ≤ C * √(Real.log M)) ∧
                ∀ z : ℝ, z₀ ≤ τ * z → (1 - ξ₀) * (⨅ j : Fin M, ζ j w / τ) ≤ -z →
                  P.meas.real (Iic (-z)) / 2 ≤ (empirical fun j : Fin M => ζ j w / τ).meas.real (Iic (-z)) ∧
                  (∫ t, max (-z - t) 0 ∂(empirical fun j : Fin M => ζ j w / τ).meas) ≤ C * P.meas.real (Iic (-z)) / τ)} ≤
            ENNReal.ofReal δ := by sorry
-- N259, l. 12085; N268, l. 12310
theorem isCompact_gaussianMoment {c : ℝ} (hc : 0 < c) (C : ℝ) :
    IsCompact {q : PTwo ℝ | GaussianMomentLE c C q.meas} := by sorry
-- N259, l. 12085; N268, l. 12310
theorem update_tendsto (ε : Coeff) {q ν : PTwo ℝ} {qi νi : ℕ → PTwo ℝ} {h : ℝ} {hi : ℕ → ℝ} {a C : ℝ} (ha : 0 < a)
    (hq : Tendsto (fun i => (qi i : ProbabilityMeasure ℝ)) atTop (𝓝 q))
    (hν : Tendsto (fun i => (νi i : ProbabilityMeasure ℝ)) atTop (𝓝 ν))
    (hC : ∀ i, GaussianMomentLE a C (qi i).meas ∧ GaussianMomentLE a C (νi i).meas)
    (hh : Tendsto hi atTop (𝓝 h)) (h01 : h ∈ Icc (0 : ℝ) 1) :
    TendstoLocallyUniformly (fun i x => x + hi i * velocity ε (qi i) (νi i) x) (fun x => x + h * velocity ε q ν x) atTop ∧
    (∀ (f : ℝ → ℝ) (K R : ℝ), Continuous f → (∀ x, |f x| ≤ K) → 0 < R → ∀ η > 0, ∀ᶠ i in atTop,
      |∫ x, f x ∂(step ε (νi i) (hi i) (qi i)).meas - ∫ x, f x ∂(step ε ν h q).meas| ≤
        2 * K * q.meas.real {x : ℝ | R ≤ |x|} + η) ∧
    (∃ C₄ : ℝ, ∀ i, ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂(step ε (νi i) (hi i) (qi i)).meas ≤ ENNReal.ofReal C₄) ∧
    Tendsto (fun i => step ε (νi i) (hi i) (qi i)) atTop (𝓝 (step ε ν h q)) := by sorry
-- N266, l. 12250; N268, l. 12310
theorem cross_mean_uniform {c : ℝ} (hc : 0 < c) (C R η : ℝ) (hη : 0 < η) : ∃ δ > 0, ∀ q ν P : PTwo ℝ,
    GaussianMomentLE c C q.meas → GaussianMomentLE c C ν.meas → GaussianMomentLE c C P.meas →
    wassersteinEDist 4 ν.meas P.meas ≤ ENNReal.ofReal δ → ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R,
      |condMean unitCoeff q ν x - condMean unitCoeff q P x| +
        |deriv (condMean unitCoeff q ν) y - deriv (condMean unitCoeff q P) y| ≤ η := by sorry
end SGF.IterationText
namespace SGF
-- N298, l. 13401
/-- **l. 13352–13355**: the essential width of `X_q` on `(u,v)` is `X_q(v-) - X_q(u+)`; the width in `ShortIntervals` is this number -/
theorem width_eq (q : PTwo ℝ) {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    Metric.ediam (q.meas.quantile '' Ioo u v) = ENNReal.ofReal (q.meas.quantile v - q.meas.upperQuantile u) ∧
    q.meas.upperQuantile u ≤ q.meas.quantile v ∧
    Tendsto q.meas.quantile (𝓝[<] v) (𝓝 (q.meas.quantile v)) ∧ Tendsto q.meas.quantile (𝓝[>] u) (𝓝 (q.meas.upperQuantile u)) := by sorry
-- N298, l. 13401
/-- **l. 13358–13363**: the ranks of the positions in `[a,b]` -/
theorem rank_interval_iff (q : PTwo ℝ) {a b u v : ℝ} (hab : a ≤ b) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    (∀ᵐ t, t ∈ Ioo u v → q.meas.quantile t ∈ Icc a b) ↔ q.meas.real (Iio a) ≤ u ∧ v ≤ q.meas.real (Iic b) := by sorry
end SGF
namespace SGF.IterationText
-- N266, l. 12250; N267, l. 12254
theorem grid_rounding (r : PTwo ℝ) (h4 : ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂r.meas < ⊤) (Ω : Type) [MeasurableSpace Ω]
    (Pr : Measure Ω) [IsProbabilityMeasure Pr] (ξ : ℕ → Ω → ℝ) (hξ : ∀ i, HasLaw (ξ i) r.meas Pr) (hi : iIndepFun ξ Pr)
    (A δ : ℝ) (hA : 0 < A) (hδ : 0 < δ) (G : Finset ℝ) (hG : ∀ z ∈ G, |z| ≤ A) (h0 : (0 : ℝ) ∈ G) (π : ℝ → ℝ)
    (hπ : Measurable π) (hπG : ∀ x, π x ∈ G) (hπ1 : ∀ x, |x| ≤ A → |π x - x| ≤ δ) (hπ2 : ∀ x, A < |x| → π x = 0)
    (l : ℕ) [NeZero l] :
    ∫⁻ w, wassersteinEDist 4 (empirical fun i : Fin l => ξ i w).meas ((empirical fun i : Fin l => ξ i w).meas.map π) ^ 4 ∂Pr +
        wassersteinEDist 4 r.meas (r.meas.map π) ^ 4 ≤
      ENNReal.ofReal (2 * δ ^ 4) + 2 * ∫⁻ x in {x : ℝ | A < |x|}, ENNReal.ofReal (x ^ 4) ∂r.meas ∧
    ∫⁻ w, wassersteinEDist 4 ((empirical fun i : Fin l => ξ i w).meas.map π) (r.meas.map π) ^ 4 ∂Pr ≤
      ENNReal.ofReal ((2 * A) ^ 4) * ∑ z ∈ G, ∫⁻ w, ENNReal.ofReal
        |(empirical fun i : Fin l => ξ i w).meas.real (π ⁻¹' {z}) - r.meas.real (π ⁻¹' {z})| ∂Pr ∧
    ENNReal.ofReal ((2 * A) ^ 4) * ∑ z ∈ G, ∫⁻ w, ENNReal.ofReal
        |(empirical fun i : Fin l => ξ i w).meas.real (π ⁻¹' {z}) - r.meas.real (π ⁻¹' {z})| ∂Pr ≤
      ENNReal.ofReal ((2 * A) ^ 4 * G.card / √l) := by sorry
-- N266, l. 12250; N267, l. 12254
theorem sample_wasserstein {c : ℝ} (hc : 0 < c) (C η : ℝ) (hη : 0 < η) : ∃ l₀ : ℕ, ∀ r : PTwo ℝ, GaussianMomentLE c C r.meas →
    ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] (ξ : ℕ → Ω → ℝ),
      (∀ i, HasLaw (ξ i) r.meas Pr) → iIndepFun ξ Pr → ∀ (l : ℕ) [NeZero l], l₀ ≤ l →
        ∫⁻ w, wassersteinEDist 4 (empirical fun i : Fin l => ξ i w).meas r.meas ^ 4 ∂Pr ≤ ENNReal.ofReal η := by sorry
-- N266, l. 12250; N267, l. 12254
theorem quantile_bracket (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hW : wassersteinEDist 4 μ ν ≠ ⊤) {s η : ℝ} (hη : 0 < η) (h1 : 0 < s - η) (h2 : s + η < 1) :
    ν.quantile (s - η) - η ^ (-(1 / 4) : ℝ) * (wassersteinEDist 4 μ ν).toReal ≤ μ.quantile s ∧
      μ.quantile s ≤ ν.quantile (s + η) + η ^ (-(1 / 4) : ℝ) * (wassersteinEDist 4 μ ν).toReal := by sorry
-- N266, l. 12250; N267, l. 12254
theorem sampling_event : ∃ c C c' C' : ℝ, 0 < c ∧ 0 < c' ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ R η κ : ℝ, 0 < η → 0 < κ → ∀ δ > 0,
    ∃ n₀ : ℕ, ∀ (U : ℝ → ℝ) (p P γ Γ : PTwo ℝ), IsRankTarget U p → IsRescaled τ p P → γ.meas = gaussianReal 0 1 →
      IsRescaled τ γ Γ → ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] (ξ ζ : ℕ → Ω → ℝ),
        IsSampling Pr γ p ξ ζ → ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
          Pr {w | ¬ ((∫ x, Real.exp (c * τ ^ 2 * x ^ 2) ∂(empirical fun i : Fin N => ξ i w / τ).meas +
                ∫ y, Real.exp (c * τ ^ 2 * y ^ 2) ∂(empirical fun j : Fin M => ζ j w / τ).meas ≤ C) ∧
              (∀ h : ℕ → ℝ, (∀ k, h k ∈ Icc (0 : ℝ) 1) → ∀ k : ℕ, GaussianMomentLE (c' * τ ^ 2) C'
                (iterate unitCoeff (empirical fun j : Fin M => ζ j w / τ) h (empirical fun i : Fin N => ξ i w / τ) k).meas) ∧
              (∀ q : PTwo ℝ, GaussianMomentLE (c' * τ ^ 2) C' q.meas → ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R,
                |condMean unitCoeff q (empirical fun j : Fin M => ζ j w / τ) x - condMean unitCoeff q P x| +
                  |deriv (condMean unitCoeff q (empirical fun j : Fin M => ζ j w / τ)) y - deriv (condMean unitCoeff q P) y| ≤ η) ∧
              wassersteinEDist 4 (empirical fun i : Fin N => ξ i w / τ).meas Γ.meas +
                wassersteinEDist 4 (empirical fun j : Fin M => ζ j w / τ).meas P.meas +
                ⨆ s ∈ Icc κ (1 - κ), ENNReal.ofReal |(empirical fun i : Fin N => ξ i w / τ).meas.quantile s - Γ.meas.quantile s| ≤
                  ENNReal.ofReal η)} ≤ ENNReal.ofReal δ := by sorry
-- N266, l. 12250; N267, l. 12254
theorem sampling_event_text : ∃ c C c' C' : ℝ, 0 < c ∧ 0 < c' ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ δ > 0,
    ∃ n₀ : ℕ, ∀ (U : ℝ → ℝ) (p P γ Γ : PTwo ℝ), IsRankTarget U p → IsRescaled τ p P → γ.meas = gaussianReal 0 1 →
      IsRescaled τ γ Γ → ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] (ξ ζ : ℕ → Ω → ℝ),
        IsSampling Pr γ p ξ ζ → ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
          Pr {w | ¬ ((∫ x, Real.exp (c * τ ^ 2 * x ^ 2) ∂(empirical fun i : Fin N => ξ i w / τ).meas +
                ∫ y, Real.exp (c * τ ^ 2 * y ^ 2) ∂(empirical fun j : Fin M => ζ j w / τ).meas ≤ C) ∧
              (∀ h : ℕ → ℝ, (∀ k, h k ∈ Icc (0 : ℝ) 1) → ∀ k : ℕ, GaussianMomentLE (c' * τ ^ 2) C'
                (iterate unitCoeff (empirical fun j : Fin M => ζ j w / τ) h (empirical fun i : Fin N => ξ i w / τ) k).meas) ∧
              (∀ q : PTwo ℝ, GaussianMomentLE (c' * τ ^ 2) C' q.meas → ∀ x ∈ Icc (-(1 / τ ^ 10)) (1 / τ ^ 10),
                ∀ y ∈ Icc (-(1 / τ ^ 10)) (1 / τ ^ 10),
                |condMean unitCoeff q (empirical fun j : Fin M => ζ j w / τ) x - condMean unitCoeff q P x| +
                  |deriv (condMean unitCoeff q (empirical fun j : Fin M => ζ j w / τ)) y - deriv (condMean unitCoeff q P) y| ≤
                    Real.exp (-(1 / τ ^ 40))) ∧
              wassersteinEDist 4 (empirical fun i : Fin N => ξ i w / τ).meas Γ.meas +
                wassersteinEDist 4 (empirical fun j : Fin M => ζ j w / τ).meas P.meas +
                ⨆ s ∈ Icc (τ ^ 10) (1 - τ ^ 10), ENNReal.ofReal |(empirical fun i : Fin N => ξ i w / τ).meas.quantile s - Γ.meas.quantile s| ≤
                  ENNReal.ofReal (Real.exp (-(1 / τ ^ 40))))} ≤ ENNReal.ofReal δ := by sorry
end SGF.IterationText
namespace SGF.OrbitLimit
open SGF.RankData
-- N301, l. 13553
/-- a dilation keeps a Gaussian moment, full support and the absence of atoms -/
theorem gm_dilate {c C l : ℝ} (hl : 0 < l) {p P : Measure ℝ} (h : P = p.map fun x => x / l) (hg : GaussianMomentLE c C p) :
    GaussianMomentLE (c * l ^ 2) C P := by sorry
end SGF.OrbitLimit
namespace SGF.SampleText
open SGF.RankData SGF.OrbitLimit
-- N301, l. 13553
/-- **l. 13566–13569**: at fixed `τ` the quantiles of the particles and of the population with the same target and the same step are close on compact rank intervals, for a
bounded number of steps. The tolerance does not depend on the target or on the step -/
theorem orbits_close (τ a C : ℝ) (hτ : 0 < τ) (ha : 0 < a) (J : ℕ) (θ : ℝ) (hθ : 0 < θ) : ∀ ε > 0, ∃ η : ℝ, 0 < η ∧ ∀ (U : ℝ → ℝ) (p P Γ q₀ ν : PTwo ℝ), IsRankTarget U p →
    IsRescaled τ p P → Γ.meas = (gaussianReal 0 1).map (fun x => x / τ) → GaussianMomentLE a C q₀.meas → GaussianMomentLE a C ν.meas →
    wassersteinEDist 4 q₀.meas Γ.meas + wassersteinEDist 4 ν.meas P.meas ≤ ENNReal.ofReal η → ∀ h ∈ Icc (0 : ℝ) 1, ∀ j ≤ J, ∀ s ∈ Icc θ (1 - θ),
      |(orbit ν q₀ h j).meas.quantile s - (orbit P Γ h j).meas.quantile s| ≤ ε ∧ |(orbit ν q₀ h j).meas.upperQuantile s - (orbit P Γ h j).meas.quantile s| ≤ ε := by sorry
-- N301, l. 13553
/-- **l. 13570–13575**: the quantiles of the population iterates are continuous and strictly increasing on compact rank intervals, uniformly in the target and the step -/
theorem population_modulus (τ : ℝ) (hτ : 0 < τ) (J : ℕ) (θ : ℝ) (hθ : 0 < θ) : ∀ ε > 0, ∃ ϑ : ℝ, 0 < ϑ ∧ ∀ (U : ℝ → ℝ) (p P Γ : PTwo ℝ), IsRankTarget U p →
    IsRescaled τ p P → Γ.meas = (gaussianReal 0 1).map (fun x => x / τ) → ∀ h ∈ Icc (0 : ℝ) 1, ∀ j ≤ J, ∀ s ∈ Icc θ (1 - θ), ∀ t ∈ Icc θ (1 - θ), s ≤ t →
      (t - s ≤ ϑ → (orbit P Γ h j).meas.quantile t - (orbit P Γ h j).meas.quantile s ≤ ε) ∧
      (ε ≤ t - s → ϑ ≤ (orbit P Γ h j).meas.quantile t - (orbit P Γ h j).meas.quantile s) := by sorry
end SGF.SampleText
section
open scoped ContDiff
namespace SGF
-- N298, l. 13401
/-- the diameter of the image of `(u,v)` without a null set is the difference of the one-sided limits of the quantile function; the limits are real at inner
ends, and the diameter is infinite if one of them is infinite -/
theorem width_eq_ends (q : PTwo ℝ) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) : ∃ a b : EReal,
    Tendsto (fun t => (q.meas.quantile t : EReal)) (𝓝[>] u) (𝓝 a) ∧ Tendsto (fun t => (q.meas.quantile t : EReal)) (𝓝[<] v) (𝓝 b) ∧
    a ≤ b ∧ a ≠ ⊤ ∧ b ≠ ⊥ ∧
    (∀ N : Set ℝ, volume N = 0 → Metric.ediam (q.meas.quantile '' (Ioo u v \ N)) = (b - a).toENNReal) ∧
    Metric.ediam (q.meas.quantile '' Ioo u v) = (b - a).toENNReal ∧
    (a = ⊥ ∨ b = ⊤ → Metric.ediam (q.meas.quantile '' Ioo u v) = ⊤) ∧
    (0 < u → a = q.meas.upperQuantile u) ∧ (v < 1 → b = q.meas.quantile v) := by sorry
end SGF
end
namespace SGF.StepText
-- N030, l. 1892; N168, l. 8446; N361, l. 15203
/-- **l. 1890–1894 and 8443–8458, (s2:rank) and (sc:row-error)**: the rank estimate at every iterate, for the population and for the particles, with an absolute constant -/
theorem rank_estimate : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ γ p : PTwo ℝ, γ.meas = gaussianReal 0 1 → p ∈ targetClass 2 (1 / 2) 2 → ∫ x, x ∂p.meas = 0 →
    ∀ ε : Coeff, ε.1 ≤ min 1 (totalVar p) →
    (∀ h : ℝ, 0 < h → h ≤ 1 → ∀ k : ℕ, rankError ε p (iterate ε p (fun _ => h) γ k) p ≤ ENNReal.ofReal (C₀ * √ε.1)) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ξ ζ : ℕ → Ω → ℝ), IsSampling P γ p ξ ζ →
      ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
        P {w | ¬ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ k : ℕ, rankError ε p (particleLaw ε (fun _ => h) ξ ζ N M k w) (empirical fun j : Fin M => ζ j w) ≤
          ENNReal.ofReal (C₀ * √ε.1)} ≤ ENNReal.ofReal δ := by sorry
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
-- N300, l. 13487
/-- **l. 13498–13499**: the update is analytic, for every target law with a Gaussian moment. For the conditional means alone this is the `analyticOnNhd_condMean` -/
theorem update_analytic (q ν : PTwo ℝ) (hν : HasGaussianMoment ν.meas) (h : ℝ) : AnalyticOnNhd ℝ (mapT q ν h) univ := by sorry
end SGF.LimitText

end

end
