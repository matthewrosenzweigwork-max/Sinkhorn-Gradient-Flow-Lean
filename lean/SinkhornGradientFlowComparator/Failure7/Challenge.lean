module

public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Stability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry
public import Mathlib
public import TauCeti.Algebra.Module.ZLattice.Dual

/-!
# Lyapunov stability and failure of convergence for the Sinkhorn gradient flow, part 7 of 7

Statements from M. Rosenzweig, *Convergence and nonconvergence of the Wasserstein gradient flow of the Sinkhorn
divergence*, manuscript dated December 26, 2026. Proposition 5.5 is stated again as the result to which this part of
the paper leads: From a periodic cubature and a trigonometric polynomial with prescribed critical points one obtains
non-Gaussian analytic targets, arbitrarily close to a given background density, with strict finite equilibria.

The configuration states 11 steps of the text, the proofs and the appendices (l. 6464 to 6632 of the manuscript), for
example: cutoff factors c_X in the truncation; residual of the truncated self factor; placement of the sites at
critical points by Brouwer; the target p_a; W_2 convergence s_a, p_a -> b_u.

The definitions stand in the order of the library, word for word; the theorems between them occur inside definitions
or are statements of the paper. The comment above a theorem says which result or row of `docs/CORRESPONDENCE.md` it
belongs to, with the lines (l.) of `paper/tex/Sinkhorn_Final_20261227_1219_MST.tex`. Every theorem ends with `sorry`
on purpose (except two that hold by `rfl`): this file only fixes the statements. They are proved in the library
`SinkhornGradientFlow`, which `Solution.lean` imports.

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
/-- positive real analytic density -/
def HasAnalyticDensity (q : Measure V) : Prop :=
  ∃ ρ : V → ℝ, AnalyticOnNhd ℝ ρ univ ∧ (∀ x, 0 < ρ x) ∧ q = volume.withDensity fun x => ENNReal.ofReal (ρ x)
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
open Complex ContinuousMultilinearMap
open scoped Nat
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {Ω : Type} [MeasurableSpace Ω] {M : Measure Ω} {S : Ω → V} {C : Ω → ℂ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- a superposition of plane waves with frequencies `S ω` and amplitudes `C ω` -/
def wave (M : Measure Ω) (S : Ω → V) (C : Ω → ℂ) (y : V) : ℂ := ∫ ω, cexp (I * ⟪S ω, y⟫) * C ω ∂M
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
open Complex
open scoped Nat
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {Ω : Type} [MeasurableSpace Ω] {M : Measure Ω} {S : Ω → V} {C C' : Ω → ℂ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the real part of a superposition of plane waves -/
def rwave (M : Measure Ω) (S : Ω → V) (C : Ω → ℂ) (y : V) : ℝ := (wave M S C y).re
end SGF
end
section
open Complex
open scoped Nat Real
namespace SGF
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {I : Type} [Fintype I]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the frequency `(2π/T) m` -/
def freqOf (T : ℝ) (m : V) : V := (2 * π / T) • m
/-- the Fourier coefficient of the array with shares `q` at the nodes `z` -/
def coef (q : I → ℝ) (z : I → V) (k : V) : ℂ := ∑ i, (q i : ℂ) * cexp (-(Complex.I * ⟪k, z i⟫))
variable (𝓛 : Submodule ℤ V)
/-- the frequencies of the array times `u`, indexed by a dual lattice vector and a frequency of `u` -/
def arrayFreq (T : ℝ) (p : ZLattice.dual 𝓛 × V) : V := freqOf T (p.1 : V) + p.2
/-- the amplitudes of the array times `u` -/
def arrayAmp (T : ℝ) (q : I → ℝ) (z : I → V) (θ : V → ℂ) (p : ZLattice.dual 𝓛 × V) : ℂ :=
  coef q z (freqOf T (p.1 : V)) * θ p.2
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the frequencies of the array up to `ρ` -/
def level (𝓛 : Submodule ℤ V) (T ρ : ℝ) : Set (ZLattice.dual 𝓛) := {m | ‖freqOf T (m : V)‖ ≤ ρ}
/-- keep only the amplitudes with first index in `A` -/
def bandCut {Γ : Type} (A : Set Γ) (C : Γ × V → ℂ) : Γ × V → ℂ := (Prod.fst ⁻¹' A).indicator C
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℤ 𝓛) {N : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the lattice points of the cell `{∑ s_j b_j : -n ≤ s_j < n}` -/
def cellPt (n : ℕ) (k : κ → Fin (2 * n)) : 𝓛 := ∑ j, ((k j : ℤ) - n) • b j
/-- the shares of the nodes in the cell -/
def nodeShare (n : ℕ) (om : Fin N → ℝ) (p : Fin N × (κ → Fin (2 * n))) : ℝ := om p.1 / (2 * n : ℕ) ^ Fintype.card κ
/-- the nodes in the cell, moved by `X` -/
def nodePos (n : ℕ) (a : ℝ) (w : Fin N → V) (X : Fin N × 𝓛 → V) (p : Fin N × (κ → Fin (2 * n))) : V :=
  a • (w p.1 + (cellPt b n p.2 : V)) + X (p.1, cellPt b n p.2)
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {I : Type} [Fintype I] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (𝓛 : Submodule ℤ V)
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `u` times the frequencies in `A` of the array -/
def bandU (ν : Measure V) (T : ℝ) (q : I → ℝ) (z : I → V) (θ : V → ℂ) (A : Set (ZLattice.dual 𝓛)) : V → ℝ :=
  rwave (Measure.count.prod ν) (arrayFreq 𝓛 T) (bandCut A (arrayAmp 𝓛 T q z θ))
/-- the Gaussian convolution of `bandU` -/
def bandH (ν : Measure V) (T : ℝ) (q : I → ℝ) (z : I → V) (θ : V → ℂ) (A : Set (ZLattice.dual 𝓛)) : V → ℝ :=
  rwave (Measure.count.prod ν) (arrayFreq 𝓛 T)
    (fun p => bandCut A (arrayAmp 𝓛 T q z θ) p * gauss (arrayFreq 𝓛 T p))
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- one frequency of the correction -/
def corrAmp (T : ℝ) (q : I → ℝ) (z : I → V) (θ : V → ℂ) (A : Set (ZLattice.dual 𝓛)) (c : ℂ) (b : V)
    (p : ZLattice.dual 𝓛 × V) : ℂ :=
  c * (bandCut A (arrayAmp 𝓛 T q z θ) p * ((gauss (arrayFreq 𝓛 T p) / gauss (arrayFreq 𝓛 T p + b) : ℝ) : ℂ))
/-- the inverse Gaussian convolution of `Q · bandH A` for `Q(y) = ∑ c_l e^{i B_l·y}` -/
def bandCorr (ν : Measure V) (T : ℝ) (q : I → ℝ) (z : I → V) (θ : V → ℂ) (A : Set (ZLattice.dual 𝓛)) (F : Finset V)
    (c : V → ℂ) (B : V → V) (w : V) : ℝ :=
  ∑ l ∈ F, rwave (Measure.count.prod ν) (fun p => arrayFreq 𝓛 T p + B l) (corrAmp 𝓛 T q z θ A (c l) (B l)) w
end
end SGF
end
section
open scoped Nat Real
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℤ 𝓛) {N : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
open Classical in
/-- the retained sites: the indices `(i, λ)` in the cell with `|a (w_i + λ)| ≤ R` -/
def retained (n : ℕ) (a R : ℝ) (w : Fin N → V) : Finset (Fin N × 𝓛) :=
  (Finset.univ.image fun p : Fin N × (κ → Fin (2 * n)) => (p.1, cellPt b n p.2)).filter
    fun j => ‖a • (w j.1 + (j.2 : V))‖ ≤ R
/-- the position of a site with motion `X` -/
def nodeSite (a : ℝ) (w : Fin N → V) (X : Fin N × 𝓛 → V) (j : Fin N × 𝓛) : V := a • (w j.1 + (j.2 : V)) + X j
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
/-- the mass of a site with cubature weight `t` at scale `a` -/
def siteMass (𝓛 : Submodule ℤ V) (a t : ℝ) : ℝ := latticeMass 𝓛 a * t
end
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- half the number of lattice cells per direction at scale `a` -/
def cellSize (Cn B₀ a : ℝ) : ℕ := ⌈Cn * (B₀ / a / a + 1)⌉₊
/-- the period of the array -/
def period (Cn B₀ a : ℝ) : ℝ := 2 * (cellSize Cn B₀ a : ℝ) * a
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {𝓛 : Submodule ℤ V} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛]
variable {κ : Type} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℤ 𝓛) {N : ℕ} {ι : Type*} {a : ι → ℝ} {Cn B₀ : ℝ} {ν : Measure V} [IsFiniteMeasure ν] {θ : V → ℂ} {u : V → ℝ} {om : Fin N → ℝ} {w' : ι → Fin N → V} {X : ι → Fin N × 𝓛 → V}
/-- the band-limited factor of the array, before the Gaussian convolution -/
def famU (ν : Measure V) (θ : V → ℂ) (Cn B₀ : ℝ) (om : Fin N → ℝ) (ϑ a : ℝ) (w' : Fin N → V) (X : Fin N × 𝓛 → V) :
    V → ℝ :=
  bandU 𝓛 ν (period Cn B₀ a) (nodeShare (κ := κ) (cellSize Cn B₀ a) om) (nodePos b (cellSize Cn B₀ a) a w' X) θ
    (level 𝓛 (period Cn B₀ a) (ϑ / a))
/-- the band-limited factor of the array, after the Gaussian convolution -/
def famH (ν : Measure V) (θ : V → ℂ) (Cn B₀ : ℝ) (om : Fin N → ℝ) (ϑ a : ℝ) (w' : Fin N → V) (X : Fin N × 𝓛 → V) :
    V → ℝ :=
  bandH 𝓛 ν (period Cn B₀ a) (nodeShare (κ := κ) (cellSize Cn B₀ a) om) (nodePos b (cellSize Cn B₀ a) a w' X) θ
    (level 𝓛 (period Cn B₀ a) (ϑ / a))
/-- the heat integral of the retained sites with radius `B₀ / a` -/
def famρ (Cn B₀ : ℝ) (om : Fin N → ℝ) (u : V → ℝ) (a : ℝ) (w' : Fin N → V) (X : Fin N × 𝓛 → V) : V → ℝ :=
  siteSum (retained b (cellSize Cn B₀ a) a (B₀ / a) w') (fun i => siteMass 𝓛 a (om i)) (nodeSite a w' X) u
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {𝓛 : Submodule ℤ V} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] {κ : Type} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℤ 𝓛) {N : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `P` is the real trigonometric polynomial with frequencies `F` and coefficients `c` -/
def IsTrig (F : Finset V) (c : V → ℂ) (P : V → ℝ) : Prop :=
  ∀ w, (P w : ℂ) = ∑ l ∈ F, c l * Complex.exp (Complex.I * (⟪l, w⟫ : ℝ))
/-- the correction of the array with the frequencies `|k| ≤ δ/a` and the polynomial `P (A⁻¹ y / a)` -/
def famCorr (ν : Measure V) (θ : V → ℂ) (Cn B₀ : ℝ) (om : Fin N → ℝ) (δ : ℝ) (Ai : V →L[ℝ] V) (F : Finset V) (c : V → ℂ)
    (a : ℝ) (w' : Fin N → V) (X : Fin N × 𝓛 → V) : V → ℝ :=
  bandCorr 𝓛 ν (period Cn B₀ a) (nodeShare (κ := κ) (cellSize Cn B₀ a) om) (nodePos b (cellSize Cn B₀ a) a w' X) θ
    (level 𝓛 (period Cn B₀ a) (δ / a)) F c fun l => a⁻¹ • Ai l
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N140, l. 6464
/-- the factor `c` of the target: the band-limited array times `u`, plus the correction -/
def famC (ν : Measure V) (θ : V → ℂ) (Cn B₀ : ℝ) (om : Fin N → ℝ) (ϑ δ : ℝ) (Ai : V →L[ℝ] V) (F : Finset V)
    (c : V → ℂ) (l a : ℝ) (w' : Fin N → V) (X : Fin N × 𝓛 → V) (y : V) : ℝ :=
  famU b ν θ Cn B₀ om ϑ a w' X y + l * famCorr b ν θ Cn B₀ om δ Ai F c a w' X y
variable {ι : Type*} {L : Filter ι} {a : ι → ℝ} {ϑ δ : ℝ} {c : ι → V → ℂ} {S l : ι → ℝ}
variable {A : V →L[ℝ] V} {α : ℝ} {P : ι → V → ℝ}
-- N141, l. 6560
/-- what the residual estimate gives for one array -/
def ResidualOK (A : V →L[ℝ] V) (α U : ℝ) (c κ Ψ ρ P : V → ℝ) (Q : V → ℝ) (l R a E : ℝ) : Prop :=
  (∃ m₀ e₁ e₂ S D δ, ResidualData 2 α c κ Ψ ρ Q l U m₀ e₁ e₂ S D R δ) ∧
    ∀ z, ‖z‖ ≤ R + 1 → JetLe 2 (fun z => factorRatio A c κ ρ z - 1 - l * P (a⁻¹ • z)) z E
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the data of the arrays -/
structure ArraySpec (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] (𝓛 : Submodule ℤ V)
    (κ : Type) (N : ℕ) where
  /-- a basis of the lattice -/
  b : Module.Basis κ ℤ 𝓛
  /-- the Fourier measure of `u` and its phase -/
  ν : Measure V
  θ : V → ℂ
  u : V → ℝ
  /-- the band of `u`, its lower and upper bound -/
  K : ℝ
  cu : ℝ
  U : ℝ
  /-- the cubature -/
  w : Fin N → V
  om : Fin N → ℝ
  M : ℝ
  /-- the matrix `A`, its inverse and its norm bound -/
  A : V →L[ℝ] V
  Ai : V →L[ℝ] V
  α : ℝ
  /-- bounds of the frequencies of the interpolants, for `A⁻¹ l` and for `l` -/
  η : ℝ
  D₀ : ℝ
  /-- the cutoffs and rates -/
  ϑ : ℝ
  δ : ℝ
  γ : ℝ
  β : ℝ
  Δ : ℝ
  B₀ : ℝ
  J : ℕ
  /-- constants of the interpolation and of the geometry -/
  c₀ : ℝ
  C₀ : ℝ
  Cn : ℝ
  Cc : ℝ
  W : ℝ
  /-- the perturbed nodes and the interpolants at scale `a` -/
  w' : ℝ → Fin N → V
  F : ℝ → Finset V
  c : ℝ → V → ℂ
  P : ℝ → V → ℝ
namespace ArraySpec
variable (D : ArraySpec V 𝓛 κ N)
/-- the perturbation `t` of the cubature at scale `a` -/
def t (a : ℝ) : ℝ := Real.exp (-(D.β / a ^ 2))
/-- the radius `t^{J+1}` of the motions -/
def r (a : ℝ) : ℝ := Real.exp (-((D.J + 1) * D.β / a ^ 2))
/-- the rate of the amplitude -/
def sl : ℝ := (D.η + 2 * D.δ) ^ 2 / 2 + (D.J + 1) * D.β
/-- the amplitude `ℓ` of the correction -/
def l (a : ℝ) : ℝ := Real.exp (-(D.sl / a ^ 2))
/-- the retained sites at scale `a` -/
def sites (a : ℝ) : Finset (Fin N × 𝓛) := retained D.b (cellSize D.Cn D.B₀ a) a (D.B₀ / a) (D.w' a)
/-- the positions of the sites -/
def pos (a : ℝ) (X : Fin N × 𝓛 → V) : Fin N × 𝓛 → V := nodeSite a (D.w' a) X
/-- the mass of the sites with first index `k` -/
def mass (a : ℝ) (k : Fin N) : ℝ := siteMass 𝓛 a (D.om k)
/-- the factor `c` -/
def cX (a : ℝ) (X : Fin N × 𝓛 → V) : V → ℝ :=
  famC D.b D.ν D.θ D.Cn D.B₀ D.om D.ϑ D.δ D.Ai (D.F a) (D.c a) (D.l a) a (D.w' a) X
/-- the band-limited factor `κ` -/
def κX (a : ℝ) (X : Fin N × 𝓛 → V) : V → ℝ := famH D.b D.ν D.θ D.Cn D.B₀ D.om D.ϑ a (D.w' a) X
/-- the band-limited factor `Ψ` -/
def ΨX (a : ℝ) (X : Fin N × 𝓛 → V) : V → ℝ := famH D.b D.ν D.θ D.Cn D.B₀ D.om D.δ a (D.w' a) X
/-- the heat integral `ρ` of the retained sites -/
def ρX (a : ℝ) (X : Fin N × 𝓛 → V) : V → ℝ := famρ D.b D.Cn D.B₀ D.om D.u a (D.w' a) X
/-- the quotient of the two Laplace factors -/
def ratio (a : ℝ) (X : Fin N × 𝓛 → V) : V → ℝ := factorRatio D.A (D.cX a X) (D.κX a X) (D.ρX a X)
/-- the motions: at most `r`, and zero at the sites that are not retained -/
def IsMotion (a : ℝ) (X : Fin N × 𝓛 → V) : Prop := (∀ j, ‖X j‖ ≤ D.r a) ∧ ∀ j ∉ D.sites a, X j = 0
/-- the properties of the perturbed nodes and interpolants at scale `a` -/
structure NodeOK (a : ℝ) : Prop where
  trig : IsTrig (D.F a) (D.c a) (D.P a)
  freq : ∀ k ∈ D.F a, k ∈ frequencies 𝓛 ∧ ‖D.Ai k‖ ≤ D.η ∧ ‖k‖ ≤ D.D₀
  coeff : ∑ k ∈ D.F a, ‖D.c a k‖ ≤ D.C₀ * (D.t a)⁻¹ ^ D.J
  near : ∀ k, ‖D.w' a k - D.w k‖ ≤ D.C₀ * D.t a
  crit : ∀ k, gradient (D.P a) (D.w' a k) = 0
  hess : ∀ k v, iteratedFDeriv ℝ 2 (D.P a) (D.w' a k) ![v, v] ≤ -D.c₀ * ‖v‖ ^ 2
variable [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛]
/-- the properties of the data -/
structure OK : Prop where
  finite : IsFiniteMeasure D.ν
  band : D.ν (Metric.closedBall 0 D.K)ᶜ = 0
  K_nonneg : 0 ≤ D.K
  meas : Measurable D.θ
  phase : ∀ x, ‖D.θ x‖ ≤ 1
  fourier : ∀ w, (D.u w : ℂ) = ∫ x, Complex.exp (Complex.I * (⟪x, w⟫ : ℝ)) * D.θ x ∂D.ν
  cu_pos : 0 < D.cu
  cu_le : ∀ w, D.cu ≤ D.u w
  le_U : ∀ w, |D.u w| ≤ D.U
  cubature : IsCubature 𝓛 D.M D.w D.om
  α_nonneg : 0 ≤ D.α
  α_lt_one : D.α < 1
  norm_A : ∀ w, ‖D.A w‖ ≤ D.α * ‖w‖
  inv_A : ∀ y, D.Ai (D.A y) = y
  symm_Ai : ∀ x y, ⟪D.Ai x, y⟫ = ⟪x, D.Ai y⟫
  ϑ_pos : 0 < D.ϑ
  ϑ_sq : D.ϑ ^ 2 < D.M
  δ_pos : 0 < D.δ
  γ_sq : D.γ ^ 2 < 1
  β_pos : 0 < D.β
  Δ_nonneg : 0 ≤ D.Δ
  B₀_pos : 0 < D.B₀
  range : D.α * D.B₀ + D.α + D.Δ ≤ D.B₀
  rate₁ : (D.η + 2 * D.δ) ^ 2 / 2 + (3 * D.J + 4) * D.β ≤ D.γ ^ 2 * D.ϑ ^ 2 / 2
  rate₂ : (3 * D.J + 3) * D.β ≤ D.γ ^ 2 * D.δ ^ 2 / 2
  rate₃ : (D.η + 2 * D.δ) ^ 2 / 2 + (3 * D.J + 4) * D.β ≤ (1 - D.α ^ 2) / 8 * D.Δ ^ 2
  c₀_pos : 0 < D.c₀
  C₀_pos : 0 < D.C₀
  node : ∀ᶠ a in 𝓝[>] 0, D.NodeOK a
  one_le_Cn : 1 ≤ D.Cn
  Cc_pos : 0 < D.Cc
  le_W : ∀ k, ‖D.w k‖ + 1 ≤ D.W
  scale : ∀ (n : ℕ) (a R r : ℝ) (w : Fin N → V)
    (X : Fin N × 𝓛 → V), 0 < a → (∀ i, ‖w i‖ ≤ D.W) → 0 ≤ r → r ≤ R → a * D.Cc ≤ R → D.Cn * (R / a + 1) ≤ n →
      (∀ j, ‖X j‖ ≤ r) → (∀ j ∉ retained D.b n a R w, X j = 0) →
      (∀ j, j ∈ retained D.b n a R w ↔ ‖a • (w j.1 + (j.2 : V))‖ ≤ R) ∧
      (∀ (p : Fin N × (κ → Fin (2 * n))) (l : 𝓛), ¬ (l = 0 ∧ (p.1, cellPt D.b n p.2) ∈ retained D.b n a R w) →
        R ≤ ‖nodePos D.b n a w X p + (2 * n * a) • (l : V)‖) ∧
      ∀ (i : Fin N) (y : V), ∃ x : 𝓛, (i, x) ∈ retained D.b n a R w ∧
        ‖nodeSite a w X (i, x) - y‖ ≤ max (‖y‖ - R) 0 + 2 * (a * D.Cc) + r
end ArraySpec
end
namespace ArraySpec
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] {D : ArraySpec V 𝓛 κ N} (hD : D.OK) {ι : Type*} {L : Filter ι} {a : ι → ℝ} (ha : Tendsto a L (𝓝[>] 0)) {X : ι → Fin N × 𝓛 → V} (hX : ∀ᶠ i in L, D.IsMotion (a i) (X i))
-- N140, l. 6464
include hD ha hX in
/-- the factor `c` is analytic and tends to `u` -/
theorem smallJets_c : (∀ᶠ i in L, AnalyticOnNhd ℝ (D.cX (a i) (X i)) univ) ∧
    SmallJets L fun i y => D.cX (a i) (X i) y - D.u y := by sorry
-- N141, l. 6560
include hD ha hX in
/-- (eq:residual): the residual is at most `ℓ r²` with two derivatives -/
theorem residual : ∀ᶠ i in L, ResidualOK D.A D.α (D.U + 1) (D.cX (a i) (X i)) (D.κX (a i) (X i)) (D.ΨX (a i) (X i))
    (D.ρX (a i) (X i)) (D.P (a i)) (fun y => D.P (a i) ((a i)⁻¹ • D.Ai y)) (D.l (a i)) (D.B₀ / a i) (a i)
    (D.l (a i) * D.r (a i) ^ 2) := by sorry
-- N140, l. 6464
include hD ha hX in
/-- the bounds of the factors for small scales -/
theorem factor_bounds : ∀ᶠ i in L, ∀ y, (D.cu / 2 ≤ D.cX (a i) (X i) y ∧ |D.cX (a i) (X i) y| ≤ D.U + 1) ∧
    (D.cu / 2 ≤ D.κX (a i) (X i) y ∧ |D.κX (a i) (X i) y| ≤ D.U + 1) := by sorry
end ArraySpec
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛]
namespace ArraySpec
section
variable (D : ArraySpec V 𝓛 κ N)
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the estimates at one scale `a`, for all motions -/
structure Good (a : ℝ) : Prop where
  pos : 0 < a
  lt_one : a < 1
  node : D.NodeOK a
  res : ∀ X, D.IsMotion a X → ResidualOK D.A D.α (D.U + 1) (D.cX a X) (D.κX a X) (D.ΨX a X)
    (D.ρX a X) (D.P a) (fun y => D.P a (a⁻¹ • D.Ai y)) (D.l a) (D.B₀ / a) a (D.l a * D.r a ^ 2)
  bounds : ∀ X, D.IsMotion a X → ∀ y, (D.cu / 2 ≤ D.cX a X y ∧ |D.cX a X y| ≤ D.U + 1) ∧
    (D.cu / 2 ≤ D.κX a X y ∧ |D.κX a X y| ≤ D.U + 1)
  low : ∀ X, D.IsMotion a X → ∀ k y, D.mass a k * D.cu *
    Real.exp (-((max (‖y‖ - D.B₀ / a) 0 + 1) ^ 2 / 2)) ≤ D.ρX a X y
  smooth : ∀ X, D.IsMotion a X → AnalyticOnNhd ℝ (D.cX a X) univ ∧ AnalyticOnNhd ℝ (D.κX a X) univ
  mem : ∀ j, j ∈ D.sites a ↔ ‖a • (D.w' a j.1 + (j.2 : V))‖ ≤ D.B₀ / a
  per : 1 ≤ period D.Cn D.B₀ a
  perϑ : 1 ≤ period D.Cn D.B₀ a * (D.ϑ / a)
  perδ : 1 ≤ period D.Cn D.B₀ a * (D.δ / a)
  r_le : D.r a ≤ 1 / 2
  r_lt : D.r a < D.c₀ / 2
  taylor : D.C₀ * (D.t a)⁻¹ ^ D.J * max 1 D.D₀ ^ 3 * (a⁻¹ * D.r a) ≤ D.c₀ / 2
end
section
variable {D : ArraySpec V 𝓛 κ N} {a : ℝ} (hD : D.OK) (hg : D.Good a)
variable {X : Fin N × 𝓛 → V} (hX : D.IsMotion a X)
-- N142, l. 6605
include hD hg hX in
/-- the gradient points inward when the motion has length `r` -/
theorem inward {j : Fin N × 𝓛} (hj : j ∈ D.sites a) (hr : ‖X j‖ = D.r a) :
    fderiv ℝ (D.ratio a X) (D.pos a X j) (X j) < 0 := by sorry
-- N142, l. 6605
include hD hg in
/-- there are motions with all sites at strict critical points of the quotient -/
theorem exists_critical : ∃ X, D.IsMotion a X ∧ ∀ j ∈ D.sites a, fderiv ℝ (D.ratio a X) (D.pos a X j) = 0 ∧
    ∀ v, iteratedFDeriv ℝ 2 (D.ratio a X) (D.pos a X j) ![v, v] ≤ -(D.l a * (D.c₀ / 2 - D.r a)) * ‖v‖ ^ 2 := by sorry
end
end ArraySpec
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛]
namespace ArraySpec
variable (D : ArraySpec V 𝓛 κ N) (a : ℝ) (X : Fin N × 𝓛 → V)
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the weight of a site, without the mass and the constant -/
def wt (z : V) : ℝ := D.u z * gauss z * (Real.exp (‖D.A z‖ ^ 2 / 2) * D.ρX a X (D.A z))
/-- the normalising constant -/
def Zn : ℝ := ∑ j ∈ D.sites a, D.mass a j.1 * D.wt a X (D.pos a X j)
/-- the heat integral `ρ` with the sites weighted by the inverse quotient -/
def ρt : V → ℝ := siteSum (D.sites a) (D.mass a) (D.pos a X) fun z => D.u z / D.ratio a X z
/-- the density of the second law in the coordinate `w`, without the constant -/
def pd (w : V) : ℝ := gaussConst V * gauss w * Real.exp (‖D.A w‖ ^ 2 / 2) *
  (D.cX a X w * D.κX a X (D.A w) * (D.ρt a X (D.A w) / D.ρX a X (D.A w)))
variable {D a X} (hD : D.OK) (hg : D.Good a)
variable {ε : Coeff} {T T' : V →L[ℝ] V} (hT : ∀ z w, ⟪T z, T w⟫ = ε.1 * ⟪D.A z, w⟫)
-- N143, l. 6632
include hD hg hT in
/-- l. 6260: the two laws, and the strict equilibrium -/
theorem exists_laws (hTT : ∀ x, T (T' x) = x) (hTT' : ∀ x, T' (T x) = x)
    (hinj : ∀ X, D.IsMotion a X → Function.Injective (D.pos a X)) : ∃ X, D.IsMotion a X ∧ ∃ s p : PTwo V,
      HasStrictEquilibrium ε p s ∧
      s.meas = ∑ j ∈ D.sites a, ENNReal.ofReal (D.mass a j.1 * D.wt a X (D.pos a X j) / D.Zn a X) •
        Measure.dirac (T (D.pos a X j)) ∧
      p.meas = (volume.withDensity fun w => ENNReal.ofReal (D.pd a X w / D.Zn a X)).map T := by sorry
end ArraySpec
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛]
namespace ArraySpec
variable {D : ArraySpec V 𝓛 κ N}
section
variable {a : ℝ} {X : Fin N × 𝓛 → V}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the logarithm of the product of the three quotients, in the coordinate `w` -/
def logL (D : ArraySpec V 𝓛 κ N) (a : ℝ) (X : Fin N × 𝓛 → V) (w : V) : ℝ :=
  Real.log (D.cX a X w / D.u w) + (Real.log (D.κX a X (D.A w) / heat 1 D.u (D.A w)) +
    Real.log (D.ρt a X (D.A w) / D.ρX a X (D.A w)))
end
end ArraySpec
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the background density in the coordinate `w`, without the constant -/
def backDens (A : V →L[ℝ] V) (u : V → ℝ) (w : V) : ℝ := gauss w * Real.exp (‖A w‖ ^ 2 / 2) * (u w * heat 1 u (A w))
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛]
namespace ArraySpec
section
variable {D : ArraySpec V 𝓛 κ N}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the log ratio -/
def logV (D : ArraySpec V 𝓛 κ N) (a : ℝ) (X : Fin N × 𝓛 → V) (K : ℝ) (T' : V →L[ℝ] V) (x : V) : ℝ :=
  Real.log (gaussConst V / (K * D.Zn a X)) + D.logL a X (T' x)
section
variable (hD : D.OK) {ι : Type*} {L : Filter ι} {a : ι → ℝ} (ha : Tendsto a L (𝓝[>] 0)) {X : ι → Fin N × 𝓛 → V} (hX : ∀ᶠ i in L, D.IsMotion (a i) (X i)) {ε : Coeff} {T T' : V →L[ℝ] V} (hT : ∀ z w, ⟪T z, T w⟫ = ε.1 * ⟪D.A z, w⟫) (hTT' : ∀ x, T' (T x) = x) {K : ℝ} (hK : 0 < K)
-- N143, l. 6632
include hD ha hX hT hTT' hK in
/-- the log ratios are smooth and tend to zero with all derivatives -/
theorem logV_small {p : ι → PTwo V} {b : PTwo V}
    (hp : ∀ᶠ i in L, (p i).meas = (volume.withDensity fun w => ENNReal.ofReal (D.pd (a i) (X i) w / D.Zn (a i) (X i))).map T)
    (hb : b.meas = (volume.withDensity fun w => ENNReal.ofReal (K * backDens D.A D.u w)).map T) :
    (∀ᶠ i in L, HasLogRatio (p i) b (D.logV (a i) (X i) K T')) ∧ SmallJets L fun i => D.logV (a i) (X i) K T' := by sorry
end
end
section
variable {D : ArraySpec V 𝓛 κ N} (hD : D.OK) {T : V →L[ℝ] V}
variable {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated] {a : ι → ℝ} (ha : Tendsto a L (𝓝[>] 0)) {X : ι → Fin N × 𝓛 → V} (hX : ∀ᶠ i in L, D.IsMotion (a i) (X i)) {s : ι → PTwo V} (hs : ∀ᶠ i in L, (s i).meas = ∑ j ∈ D.sites (a i), ENNReal.ofReal (D.mass (a i) j.1 * D.wt (a i) (X i) (D.pos (a i) (X i) j) / D.Zn (a i) (X i)) • Measure.dirac (T (D.pos (a i) (X i) j))) {K : ℝ} (hK : 0 < K) {b : PTwo V} (hb : b.meas = (volume.withDensity fun w => ENNReal.ofReal (K * backDens D.A D.u w)).map T)
-- N143, l. 6632
include hD ha hX hs hK hb in
/-- the first laws tend to the background in `W₂` -/
theorem tendsto_first : Tendsto s L (𝓝 b) := by sorry
end
end ArraySpec
end
end SGF
end
section
open scoped ContDiff
namespace SGF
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
end SGF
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
/-- `f` is the Fourier transform of a finite measure on `|ξ| ≤ K` of total variation at most `m` -/
def HasBand (K m : ℝ) (f : E d → ℝ) : Prop :=
  ∃ (ν : Measure (E d)) (θ : E d → ℂ), IsFiniteMeasure ν ∧ Measurable θ ∧ (∀ ξ, ‖θ ξ‖ ≤ 1) ∧ ν (Metric.closedBall 0 K)ᶜ = 0 ∧
    ν univ ≤ ENNReal.ofReal m ∧ ∀ y, (f y : ℂ) = ∫ ξ, Complex.exp (Complex.I * (⟪ξ, y⟫ : ℝ)) * θ ξ ∂ν
end SGF.Arr
namespace SGF.Cut
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
section
variable {ι : Type} [Fintype ι] {ε : Coeff} {T : V ≃L[ℝ] V} {z : ι → V} {c : ι → ℝ} {β : Measure V}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `log (F/G)` in the coordinate `y = T⁻¹ x` -/
def logFG (ε : Coeff) (T : V ≃L[ℝ] V) (z : ι → V) (c : ι → ℝ) (β : Measure V) (y : V) : ℝ :=
  Real.log ((∫ x, Real.exp (⟪T y, x⟫ / ε.1) ∂β) / ∑ i, c i * Real.exp (⟪T y, T (z i)⟫ / ε.1))
end
end SGF.Cut
namespace SGF.Arr
section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `diag (a_i)` on `ℝ^d` -/
def dg {d : ℕ} (a : Fin d → ℝ) (x : E d) : E d := WithLp.toLp 2 fun i => a i * x i
/-- the data of Proposition 5.5 and the parameters of l. 6301–6319: the lattice, the cubature `(w_i, ω_i)`, the displaced nodes `w_i(t)`, the
polynomials `P_t`, the matrix `A = diag α`, the factor `u`, and the numbers chosen in the proof -/
structure Data (d N : ℕ) where
  𝓛 : Submodule ℤ (E d)
  w : Fin N → E d
  om : Fin N → ℝ
  wt : ℝ → Fin N → E d
  P : ℝ → E d → ℝ
  α : Fin d → ℝ
  u : E d → ℝ
  Mg : ℝ
  n₀ : ℝ
  c : ℝ
  C : ℝ
  J : ℕ
  δ : ℝ
  θ₀ : ℝ
  θ₁ : ℝ
  θ₂ : ℝ
  B : ℝ
  L₁ : ℝ
  b : ℝ
  B₀ : ℝ
variable {d N : ℕ}
namespace Data
section
variable (D : Data d N)
/-- `u_* = √n₀ / α_- + δ` -/
def us : ℝ := √D.n₀ / (⨅ i, D.α i) + D.δ
/-- the displacement `t` on the torus -/
def t (a : ℝ) : ℝ := Real.exp (-(D.b / a ^ 2))
/-- the radius `r_a = t^{L₁}` -/
def r (a : ℝ) : ℝ := D.t a ^ D.L₁
/-- the amplitude `ℓ_a` -/
def l (a : ℝ) : ℝ := Real.exp (-(D.us ^ 2 / (2 * a ^ 2))) * D.t a ^ D.B
/-- the truncation radius -/
def R (a : ℝ) : ℝ := D.B₀ / a
/-- the points `a (w_i(t) + m)`, l. 6339 -/
def pos0 (a : ℝ) (j : Fin N × D.𝓛) : E d := a • (D.wt (D.t a) j.1 + (j.2 : E d))
/-- the retained points: those in `[-R,R]^d` -/
def ret (a : ℝ) : Set (Fin N × D.𝓛) := {j | ∀ i, |D.pos0 a j i| ≤ D.R a}
/-- the masses `a^d |Ω| ω_i` -/
def mass (a : ℝ) (j : Fin N × D.𝓛) : ℝ := a ^ d * ZLattice.covolume D.𝓛 * D.om j.1
/-- the independent motions `X`, l. 6343–6348; the other points stay fixed -/
def IsMotion (a : ℝ) (X : Fin N × D.𝓛 → E d) : Prop := (∀ j, ‖X j‖ ≤ D.r a) ∧ ∀ j ∉ D.ret a, X j = 0
/-- the points `z_i` after the motions -/
def pos (a : ℝ) (X : Fin N × D.𝓛 → E d) (j : Fin N × D.𝓛) : E d := D.pos0 a j + X j
/-- `∫ f dμ_X` -/
def S (a : ℝ) (X : Fin N × D.𝓛 → E d) (f : E d → ℝ) : ℝ := ∑' j, D.mass a j * f (D.pos a X j)
/-- `∫ f dμ_X^R` -/
def SR (a : ℝ) (X : Fin N × D.𝓛 → E d) (f : E d → ℝ) : ℝ := ∑' j : D.ret a, D.mass a j.1 * f (D.pos a X j.1)
/-- the box `|z|_∞ ≤ R + 2 r_a` -/
def box (a : ℝ) : Set (E d) := {z | ∀ i, |z i| ≤ D.R a + 2 * D.r a}
/-- the hypotheses of Proposition 5.5 and the inequalities of l. 6303–6331 -/
structure OK : Prop where
  discrete : DiscreteTopology D.𝓛
  span : Submodule.span ℝ (D.𝓛 : Set (E d)) = ⊤
  cubature : IsCubature D.𝓛 D.Mg D.w D.om
  factor : IsFactor D.u
  α_mem : ∀ i, 0 < D.α i ∧ D.α i < 1
  n₀_nonneg : 0 ≤ D.n₀
  c_pos : 0 < D.c
  C_pos : 0 < D.C
  interp : ∀ᶠ t in 𝓝[>] (0 : ℝ), IsTrigPoly D.𝓛 D.n₀ (D.C * t⁻¹ ^ D.J) (D.P t) ∧ ∀ i, ‖D.wt t i - D.w i‖ ≤ D.C * t ∧
    gradient (D.P t) (D.wt t i) = 0 ∧ ∀ v, iteratedFDeriv ℝ 2 (D.P t) (D.wt t i) ![v, v] ≤ -D.c * ‖v‖ ^ 2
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
end
section
variable (D : Data d N) (ϑ χ : E d → ℝ)
/-- `ρ_X = H(u μ_X)` -/
def ρ (a : ℝ) (X : Fin N × D.𝓛 → E d) (y : E d) : ℝ := D.S a X fun z => D.u z * g (y - z)
/-- `ρ_R = H(u μ_X^R)` -/
def ρR (a : ℝ) (X : Fin N × D.𝓛 → E d) (y : E d) : ℝ := D.SR a X fun z => D.u z * g (y - z)
/-- `T_a μ_X` -/
def Tμ (a : ℝ) (X : Fin N × D.𝓛 → E d) (y : E d) : ℝ := D.S a X fun z => ker ϑ a (y - z)
/-- `Ψ_X`, l. 6425–6427 -/
def Ψ (a : ℝ) (X : Fin N × D.𝓛 → E d) (y : E d) : ℝ := ∫ x, ker χ a (y - x) * D.ρ a X x
/-- the bracket in l. 6467, `Ψ_X P_t(A⁻¹ · / a)` -/
def bracket (a : ℝ) (X : Fin N × D.𝓛 → E d) (y : E d) : ℝ := D.Ψ χ a X y * D.P (D.t a) (a⁻¹ • dg (fun i => (D.α i)⁻¹) y)
/-- `e = H⁻¹[Ψ_X P_t(A⁻¹ · / a)]`: `e` has a finite Fourier measure of compact support and `H e` is the bracket -/
def IsInverse (a : ℝ) (X : Fin N × D.𝓛 → E d) (e : E d → ℝ) : Prop := (∃ K m, HasBand K m e) ∧ ∀ y, heat 1 e y = D.bracket χ a X y
/-- the factor `c_X`, l. 6466–6468 -/
def cX (a : ℝ) (X : Fin N × D.𝓛 → E d) (e : E d → ℝ) (w : E d) : ℝ := D.u w * D.Tμ ϑ a X w + D.l a * e w
end
end Data
/-- the array, the cubature and the two symbols as in the preceding statements -/
structure Full (D : Data d N) (ϑ χ : E d → ℝ) : Prop where
  ok : D.OK
  dim : 0 < d
  symϑ : IsSymbol ϑ D.θ₁ D.θ₂
  symχ : IsSymbol χ (D.δ / 2) D.δ
namespace Data
variable (D : Data d N) (ϑ χ : E d → ℝ)
/-- `A z` -/
def Az (z : E d) : E d := dg D.α z
/-- `D z = (ε A)^{1/2} z` -/
def Dz (ε : Coeff) (z : E d) : E d := dg (fun i => √(ε.1 * D.α i)) z
/-- the second density of l. 6494 -/
def βd (a : ℝ) (X : Fin N × D.𝓛 → E d) (e : E d → ℝ) (w : E d) : ℝ := g w * D.cX ϑ a X e w * (D.ρ a X (D.Az w) / D.ρR a X (D.Az w))
/-- `σ`, l. 6491–6498 -/
def sig (ε : Coeff) (a : ℝ) (X : Fin N × D.𝓛 → E d) : Measure (E d) :=
  (Measure.sum fun j : D.ret a => ENNReal.ofReal (D.mass a j.1 * (g (D.pos a X j.1) * D.u (D.pos a X j.1))) • Measure.dirac (D.pos a X j.1)).map (D.Dz ε)
/-- `β`, l. 6491–6495 -/
def bet (ε : Coeff) (a : ℝ) (X : Fin N × D.𝓛 → E d) (e : E d → ℝ) : Measure (E d) :=
  ((volume : Measure (E d)).withDensity fun w => ENNReal.ofReal (D.βd ϑ a X e w)).map (D.Dz ε)
/-- `G(Dz)` -/
def GD (a : ℝ) (X : Fin N × D.𝓛 → E d) (z : E d) : ℝ := D.SR a X fun w => g w * D.u w * Real.exp ⟪D.Az z, w⟫
/-- `F(Dz)` -/
def FD (a : ℝ) (X : Fin N × D.𝓛 → E d) (e : E d → ℝ) (z : E d) : ℝ := ∫ w, D.βd ϑ a X e w * Real.exp ⟪D.Az z, w⟫
/-- `h(z) = ((F - G)/G)(Dz)`, l. 6586 -/
def hX (a : ℝ) (X : Fin N × D.𝓛 → E d) (e : E d → ℝ) (z : E d) : ℝ := (D.FD ϑ a X e z - D.GD a X z) / D.GD a X z
/-- `f_X(z) = log (F/G)(Dz)`, l. 6580 -/
def fX (a : ℝ) (X : Fin N × D.𝓛 → E d) (e : E d → ℝ) (z : E d) : ℝ := Real.log (D.FD ϑ a X e z / D.GD a X z)
/-- `P_t(z/a)` -/
def Pa (a : ℝ) (z : E d) : ℝ := D.P (D.t a) (a⁻¹ • z)
end Data
/-- the conclusion of the preceding theorem for the constant `B₀` of `D` -/
def SmallResidual (D : Data d N) (ϑ χ : E d → ℝ) : Prop := ∀ η : ℝ, 0 < η → ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e →
  ∀ z ∈ D.box a, ∀ i ≤ 2, ‖iteratedFDeriv ℝ i (fun z => D.hX ϑ a X e z - D.l a * D.Pa a z) z‖ ≤ η * (D.l a * D.r a ^ 2)
/-- (eq:density-inverse) for two measures `σ`, `β`, l. 6151, in the form of integrals -/
def IsPair (ε : Coeff) (σ β : Measure (E d)) (s p : PTwo (E d)) : Prop :=
  s.meas = σ.withDensity (fun x => ENNReal.ofReal ((∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂σ) / ∫ x, ∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂σ ∂σ)) ∧
    p.meas = β.withDensity fun y => ENNReal.ofReal (∫ x, (∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂σ) / (∫ x, ∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂σ ∂σ) /
      (∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂β) * Real.exp (⟪x, y⟫ / ε.1) ∂σ)
theorem dg_apply (a : Fin d → ℝ) (x : E d) (i : Fin d) : dg a x i = a i * x i := rfl
end
section
variable {d N : ℕ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `diag (a_i)` as a continuous linear map -/
def dgL (a : Fin d → ℝ) : E d →L[ℝ] E d := LinearMap.toContinuousLinearMap
  { toFun := dg a, map_add' := fun x y => by ext i; simp [dg_apply, mul_add], map_smul' := fun c x => by ext i; simp [dg_apply]; ring }
@[simp] theorem dgL_apply (a : Fin d → ℝ) (x : E d) : dgL a x = dg a x := rfl
end
section
variable {d N : ℕ} {D : Data d N}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `diag (a_i)` with nonzero entries as an isomorphism -/
def dgE (a : Fin d → ℝ) (h : ∀ i, a i ≠ 0) : E d ≃L[ℝ] E d := .ofContinuousLinearMap (dgL a) (dgL fun i => (a i)⁻¹)
  (by ext x i; simp [dg_apply, h i]) (by ext x i; simp [dg_apply, h i])
namespace Data
/-- the weights of `σ` -/
def weight (D : Data d N) (a : ℝ) (X : Fin N × D.𝓛 → E d) (j : D.ret a) : ℝ := D.mass a j * (g (D.pos a X j) * D.u (D.pos a X j))
namespace OK
variable (hD : D.OK)
include hD
theorem sqrt_pos (ε : Coeff) (i : Fin d) : 0 < √(ε.1 * D.α i) := by sorry
/-- `D = (ε A)^{1/2}` as an isomorphism -/
def DzE (ε : Coeff) : E d ≃L[ℝ] E d := dgE (fun i => √(ε.1 * D.α i)) fun i => (hD.sqrt_pos ε i).ne'
end OK
end Data
end
section
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}
-- N143, l. 6632
/-- the pair `s_a, p_a` of (eq:density-inverse) exists for every motion, and `p_a` has a positive analytic density, l. 6664–6667 -/
theorem exists_pair (hF : Full D ϑ χ) (hR : SmallResidual D ϑ χ) (ε : Coeff) : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e →
    (∃ s p : PTwo (E d), IsPair ε (D.sig ε a X) (D.bet ϑ ε a X e) s p) ∧
      ∀ s p : PTwo (E d), IsPair ε (D.sig ε a X) (D.bet ϑ ε a X e) s p → HasAnalyticDensity p.meas := by sorry
-- N142, l. 6605
/-- **l. 6611–6619**: the velocity and its derivative at the sites, and the positive masses -/
theorem critical_sites_strict (hF : Full D ϑ χ) (hR : SmallResidual D ϑ χ) (ε : Coeff) : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X →
    ∀ e, D.IsInverse χ a X e → (∀ j ∈ D.ret a, gradient (D.fX ϑ a X e) (D.pos a X j) = 0) → ∀ s p : PTwo (E d),
      IsPair ε (D.sig ε a X) (D.bet ϑ ε a X e) s p → ∀ j ∈ D.ret a, 0 < s.meas {D.Dz ε (D.pos a X j)} ∧
        velocity ε s p (D.Dz ε (D.pos a X j)) = 0 ∧ ∀ v, ⟪fderiv ℝ (velocity ε s p) (D.Dz ε (D.pos a X j)) v, v⟫ =
            ε.1 * iteratedFDeriv ℝ 2 (D.fX ϑ a X e) (D.pos a X j) ![dg (fun i => (√(ε.1 * D.α i))⁻¹) v, dg (fun i => (√(ε.1 * D.α i))⁻¹) v] ∧
          ⟪fderiv ℝ (velocity ε s p) (D.Dz ε (D.pos a X j)) v, v⟫ ≤ -(c₁ * ε.1 * D.l a * a⁻¹ ^ 2 * ((⨆ i, √(ε.1 * D.α i)) ^ 2)⁻¹) * ‖v‖ ^ 2 := by sorry
-- N143, l. 6632
/-- **l. 6611–6619 and 6682–6685**: at a motion whose sites are critical, `s_a` is a strict finite equilibrium for `p_a`, and `p_a` is not Gaussian -/
theorem critical_pair (hF : Full D ϑ χ) (hR : SmallResidual D ϑ χ) (ε : Coeff) : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e →
    (∀ j ∈ D.ret a, gradient (D.fX ϑ a X e) (D.pos a X j) = 0) → ∀ s p : PTwo (E d), IsPair ε (D.sig ε a X) (D.bet ϑ ε a X e) s p →
      HasStrictEquilibrium ε p s ∧ ¬ IsGaussian p.meas := by sorry
end
end SGF.Arr
end

end

end
