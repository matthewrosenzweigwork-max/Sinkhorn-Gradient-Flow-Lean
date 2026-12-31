module

public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Stability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry
public import Mathlib

/-!
# Lyapunov stability and failure of convergence for the Sinkhorn gradient flow, part 5 of 7

Statements from M. Rosenzweig, *Convergence and nonconvergence of the Wasserstein gradient flow of the Sinkhorn
divergence*, manuscript dated December 26, 2026. Lemma 5.6: The cubature and the interpolating polynomial exist in
dimensions three and four, with explicit frequency bounds. Lemma 5.8: The same in every dimension d >= 9, with
cancellation up to squared frequency 8.

It also states 20 further claims of the text, the proofs and the appendices (l. 6370 to 7825 of the manuscript), for
example: high-frequency Fourier estimate; cutoff factors c_X in the truncation; residual of the truncated self
factor; truncation error of the array; loss of derivatives in the original variables.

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
section
open Real
namespace SGF.Trig
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- one frequency: coordinates `m`, the sine coefficient `b` of `P₀`, the cosine coefficient `a`
of `P₁` and the sine coefficients `r` of the corrections -/
structure Row where
  m : List ℤ
  b : ℤ
  a : ℤ
  r : List ℤ
/-- the data of a certificate -/
structure Cert where
  rows : List Row
  /-- number of corrections -/
  nR : ℕ
  /-- common denominator of the displacements -/
  D : ℕ
  /-- common denominator of the multipliers -/
  Δ : ℤ
  /-- bound for `|⟨m, D τ⟩|` -/
  L : ℕ
  /-- `D τ` at a node -/
  T : List ℕ → List ℤ
  α : ℕ → ℕ → ℤ
  β : ℕ → ℕ → ℤ
  γ : ℕ → ℕ → ℕ → ℤ
  /-- the diagonal part of the leading Hessian -/
  diag : ℤ
  /-- the remaining squares `w (e · y)²` of the leading Hessian at a node -/
  squares : List ℕ → List (ℤ × List ℤ)
/-- the scalar product of two integer vectors -/
def dot (l : List ℤ) (l' : List ℤ) : ℤ := (List.zipWith (· * ·) l l').sum
/-- the `j`-th coordinate of the frequency -/
def Row.at (R : Row) (j : ℕ) : ℤ := R.m.getD j 0
/-- the sign `(-1)^{⟨m, ε⟩}` of the frequency at the node `ε` -/
def sig (R : Row) (ε : List ℕ) : ℤ := if dot R.m (ε.map Int.ofNat) % 2 = 0 then 1 else -1
/-- the sum of `f` over a list of frequencies -/
def lsum (l : List Row) (f : Row → ℤ) : ℤ := (l.map f).sum
/-- the sum of `f` over `0, …, n - 1` -/
def nsum (n : ℕ) (f : ℕ → ℤ) : ℤ := ((List.range n).map f).sum
/-- the `2^d` nodes with coordinates 0 and 1 -/
def allNodes : ℕ → List (List ℕ)
  | 0 => [[]]
  | d + 1 => (allNodes d).flatMap fun l => [0 :: l, 1 :: l]
/-- the correction table `g_b` at `t = 0` -/
def gtab (c : Cert) (ε : List ℕ) (j b : ℕ) : ℤ :=
  lsum c.rows fun R => sig R ε * R.r.getD b 0 * R.at j
/-- the check for coordinate `j` at the node `ε`: over the frequencies with `|⟨m, D τ⟩| = n`, the sums formed with `P₀`, `P₁` and the corrections are combinations of the correction table, with the multipliers `α`, `β`, `γ` -/
def checkSpan (c : Cert) (ε : List ℕ) (j n : ℕ) : Bool :=
  let N := fun R : Row => dot R.m (c.T ε)
  let cls := c.rows.filter fun R => (N R).natAbs == n
  let g := (List.range c.nR).map (gtab c ε j)
  (c.Δ * lsum cls (fun R => sig R ε * R.b * R.at j)
      == nsum c.nR fun b => c.α b n * g.getD b 0)
  && (c.Δ * lsum cls (fun R => (N R).sign * (sig R ε * R.a * R.at j))
      == nsum c.nR fun b => c.β b n * g.getD b 0)
  && (List.range c.nR).all fun b' =>
    c.Δ * lsum cls (fun R => sig R ε * R.r.getD b' 0 * R.at j)
      == nsum c.nR fun b => c.γ b b' n * g.getD b 0
/-- the check for the entry `(i, j)` of the leading Hessian at the node `ε`: it is the diagonal part plus the listed squares -/
def checkHess (c : Cert) (ε : List ℕ) (i j : ℕ) : Bool :=
  lsum c.rows (fun R => sig R ε * (R.b * dot R.m (c.T ε) + c.D * R.a) * (R.at i * R.at j))
    == (if i = j then c.diag else 0)
      + ((c.squares ε).map fun q => q.1 * (q.2.getD i 0 * q.2.getD j 0)).sum
/-- all checks at the node `ε`: the gradient of `P₀` vanishes, the lengths and bounds are as declared, the weights of the squares are nonnegative, and `checkHess` and `checkSpan` hold -/
def checkNode (d : ℕ) (c : Cert) (ε : List ℕ) : Bool :=
  ((List.range d).all fun j => lsum c.rows (fun R => sig R ε * R.b * R.at j) == 0)
  && (c.rows.all fun R => R.m.length == d)
  && (c.rows.all fun R => decide ((dot R.m (c.T ε)).natAbs < c.L))
  && ((c.squares ε).all fun q => decide (0 ≤ q.1))
  && ((List.range d).all fun i => (List.range d).all fun j => checkHess c ε i j)
  && ((List.range d).all fun j => (List.range c.L).all fun n => checkSpan c ε j n)
end SGF.Trig
end
namespace SGF.Trig
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the frequencies and coefficients in dimension three -/
def cert3Rows : List Row :=
  [⟨[0, 0, 1], -2, 0, [1]⟩,
   ⟨[0, 1, -1], 0, 3, [0]⟩,
   ⟨[0, 1, 0], -2, 0, [1]⟩,
   ⟨[0, 1, 1], 0, -10, [0]⟩,
   ⟨[0, 1, 2], 2, 0, [0]⟩,
   ⟨[0, 2, 1], 2, 0, [0]⟩,
   ⟨[1, -1, -1], 2, 0, [0]⟩,
   ⟨[1, -1, 0], 0, 3, [0]⟩,
   ⟨[1, -1, 1], -2, 0, [0]⟩,
   ⟨[1, 0, -1], 0, 3, [0]⟩,
   ⟨[1, 0, 0], -2, 0, [1]⟩,
   ⟨[1, 0, 1], 0, -10, [0]⟩,
   ⟨[1, 0, 2], 2, 0, [0]⟩,
   ⟨[1, 1, -1], -2, 0, [0]⟩,
   ⟨[1, 1, 0], 0, -10, [0]⟩,
   ⟨[1, 1, 1], 2, 0, [-1]⟩,
   ⟨[1, 1, 2], 0, 3, [0]⟩,
   ⟨[1, 2, 0], 2, 0, [0]⟩,
   ⟨[1, 2, 1], 0, 3, [0]⟩,
   ⟨[1, 2, 2], -2, 0, [0]⟩,
   ⟨[2, 0, 1], 2, 0, [0]⟩,
   ⟨[2, 1, 0], 2, 0, [0]⟩,
   ⟨[2, 1, 1], 0, 3, [0]⟩,
   ⟨[2, 1, 2], -2, 0, [0]⟩,
   ⟨[2, 2, 1], -2, 0, [0]⟩]
/-- the displacements `D τ` at the nodes in dimension three -/
def cert3T : List ℕ → List ℤ
  | [0, 0, 0] => [0, 0, 0]
  | [0, 0, 1] => [1, 1, -1]
  | [0, 1, 0] => [1, -1, 1]
  | [0, 1, 1] => [1, -1, -1]
  | [1, 0, 0] => [-1, 1, 1]
  | [1, 0, 1] => [-1, 1, -1]
  | [1, 1, 0] => [-1, -1, 1]
  | [1, 1, 1] => [0, 0, 0]
  | _ => []
/-- the remaining squares of the leading Hessian at the nodes in dimension three -/
def cert3Squares : List ℕ → List (ℤ × List ℤ)
  | [0, 0, 0] => [(4, [1, 1, 1])]
  | [0, 0, 1] => [(4, [1, 1, 1])]
  | [0, 1, 0] => [(4, [1, 1, 1])]
  | [0, 1, 1] => [(4, [1, 1, 1])]
  | [1, 0, 0] => [(4, [1, 1, 1])]
  | [1, 0, 1] => [(4, [1, 1, 1])]
  | [1, 1, 0] => [(4, [1, 1, 1])]
  | [1, 1, 1] => [(4, [1, 1, 1])]
  | _ => []
/-- the certificate in dimension three -/
def cert3 : Cert where
  rows := cert3Rows
  nR := 1
  D := 2
  Δ := 1
  L := 4
  T := cert3T
  α b n := ([[0, -6, 0, 6]].getD b []).getD n 0
  β b n := ([[0, 0, -11, 0]].getD b []).getD n 0
  γ b b' n := (([[[0, 1, 0, 0]]].getD b []).getD b' []).getD n 0
  diag := 4
  squares := cert3Squares
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the frequencies and coefficients in dimension four -/
def cert4Rows : List Row :=
  [⟨[0, 0, 0, 1], 0, 88, [1, 0]⟩,
   ⟨[0, 0, 1, -1], 0, 2, [0, 0]⟩,
   ⟨[0, 0, 1, 0], 0, 88, [1, 0]⟩,
   ⟨[0, 0, 1, 1], -10, -47, [0, 1]⟩,
   ⟨[0, 1, -1, -1], 10, 7, [0, 0]⟩,
   ⟨[0, 1, -1, 0], 0, 2, [0, 0]⟩,
   ⟨[0, 1, -1, 1], -10, 7, [0, 0]⟩,
   ⟨[0, 1, 0, -1], 0, 2, [0, 0]⟩,
   ⟨[0, 1, 0, 0], 0, 88, [1, 0]⟩,
   ⟨[0, 1, 0, 1], -10, -47, [0, 1]⟩,
   ⟨[0, 1, 1, -1], -10, 7, [0, 0]⟩,
   ⟨[0, 1, 1, 0], -10, -47, [0, 1]⟩,
   ⟨[0, 1, 1, 1], 10, -47, [0, -1]⟩,
   ⟨[0, 1, 1, 2], 10, 7, [0, 0]⟩,
   ⟨[0, 1, 2, 1], 10, 7, [0, 0]⟩,
   ⟨[0, 2, 1, 1], 10, 7, [0, 0]⟩,
   ⟨[1, -1, -1, 0], 10, 7, [0, 0]⟩,
   ⟨[1, -1, 0, -1], 10, 7, [0, 0]⟩,
   ⟨[1, -1, 0, 0], 0, 2, [0, 0]⟩,
   ⟨[1, -1, 0, 1], -10, 7, [0, 0]⟩,
   ⟨[1, -1, 1, 0], -10, 7, [0, 0]⟩,
   ⟨[1, 0, -1, -1], 10, 7, [0, 0]⟩,
   ⟨[1, 0, -1, 0], 0, 2, [0, 0]⟩,
   ⟨[1, 0, -1, 1], -10, 7, [0, 0]⟩,
   ⟨[1, 0, 0, -1], 0, 2, [0, 0]⟩,
   ⟨[1, 0, 0, 0], 0, 88, [1, 0]⟩,
   ⟨[1, 0, 0, 1], -10, -47, [0, 1]⟩,
   ⟨[1, 0, 1, -1], -10, 7, [0, 0]⟩,
   ⟨[1, 0, 1, 0], -10, -47, [0, 1]⟩,
   ⟨[1, 0, 1, 1], 10, -47, [0, -1]⟩,
   ⟨[1, 0, 1, 2], 10, 7, [0, 0]⟩,
   ⟨[1, 0, 2, 1], 10, 7, [0, 0]⟩,
   ⟨[1, 1, -1, 0], -10, 7, [0, 0]⟩,
   ⟨[1, 1, 0, -1], -10, 7, [0, 0]⟩,
   ⟨[1, 1, 0, 0], -10, -47, [0, 1]⟩,
   ⟨[1, 1, 0, 1], 10, -47, [0, -1]⟩,
   ⟨[1, 1, 0, 2], 10, 7, [0, 0]⟩,
   ⟨[1, 1, 1, 0], 10, -47, [0, -1]⟩,
   ⟨[1, 1, 1, 1], 0, 88, [-1, 0]⟩,
   ⟨[1, 1, 1, 2], 0, 2, [0, 0]⟩,
   ⟨[1, 1, 2, 0], 10, 7, [0, 0]⟩,
   ⟨[1, 1, 2, 1], 0, 2, [0, 0]⟩,
   ⟨[1, 1, 2, 2], -10, 7, [0, 0]⟩,
   ⟨[1, 2, 0, 1], 10, 7, [0, 0]⟩,
   ⟨[1, 2, 1, 0], 10, 7, [0, 0]⟩,
   ⟨[1, 2, 1, 1], 0, 2, [0, 0]⟩,
   ⟨[1, 2, 1, 2], -10, 7, [0, 0]⟩,
   ⟨[1, 2, 2, 1], -10, 7, [0, 0]⟩,
   ⟨[2, 0, 1, 1], 10, 7, [0, 0]⟩,
   ⟨[2, 1, 0, 1], 10, 7, [0, 0]⟩,
   ⟨[2, 1, 1, 0], 10, 7, [0, 0]⟩,
   ⟨[2, 1, 1, 1], 0, 2, [0, 0]⟩,
   ⟨[2, 1, 1, 2], -10, 7, [0, 0]⟩,
   ⟨[2, 1, 2, 1], -10, 7, [0, 0]⟩,
   ⟨[2, 2, 1, 1], -10, 7, [0, 0]⟩]
/-- the displacements `D τ` at the nodes in dimension four -/
def cert4T : List ℕ → List ℤ
  | [0, 0, 0, 0] => [0, 0, 0, 0]
  | [0, 0, 0, 1] => [2, 2, 2, -3]
  | [0, 0, 1, 0] => [2, 2, -3, 2]
  | [0, 0, 1, 1] => [2, 2, -3, -3]
  | [0, 1, 0, 0] => [2, -3, 2, 2]
  | [0, 1, 0, 1] => [2, -3, 2, -3]
  | [0, 1, 1, 0] => [2, -3, -3, 2]
  | [0, 1, 1, 1] => [-12, 3, 3, 3]
  | [1, 0, 0, 0] => [-3, 2, 2, 2]
  | [1, 0, 0, 1] => [-3, 2, 2, -3]
  | [1, 0, 1, 0] => [-3, 2, -3, 2]
  | [1, 0, 1, 1] => [3, -12, 3, 3]
  | [1, 1, 0, 0] => [-3, -3, 2, 2]
  | [1, 1, 0, 1] => [3, 3, -12, 3]
  | [1, 1, 1, 0] => [3, 3, 3, -12]
  | [1, 1, 1, 1] => [3, 3, 3, 3]
  | _ => []
/-- the remaining squares of the leading Hessian at the nodes in dimension four -/
def cert4Squares : List ℕ → List (ℤ × List ℤ)
  | [0, 0, 0, 0] => [(480, [1, 0, 0, 0]), (480, [0, 1, 0, 0]), (480, [0, 0, 1, 0]), (480, [0, 0, 0, 1]), (520, [1, 1, 1, 1])]
  | [0, 0, 0, 1] => [(80, [1, 0, 0, 0]), (80, [0, 1, 0, 0]), (80, [0, 0, 1, 0]), (80, [0, 0, 0, 1]), (120, [1, 1, 1, 1])]
  | [0, 0, 1, 0] => [(80, [1, 0, 0, 0]), (80, [0, 1, 0, 0]), (80, [0, 0, 1, 0]), (80, [0, 0, 0, 1]), (120, [1, 1, 1, 1])]
  | [0, 0, 1, 1] => [(80, [1, 0, 0, 0]), (80, [0, 1, 0, 0]), (80, [0, 0, 1, 0]), (80, [0, 0, 0, 1]), (120, [1, 1, 1, 1])]
  | [0, 1, 0, 0] => [(80, [1, 0, 0, 0]), (80, [0, 1, 0, 0]), (80, [0, 0, 1, 0]), (80, [0, 0, 0, 1]), (120, [1, 1, 1, 1])]
  | [0, 1, 0, 1] => [(80, [1, 0, 0, 0]), (80, [0, 1, 0, 0]), (80, [0, 0, 1, 0]), (80, [0, 0, 0, 1]), (120, [1, 1, 1, 1])]
  | [0, 1, 1, 0] => [(80, [1, 0, 0, 0]), (80, [0, 1, 0, 0]), (80, [0, 0, 1, 0]), (80, [0, 0, 0, 1]), (120, [1, 1, 1, 1])]
  | [0, 1, 1, 1] => [(40, [1, 1, 1, 1])]
  | [1, 0, 0, 0] => [(80, [1, 0, 0, 0]), (80, [0, 1, 0, 0]), (80, [0, 0, 1, 0]), (80, [0, 0, 0, 1]), (120, [1, 1, 1, 1])]
  | [1, 0, 0, 1] => [(80, [1, 0, 0, 0]), (80, [0, 1, 0, 0]), (80, [0, 0, 1, 0]), (80, [0, 0, 0, 1]), (120, [1, 1, 1, 1])]
  | [1, 0, 1, 0] => [(80, [1, 0, 0, 0]), (80, [0, 1, 0, 0]), (80, [0, 0, 1, 0]), (80, [0, 0, 0, 1]), (120, [1, 1, 1, 1])]
  | [1, 0, 1, 1] => [(40, [1, 1, 1, 1])]
  | [1, 1, 0, 0] => [(80, [1, 0, 0, 0]), (80, [0, 1, 0, 0]), (80, [0, 0, 1, 0]), (80, [0, 0, 0, 1]), (120, [1, 1, 1, 1])]
  | [1, 1, 0, 1] => [(40, [1, 1, 1, 1])]
  | [1, 1, 1, 0] => [(40, [1, 1, 1, 1])]
  | [1, 1, 1, 1] => [(40, [1, 1, 1, 1])]
  | _ => []
/-- the certificate in dimension four -/
def cert4 : Cert where
  rows := cert4Rows
  nR := 2
  D := 5
  Δ := 8
  L := 19
  T := cert4T
  α b n := ([[0, -30, -90, -210, -60, 0, 60, 210, 120, 30, 0, 0, -120, 0, 0, 0, 0, 0, 90],
    [0, -10, -30, -30, -20, 0, -20, 70, 40, -30, 0, 0, 120, 0, 0, 0, 0, 0, -90]].getD b []).getD n 0
  β b n := ([[0, 141, 327, -281, -282, -30, 0, -147, 84, -141, 0, 0, -172, 0, 0, 10, 0, 0, -63],
    [0, 47, 109, -239, -94, -10, -188, -49, 28, 141, 0, 0, 172, 0, 0, -10, 0, 0, 63]].getD b []).getD n 0
  γ b b' n := (([[[0, 0, 3, 4, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    [0, 3, 0, 0, 6, 0, -6, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    [[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 2, 0, 2, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0]]].getD b []).getD b' []).getD n 0
  diag := 40
  squares := cert4Squares
end SGF.Trig
namespace SGF
open Trig
-- Lemma 5.6, l. 6715–6726
theorem cubature_three_four :
    LatticeCubature 3 (3 / 4) (11 / 12 * (3 / 4)) False ∧ LatticeCubature 4 (4 / 5) (7 / 8 * (4 / 5)) False := by sorry
end SGF
namespace SGF.Nine
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- a frequency on the first nine coordinates: entries `m`, sine coefficient `(b0 + α b1)/160`,
cosine coefficient `(a0 + α a1)/160`, character `ξ^x η^y ζ^z` and parity `κ` of the first eight -/
structure Row where
  m : List ℤ
  b0 : ℤ
  b1 : ℤ
  a0 : ℤ
  a1 : ℤ
  x : ℕ
  y : ℕ
  z : ℕ
  κ : ℕ
/-- the frequencies on the first nine coordinates with their coefficients -/
def rows : List Row :=
  [⟨[0, 0, 0, 1, 1, 1, 1, 1, -1], -10, 0, 0, 0, 1, 0, 0, 1⟩,
   ⟨[0, 0, 0, 1, 1, 1, 1, -1, 1], 10, 0, 0, 0, 1, 0, 0, 1⟩,
   ⟨[0, 0, 0, 1, 1, 1, -1, 1, 1], 10, 0, 0, 0, 1, 0, 0, 1⟩,
   ⟨[0, 0, 0, 1, 1, 1, -1, -1, -1], -10, 0, 0, 0, 1, 0, 0, 1⟩,
   ⟨[0, 0, 0, 1, 1, -1, 1, 1, 1], 10, 0, 0, 0, 1, 0, 0, 1⟩,
   ⟨[0, 0, 0, 1, 1, -1, 1, -1, -1], -10, 0, 0, 0, 1, 0, 0, 1⟩,
   ⟨[0, 0, 0, 1, 1, -1, -1, 1, -1], -10, 0, 0, 0, 1, 0, 0, 1⟩,
   ⟨[0, 0, 0, 1, 1, -1, -1, -1, 1], 10, 0, 0, 0, 1, 0, 0, 1⟩,
   ⟨[0, 0, 0, 1, -1, 1, 1, 1, 1], 10, 0, 0, 0, 1, 0, 0, 1⟩,
   ⟨[0, 0, 0, 1, -1, 1, 1, -1, -1], -10, 0, 0, 0, 1, 0, 0, 1⟩,
   ⟨[0, 0, 0, 1, -1, 1, -1, 1, -1], -10, 0, 0, 0, 1, 0, 0, 1⟩,
   ⟨[0, 0, 0, 1, -1, 1, -1, -1, 1], 10, 0, 0, 0, 1, 0, 0, 1⟩,
   ⟨[0, 0, 0, 1, -1, -1, 1, 1, -1], -10, 0, 0, 0, 1, 0, 0, 1⟩,
   ⟨[0, 0, 0, 1, -1, -1, 1, -1, 1], 10, 0, 0, 0, 1, 0, 0, 1⟩,
   ⟨[0, 0, 0, 1, -1, -1, -1, 1, 1], 10, 0, 0, 0, 1, 0, 0, 1⟩,
   ⟨[0, 0, 0, 1, -1, -1, -1, -1, -1], -10, 0, 0, 0, 1, 0, 0, 1⟩,
   ⟨[1, 1, 1, 0, 0, 0, 0, 0, 1], -40, 0, 0, 0, 1, 0, 0, 0⟩,
   ⟨[1, 1, -1, 0, 0, 0, 0, 0, -1], 40, 0, 0, 0, 1, 0, 0, 0⟩,
   ⟨[1, -1, 1, 0, 0, 0, 0, 0, -1], 40, 0, 0, 0, 1, 0, 0, 0⟩,
   ⟨[1, -1, -1, 0, 0, 0, 0, 0, 1], -40, 0, 0, 0, 1, 0, 0, 0⟩,
   ⟨[2, 0, 0, 1, -1, 0, 0, 0, 0], 6, 0, 0, 0, 0, 1, 0, 0⟩,
   ⟨[2, 0, 0, -1, 1, 0, 0, 0, 0], -6, 0, 0, 0, 0, 1, 0, 0⟩,
   ⟨[0, 2, 0, 1, -1, 0, 0, 0, 0], 6, 0, 0, 0, 0, 1, 0, 0⟩,
   ⟨[0, 2, 0, -1, 1, 0, 0, 0, 0], -6, 0, 0, 0, 0, 1, 0, 0⟩,
   ⟨[0, 0, 2, 1, -1, 0, 0, 0, 0], 6, 0, 0, 0, 0, 1, 0, 0⟩,
   ⟨[0, 0, 2, -1, 1, 0, 0, 0, 0], -6, 0, 0, 0, 0, 1, 0, 0⟩,
   ⟨[0, 0, 0, 1, -1, 2, 0, 0, 0], -8, 0, 0, 0, 0, 1, 0, 0⟩,
   ⟨[0, 0, 0, 1, -1, -2, 0, 0, 0], -8, 0, 0, 0, 0, 1, 0, 0⟩,
   ⟨[0, 0, 0, 1, -1, 0, 2, 0, 0], -8, 0, 0, 0, 0, 1, 0, 0⟩,
   ⟨[0, 0, 0, 1, -1, 0, -2, 0, 0], -8, 0, 0, 0, 0, 1, 0, 0⟩,
   ⟨[0, 0, 0, 1, -1, 0, 0, 2, 0], -3, 0, 0, 0, 0, 1, 0, 0⟩,
   ⟨[0, 0, 0, 1, -1, 0, 0, -2, 0], -3, 0, 0, 0, 0, 1, 0, 0⟩,
   ⟨[0, 0, 0, 1, -1, 0, 0, 0, 2], 0, 10, 0, 0, 0, 1, 0, 0⟩,
   ⟨[0, 0, 0, 1, -1, 0, 0, 0, -2], 0, 10, 0, 0, 0, 1, 0, 0⟩,
   ⟨[2, 0, 0, 0, 0, 1, -1, 0, 0], 6, 0, 0, 0, 0, 0, 1, 0⟩,
   ⟨[2, 0, 0, 0, 0, -1, 1, 0, 0], -6, 0, 0, 0, 0, 0, 1, 0⟩,
   ⟨[0, 2, 0, 0, 0, 1, -1, 0, 0], 6, 0, 0, 0, 0, 0, 1, 0⟩,
   ⟨[0, 2, 0, 0, 0, -1, 1, 0, 0], -6, 0, 0, 0, 0, 0, 1, 0⟩,
   ⟨[0, 0, 2, 0, 0, 1, -1, 0, 0], 6, 0, 0, 0, 0, 0, 1, 0⟩,
   ⟨[0, 0, 2, 0, 0, -1, 1, 0, 0], -6, 0, 0, 0, 0, 0, 1, 0⟩,
   ⟨[0, 0, 0, 2, 0, 1, -1, 0, 0], -8, 0, 0, 0, 0, 0, 1, 0⟩,
   ⟨[0, 0, 0, 2, 0, -1, 1, 0, 0], 8, 0, 0, 0, 0, 0, 1, 0⟩,
   ⟨[0, 0, 0, 0, 2, 1, -1, 0, 0], -8, 0, 0, 0, 0, 0, 1, 0⟩,
   ⟨[0, 0, 0, 0, 2, -1, 1, 0, 0], 8, 0, 0, 0, 0, 0, 1, 0⟩,
   ⟨[0, 0, 0, 0, 0, 1, -1, 2, 0], -3, 0, 0, 0, 0, 0, 1, 0⟩,
   ⟨[0, 0, 0, 0, 0, 1, -1, -2, 0], -3, 0, 0, 0, 0, 0, 1, 0⟩,
   ⟨[0, 0, 0, 0, 0, 1, -1, 0, 2], 0, 10, 0, 0, 0, 0, 1, 0⟩,
   ⟨[0, 0, 0, 0, 0, 1, -1, 0, -2], 0, 10, 0, 0, 0, 0, 1, 0⟩,
   ⟨[1, 1, 1, 1, -1, 0, 0, 0, -1], 0, 0, 20, 10, 1, 1, 0, 0⟩,
   ⟨[1, 1, 1, -1, 1, 0, 0, 0, -1], 0, 0, -20, -10, 1, 1, 0, 0⟩,
   ⟨[1, 1, -1, 1, -1, 0, 0, 0, 1], 0, 0, -20, -10, 1, 1, 0, 0⟩,
   ⟨[1, 1, -1, -1, 1, 0, 0, 0, 1], 0, 0, 20, 10, 1, 1, 0, 0⟩,
   ⟨[1, -1, 1, 1, -1, 0, 0, 0, 1], 0, 0, -20, -10, 1, 1, 0, 0⟩,
   ⟨[1, -1, 1, -1, 1, 0, 0, 0, 1], 0, 0, 20, 10, 1, 1, 0, 0⟩,
   ⟨[1, -1, -1, 1, -1, 0, 0, 0, -1], 0, 0, 20, 10, 1, 1, 0, 0⟩,
   ⟨[1, -1, -1, -1, 1, 0, 0, 0, -1], 0, 0, -20, -10, 1, 1, 0, 0⟩,
   ⟨[1, 1, 1, 0, 0, 1, -1, 0, -1], 0, 0, 20, 10, 1, 0, 1, 0⟩,
   ⟨[1, 1, 1, 0, 0, -1, 1, 0, -1], 0, 0, -20, -10, 1, 0, 1, 0⟩,
   ⟨[1, 1, -1, 0, 0, 1, -1, 0, 1], 0, 0, -20, -10, 1, 0, 1, 0⟩,
   ⟨[1, 1, -1, 0, 0, -1, 1, 0, 1], 0, 0, 20, 10, 1, 0, 1, 0⟩,
   ⟨[1, -1, 1, 0, 0, 1, -1, 0, 1], 0, 0, -20, -10, 1, 0, 1, 0⟩,
   ⟨[1, -1, 1, 0, 0, -1, 1, 0, 1], 0, 0, 20, 10, 1, 0, 1, 0⟩,
   ⟨[1, -1, -1, 0, 0, 1, -1, 0, -1], 0, 0, 20, 10, 1, 0, 1, 0⟩,
   ⟨[1, -1, -1, 0, 0, -1, 1, 0, -1], 0, 0, -20, -10, 1, 0, 1, 0⟩,
   ⟨[0, 0, 0, 1, -1, 1, -1, 0, 0], 0, 0, 64, 0, 0, 1, 1, 0⟩,
   ⟨[0, 0, 0, 1, -1, -1, 1, 0, 0], 0, 0, -64, 0, 0, 1, 1, 0⟩,
   ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0], 0, 0, 0, 0, 0, 0, 0, 0⟩,
   ⟨[0, 0, 0, 1, 1, 0, 0, 0, 0], 0, 0, 0, 0, 0, 1, 0, 0⟩,
   ⟨[0, 0, 0, 0, 0, 1, 1, 0, 0], 0, 0, 0, 0, 0, 0, 1, 0⟩,
   ⟨[0, 0, 0, 0, 0, 0, 0, 1, -1], 0, 0, 0, 0, 1, 1, 1, 1⟩,
   ⟨[2, 0, 0, 0, 0, 0, 0, 1, 1], 0, 0, 0, 0, 1, 1, 1, 1⟩,
   ⟨[2, 0, 0, 0, 0, 0, 0, -1, -1], 0, 0, 0, 0, 1, 1, 1, 1⟩,
   ⟨[0, 2, 0, 0, 0, 0, 0, 1, 1], 0, 0, 0, 0, 1, 1, 1, 1⟩,
   ⟨[0, 2, 0, 0, 0, 0, 0, -1, -1], 0, 0, 0, 0, 1, 1, 1, 1⟩,
   ⟨[0, 0, 2, 0, 0, 0, 0, 1, 1], 0, 0, 0, 0, 1, 1, 1, 1⟩,
   ⟨[0, 0, 2, 0, 0, 0, 0, -1, -1], 0, 0, 0, 0, 1, 1, 1, 1⟩,
   ⟨[0, 0, 0, 2, 0, 0, 0, 1, 1], 0, 0, 0, 0, 1, 1, 1, 1⟩,
   ⟨[0, 0, 0, 2, 0, 0, 0, -1, -1], 0, 0, 0, 0, 1, 1, 1, 1⟩,
   ⟨[0, 0, 0, 0, 2, 0, 0, 1, 1], 0, 0, 0, 0, 1, 1, 1, 1⟩,
   ⟨[0, 0, 0, 0, 2, 0, 0, -1, -1], 0, 0, 0, 0, 1, 1, 1, 1⟩,
   ⟨[0, 0, 0, 0, 0, 2, 0, 1, 1], 0, 0, 0, 0, 1, 1, 1, 1⟩,
   ⟨[0, 0, 0, 0, 0, 2, 0, -1, -1], 0, 0, 0, 0, 1, 1, 1, 1⟩,
   ⟨[0, 0, 0, 0, 0, 0, 2, 1, 1], 0, 0, 0, 0, 1, 1, 1, 1⟩,
   ⟨[0, 0, 0, 0, 0, 0, 2, -1, -1], 0, 0, 0, 0, 1, 1, 1, 1⟩]
end SGF.Nine
section
open Real
namespace SGF.Nine
open SGF.Trig
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- index of the rows on the first nine coordinates -/
abbrev K0 := Fin rows.length
end SGF.Nine
-- Lemma 5.8, l. 7000–7009
open SGF SGF.Trig SGF.Nine in
theorem SGF.cubature_nine {d : ℕ} (hd : 9 ≤ d) : HasInterpolatedCubature (standardPeriods d) 8 6 1 True := by sorry
end
section
open scoped ContDiff
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `u` is real, bounded below by a positive constant, with finite Fourier measure of compact support;
the complex measure is written as a bounded density against a finite measure -/
def IsFactor (u : V → ℝ) : Prop :=
  (∃ c > 0, ∀ w, c ≤ u w) ∧ ∃ (ν : Measure V) (θ : V → ℂ) (K : ℝ), IsFiniteMeasure ν ∧ Measurable θ ∧
    (∀ x, ‖θ x‖ ≤ 1) ∧ ν (Metric.closedBall 0 K)ᶜ = 0 ∧
    ∀ w, (u w : ℂ) = ∫ x, Complex.exp (Complex.I * (⟪x, w⟫ : ℝ)) * θ x ∂ν
/-- convolution with the centred Gaussian of variance `a` -/
def heat (a : ℝ) (u : V → ℝ) (x : V) : ℝ := ∫ g, u (x + √a • g) ∂stdGaussian V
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
end SGF
end
section
open scoped ContDiff
namespace SGF.Arr
section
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
end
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
/-- the same data with another constant `B₀` -/
def withB (B₀ : ℝ) : Data d N := { D with B₀ := B₀ }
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
/-- the second density of l. 6494 -/
def βd (a : ℝ) (X : Fin N × D.𝓛 → E d) (e : E d → ℝ) (w : E d) : ℝ := g w * D.cX ϑ a X e w * (D.ρ a X (D.Az w) / D.ρR a X (D.Az w))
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
end
section
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}
-- N153, l. 7825
/-- **l. 7837–7838**: the Fourier mass of the change after the multiplier `T_a` -/
theorem motion_mass (hD : D.OK) (hϑ : IsSymbol ϑ D.θ₁ D.θ₂) : ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X →
    HasBand (D.θ₂ / a) (C * a⁻¹ ^ C * D.r a) fun y => D.Tμ ϑ a X y - D.Tμ ϑ a 0 y := by sorry
-- N140, l. 6464
/-- **N140, l. 6453–6466**: the Fourier bound of the bracket, and the existence, the bound and the uniqueness of the inverse heat transform of the
added term -/
theorem inverse_heat (hD : D.OK) (hd : 0 < d) (hχ : IsSymbol χ (D.δ / 2) D.δ) : ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X →
    HasBand (D.us / a) (C * a⁻¹ ^ C * (D.t a)⁻¹ ^ D.J) (D.bracket χ a X) ∧ ∃! e : E d → ℝ, D.IsInverse χ a X e ∧
      HasBand (D.us / a) (C * a⁻¹ ^ C * (D.t a)⁻¹ ^ D.J * Real.exp (D.us ^ 2 / (2 * a ^ 2))) e := by sorry
-- N140, l. 6464
/-- **l. 6466–6482**: the factor with the added term: the bound of the added term, `c_X` is positive and analytic, and it converges to `u` in every `C_b^j` -/
theorem cutoff_factor (hD : D.OK) (hd : 0 < d) (hϑ : IsSymbol ϑ D.θ₁ D.θ₂) (hχ : IsSymbol χ (D.δ / 2) D.δ) :
    (∀ j : ℕ, ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e → ∀ i ≤ j, ∀ w,
        ‖iteratedFDeriv ℝ i (fun w => D.l a * e w) w‖ ≤ C * a⁻¹ ^ C * D.l a * (D.t a)⁻¹ ^ D.J * Real.exp (D.us ^ 2 / (2 * a ^ 2)) ∧
        C * a⁻¹ ^ C * D.l a * (D.t a)⁻¹ ^ D.J * Real.exp (D.us ^ 2 / (2 * a ^ 2)) = C * a⁻¹ ^ C * Real.exp (-((D.B - D.J) * D.b / a ^ 2))) ∧
      (∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e →
        AnalyticOnNhd ℝ (D.cX ϑ a X e) univ ∧ ∃ m : ℝ, 0 < m ∧ ∀ w, m ≤ D.cX ϑ a X e w) ∧
      ∀ (j : ℕ) (η : ℝ), 0 < η → ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e → ∀ w,
        ‖iteratedFDeriv ℝ j (fun w => D.cX ϑ a X e w - D.u w) w‖ ≤ η := by sorry
-- N140, l. 6464
/-- **l. 6483–6484** -/
theorem heat_cutoff_factor (hD : D.OK) (hd : 0 < d) (hϑ : IsSymbol ϑ D.θ₁ D.θ₂) (hχ : IsSymbol χ (D.δ / 2) D.δ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e → ∀ w, heat 1 (D.cX ϑ a X e) w - D.ρ a X w =
      (heat 1 (fun w => D.u w * D.Tμ ϑ a X w) w - D.ρ a X w) + D.l a * D.bracket χ a X w := by sorry
-- N139, l. 6370
/-- **l. 6366–6371, (eq:high)** -/
theorem high_frequency (hD : D.OK) (hϑ : IsSymbol ϑ D.θ₁ D.θ₂) (j : ℕ) : ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ i ≤ j, ∀ y,
    ‖iteratedFDeriv ℝ i (fun y => heat 1 (fun w => D.u w * D.Tμ ϑ a X w) y - D.ρ a X y) y‖ ≤ C * a⁻¹ ^ C * Real.exp (-(D.θ₀ ^ 2 / (2 * a ^ 2))) := by sorry
-- N139, l. 6370
/-- **l. 6416–6419**: the decomposition of `ρ_X - H u` and `ρ_X → H u` in every `C_b^j`, uniformly in the motions -/
theorem heat_array_limit (hD : D.OK) (hϑ : IsSymbol ϑ D.θ₁ D.θ₂) :
    (∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ y, D.ρ a X y - heat 1 D.u y =
        heat 1 (fun w => D.u w * (D.Tμ ϑ a X w - 1)) y - (heat 1 (fun w => D.u w * D.Tμ ϑ a X w) y - D.ρ a X y)) ∧
      ∀ (j : ℕ) (η : ℝ), 0 < η → ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ y, ‖iteratedFDeriv ℝ j (fun y => D.ρ a X y - heat 1 D.u y) y‖ ≤ η := by sorry
-- N140, l. 6464
/-- **l. 6427–6432** -/
theorem cutoff_heat_array (hD : D.OK) (hχ : IsSymbol χ (D.δ / 2) D.δ) (j : ℕ) : ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ i ≤ j, ∀ y,
    ‖iteratedFDeriv ℝ i (fun y => D.Ψ χ a X y - D.ρ a X y) y‖ ≤ C * a⁻¹ ^ C * Real.exp (-(D.δ ^ 2 / (16 * a ^ 2))) := by sorry
-- N140, l. 6464
/-- **l. 6433–6446**: `T_a μ_X` and `Ψ_X` are Fourier transforms of finite measures of compact support, with polynomial bounds, and these depend
continuously in total variation on the motions -/
theorem finite_fourier_measures (hD : D.OK) (hϑ : IsSymbol ϑ D.θ₁ D.θ₂) (hχ : IsSymbol χ (D.δ / 2) D.δ) :
    (∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → HasBand (D.θ₂ / a) (C * a⁻¹ ^ C) (D.Tμ ϑ a X) ∧ HasBand (D.δ / a) (C * a⁻¹ ^ C) (D.Ψ χ a X)) ∧
      ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ η : ℝ, 0 < η → ∃ ζ : ℝ, 0 < ζ ∧ ∀ X', D.IsMotion a X' → (∀ j, ‖X' j - X j‖ ≤ ζ) →
        HasBand (D.θ₂ / a) η (fun y => D.Tμ ϑ a X' y - D.Tμ ϑ a X y) ∧ HasBand (D.δ / a) η (fun y => D.Ψ χ a X' y - D.Ψ χ a X y) := by sorry
-- N141, l. 6560
/-- **l. 6508–6515**: for `|w|_∞ ≤ v R` every omitted site is far from `A w`, the truncation error there is `O(e^{-cR²})` in `C²`, and `ρ_X` is bounded
below. The constants do not depend on `B₀` -/
theorem truncation_interior (hF : Full D ϑ χ) {v : ℝ} (hv : 1 < v) (hvα : ∀ i, v * D.α i < 1) : ∃ c C m : ℝ, 0 < c ∧ 0 < m ∧ ∀ B₀ : ℝ, 0 < B₀ →
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, (D.withB B₀).IsMotion a X → (∀ y, m ≤ (D.withB B₀).ρ a X y) ∧ ∀ w : E d, (∀ i, |w i| ≤ v * (D.withB B₀).R a) →
      (∀ j ∉ (D.withB B₀).ret a, (1 - v * ⨆ i, D.α i) * (D.withB B₀).R a ≤ ‖(D.withB B₀).pos a X j - D.Az w‖) ∧
      ∀ i ≤ 2, ‖iteratedFDeriv ℝ i (fun w => (D.withB B₀).ρR a X (D.Az w) - (D.withB B₀).ρ a X (D.Az w)) w‖ ≤ C * Real.exp (-(c * (D.withB B₀).R a ^ 2)) := by sorry
-- N141, l. 6560
/-- **l. 6539–6540**: at a fixed small scale `∇ log (F/G)` is continuous in the motions and in the point -/
theorem gradient_continuous (hF : Full D ϑ χ) : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ (X : ℕ → Fin N × D.𝓛 → E d) (Y : Fin N × D.𝓛 → E d) (e : ℕ → E d → ℝ) (e' : E d → ℝ)
    (z : ℕ → E d) (y : E d), (∀ n, D.IsMotion a (X n)) → D.IsMotion a Y → (∀ n, D.IsInverse χ a (X n) (e n)) → D.IsInverse χ a Y e' →
      (∀ j, Tendsto (fun n => X n j) atTop (𝓝 (Y j))) → Tendsto z atTop (𝓝 y) →
      Tendsto (fun n => gradient (D.fX ϑ a (X n) (e n)) (z n)) atTop (𝓝 (gradient (D.fX ϑ a Y e') y)) := by sorry
end
end SGF.Arr
end
section
open scoped ContDiff Nat
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}
-- N141, l. 6560
/-- **l. 6515–6521**: the lower bound of `ρ_R(Aw)` at every `w` -/
theorem truncated_lower_bound (hF : Full D ϑ χ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ B₀ : ℝ, 0 < B₀ → ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, (D.withB B₀).IsMotion a X →
    ∀ w : E d, c * a ^ d * Real.exp (-(1 / 2) * ∑ j, (max (D.α j * |w j| - (D.withB B₀).R a) 0 + C * a) ^ 2) ≤ (D.withB B₀).ρR a X (D.Az w) := by sorry
-- N141, l. 6560; N218, l. 10116
/-- **l. 6522–6532**: the three inequalities; `C` in the second one is any constant, in the text the one of the lower bound -/
theorem exterior_inequalities (hF : Full D ϑ χ) {α' : ℝ} (hα : ∀ i, D.α i < α') (hα0 : 0 < α') (hα1 : α' < 1) :
    (∀ a : ℝ, 0 < a → ∀ z ∈ D.box a, ∀ (w : E d) (j : Fin d), max (D.α j * |w j| - D.R a) 0 ≤ (⨆ i, D.α i) * |w j - D.α j * z j| + 2 * D.r a) ∧
      (∀ C : ℝ, 0 < C → ∃ C' : ℝ, ∀ B₀ : ℝ, 0 < B₀ → ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ z ∈ (D.withB B₀).box a, ∀ w : E d,
        ∑ j, (max (D.α j * |w j| - (D.withB B₀).R a) 0 + C * a) ^ 2 ≤ α' ^ 2 * ‖w - D.Az z‖ ^ 2 + C') ∧
      ∃ C : ℝ, ∀ B₀ : ℝ, 0 < B₀ → ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, (D.withB B₀).IsMotion a X → ∀ z ∈ (D.withB B₀).box a, ∀ w : E d, ∀ i ≤ 2,
        ‖iteratedFDeriv ℝ i (fun z => g (w - D.Az z)) z‖ / (D.withB B₀).ρR a X (D.Az w) ≤
          C * a⁻¹ ^ d * (1 + ‖w - D.Az z‖ ^ 2) * Real.exp (-((1 - α' ^ 2) * ‖w - D.Az z‖ ^ 2 / 2)) := by sorry
end SGF.Arr
end
section
open scoped ContDiff
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}
-- N141, l. 6560
/-- **l. 6505–6540**: `e^{-|Az|²/2} F(Dz)` is the full heat integral `(H c_X)(Az)` up to `O(a^{-d} e^{-cR²})` in `C²`, uniformly on the box; `β` has a
Gaussian moment. The constants do not depend on `B₀` -/
theorem truncated_heat (hF : Full D ϑ χ) {v : ℝ} (hv : 1 < v) (hvα : ∀ i, v * D.α i < 1) : ∃ c C : ℝ, 0 < c ∧ ∀ B₀ : ℝ, 0 < B₀ → ∀ᶠ a in 𝓝[>] (0 : ℝ),
    ∀ X, (D.withB B₀).IsMotion a X → ∀ e, (D.withB B₀).IsInverse χ a X e →
      (∃ b : ℝ, 0 < b ∧ Integrable fun w => (D.withB B₀).βd ϑ a X e w * Real.exp (b * ‖w‖ ^ 2)) ∧ ∀ z ∈ (D.withB B₀).box a,
      (∀ w : E d, (∃ i, v * (D.withB B₀).R a < |w i|) → c * (D.withB B₀).R a ≤ ‖w - D.Az z‖) ∧
      ∀ i ≤ 2, ‖iteratedFDeriv ℝ i (fun z => Real.exp (-‖D.Az z‖ ^ 2 / 2) * (D.withB B₀).FD ϑ a X e z - heat 1 ((D.withB B₀).cX ϑ a X e) (D.Az z)) z‖ ≤
        C * a⁻¹ ^ d * Real.exp (-(c * (D.withB B₀).R a ^ 2)) := by sorry
-- N143, l. 6632
theorem second_factor_limit (hF : Full D ϑ χ) : (∀ (k : ℕ) (η : ℝ), 0 < η → ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e → ∀ w,
      ‖iteratedFDeriv ℝ k (fun w => D.cX ϑ a X e w * D.ρ a X (D.Az w) - D.u w * heat 1 D.u (D.Az w)) w‖ ≤ η) ∧
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e → ∀ w, m ≤ D.cX ϑ a X e w * D.ρ a X (D.Az w) := by sorry
-- N142, l. 6605
/-- **l. 6586–6592** -/
theorem ratio_derivatives (hF : Full D ϑ χ) (hR : SmallResidual D ϑ χ) {η : ℝ} (hη : 0 < η) : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X →
    ∀ e, D.IsInverse χ a X e → (∀ z ∈ D.box a, |D.hX ϑ a X e z| ≤ η) ∧ ∀ j ∈ D.ret a, gradient (D.P (D.t a)) (a⁻¹ • D.pos0 a j) = 0 ∧
      ‖gradient (D.hX ϑ a X e) (D.pos0 a j)‖ ≤ η * (D.l a * D.r a ^ 2) ∧ ∀ z, ‖z - D.pos0 a j‖ ≤ 2 * D.r a →
        ‖iteratedFDeriv ℝ 2 (D.hX ϑ a X e) z - (D.l a * a⁻¹ ^ 2) • iteratedFDeriv ℝ 2 (D.P (D.t a)) (a⁻¹ • D.pos0 a j)‖ ≤ η * (D.l a * a⁻¹ ^ 2) := by sorry
-- N142, l. 6605
/-- **l. 6593–6604** -/
theorem log_ratio_concave (hF : Full D ϑ χ) (hR : SmallResidual D ϑ χ) : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ η : ℝ, 0 < η → ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X →
    ∀ e, D.IsInverse χ a X e → ∀ j ∈ D.ret a, ‖gradient (D.fX ϑ a X e) (D.pos0 a j)‖ ≤ η * (D.l a * D.r a ^ 2) ∧
      (∀ z, ‖z - D.pos0 a j‖ ≤ 2 * D.r a → ∀ v, iteratedFDeriv ℝ 2 (D.fX ϑ a X e) z ![v, v] =
          iteratedFDeriv ℝ 2 (D.hX ϑ a X e) z ![v, v] / (1 + D.hX ϑ a X e z) - ⟪gradient (D.hX ϑ a X e) z, v⟫ ^ 2 / (1 + D.hX ϑ a X e z) ^ 2 ∧
        iteratedFDeriv ℝ 2 (D.fX ϑ a X e) z ![v, v] ≤ -(c₁ * D.l a * a⁻¹ ^ 2) * ‖v‖ ^ 2) ∧
      ∀ z, ‖z - D.pos0 a j‖ = D.r a → ⟪z - D.pos0 a j, gradient (D.fX ϑ a X e) z⟫ ≤ η * (D.l a * D.r a ^ 3) - c₁ * D.l a * D.r a ^ 2 / a ^ 2 ∧
        η * (D.l a * D.r a ^ 3) - c₁ * D.l a * D.r a ^ 2 / a ^ 2 < 0 := by sorry
-- N142, l. 6605
/-- **l. 6605–6611, (N142)**: the map to the projections has a fixed point, written as the projection inequality, and at every fixed point all
coordinates are interior and critical -/
theorem interior_critical_points (hF : Full D ϑ χ) (hR : SmallResidual D ϑ χ) : ∀ᶠ a in 𝓝[>] (0 : ℝ),
    (∃ X, D.IsMotion a X ∧ ∃ e, D.IsInverse χ a X e ∧ ∀ j ∈ D.ret a, ∀ y, ‖y - D.pos0 a j‖ ≤ D.r a →
        ⟪gradient (D.fX ϑ a X e) (D.pos a X j), y - D.pos a X j⟫ ≤ 0) ∧
      ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e → (∀ j ∈ D.ret a, ∀ y, ‖y - D.pos0 a j‖ ≤ D.r a →
        ⟪gradient (D.fX ϑ a X e) (D.pos a X j), y - D.pos a X j⟫ ≤ 0) → ∀ j ∈ D.ret a, ‖X j‖ < D.r a ∧ gradient (D.fX ϑ a X e) (D.pos a X j) = 0 := by sorry
-- N141, l. 6560
/-- **l. 6541–6560** -/
theorem oscillatory_difference (hF : Full D ϑ χ) : ∃ B₁ : ℝ, 0 < B₁ ∧ ∀ B₀ : ℝ, B₁ ≤ B₀ → ∃ C m : ℝ, 0 < m ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ),
    ∀ X, (D.withB B₀).IsMotion a X → ∀ e, (D.withB B₀).IsInverse χ a X e → ∀ z ∈ (D.withB B₀).box a, m ≤ (D.withB B₀).ρR a X (D.Az z) ∧ ∀ i ≤ 2,
      ‖iteratedFDeriv ℝ i (fun z => Real.exp (-‖D.Az z‖ ^ 2 / 2) * ((D.withB B₀).FD ϑ a X e z - (D.withB B₀).GD a X z) -
          D.l a * (D.withB B₀).Ψ χ a X (D.Az z) * D.Pa a z) z‖ ≤ C * a⁻¹ ^ C * Real.exp (-(D.θ₀ ^ 2 / (2 * a ^ 2))) ∧
      ‖iteratedFDeriv ℝ i (fun z => (D.withB B₀).ρR a X (D.Az z)) z‖ ≤ C ∧
      ‖iteratedFDeriv ℝ i (fun z => ((D.withB B₀).hX ϑ a X e z - D.l a * D.Pa a z) -
          D.l a * D.Pa a z * (((D.withB B₀).Ψ χ a X (D.Az z) - (D.withB B₀).ρR a X (D.Az z)) / (D.withB B₀).ρR a X (D.Az z))) z‖ ≤
        C * a⁻¹ ^ C * Real.exp (-(D.θ₀ ^ 2 / (2 * a ^ 2))) ∧
      ‖iteratedFDeriv ℝ i (fun z => (D.withB B₀).Ψ χ a X (D.Az z) - (D.withB B₀).ρR a X (D.Az z)) z‖ ≤ C * a⁻¹ ^ C * Real.exp (-(D.δ ^ 2 / (16 * a ^ 2))) := by sorry
-- N141, l. 6560; N219, l. 10248
/-- **l. 6561–6580, (eq:residual)** -/
theorem residual (hF : Full D ϑ χ) : ∃ B₁ : ℝ, 0 < B₁ ∧ ∀ B₀ : ℝ, B₁ ≤ B₀ → (∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ),
      (∀ i ≤ 2, ∀ z, ‖iteratedFDeriv ℝ i (D.Pa a) z‖ ≤ C * a⁻¹ ^ 2 * (D.t a)⁻¹ ^ D.J) ∧
      ∀ X, (D.withB B₀).IsMotion a X → ∀ e, (D.withB B₀).IsInverse χ a X e → ∀ z ∈ (D.withB B₀).box a, ∀ i ≤ 2,
        ‖iteratedFDeriv ℝ i (fun z => (D.withB B₀).hX ϑ a X e z - D.l a * D.Pa a z) z‖ ≤
          C * a⁻¹ ^ C * (Real.exp (-(D.θ₀ ^ 2 / (2 * a ^ 2))) + D.l a * (D.t a)⁻¹ ^ D.J * Real.exp (-(D.δ ^ 2 / (16 * a ^ 2))))) ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, (D.withB B₀).IsMotion a X → ∀ e, (D.withB B₀).IsInverse χ a X e → ∀ z ∈ (D.withB B₀).box a, ∀ i ≤ 2,
      ‖iteratedFDeriv ℝ i (fun z => (D.withB B₀).hX ϑ a X e z - D.l a * D.Pa a z) z‖ ≤ η * (D.l a * D.r a ^ 2) := by sorry
-- N141, l. 6560; N142, l. 6605; N143, l. 6632; N153, l. 7825
/-- the hypothesis `SmallResidual` of the later texts holds for all large `B₀` -/
theorem exists_smallResidual (hF : Full D ϑ χ) : ∃ B₁ : ℝ, 0 < B₁ ∧ ∀ B₀ : ℝ, B₁ ≤ B₀ → SmallResidual (D.withB B₀) ϑ χ := by sorry
end SGF.Arr
end

end

end
