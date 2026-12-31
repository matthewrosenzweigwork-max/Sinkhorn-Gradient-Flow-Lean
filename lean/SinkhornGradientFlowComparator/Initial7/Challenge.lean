module

public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Stability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry
public import Mathlib

/-!
# The Sinkhorn gradient flow from Gaussian initial laws, part 7 of 11

Statements from M. Rosenzweig, *Convergence and nonconvergence of the Wasserstein gradient flow of the Sinkhorn
divergence*, manuscript dated December 26, 2026. Proposition 7.1 is stated again as the result to which this part of
the paper leads: In high dimension there are nearly Gaussian analytic targets for which the iteration from a small
Gaussian keeps 98 percent of its mass in a small tube around finitely many curves.

The configuration states 19 steps of the text, the proofs and the appendices (l. 17573 to 18112 of the manuscript),
for example: confinement for all later times by contraction; rough bounds on a sublevel set; block positions
uniformly small; equation for H with error O(P t^{1/2}(1+v)); integrated equation for H with error P t^{1/2}.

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
/-- positive real analytic density -/
def HasAnalyticDensity (q : Measure V) : Prop :=
  ∃ ρ : V → ℝ, AnalyticOnNhd ℝ ρ univ ∧ (∀ x, 0 < ρ x) ∧ q = volume.withDensity fun x => ENNReal.ofReal (ρ x)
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
end
/-- the Euclidean space `ℝ^d` -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- centred isotropic Gaussian -/
def scaledGaussian (d : ℕ) (σ : ℝ) : Measure (E d) := (stdGaussian (E d)).map fun x => σ • x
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
open scoped ContDiff Nat
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
section
variable {ι κ : Type} [Fintype ι] [Fintype κ]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `x^α` -/
def monomialAt (α : ι →₀ ℕ) (x : EuclideanSpace ℝ ι) : ℝ := ∏ i, x i ^ α i
/-- `m_α(μ) = ∫ x^α dμ` -/
def rawMoment (μ : Measure (EuclideanSpace ℝ ι)) (α : ι →₀ ℕ) : ℝ := ∫ x, monomialAt α x ∂μ
open Classical in

/-- multi-indices of order `n` -/
def ofOrder (ι : Type) [Fintype ι] (n : ℕ) : Finset (ι →₀ ℕ) := Finset.finsuppAntidiag Finset.univ n
/-- `(x, H)` as one vector -/
def joinE (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) : EuclideanSpace ℝ (ι ⊕ κ) :=
  WithLp.toLp 2 (Sum.elim x y)
end
section
variable {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
/-- the ambient space: two blocks and a last scalar coordinate -/
abbrev Joint (ι₁ ι₂ : Type) := EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ Unit)
/-- the point with first block `x`, second block `y` and last coordinate `H` -/
def joint (x : EuclideanSpace ℝ ι₁) (y : EuclideanSpace ℝ ι₂) (H : ℝ) : Joint ι₁ ι₂ :=
  joinE (joinE x y) (WithLp.toLp 2 fun _ => H)
/-- the first block of a point -/
def blockOne (z : Joint ι₁ ι₂) : EuclideanSpace ℝ ι₁ := WithLp.toLp 2 fun i => z (.inl (.inl i))
/-- the second block of a point -/
def blockTwo (z : Joint ι₁ ι₂) : EuclideanSpace ℝ ι₂ := WithLp.toLp 2 fun i => z (.inl (.inr i))
/-- the two blocks of a point without the last coordinate -/
def blocks (z : Joint ι₁ ι₂) : EuclideanSpace ℝ (ι₁ ⊕ ι₂) := WithLp.toLp 2 fun i => z (.inl i)
/-- the last coordinate -/
def lastCoord (z : Joint ι₁ ι₂) : ℝ := z (.inr ())
end
/-- `He_24` -/
def hermite24 (x : ℝ) : ℝ := Polynomial.aeval x (Polynomial.hermite 24)
/-- `v_c · v_{c'} = J 1_{c = c'} - 1` -/
def IsCodeFrame (J : ℕ) [NeZero J] (v : ZMod J → E (J - 1)) : Prop :=
  ∀ c c', ⟪v c, v c'⟫ = J * (if c = c' then 1 else 0) - 1
/-- block coordinates `x = (u, z) ∈ ℝ^{J-1} × ℝ^e`; the block dimension is `d = J - 1 + e` -/
abbrev Blk (J e : ℕ) := EuclideanSpace ℝ (Fin (J - 1) ⊕ Fin e)
/-- sites, weights, groups, and the pairing `x_i ↦ -x_i` -/
structure SiteArray (J e : ℕ) where
  n : ℕ
  x : Fin n → Blk J e
  a : Fin n → ℝ
  c : Fin n → ZMod J
  opp : Equiv.Perm (Fin n)
namespace SiteArray
variable {J e : ℕ} [NeZero J] (S : SiteArray J e)
/-- the law `∑ a_i δ_{x_i}` of the array -/
def law : Measure (Blk J e) := ∑ i, ENNReal.ofReal (S.a i) • Measure.dirac (S.x i)
/-- `J Σ_{c(i) = c} a_i x_i^α - Σ_i a_i x_i^α` -/
def groupDefect (c : ZMod J) (α : (Fin (J - 1) ⊕ Fin e) →₀ ℕ) : ℝ :=
  J * (∑ i, if S.c i = c then S.a i * monomialAt α (S.x i) else 0) - ∑ i, S.a i * monomialAt α (S.x i)
/-- parts 1 and 2 of Lemma C.5 -/
structure IsCode (v : ZMod J → E (J - 1)) (η : ℝ) : Prop where
  injective : Function.Injective S.x
  pos : ∀ i, 0 < S.a i
  sum_one : ∑ i, S.a i = 1
  opposite : ∀ i, S.opp i ≠ i ∧ S.x (S.opp i) = -S.x i ∧ S.a (S.opp i) = S.a i ∧ S.c (S.opp i) = S.c i
  group_low : ∀ c α, Finsupp.degree α ≤ 23 → S.groupDefect c α = 0
  covariance : ∀ u w, ∑ i, S.a i * ⟪S.x i, u⟫ * ⟪S.x i, w⟫ = ⟪u, w⟫
  hermite : ∀ i b, hermite24 (S.x i (.inl b)) = η * v (S.c i) b
  group_special : ∀ c b, S.groupDefect c (Finsupp.single (.inl b) 24) = η * v c b
  group_other : ∀ c α, Finsupp.degree α = 24 → (∀ b, α ≠ Finsupp.single (.inl b) 24) → S.groupDefect c α = 0
  group_injective : ∀ c, ∀ P Q : MvPolynomial (Fin (J - 1) ⊕ Fin e) ℝ, P.totalDegree ≤ 23 → Q.totalDegree ≤ 23 →
    (∀ i, S.c i = c → MvPolynomial.eval (S.x i) P = MvPolynomial.eval (S.x i) Q) → P = Q
  interpolation : ∀ I : Finset (Fin S.n), (∀ i, i ∈ I ↔ S.opp i ∉ I) →
    ∀ (b : Fin S.n → ℝ) (w : Fin S.n → Blk J e) (M : Fin S.n → Blk J e →ₗ[ℝ] Blk J e), (∀ i, (M i).IsSymmetric) →
      ∃ P : MvPolynomial (Fin (J - 1) ⊕ Fin e) ℝ, P.totalDegree ≤ 32 ∧
        (∀ x : Blk J e, MvPolynomial.eval (-x) P = MvPolynomial.eval x P) ∧ ∀ i ∈ I,
          let f : Blk J e → ℝ := fun x => MvPolynomial.eval x P
          f (S.x i) = b i ∧ gradient f (S.x i) = w i ∧
            ∀ y z, iteratedFDeriv ℝ 2 f (S.x i) ![y, z] = ⟪M i y, z⟫
end SiteArray
/-- standard Gaussian density -/
def gaussDensity {ι : Type} [Fintype ι] (x : EuclideanSpace ℝ ι) : ℝ :=
  (√(2 * Real.pi))⁻¹ ^ Fintype.card ι * Real.exp (-‖x‖ ^ 2 / 2)
/-- `p` has density `r` -/
def HasDensity {V : Type} [MeasureSpace V] (p : Measure V) (r : V → ℝ) : Prop :=
  p = volume.withDensity fun x => ENNReal.ofReal (r x)
/-- part 3 of Lemma C.5: the block targets `p_{block,t}`, `0 < t < t₁`, with densities `r_t`, smooth in `t` up to
zero; `c₀` and `Ck` are the constants of the comparison with the standard Gaussian -/
structure IsBlockFamily {J e : ℕ} (S : SiteArray J e) (δ θ₀ t₁ c₀ : ℝ) (Ck : ℕ → ℝ)
    (p : ℝ → PTwo (Blk J e)) (r : ℝ → Blk J e → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ (Function.uncurry r) (Ico 0 t₁ ×ˢ univ)
  density : ∀ t ∈ Ioo 0 t₁, HasDensity (p t).meas (r t)
  analytic : ∀ t ∈ Ioo 0 t₁, AnalyticOnNhd ℝ (r t) univ
  pos : ∀ t ∈ Ioo 0 t₁, ∀ x, 0 < r t x
  even : ∀ t ∈ Ioo 0 t₁, ∀ x, r t (-x) = r t x
  hessian : ∀ t ∈ Ioo 0 t₁, HessianGE (1 - δ) (fun x => -Real.log (r t x)) ∧
    HessianLE (1 + δ) fun x => -Real.log (r t x)
  covariance : ∀ t ∈ Ioo 0 t₁, ∀ u w, covarianceBilin (p t).meas u w = (1 - θ₀ * t ^ 30) * ⟪u, w⟫
  stationary : ∀ t ∈ Ioo 0 t₁, ∀ (ε : Coeff) (q : PTwo (Blk J e)), ε.1 = t⁻¹ → q.meas = S.law →
    (∀ i, velocity ε q (p t) (S.x i) = 0 ∧ ∀ u, fderiv ℝ (velocity ε q (p t)) (S.x i) u = -(θ₀ * t ^ 31) • u) ∧
    ∀ f, IsDualPair ε q q f f → ∃ g, IsDualPair ε q (p t) f g
  lower : ∀ t ∈ Ioo 0 t₁, ∀ x, c₀ ≤ r t x / gaussDensity x
  upper : ∀ t ∈ Ioo 0 t₁, ∀ k x, ‖iteratedFDeriv ℝ k (fun y => r t y / gaussDensity y) x‖ ≤ Ck k
/-- the block velocity and its first two derivatives are `O(t³¹)` on every ball (proof of Lemma C.5, l. 16399-16447) -/
def IsFlat {J e : ℕ} (S : SiteArray J e) (t₁ : ℝ) (p : ℝ → PTwo (Blk J e)) : Prop :=
  ∀ ρ : ℝ, ∃ Kρ : ℝ, ∀ t ∈ Ioo 0 t₁, ∀ (ε : Coeff) (q : PTwo (Blk J e)), ε.1 = t⁻¹ → q.meas = S.law →
    ∀ k ≤ 2, ∀ x, ‖x‖ ≤ ρ → ‖iteratedFDeriv ℝ k (velocity ε q (p t)) x‖ ≤ Kρ * t ^ 31
/-- centred Gaussian on the line with standard deviation `B` -/
def lineGaussian (B : ℝ) : Measure ℝ := gaussianReal 0 ⟨B ^ 2, sq_nonneg B⟩
/-- the rescaled nodes of Lemma C.4 with `r = 120` -/
structure IsNodes (J : ℕ) [NeZero J] (B : ℝ) (h : ZMod J → ℝ) : Prop where
  injective : Function.Injective h
  moments : ∀ k ≤ 120, (J : ℝ)⁻¹ * ∑ s, h s ^ k = ∫ x, x ^ k ∂lineGaussian B
  phases : ∀ n : ZMod J, n ≠ 0 → ∀ P Q : Polynomial ℂ, P.natDegree ≤ 52 → Q.natDegree ≤ 52 →
    (∀ s : ZMod J, P.eval (h s : ℂ) +
      Complex.exp (2 * Real.pi * Complex.I * (n * s : ZMod J).val / J) * Q.eval (h s : ℂ) = 0) → P = 0 ∧ Q = 0
section
variable {J e e' : ℕ} [NeZero J]
/-- two arrays with common `J, v, η`, the nodes, and `1 < B² < 1.05` -/
structure IsCodePair (v : ZMod J → E (J - 1)) (B η : ℝ) (h : ZMod J → ℝ) (S : SiteArray J e)
    (S' : SiteArray J e') : Prop where
  prime : J.Prime
  frame : IsCodeFrame J v
  pos : 0 < B
  gt : 1 < B ^ 2
  lt : B ^ 2 < 1.05
  nodes : IsNodes J B h
  eta_pos : 0 < η
  code : S.IsCode v η
  code' : S'.IsCode v η
/-- labels `((i,j),G)` with law `a_i a'_j ⊗ N(0,B²)` -/
def labelMeasure (B : ℝ) (S : SiteArray J e) (S' : SiteArray J e') : Measure ((Fin S.n × Fin S'.n) × ℝ) :=
  (∑ i, ∑ j, ENNReal.ofReal (S.a i * S'.a j) • Measure.dirac (i, j)).prod (lineGaussian B)
/-- `F = h_{c(i)+c(j)}` -/
def nodeF (h : ZMod J → ℝ) (S : SiteArray J e) (S' : SiteArray J e') (ij : Fin S.n × Fin S'.n) : ℝ :=
  h (S.c ij.1 + S'.c ij.2)
/-- `Y_ρ = ρ F + √(1-ρ²) G` -/
def mixY (h : ZMod J → ℝ) (S : SiteArray J e) (S' : SiteArray J e') (ρ : ℝ)
    (w : (Fin S.n × Fin S'.n) × ℝ) : ℝ := ρ * nodeF h S S' w.1 + √(1 - ρ ^ 2) * w.2
/-- `μ_ρ`, the law of `(z_*, Y_ρ)` -/
def mixLaw (B : ℝ) (h : ZMod J → ℝ) (S : SiteArray J e) (S' : SiteArray J e') (ρ : ℝ) :
    Measure (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')) :=
  (labelMeasure B S S').map fun w => joint (S.x w.1.1) (S'.x w.1.2) (mixY h S S' ρ w)
-- N365, l. 16509
/-- (ng:eq:code-D) -/
def codeD (v : ZMod J → E (J - 1)) (η : ℝ) (h : ZMod J → ℝ) (S : SiteArray J e) (S' : SiteArray J e')
    (a b : Fin (J - 1)) : ℝ :=
  η ^ 2 * ∑ i, ∑ j, S.a i * S'.a j * (nodeF h S S' (i, j) * v (S.c i) a * v (S'.c j) b)
/-- the multi-index of `H u_a^24 (u'_b)^24` -/
def specialIndex (e e' : ℕ) (a b : Fin (J - 1)) :
    (((Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e')) ⊕ Unit) →₀ ℕ :=
  Finsupp.single (.inr ()) 1 + Finsupp.single (.inl (.inl (.inl a))) 24 + Finsupp.single (.inl (.inr (.inl b))) 24
-- N367, l. 16591
/-- the target of Lemma C.7 at inverse coefficient `t`: `p` has density `r`; `r₁, r₂` are the block densities;
`C, c₁, Ck` are the constants of the comparison with `r₁ ⊗ r₂ ⊗ N(0,B²)` -/
structure IsJointTarget (v : ZMod J → E (J - 1)) (B η θ₀ t : ℝ) (h : ZMod J → ℝ) (S : SiteArray J e)
    (S' : SiteArray J e') (r₁ : Blk J e → ℝ) (r₂ : Blk J e' → ℝ) (C c₁ : ℝ) (Ck : ℕ → ℝ)
    (p : PTwo (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')))
    (r : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') → ℝ) : Prop where
  density : HasDensity p.meas r
  pos : ∀ z, 0 < r z
  analytic : AnalyticOnNhd ℝ r univ
  hessian : ∀ z u, u ≠ 0 → 0.93 * ‖u‖ ^ 2 < iteratedFDeriv ℝ 2 (fun z => -Real.log (r z)) z ![u, u] ∧
    iteratedFDeriv ℝ 2 (fun z => -Real.log (r z)) z ![u, u] < 1.05 * ‖u‖ ^ 2
  log_ratio : ∀ k ≤ 2, ∀ z, ‖iteratedFDeriv ℝ k (fun z => Real.log (r z /
    (r₁ (blockOne z) * r₂ (blockTwo z) * gaussianPDFReal 0 ⟨B ^ 2, sq_nonneg B⟩ (lastCoord z)))) z‖ ≤ C * η ^ 2
  ratio_lower : ∀ z, c₁ ≤ r z /
    (r₁ (blockOne z) * r₂ (blockTwo z) * gaussianPDFReal 0 ⟨B ^ 2, sq_nonneg B⟩ (lastCoord z))
  ratio_deriv : ∀ k z, ‖iteratedFDeriv ℝ k (fun z => r z /
    (r₁ (blockOne z) * r₂ (blockTwo z) * gaussianPDFReal 0 ⟨B ^ 2, sq_nonneg B⟩ (lastCoord z))) z‖ ≤ Ck k
  last_marginal : p.meas.map lastCoord = lineGaussian B
  block_marginal : HasDensity (p.meas.map fun z => (blockOne z, blockTwo z)) fun y => r₁ y.1 * r₂ y.2
  cond_mean : ∀ u, p.meas[fun z => ⟪blocks z, u⟫ | MeasurableSpace.comap lastCoord inferInstance] =ᵐ[p.meas] 0
  cond_cov : ∀ u w, p.meas[fun z => ⟪blocks z, u⟫ * ⟪blocks z, w⟫ | MeasurableSpace.comap lastCoord inferInstance]
    =ᵐ[p.meas] fun _ => (1 - θ₀ * t ^ 30) * ⟪u, w⟫
  special : ∀ a b, rawMoment p.meas (specialIndex e e' a b) -
    ∫ z, monomialAt (specialIndex e e' a b) z * (r₁ (blockOne z) * r₂ (blockTwo z) *
      gaussianPDFReal 0 ⟨B ^ 2, sq_nonneg B⟩ (lastCoord z)) = 2 * codeD v η h S S' a b
  other : ∀ α, Finsupp.degree α ≤ 49 → (∀ a b, α ≠ specialIndex e e' a b) → rawMoment p.meas α -
    ∫ z, monomialAt α z * (r₁ (blockOne z) * r₂ (blockTwo z) *
      gaussianPDFReal 0 ⟨B ^ 2, sq_nonneg B⟩ (lastCoord z)) = 0
  reverse : ∀ x y H, r (joint (-x) y H) = r (joint x y H) ∧ r (joint x (-y) H) = r (joint x y H)
end
end SGF
end
namespace SGF.EndText
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `max(-L, min(G, L))` -/
def clip (L g : ℝ) : ℝ := max (-L) (min g L)
/-- `L = Λ √log(1/t)`, l. 18361; the source takes `Λ = 1000`. Proposition C.11 gives its conclusion for all
`Λ ≥ Λ₀` with an unspecified `Λ₀`, so `Λ` stays a parameter here -/
def cutL (Λ t : ℝ) : ℝ := Λ * √(Real.log (1 / t))
end SGF.EndText
section
open scoped Nat
namespace SGF.SlowText
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the block variables `z = (x, x')` -/
abbrev Bx (J e e' : ℕ) : Type := (Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e')
/-- the ambient space of `(z, H)` -/
abbrev Jt (J e e' : ℕ) : Type := Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')
/-- multi-indices of `(z, H)` -/
abbrev Ix (J e e' : ℕ) : Type := (Bx J e e' ⊕ Unit) →₀ ℕ
/-- the hypotheses of `slow_confinement`, and the two arrays as elements of `PTwo` -/
structure Data (J e e' : ℕ) [NeZero J] where
  (v : ZMod J → E (J - 1)) (B η : ℝ) (h : ZMod J → ℝ)
  (S : SiteArray J e) (S' : SiteArray J e')
  (δ θ₀ t₁ c₀ : ℝ) (Ck : ℕ → ℝ)
  (p₁ : ℝ → PTwo (Blk J e)) (r₁ : ℝ → Blk J e → ℝ)
  (p₂ : ℝ → PTwo (Blk J e')) (r₂ : ℝ → Blk J e' → ℝ)
  (C c₁ : ℝ) (Ck' : ℕ → ℝ)
  (p : ℝ → PTwo (Jt J e e')) (r : ℝ → Jt J e e' → ℝ)
  (q₁ : PTwo (Blk J e)) (q₂ : PTwo (Blk J e'))
  pair : IsCodePair v B η h S S'
  delta_pos : 0 < δ
  delta_le : δ ≤ 0.01
  theta_pos : 0 < θ₀
  time_pos : 0 < t₁
  c₀_pos : 0 < c₀
  c₁_pos : 0 < c₁
  block₁ : IsBlockFamily S δ θ₀ t₁ c₀ Ck p₁ r₁
  block₂ : IsBlockFamily S' δ θ₀ t₁ c₀ Ck p₂ r₂
  flat₁ : IsFlat S t₁ p₁
  flat₂ : IsFlat S' t₁ p₂
  target : ∀ t ∈ Ioo 0 t₁, IsJointTarget v B η θ₀ t h S S' (r₁ t) (r₂ t) C c₁ Ck' (p t) (r t)
  source₁ : q₁.meas = S.law
  source₂ : q₂.meas = S'.law
section
variable {J e e' : ℕ}
/-- the block part of a multi-index -/
def zPart (α : Ix J e e') : Bx J e e' →₀ ℕ := Finsupp.equivFunOnFinite.symm fun s => α (.inl s)
/-- the exponent of `H` -/
def hPart (α : Ix J e e') : ℕ := α (.inr ())
/-- multi-indices of order between `a` and `b` -/
def orders (J e e' a b : ℕ) : Finset (Ix J e e') := by
  classical exact (Finset.Icc a b).biUnion (ofOrder (Bx J e e' ⊕ Unit))
/-- `∂_H x^α`, taken before evaluation -/
def dLast (α : Ix J e e') (x : Jt J e e') : ℝ :=
  hPart α * monomialAt (zPart α) (blocks x) * lastCoord x ^ (hPart α - 1)
/-- `α!` -/
def fact (α : Ix J e e') : ℝ := α.prod fun _ k => (k ! : ℝ)
end
variable {J e e' : ℕ} [NeZero J]
namespace Data
variable (D : Data J e e')
/-- the labels `((i,j),G)` -/
abbrev Lb : Type := (Fin D.S.n × Fin D.S'.n) × ℝ
/-- `z_*` -/
def site (ij : Fin D.S.n × Fin D.S'.n) : EuclideanSpace ℝ (Bx J e e') := joinE (D.S.x ij.1) (D.S'.x ij.2)
/-- `(z_*, H)` -/
def at' (ij : Fin D.S.n × Fin D.S'.n) (H : ℝ) : Jt J e e' := joint (D.S.x ij.1) (D.S'.x ij.2) H
/-- `F = h_{c(i)+c(j)}` -/
def F (w : D.Lb) : ℝ := nodeF D.h D.S D.S' w.1
/-- `Y_ρ` -/
def Y (ρ : ℝ) (w : D.Lb) : ℝ := mixY D.h D.S D.S' ρ w
/-- `Y^L = ρF + √(1-ρ²) G_L`, l. 18125 -/
def YL (L ρ : ℝ) (w : D.Lb) : ℝ := ρ * D.F w + √(1 - ρ ^ 2) * EndText.clip L w.2
/-- `Law(X_*)`, `X_* = (z_*, G)` -/
def star : Measure (Jt J e e') := mixLaw D.B D.h D.S D.S' 0
/-- `κ = η⁴/(24!)²` -/
def kappa : ℝ := D.η ^ 4 / (24 ! : ℝ) ^ 2
/-- `d_α^F = E[(z_*,F)^α - X_*^α]`, l. 17731 -/
def dF (α : Ix J e e') : ℝ := rawMoment (mixLaw D.B D.h D.S D.S' 1) α - rawMoment D.star α
/-- `sup_ρ ‖Y_ρ‖_400` -/
def top400 : ℝ := ⨆ ρ : Icc (0 : ℝ) 1, (eLpNorm (D.Y ρ) 400 (labelMeasure D.B D.S D.S')).toReal
/-- a probability space with the labels -/
structure Space where
  Ω : Type
  [ms : MeasurableSpace Ω]
  P : Measure Ω
  [prob : IsProbabilityMeasure P]
  lab : Ω → D.Lb
  law : HasLaw lab (labelMeasure D.B D.S D.S') P
attribute [instance] Space.ms Space.prob
/-- `L = C_cut √log(1/t)` -/
abbrev L (_D : Data J e e') (Ccut t : ℝ) : ℝ := EndText.cutL Ccut t
/-- the selected monomials in `z`, and the coefficients of the replacements -/
structure Selection where
  sel : Finset (Bx J e e' →₀ ℕ)
  c : (Bx J e e' →₀ ℕ) → (Bx J e e' →₀ ℕ) → ℝ
  deg_le : ∀ β ∈ sel, Finsupp.degree β ≤ 48
  zero_mem : 0 ∈ sel
  indep : LinearIndependent ℝ fun (β : sel) (ij : Fin D.S.n × Fin D.S'.n) => monomialAt (β : Bx J e e' →₀ ℕ) (D.site ij)
  repl : ∀ α, α ∉ sel → Finsupp.degree α ≤ 48 → ∀ ij, monomialAt α (D.site ij) =
    ∑ β ∈ sel with Finsupp.degree β ≤ Finsupp.degree α, c α β * monomialAt β (D.site ij)
variable {D}
namespace Selection
variable (s : D.Selection)
open Classical in
/-- the list `R` -/
def idxR : Finset (Ix J e e') := (orders J e e' 1 48).filter fun α => zPart α ∈ s.sel ∧ 1 ≤ hPart α
end Selection
variable (D)
variable {D}
/-- `2c_* ≤ min_ρ λ_min(M(Y_ρ))`, `c_* > 0` -/
def IsGramBound (s : D.Selection) (cs : ℝ) : Prop := 0 < cs ∧ ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ b : Ix J e e' → ℝ,
  2 * cs * ∑ γ ∈ s.idxR, b γ ^ 2 ≤
    ∫ w, (∑ γ ∈ s.idxR, b γ * dLast γ (D.at' w.1 (D.Y ρ w))) ^ 2 ∂labelMeasure D.B D.S D.S'
section
variable (Λ : D.Space)
/-- `(z_*, H)` for a scalar position `H` -/
def Space.pos (H : Λ.Ω → ℝ) (w : Λ.Ω) : Jt J e e' := D.at' (Λ.lab w).1 (H w)
/-- the column `r_α(H) = ∂_H (z_*,H)^α` -/
def Space.col (H : Λ.Ω → ℝ) (α : Ix J e e') (w : Λ.Ω) : ℝ := dLast α (Λ.pos H w)
/-- `d_α(H) = E[(z_*,H)^α - X_*^α]` -/
def Space.dAt (H : Λ.Ω → ℝ) (α : Ix J e e') : ℝ := ∫ w, monomialAt α (Λ.pos H w) ∂Λ.P - rawMoment D.star α
/-- `U(H)`; only the orders `|α| = 49` enter -/
def Space.U (H : Λ.Ω → ℝ) (w : Λ.Ω) : ℝ :=
  ∑ α ∈ orders J e e' 49 49, (2 * D.dF α - Λ.dAt H α) / fact α * Λ.col H α w
/-- the Gram matrix `M(H) = C(H)^* C(H)` -/
def Space.gram (s : D.Selection) (H : Λ.Ω → ℝ) : Matrix s.idxR s.idxR ℝ :=
  fun γ γ' => ∫ w, Λ.col H γ w * Λ.col H γ' w ∂Λ.P
/-- `C(H) b` -/
def Space.colMap (s : D.Selection) (H : Λ.Ω → ℝ) (b : s.idxR → ℝ) (w : Λ.Ω) : ℝ := ∑ γ, b γ * Λ.col H γ w
/-- `C(H)^* g` -/
def Space.colAdj (s : D.Selection) (H g : Λ.Ω → ℝ) (γ : s.idxR) : ℝ := ∫ w, Λ.col H γ w * g w ∂Λ.P
open Classical in
/-- `P(H) g = C(H) M(H)⁻¹ C(H)^* g` -/
def Space.proj (s : D.Selection) (H g : Λ.Ω → ℝ) : Λ.Ω → ℝ :=
  Λ.colMap s H ((Λ.gram s H)⁻¹.mulVec (Λ.colAdj s H g))
/-- `f(H) = (I - P(H)) U(H)` -/
def Space.f (s : D.Selection) (H : Λ.Ω → ℝ) (w : Λ.Ω) : ℝ := Λ.U H w - Λ.proj s H (Λ.U H) w
/-- `m(H) = E[R(z_*,H) - R(X_*)]`, l. 18049 -/
def Space.m (s : D.Selection) (H : Λ.Ω → ℝ) (γ : s.idxR) : ℝ := Λ.dAt H γ
/-- the bounds on the last coordinate up to first contact: `‖H‖_∞ ≤ 2L` and the two of l. 17587–17591 -/
structure IsLast (s : D.Selection) (cs Ccut t : ℝ) (H : Λ.Ω → ℝ) : Prop where
  meas : Measurable H
  sup : ∀ᵐ w ∂Λ.P, |H w| ≤ 2 * D.L Ccut t
  norm400 : eLpNorm H 400 Λ.P ≤ ENNReal.ofReal (1 + D.top400)
  gram : ∀ b : s.idxR → ℝ, cs * ∑ γ, b γ ^ 2 ≤ ∫ w, Λ.colMap s H b w ^ 2 ∂Λ.P
end
variable (D)
variable {D}
/-- `𝒫 = C(1+L)^C` -/
def cP (Ccut t C : ℝ) : ℝ := C * (1 + EndText.cutL Ccut t) ^ C
/-- the positions and velocities at one time before first contact, in the time `s = t^48 u`: `ζ` and `H` in the region, and
`Ẋ = t^{-48} F_{p_t}(X)` up to `t²` -/
structure State (s : D.Selection) (cs Ccut t : ℝ) (Λ : D.Space) where
  X : Λ.Ω → Jt J e e'
  V : Λ.Ω → Jt J e e'
  q : PTwo (Jt J e e')
  ε : Coeff
  coeff : ε.1 = t⁻¹
  measX : Measurable X
  measV : Measurable V
  law : q.meas = Λ.P.map X
  block : ∀ᵐ w ∂Λ.P, ‖blocks (X w) - D.site (Λ.lab w).1‖ ≤ t ^ (17 / 4 : ℝ)
  last : IsLast Λ s cs Ccut t fun w => lastCoord (X w)
  vel : ∀ᵐ w ∂Λ.P, ‖V w - (t ^ 48)⁻¹ • velocity ε q (D.p t) (X w)‖ ≤ t ^ 2
namespace State
variable {s : D.Selection} {cs Ccut t : ℝ} {Λ : D.Space} (Z : State s cs Ccut t Λ)
/-- `H` -/
def H (w : Λ.Ω) : ℝ := lastCoord (Z.X w)
/-- `ζ = Z - z_*` -/
def zeta (w : Λ.Ω) : EuclideanSpace ℝ (Bx J e e') := blocks (Z.X w) - D.site (Λ.lab w).1
/-- `v = ‖Ẋ‖_2` -/
def v : ℝ := √(∫ w, ‖Z.V w‖ ^ 2 ∂Λ.P)
end State
variable (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs)
include hcs
/-- an evolution on `[0,T]` before first contact, from the initial positions of the proposition -/
structure Run (s : D.Selection) (cs Ccut t : ℝ) (Λ : D.Space) (T : ℝ) where
  st : ℝ → State s cs Ccut t Λ
  time : 0 ≤ T
  measX : Measurable (Function.uncurry fun u w => (st u).X w)
  measV : Measurable (Function.uncurry fun u w => (st u).V w)
  eqn : ∀ᵐ w ∂Λ.P, ∀ u ∈ Icc 0 T, IntervalIntegrable (fun u => (st u).V w) volume 0 u ∧
    (st u).X w = (st 0).X w + ∫ u' in (0 : ℝ)..u, (st u').V w
  start : ∀ᵐ w ∂Λ.P, ‖(st 0).zeta w‖ ≤ t ^ 26 ∧ |(st 0).H w - EndText.clip (D.L Ccut t) (Λ.lab w).2| ≤ t ^ 26
variable (D) in
/-- `T_0(z_*)`, l. 18099 -/
def T0 (ij : Fin D.S.n × Fin D.S'.n) : ℝ := ((24 ! : ℝ) ^ 2)⁻¹ * ∑ a, ∑ b, codeD D.v D.η D.h D.S D.S' a b *
  (D.S.x ij.1 (.inl a) ^ 24 * D.S'.x ij.2 (.inl b) ^ 24 -
    hermite24 (D.S.x ij.1 (.inl a)) * hermite24 (D.S'.x ij.2 (.inl b)))
variable (D) in
/-- the scalar equation `ρ' = κ(2-ρ)(1-ρ²)`, `ρ(0) = 0` -/
def IsRho (ρ : ℝ → ℝ) : Prop :=
  ρ 0 = 0 ∧ ∀ u ≥ 0, HasDerivAt ρ (D.kappa * (2 - ρ u) * (1 - ρ u ^ 2)) u
open Classical in
/-- `ξ(H) = M(H)⁻¹ C(H)^* U(H)` -/
def Space.xi (Λ : D.Space) (s : D.Selection) (H : Λ.Ω → ℝ) : s.idxR → ℝ := (Λ.gram s H)⁻¹.mulVec (Λ.colAdj s H (Λ.U H))
open Classical in
/-- the damped field `g(H) = f(H) - κ C(H) M(H)⁻¹ m(H)` -/
def Space.g (Λ : D.Space) (s : D.Selection) (H : Λ.Ω → ℝ) (w : Λ.Ω) : ℝ :=
  Λ.f s H w - D.kappa * Λ.colMap s H ((Λ.gram s H)⁻¹.mulVec (Λ.m s H)) w
/-- `F` as a position of the labels -/
def Space.F (Λ : D.Space) (w : Λ.Ω) : ℝ := D.F (Λ.lab w)
/-- `K_F x = Σ_{|α|=49} r_α(F) ⟨r_α(F), x⟩ / α!` -/
def Space.KF (Λ : D.Space) (x : Λ.Ω → ℝ) (w : Λ.Ω) : ℝ :=
  ∑ α ∈ orders J e e' 49 49, Λ.col Λ.F α w * (∫ w', Λ.col Λ.F α w' * x w' ∂Λ.P) / fact α
/-- `Dg(F) x = -κ x - (I - P(F)) K_F x`, l. 18259 -/
def Space.Dg (Λ : D.Space) (s : D.Selection) (x : Λ.Ω → ℝ) (w : Λ.Ω) : ℝ :=
  -D.kappa * x w - (Λ.KF x w - Λ.proj s Λ.F (Λ.KF x) w)
/-- a solution on `[0,T]` of `Φ' = A(Φ)` on almost every label, bounded and jointly measurable -/
structure Space.IsSol (Λ : D.Space) (A : (Λ.Ω → ℝ) → Λ.Ω → ℝ) (T : ℝ) (Φ : ℝ → Λ.Ω → ℝ) : Prop where
  meas : Measurable (Function.uncurry Φ)
  bound : ∃ K, ∀ u ∈ Icc 0 T, ∀ᵐ w ∂Λ.P, |Φ u w| ≤ K
  eqn : ∀ᵐ w ∂Λ.P, ∀ u ∈ Icc 0 T, IntervalIntegrable (fun u => A (Φ u) w) volume 0 u ∧
    Φ u w = Φ 0 w + ∫ u' in (0 : ℝ)..u, A (Φ u') w
end Data
end SGF.SlowText
end
namespace SGF.SlowText
namespace Data
section
variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}
variable (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs)
include hcs
-- N380, l. 17667–17670, 17791–17797; N380, l. 17804
/-- **l. 17667–17670**: the preliminary bounds hold strictly at the initial time -/
theorem initial_bounds {Ccut : ℝ} (hCcut : 0 < Ccut) : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space)
    (H₀ : Λ.Ω → ℝ), Measurable H₀ → (∀ᵐ w ∂Λ.P, |H₀ w - EndText.clip (D.L Ccut t) (Λ.lab w).2| ≤ t ^ 26) →
      eLpNorm H₀ 400 Λ.P < ENNReal.ofReal (1 + D.top400) ∧
      ∀ b : s.idxR → ℝ, 3 / 2 * cs * ∑ γ, b γ ^ 2 ≤ ∫ w, Λ.colMap s H₀ b w ^ 2 ∂Λ.P := by sorry
end
section
variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}
-- N380, l. 17667–17670, 17791–17797; N380, l. 17804
/-- the evolution of the proposition on `[0,u]`, in the time `s = t^48 u`, as long as the region holds -/
theorem exists_run {s : D.Selection} {cs Ccut t : ℝ} (ht : t ∈ Ioo 0 D.t₁) (Λ : D.Space) {ε : Coeff} (hε : ε.1 = t⁻¹) {T : ℝ}
    {X err : ℝ → Λ.Ω → Jt J e e'} {q : ℝ → PTwo (Jt J e e')} (mX : Measurable (Function.uncurry X)) (me : Measurable (Function.uncurry err))
    (hq : ∀ u ∈ Ico 0 T, (q u).meas = Λ.P.map (X u) ∧ ∃ M : ℝ≥0, ∀ s ∈ Icc 0 u, eLpNorm (X s) ⊤ Λ.P ≤ M ∧ eLpNorm (err s) ⊤ Λ.P ≤ M)
    (heq : ∀ᵐ w ∂Λ.P, ∀ u ∈ Ico 0 T, IntervalIntegrable (fun s => velocity ε (q s) (D.p t) (X s w) + err s w) volume 0 u ∧
      X u w = X 0 w + ∫ s in (0 : ℝ)..u, (velocity ε (q s) (D.p t) (X s w) + err s w))
    (start : ∀ᵐ w ∂Λ.P, ‖blocks (X 0 w) - D.site (Λ.lab w).1‖ ≤ t ^ 26 ∧ |lastCoord (X 0 w) - EndText.clip (D.L Ccut t) (Λ.lab w).2| ≤ t ^ 26)
    {u : ℝ} (hu : u ∈ Ico 0 T) (region : ∀ r ∈ Icc 0 u, (∀ᵐ w ∂Λ.P, ‖blocks (X r w) - D.site (Λ.lab w).1‖ ≤ t ^ (17 / 4 : ℝ)) ∧
      IsLast Λ s cs Ccut t (fun w => lastCoord (X r w)) ∧ ∀ᵐ w ∂Λ.P, ‖err r w‖ ≤ t ^ 50) :
    ∃ R : Run s cs Ccut t Λ (t ^ 48 * u), ∀ r ∈ Icc 0 u, (R.st (t ^ 48 * r)).X = X r := by sorry
end
end Data
end SGF.SlowText
namespace SGF.SlowText.Data
variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the bounds that define the region, with a margin -/
def Margin (Λ : D.Space) (s : D.Selection) (cs Ccut t : ℝ) (X : Λ.Ω → Jt J e e') : Prop :=
  (∀ᵐ w ∂Λ.P, ‖blocks (X w) - D.site (Λ.lab w).1‖ ≤ 1 / 2 * t ^ (17 / 4 : ℝ)) ∧ (∀ᵐ w ∂Λ.P, |lastCoord (X w)| ≤ 3 / 2 * D.L Ccut t) ∧
    eLpNorm (fun w => lastCoord (X w)) 400 Λ.P < ENNReal.ofReal (1 + D.top400) ∧
    ∀ b : s.idxR → ℝ, 3 / 2 * cs * ∑ γ, b γ ^ 2 ≤ ∫ w, Λ.colMap s (fun w => lastCoord (X w)) b w ^ 2 ∂Λ.P
/-- the region: strict bounds for the blocks and the last coordinate -/
def Region (Λ : D.Space) (s : D.Selection) (cs Ccut t : ℝ) (X : Λ.Ω → Jt J e e') : Prop :=
  (eLpNorm (fun w => blocks (X w) - D.site (Λ.lab w).1) ⊤ Λ.P < ENNReal.ofReal (t ^ (17 / 4 : ℝ)) ∧
    eLpNorm (fun w => lastCoord (X w)) ⊤ Λ.P < ENNReal.ofReal (2 * D.L Ccut t)) ∧ IsLast Λ s cs Ccut t (fun w => lastCoord (X w))
-- N380, l. 17667–17670, 17791–17797; N380, l. 17804
/-- **there is no first contact**: if the bounds hold with a margin along every `Run`, then the region holds on `[0,T)` -/
theorem stays {s : D.Selection} {cs Ccut t : ℝ} (hcs : 0 < cs) (ht : t ∈ Ioo 0 D.t₁) (hL : 1 ≤ D.L Ccut t) (Λ : D.Space) {ε : Coeff} (hε : ε.1 = t⁻¹) {T : ℝ}
    {X err : ℝ → Λ.Ω → Jt J e e'} {q : ℝ → PTwo (Jt J e e')} (mX : Measurable (Function.uncurry X)) (me : Measurable (Function.uncurry err))
    (hq : ∀ u ∈ Ico 0 T, (q u).meas = Λ.P.map (X u) ∧ ∃ M : ℝ≥0, ∀ s ∈ Icc 0 u, eLpNorm (X s) ⊤ Λ.P ≤ M ∧ eLpNorm (err s) ⊤ Λ.P ≤ M)
    (heq : ∀ᵐ w ∂Λ.P, ∀ u ∈ Ico 0 T, IntervalIntegrable (fun s => velocity ε (q s) (D.p t) (X s w) + err s w) volume 0 u ∧
      X u w = X 0 w + ∫ s in (0 : ℝ)..u, (velocity ε (q s) (D.p t) (X s w) + err s w))
    (start : ∀ᵐ w ∂Λ.P, ‖blocks (X 0 w) - D.site (Λ.lab w).1‖ ≤ t ^ 26 ∧ |lastCoord (X 0 w) - EndText.clip (D.L Ccut t) (Λ.lab w).2| ≤ t ^ 26)
    (herr : ∀ u ∈ Ico 0 T, (∀ r ∈ Icc 0 u, Region Λ s cs Ccut t (X r)) → ∀ᵐ w ∂Λ.P, ‖err u w‖ ≤ t ^ 50)
    (init : Region Λ s cs Ccut t (X 0))
    (margin : ∀ (T : ℝ) (R : Run s cs Ccut t Λ T), ∀ u ∈ Icc 0 T, Margin Λ s cs Ccut t (R.st u).X) : ∀ u ∈ Ico 0 T, Region Λ s cs Ccut t (X u) := by sorry
end SGF.SlowText.Data
section
open scoped Nat
namespace SGF.SlowText.Data
section
variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}
variable (s : D.Selection)
-- N391, l. 18112; N392, l. 18128
/-- **l. 18087–18102 and 18109–18110**: the signal and the columns with `l = 1`; `H` is in the range of `C(H)` -/
theorem signal_split :
    (∀ α ∈ orders J e e' 49 49, D.dF α ≠ 0 → hPart α = 1) ∧
    (∀ ij H, ∑ α ∈ orders J e e' 49 49, D.dF α / fact α * dLast α (D.at' ij H) = D.kappa * nodeF D.h D.S D.S' ij + D.T0 ij) ∧
    ∃ b b' : s.idxR → ℝ, (∀ γ : s.idxR, b γ ≠ 0 → hPart (γ : Ix J e e') = 1) ∧ ∀ (Λ : D.Space) (H : Λ.Ω → ℝ) (w : Λ.Ω),
      Λ.colMap s H b w = D.T0 (Λ.lab w).1 ∧ Λ.colMap s H b' w = H w := by sorry
end
section
variable {J e e' : ℕ} [NeZero J] {D : Data J e e'} (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs)
include hcs
-- N391, l. 18112; N392, l. 18128
/-- **l. 18103–18113, (ng:eq:rho)**, first part: the projected field on the curve `Y_ρ` -/
theorem curve_field {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (Λ : D.Space) :
    let Y : Λ.Ω → ℝ := fun w => D.Y ρ (Λ.lab w)
    (∀ α ∈ orders J e e' 1 49, Λ.dAt Y α = ρ * D.dF α) ∧
    (∀ w, Λ.U Y w = (2 - ρ) * (D.kappa * D.F (Λ.lab w) + D.T0 (Λ.lab w).1)) ∧
    (∀ γ, Λ.colAdj s Y (fun w => D.F (Λ.lab w) - ρ * Y w) γ = 0) ∧
    ∀ w, Λ.f s Y w = D.kappa * (2 - ρ) * (D.F (Λ.lab w) - ρ * Y w) := by sorry
-- N391, l. 18112; N392, l. 18128
/-- **l. 18134–18158**: the coefficients at `Y` with the polynomials at `H`, and the Lipschitz bounds of the coefficients -/
theorem tracking_coefficients (Ccut : ℝ) : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ (Λ : D.Space)
    (H : Λ.Ω → ℝ), IsLast Λ s cs Ccut t H →
      let Y : Λ.Ω → ℝ := fun w => D.Y ρ (Λ.lab w)
      let d : ℝ := √(∫ w, (H w - Y w) ^ 2 ∂Λ.P)
      (∀ w, Λ.colMap s H (Λ.xi s Y) w = (2 - ρ) * (D.T0 (Λ.lab w).1 + D.kappa * ρ * H w)) ∧
      (∀ w, ∑ α ∈ orders J e e' 49 49, (2 * D.dF α - Λ.dAt Y α) / fact α * Λ.col H α w - Λ.colMap s H (Λ.xi s Y) w =
        D.kappa * (2 - ρ) * (D.F (Λ.lab w) - ρ * H w)) ∧
      (∀ α ∈ orders J e e' 1 49, |Λ.dAt H α - Λ.dAt Y α| ≤ C * d) ∧
      (∀ γ γ', |Λ.gram s H γ γ' - Λ.gram s Y γ γ'| ≤ C * d) ∧ ∀ γ, |Λ.xi s H γ - Λ.xi s Y γ| ≤ C * d := by sorry
-- N391, l. 18112; N392, l. 18128
/-- **l. 18125–18168, (ng:eq:tracking)**: the constant of the `L²` bound does not depend on `t` -/
theorem tracking (Ccut : ℝ) : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ (Λ : D.Space)
    (H : Λ.Ω → ℝ), IsLast Λ s cs Ccut t H →
      let d : ℝ := √(∫ w, (H w - D.Y ρ (Λ.lab w)) ^ 2 ∂Λ.P)
      √(∫ w, (Λ.f s H w - D.kappa * (2 - ρ) * (D.F (Λ.lab w) - ρ * H w)) ^ 2 ∂Λ.P) ≤ C * d ∧
      ∀ᵐ w ∂Λ.P, |Λ.f s H w - D.kappa * (2 - ρ) * (D.F (Λ.lab w) - ρ * H w)| ≤ cP Ccut t C * d := by sorry
end
end SGF.SlowText.Data
end
namespace SGF.SlowText.Data
variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}
variable (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs)
include hcs
-- N388, l. 18002
/-- **l. 17976–17992**: the decay of the block deviation on almost every label -/
theorem label_decay : ∃ Cc : ℝ, ∀ Ccut ≥ Cc, ∃ c C t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ →
    ∀ (Λ : D.Space) (T : ℝ) (R : Run s cs Ccut t Λ T), ∀ᵐ w ∂Λ.P, ∀ r ∈ Icc 0 T, ‖(R.st r).zeta w‖ ≤
      Real.exp (-c * (t ^ 17)⁻¹ * r) * ‖(R.st 0).zeta w‖ +
        cP Ccut t C * (t ^ 4)⁻¹ * ∫ u in (0 : ℝ)..r, Real.exp (-c * (t ^ 17)⁻¹ * (r - u)) * (1 + (R.st u).v) := by sorry
-- N388, l. 18002; N389, l. 18028
/-- **l. 18001–18004, (ng:eq:supz)** -/
theorem block_confined : ∃ Cc : ℝ, ∀ Ccut ≥ Cc, ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (T : ℝ)
    (R : Run s cs Ccut t Λ T), t ^ 26 + cP Ccut t C * t ^ (9 / 2 : ℝ) < 1 / 2 * t ^ (17 / 4 : ℝ) ∧
      ∀ r ∈ Icc 0 T, ∀ᵐ w ∂Λ.P, ‖(R.st r).zeta w‖ ≤ t ^ 26 + cP Ccut t C * t ^ (9 / 2 : ℝ) := by sorry
-- N390, l. 18078
omit hcs in
/-- **l. 18052**: `ṁ = C(H)^* Ḣ`, integrated in time -/
theorem constraint_rate {Ccut t : ℝ} {Λ : D.Space} {T : ℝ} (R : Run s cs Ccut t Λ T) {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c)
    (hc : c ≤ T) (γ : s.idxR) : Λ.m s (R.st c).H γ - Λ.m s (R.st b).H γ =
      ∫ u in b..c, Λ.colAdj s (R.st u).H (fun w => lastCoord ((R.st u).V w)) γ := by sorry
-- N390, l. 18078
/-- the integral equation for all times of an interval of length at most one -/
theorem integral_equation_all : ∃ Cc : ℝ, ∀ Ccut ≥ Cc, ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (T : ℝ)
    (R : Run s cs Ccut t Λ T), ∀ b c, 0 ≤ b → b ≤ c → c ≤ T → c ≤ b + 1 → ∀ᵐ w ∂Λ.P, ∀ y ∈ Icc b c,
      IntervalIntegrable (fun u => Λ.f s (R.st u).H w) volume b y ∧
      |(R.st y).H w - (R.st b).H w - ∫ u in b..y, Λ.f s (R.st u).H w| ≤ cP Ccut t C * t ^ (1 / 2 : ℝ) := by sorry
-- N390, l. 18078
/-- **l. 18056–18084, (ng:eq:integral)** -/
theorem integral_equation : ∃ Cc : ℝ, ∀ Ccut ≥ Cc, ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (T : ℝ)
    (R : Run s cs Ccut t Λ T), ∀ b c, 0 ≤ b → b ≤ c → c ≤ T → c ≤ b + 1 → ∀ᵐ w ∂Λ.P,
      IntervalIntegrable (fun u => Λ.f s (R.st u).H w) volume b c ∧
      |(R.st c).H w - (R.st b).H w - ∫ u in b..c, Λ.f s (R.st u).H w| ≤ cP Ccut t C * t ^ (1 / 2 : ℝ) := by sorry
end SGF.SlowText.Data
section
open scoped Nat
namespace SGF.SlowText.Data
section
variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}
variable (s : D.Selection)
-- N393, l. 17573–17582, 18170–18326; N393, l. 18217
/-- **l. 18262–18263**: `K_F` and `P(F)` vanish on functions with zero conditional mean given the site pair -/
theorem zero_mean_part (Λ : D.Space) {x : Λ.Ω → ℝ} (hx : Integrable x Λ.P)
    (h0 : ∀ ij, ∫ w in {w | (Λ.lab w).1 = ij}, x w ∂Λ.P = 0) (w : Λ.Ω) : Λ.KF x w = 0 ∧ Λ.proj s Λ.F x w = 0 := by sorry
end
section
variable {J e e' : ℕ} [NeZero J] {D : Data J e e'} (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs)
include hcs
-- N393, l. 17573–17582, 18170–18326; N393, l. 18217
/-- **l. 18218–18261**: the damped field near `F`: `C^* g = -κ m`, its distance to `f`, its derivative at `F` and the bounds in
the supremum norm; no constant depends on `t` or on the label space -/
theorem damped_field : ∃ R₀ C : ℝ, 0 < R₀ ∧ ∀ (Λ : D.Space) (H H' : Λ.Ω → ℝ), Measurable H → Measurable H' →
    (∀ᵐ w ∂Λ.P, |H w - Λ.F w| ≤ R₀) → (∀ᵐ w ∂Λ.P, |H' w - Λ.F w| ≤ R₀) →
      (∀ b : s.idxR → ℝ, 3 / 2 * cs * ∑ γ, b γ ^ 2 ≤ ∫ w, Λ.colMap s H b w ^ 2 ∂Λ.P) ∧
      (∀ γ, Λ.colAdj s H (Λ.g s H) γ = -D.kappa * Λ.m s H γ) ∧
      (∀ᵐ w ∂Λ.P, |Λ.g s H w - Λ.f s H w| ≤ C * ∑ γ, |Λ.m s H γ|) ∧ (∀ w, Λ.g s Λ.F w = 0) ∧
      (∀ r, (∀ᵐ w ∂Λ.P, |H w - H' w| ≤ r) → ∀ᵐ w ∂Λ.P, |Λ.g s H w - Λ.g s H' w| ≤ C * r) ∧
      ∀ r, (∀ᵐ w ∂Λ.P, |H w - Λ.F w| ≤ r) →
        ∀ᵐ w ∂Λ.P, |Λ.g s H w - Λ.Dg s (fun w => H w - Λ.F w) w| ≤ C * r ^ 2 := by sorry
end
end SGF.SlowText.Data
end
namespace SGF.SlowText.Data
variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}
variable (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs)
include hcs
-- N393, l. 17573–17582, 18170–18326; N393, l. 18217
/-- **l. 18170–18215**: up to the time `S_L = (10/κ) log L` the last coordinate follows `Y^L`; the preliminary bounds stay strict,
and `H(S_L)` is close to `F` -/
theorem approach : ∃ Cc : ℝ, ∀ Ccut ≥ Cc, ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (T : ℝ)
    (R : Run s cs Ccut t Λ T) (ρ : ℝ → ℝ), D.IsRho ρ → ∀ u ∈ Icc 0 T, u ≤ 10 / D.kappa * Real.log (D.L Ccut t) →
      √(∫ w, ((R.st u).H w - D.YL (D.L Ccut t) (ρ u) (Λ.lab w)) ^ 2 ∂Λ.P) ≤ cP Ccut t C * t ^ (1 / 2 : ℝ) ∧
      (∀ᵐ w ∂Λ.P, |(R.st u).H w - D.YL (D.L Ccut t) (ρ u) (Λ.lab w)| ≤ cP Ccut t C * t ^ (1 / 2 : ℝ)) ∧
      (∀ᵐ w ∂Λ.P, |(R.st u).H w| ≤ 3 / 2 * D.L Ccut t) ∧ eLpNorm (R.st u).H 400 Λ.P < ENNReal.ofReal (1 + D.top400) ∧
      (∀ b : s.idxR → ℝ, 3 / 2 * cs * ∑ γ, b γ ^ 2 ≤ ∫ w, Λ.colMap s (R.st u).H b w ^ 2 ∂Λ.P) ∧
      (u = 10 / D.kappa * Real.log (D.L Ccut t) → ∀ᵐ w ∂Λ.P, |(R.st u).H w - D.F (Λ.lab w)| ≤
        cP Ccut t C * t ^ (1 / 2 : ℝ) + (D.L Ccut t ^ 10)⁻¹ * |D.F (Λ.lab w)| + √2 * (D.L Ccut t ^ 4)⁻¹) := by sorry
end SGF.SlowText.Data
section
open scoped Nat
namespace SGF.SlowText.Data
variable {J e e' : ℕ} [NeZero J] {D : Data J e e'} (s : D.Selection)
variable {s}
variable (s)
variable {cs : ℝ} (hcs : IsGramBound s cs)
include hcs
-- N393, l. 17573–17582, 18170–18326; N393, l. 18217
/-- **l. 18262–18284**: `‖e^{sDg(F)}‖_{∞→∞} ≤ C(1+s)e^{-κs}` -/
theorem linear_decay : ∃ C : ℝ, ∀ (Λ : D.Space) (T K : ℝ) (Φ : ℝ → Λ.Ω → ℝ), Λ.IsSol (Λ.Dg s) T Φ →
    (∀ᵐ w ∂Λ.P, |Φ 0 w| ≤ K) → ∀ u ∈ Icc 0 T, ∀ᵐ w ∂Λ.P, |Φ u w| ≤ C * (1 + u) * Real.exp (-D.kappa * u) * K := by sorry
end SGF.SlowText.Data
end
section
open scoped Nat BoundedContinuousFunction
namespace SGF.SlowText.Data
variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}
variable {Λ : D.Space} {H₀ : Λ.Ω → ℝ} {r : ℝ}
variable {s : D.Selection}
variable (s) {cs : ℝ} (hcs : IsGramBound s cs)
include hcs
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N393, l. 17573–17582, 18170–18326; N393, l. 18217
/-- **l. 18286–18311**: the flow of `g` contracts a small ball about `F` by the factor `1/2` in a fixed time `S` -/
theorem damped_contraction {R₁ : ℝ} (hR₁ : 0 < R₁) : ∃ S r₀ : ℝ, 1 < S ∧ 0 < r₀ ∧ ∀ r ∈ Ioc 0 r₀, ∀ (Λ : D.Space)
    (H₀ : Λ.Ω → ℝ), Measurable H₀ → (∀ᵐ w ∂Λ.P, |H₀ w - Λ.F w| ≤ r) → ∃ Φ, Λ.IsSol (Λ.g s) S Φ ∧ Φ 0 = H₀ ∧
      (∀ u ∈ Icc 0 S, ∀ᵐ w ∂Λ.P, |Φ u w - Λ.F w| < R₁ / 2) ∧ ∀ᵐ w ∂Λ.P, |Φ S w - Λ.F w| ≤ r / 2 := by sorry
end SGF.SlowText.Data
end
namespace SGF.SlowText.Data
variable {J e e' : ℕ} [NeZero J] {D : Data J e e'} (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs)
include hcs
-- N393, l. 17573–17582, 18170–18326; N393, l. 18217
/-- **l. 18312–18326**: an evolution that comes close to `F` stays close to it -/
theorem late_confinement {R₁ : ℝ} (hR₁ : 0 < R₁) : ∃ Cc r : ℝ, 0 < r ∧ ∀ Ccut ≥ Cc, ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ →
    ∀ (Λ : D.Space) (T : ℝ) (R : Run s cs Ccut t Λ T), ∀ u₀ ∈ Icc 0 T, (∀ᵐ w ∂Λ.P, |(R.st u₀).H w - Λ.F w| ≤ r) →
      ∀ u ∈ Icc u₀ T, ∀ᵐ w ∂Λ.P, |(R.st u).H w - Λ.F w| < R₁ := by sorry
-- N393, l. 17573–17582, 18170–18326; N393, l. 18217
/-- **l. 17573–17582, 18203–18215 and 18326**: all bounds that define the region hold with a margin along an evolution, so
there is no first contact -/
theorem no_contact : ∃ Cc : ℝ, ∀ Ccut ≥ Cc, ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (T : ℝ)
    (R : Run s cs Ccut t Λ T), ∀ u ∈ Icc 0 T, (∀ᵐ w ∂Λ.P, ‖(R.st u).zeta w‖ ≤ 1 / 2 * t ^ (17 / 4 : ℝ)) ∧
      (∀ᵐ w ∂Λ.P, |(R.st u).H w| ≤ 3 / 2 * D.L Ccut t) ∧ eLpNorm (R.st u).H 400 Λ.P < ENNReal.ofReal (1 + D.top400) ∧
      ∀ b : s.idxR → ℝ, 3 / 2 * cs * ∑ γ, b γ ^ 2 ≤ ∫ w, Λ.colMap s (R.st u).H b w ^ 2 ∂Λ.P := by sorry
end SGF.SlowText.Data
section
open scoped ContDiff
namespace SGF
-- Proposition 7.1, l. 8594–8621
/-- **Proposition 7.1** -/
theorem small_initial_variance : ∀ᶠ d : ℕ in atTop, ∀ δ > 0, ∃ (m₀ : ℝ) (C : ℕ) (I : Finset (Fin d)),
    0 < m₀ ∧ 2 ≤ I.card ∧ ∀ r : ℝ, 0 < r → r < 1 →
    ∃ (ε : Coeff) (p : PTwo (E d)) (Γ : Fin C → ℝ → E d),
      p ∈ targetClass ⊤ m₀ ((1 + δ) * m₀) ∧ HasAnalyticDensity p.meas ∧ ∫ x, x ∂p.meas = 0 ∧
      (∀ v : E d, 1 / 2 * ‖v‖ ^ 2 ≤ covarianceBilin p.meas v v ∧
        covarianceBilin p.meas v v ≤ 2 * ‖v‖ ^ 2) ∧
      (∀ i, ContinuousOn (Γ i) (Icc 0 1) ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ j ∉ I, Γ i s j = 0) ∧
      ∑ i, eVariationOn (Γ i) (Icc 0 1) ≤ C ∧
      ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∃ h₀ δ₀ a₀ C₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ 0 < δ₀ ∧ 0 < a₀ ∧ a₀ < m₀ / 8 ∧
        ∫ y, Real.exp (a₀ * ‖y‖ ^ 2) ∂p.meas < C₀ ∧
        ∀ (g : PTwo (E d)), g.meas = scaledGaussian d σ → ∀ (N M : ℕ) [NeZero N] [NeZero M]
          (x : Fin N → E d) (y : Fin M → E d), dist (empirical x) g + dist (empirical y) p < δ₀ →
          ∫ y, Real.exp (a₀ * ‖y‖ ^ 2) ∂(empirical y).meas ≤ C₀ →
          ∀ h : ℕ → ℝ, (∀ j, 0 < h j ∧ h j ≤ h₀) → ∀ k,
          0.98 ≤ (iterate ε (empirical y) h (empirical x) k).meas.real
            {x | ∃ i, ∃ s ∈ Icc (0 : ℝ) 1,
              dist (WithLp.toLp 2 fun j => if j ∈ I then x j else 0) (Γ i s) ≤ r} := by sorry
end SGF
end

end

end
