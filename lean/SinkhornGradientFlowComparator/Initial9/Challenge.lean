module

public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Stability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry
public import Mathlib

/-!
# The Sinkhorn gradient flow from Gaussian initial laws, part 9 of 11

Statements from M. Rosenzweig, *Convergence and nonconvergence of the Wasserstein gradient flow of the Sinkhorn
divergence*, manuscript dated December 26, 2026. Proposition 7.1 is stated again as the result to which this part of
the paper leads: In high dimension there are nearly Gaussian analytic targets for which the iteration from a small
Gaussian keeps 98 percent of its mass in a small tube around finitely many curves.

The configuration states 3 steps of the text, the proofs and the appendices (l. 17767 to 18660 of the manuscript),
for example: graded two-sided bound for the moment energy matrix K; confinement of the auxiliary polygon.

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
/-- (s2:pop) and, for empirical data, (eq:iteration) -/
def iterate (ε : Coeff) (p : PTwo V) (h : ℕ → ℝ) (q₀ : PTwo V) : ℕ → PTwo V
  | 0 => q₀
  | k + 1 => step ε p (h k) (iterate ε p h q₀ k)
end SGF
section
open scoped ContDiff Nat
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `∫ e^{a|y|²} dp ≤ C₁` -/
def GaussianMomentLE {V : Type} [NormedAddCommGroup V] [MeasurableSpace V] (a C₁ : ℝ) (p : Measure V) : Prop :=
  ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂p ≤ ENNReal.ofReal C₁
section
variable {ι κ : Type} [Fintype ι] [Fintype κ]
/-- `x^α` -/
def monomialAt (α : ι →₀ ℕ) (x : EuclideanSpace ℝ ι) : ℝ := ∏ i, x i ^ α i
/-- `m_α(μ) = ∫ x^α dμ` -/
def rawMoment (μ : Measure (EuclideanSpace ℝ ι)) (α : ι →₀ ℕ) : ℝ := ∫ x, monomialAt α x ∂μ
open Classical in

/-- multi-indices of order `n` -/
def ofOrder (ι : Type) [Fintype ι] (n : ℕ) : Finset (ι →₀ ℕ) := Finset.finsuppAntidiag Finset.univ n
/-- the moments of `q` (left) and of `p` (right) as independent variables -/
abbrev MomentVar (ι : Type) := (ι →₀ ℕ) ⊕ (ι →₀ ℕ)
/-- the order `|α|` of the moment that the variable stands for -/
def MomentVar.order (v : MomentVar ι) : ℕ := v.elim Finsupp.degree Finsupp.degree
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
section
variable {ι : Type} [Fintype ι]
/-- a point without its last coordinate -/
def firstPart (z : EuclideanSpace ℝ (ι ⊕ Unit)) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => z (.inl i)
/-- the last coordinate -/
def lastPart (z : EuclideanSpace ℝ (ι ⊕ Unit)) : ℝ := z (.inr ())
/-- density of `N(0,I_D) ⊗ N(0,B²)` -/
def splitDensity (B : ℝ) (z : EuclideanSpace ℝ (ι ⊕ Unit)) : ℝ :=
  gaussDensity (firstPart z) * gaussianPDFReal 0 ⟨B ^ 2, sq_nonneg B⟩ (lastPart z)
/-- the point with first part `y` and last coordinate `h` -/
def withLast (y : EuclideanSpace ℝ ι) (h : ℝ) : EuclideanSpace ℝ (ι ⊕ Unit) := joinE y (WithLp.toLp 2 fun _ => h)
/-- hypotheses of Lemma C.10 on the target at inverse coefficient `t`; `r` is the density ratio -/
structure IsStartTarget (B θ₀ c₀ K₀ t : ℝ) (p : PTwo (EuclideanSpace ℝ (ι ⊕ Unit)))
    (r : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ) : Prop where
  density : HasDensity p.meas fun z => r z * splitDensity B z
  last_marginal : p.meas.map lastPart = lineGaussian B
  cond_mean : ∀ u, p.meas[fun z => ⟪firstPart z, u⟫ | MeasurableSpace.comap lastPart inferInstance] =ᵐ[p.meas] 0
  cond_cov : ∀ u w, p.meas[fun z => ⟪firstPart z, u⟫ * ⟪firstPart z, w⟫ |
    MeasurableSpace.comap lastPart inferInstance] =ᵐ[p.meas] fun _ => (1 - θ₀ * t ^ 30) * ⟪u, w⟫
  analytic : AnalyticOnNhd ℝ r univ
  hessian : HessianGE 0.92 fun z => -Real.log (r z * splitDensity B z)
  lower : ∀ z, c₀ ≤ r z
  upper : ∀ k ≤ 2, ∀ z, ‖iteratedFDeriv ℝ k r z‖ ≤ K₀
end
end SGF
end
section
open PowerSeries Finset
namespace SGF.Fml
variable {R : Type*} [CommRing R] [Algebra ℚ R]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the formal exponential `exp(f)`, by substitution -/
def expS (f : R⟦X⟧) : R⟦X⟧ := (PowerSeries.exp R).subst f
/-- the formal logarithm `log F` -/
def logS (F : R⟦X⟧) : R⟦X⟧ := PowerSeries.logOf F
variable {R' : Type*} [CommRing R'] [Algebra ℚ R']
/-- the formal fixed point of a map that gains one order: its `n`-th coefficient is that of the `(n+1)`-st iterate from 0 -/
def fixS (Φ : R⟦X⟧ → R⟦X⟧) : R⟦X⟧ := PowerSeries.mk fun n => coeff n (Φ^[n + 1] 0)
end SGF.Fml
end
section
open PowerSeries Finset
open MvPolynomial (basisMonomials coe_basisMonomials smul_monomial C_mul' C_mul_monomial)
open scoped Nat
namespace SGF.Fml
variable {ι : Type} [Fintype ι] {A : Type*} [CommRing A] [Algebra ℚ A]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- multi-indices of order `k` -/
def ordI (ι : Type) [Fintype ι] (k : ℕ) : Finset (ι →₀ ℕ) := by
  classical exact Finset.finsuppAntidiag Finset.univ k
/-- `β!⁻¹` -/
def ifact (β : ι →₀ ℕ) : ℚ := ((β.prod fun _ k => k ! : ℕ) : ℚ)⁻¹
/-- expectation: `x^γ ↦ m γ` -/
def Em (m : (ι →₀ ℕ) → A) : MvPolynomial ι A →ₗ[A] A := (basisMonomials ι A).constr A m
/-- the order-`k` part of `∫ e^{x·y} f(x) dm(x)`, a polynomial in `y` -/
def kr (m : (ι →₀ ℕ) → A) (k : ℕ) (f : MvPolynomial ι A) : MvPolynomial ι A :=
  ∑ β ∈ ordI ι k, MvPolynomial.monomial β (Em m (MvPolynomial.monomial β 1 * f) * algebraMap ℚ A (ifact β))
/-- `∫ e^{b x·y} F(x) dm(x)` -/
def Kop (m : (ι →₀ ℕ) → A) (F : (MvPolynomial ι A)⟦X⟧) : (MvPolynomial ι A)⟦X⟧ :=
  PowerSeries.mk fun n => ∑ x ∈ antidiagonal n, kr m x.1 (PowerSeries.coeff x.2 F)
/-- a series in `b` with coefficients constant in `x` -/
abbrev cst : A⟦X⟧ →+* (MvPolynomial ι A)⟦X⟧ := PowerSeries.map (MvPolynomial.C : A →+* MvPolynomial ι A)
/-- coefficientwise expectation -/
def Eser (m : (ι →₀ ℕ) → A) (F : (MvPolynomial ι A)⟦X⟧) : A⟦X⟧ :=
  PowerSeries.mk fun n => Em m (PowerSeries.coeff n F)
/-- the value at `x = 0`, as a series constant in `x` -/
def atZero (F : (MvPolynomial ι A)⟦X⟧) : (MvPolynomial ι A)⟦X⟧ :=
  cst (PowerSeries.map (MvPolynomial.constantCoeff : MvPolynomial ι A →+* A) F)
/-- normalisation at `x = 0` -/
def nz (F : (MvPolynomial ι A)⟦X⟧) : (MvPolynomial ι A)⟦X⟧ := F - atZero F
/-- the next half step of the Sinkhorn recursion -/
def Psi (m : (ι →₀ ℕ) → A) (v : (MvPolynomial ι A)⟦X⟧) : (MvPolynomial ι A)⟦X⟧ :=
  nz (logS (Kop m (expS (-v))))
variable {m m' : (ι →₀ ℕ) → A}
/-- the potential `w_{m,m'}` -/
def Wf (m m' : (ι →₀ ℕ) → A) : (MvPolynomial ι A)⟦X⟧ := fixS (Psi m' ∘ Psi m)
/-- the formal series `S = ∫ exp(b · y - w) dm` for the potential `w = w_{m,m'}`: the operator `Kop m` applied to `exp(-w)` -/
def Sf (m m' : (ι →₀ ℕ) → A) : (MvPolynomial ι A)⟦X⟧ := Kop m (expS (-Wf m m'))
end SGF.Fml
end
section
open PowerSeries Finset
open MvPolynomial (basisMonomials coeff_sum)
open scoped Nat
namespace SGF.Fml
variable {ι : Type} [Fintype ι] {A : Type*} [CommRing A] [Algebra ℚ A]
variable {m m' e : (ι →₀ ℕ) → A}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `A(q,ν) = ∫ w dq + ∫ log S dν` -/
def Aval (m m' : (ι →₀ ℕ) → A) : A⟦X⟧ := Eser m (Wf m m') + Eser m' (logS (Sf m m'))
end SGF.Fml
end
section
open Finset
open scoped ContDiff Nat
namespace SGF.Mom
open SGF.Fml
variable {ι : Type} [Fintype ι] [DecidableEq ι]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the source moments as variables -/
def mU (ι : Type) [Fintype ι] (γ : ι →₀ ℕ) : MvPolynomial (MomentVar ι) ℝ := by
  classical exact if γ = 0 then 1 else MvPolynomial.X (.inl γ)
/-- the target moments as variables -/
def mU' (ι : Type) [Fintype ι] (γ : ι →₀ ℕ) : MvPolynomial (MomentVar ι) ℝ := by
  classical exact if γ = 0 then 1 else MvPolynomial.X (.inr γ)
/-- variables of order between `1` and `j` -/
def Rg (ι : Type) [Fintype ι] (j : ℕ) : Subalgebra ℚ (MvPolynomial (MomentVar ι) ℝ) :=
  (MvPolynomial.supported ℝ {v : MomentVar ι | 1 ≤ v.order ∧ v.order ≤ j}).restrictScalars ℚ
/-- `E_n`, the coefficient of `b^n` in `A(q,q)/2 - A(q,p)` -/
def En (ι : Type) [Fintype ι] (n : ℕ) : MvPolynomial (MomentVar ι) ℝ :=
  PowerSeries.coeff n (Aval (mU ι) (mU ι)) * MvPolynomial.C (1 / 2)
    - PowerSeries.coeff n (Aval (mU ι) (mU' ι))
end SGF.Mom
end
section
open scoped ContDiff Nat
namespace SGF.Mom
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the universal polynomials -/
def EnU (ι : Type) [Fintype ι] (n : ℕ) : MvPolynomial (MomentVar ι) ℝ := by
  classical exact En ι n
end SGF.Mom
end
namespace SGF.EndText
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the data of l. 18338–18358, all fixed before `t`: the arrays, the nodes, the block targets of Lemma C.5, and the
joint targets of Lemma C.7 together with the clause of `code_target_cond` -/
structure Setup (J e e' : ℕ) [NeZero J] where
  (v : ZMod J → E (J - 1)) (B η : ℝ) (h : ZMod J → ℝ)
  (S : SiteArray J e) (S' : SiteArray J e')
  (δ θ₀ t₁ c₀ : ℝ) (Ck : ℕ → ℝ)
  (p₁ : ℝ → PTwo (Blk J e)) (r₁ : ℝ → Blk J e → ℝ)
  (p₂ : ℝ → PTwo (Blk J e')) (r₂ : ℝ → Blk J e' → ℝ)
  (C c₁ : ℝ) (Ck' : ℕ → ℝ)
  (p : ℝ → PTwo (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')))
  (r : ℝ → Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') → ℝ)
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
  low : ∀ t ∈ Ioo 0 t₁, ∀ α : ((Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e')) →₀ ℕ, Finsupp.degree α ≤ 47 →
    ∀ g : ℝ → ℝ, Measurable g → (∃ K, ∀ H, |g H| ≤ K) →
      ∫ z, monomialAt α (blocks z) * g (lastCoord z) ∂(p t).meas =
        ∫ z, monomialAt α (blocks z) * g (lastCoord z) * (r₁ t (blockOne z) * r₂ t (blockTwo z) *
          gaussianPDFReal 0 ⟨B ^ 2, sq_nonneg B⟩ (lastCoord z))
/-- `max(-L, min(G, L))` -/
def clip (L g : ℝ) : ℝ := max (-L) (min g L)
/-- `L = Λ √log(1/t)`, l. 18361; the source takes `Λ = 1000`. Proposition C.11 gives its conclusion for all
`Λ ≥ Λ₀` with an unspecified `Λ₀`, so `Λ` stays a parameter here -/
def cutL (Λ t : ℝ) : ℝ := Λ * √(Real.log (1 / t))
section
variable {J e e' : ℕ} [NeZero J]
/-- `(z_*, G_L)` as a function of the label -/
def Setup.goal (D : Setup J e e') (L : ℝ) (w : (Fin D.S.n × Fin D.S'.n) × ℝ) :
    Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') := joint (D.S.x w.1.1) (D.S'.x w.1.2) (clip L w.2)
end
end SGF.EndText
section
open scoped Nat
namespace SGF.SlowText
section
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
/-- `α!` -/
def fact (α : Ix J e e') : ℝ := α.prod fun _ k => (k ! : ℝ)
end
variable {J e e' : ℕ} [NeZero J]
namespace Data
variable (D : Data J e e')
/-- `z_*` -/
def site (ij : Fin D.S.n × Fin D.S'.n) : EuclideanSpace ℝ (Bx J e e') := joinE (D.S.x ij.1) (D.S'.x ij.2)
/-- `Law(X_*)`, `X_* = (z_*, G)` -/
def star : Measure (Jt J e e') := mixLaw D.B D.h D.S D.S' 0
/-- `p_t⁰`, the product of the two block targets and `N(0,B²)` -/
def p0 (t : ℝ) : Measure (Jt J e e') := volume.withDensity fun z =>
  ENNReal.ofReal (D.r₁ t (blockOne z) * D.r₂ t (blockTwo z) * gaussianPDFReal 0 ⟨D.B ^ 2, sq_nonneg D.B⟩ (lastCoord z))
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
/-- the matrix of the change of basis: `x^α = Σ_γ chg α γ · bas_γ` up to a constant -/
def chg (α γ : Ix J e e') : ℝ :=
  if α = γ then 1 else if zPart α ∉ s.sel ∧ zPart γ ∈ s.sel ∧ hPart γ = hPart α ∧
    Finsupp.degree (zPart γ) ≤ Finsupp.degree (zPart α) then s.c (zPart α) (zPart γ) else 0
end Selection
variable (D)
variable {D}
variable (D)
/-- the point `(m(Law X_*) + m, m(p_t))` at which the polynomials `E_n` are evaluated -/
def point (t : ℝ) (m : Ix J e e' → ℝ) : MomentVar (Bx J e e' ⊕ Unit) → ℝ :=
  Sum.elim (fun α => rawMoment D.star α + m α) (rawMoment (D.p t).meas)
/-- the base point `(m(Law X_*), m(p_t⁰))` -/
def base (t : ℝ) : MomentVar (Bx J e e' ⊕ Unit) → ℝ := Sum.elim (rawMoment D.star) (rawMoment (D.p0 t))
/-- `𝓑_n`, l. 17692, as a function of the differences `m_α = E[X^α - X_*^α]` -/
def breg (t : ℝ) (n : ℕ) (m : Ix J e e' → ℝ) : ℝ :=
  MvPolynomial.eval (D.point t m) (Mom.EnU _ n) - MvPolynomial.eval (D.base t) (Mom.EnU _ n) -
    ∑ α ∈ orders J e e' 1 n, MvPolynomial.eval (D.base t) (MvPolynomial.pderiv (Sum.inl α) (Mom.EnU _ n)) * m α
/-- `∂𝓑_n/∂m_α` -/
def bregD (t : ℝ) (n : ℕ) (α : Ix J e e') (m : Ix J e e' → ℝ) : ℝ :=
  MvPolynomial.eval (D.point t m) (MvPolynomial.pderiv (Sum.inl α) (Mom.EnU _ n)) -
    MvPolynomial.eval (D.base t) (MvPolynomial.pderiv (Sum.inl α) (Mom.EnU _ n))
/-- `∂²𝓑_n/∂m_α∂m_β` -/
def bregH (t : ℝ) (n : ℕ) (α β : Ix J e e') (m : Ix J e e' → ℝ) : ℝ :=
  MvPolynomial.eval (D.point t m) (MvPolynomial.pderiv (Sum.inl α) (MvPolynomial.pderiv (Sum.inl β) (Mom.EnU _ n)))
/-- `𝓑 = Σ_{n ≤ 48} t^{n-1} 𝓑_n`; `Q` is `breg t 49` -/
def calB (t : ℝ) (m : Ix J e e' → ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 48, t ^ (n - 1) * D.breg t n m
/-- `∂𝓑/∂m_α` -/
def calBD (t : ℝ) (α : Ix J e e') (m : Ix J e e' → ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 48, t ^ (n - 1) * D.bregD t n α m
variable {D}
/-- the entry `(γ,γ')` of the Hessian of `𝓑` in the new coordinates -/
def Selection.K (s : D.Selection) (t : ℝ) (m : Ix J e e' → ℝ) (γ γ' : Ix J e e') : ℝ :=
  ∑ α ∈ orders J e e' 1 48, ∑ α' ∈ orders J e e' 1 48, s.chg α γ * s.chg α' γ' *
    ∑ n ∈ Finset.Icc 1 48, t ^ (n - 1) * D.bregH t n α α' m
variable (s : D.Selection)
end Data
end
section
variable {J e e' : ℕ} [NeZero J]
namespace Data
variable {D : Data J e e'}
-- N379, l. 17767
/-- **l. 17764–17785, (ng:eq:graded)**, for the Hessian at a point and for its average on the segment from zero, with
`λ = ∇𝓑 = Kδ` (l. 17806) and `𝓑 ≍ |Dδ|²` -/
theorem graded (s : D.Selection) (R : ℝ) : ∃ c C t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ →
    ∀ m : Ix J e e' → ℝ, (∀ α ∈ orders J e e' 1 48, |m α| ≤ R) →
    (∀ K : Ix J e e' → Ix J e e' → ℝ, (K = s.K t m ∨ K = fun γ γ' => ∫ r in (0 : ℝ)..1, s.K t (r • m) γ γ') →
      (∀ b : Ix J e e' → ℝ,
        c * ∑ γ ∈ orders J e e' 1 48, t ^ (Finsupp.degree γ - 1) * b γ ^ 2 ≤
            ∑ γ ∈ orders J e e' 1 48, ∑ γ' ∈ orders J e e' 1 48, b γ * K γ γ' * b γ' ∧
          ∑ γ ∈ orders J e e' 1 48, ∑ γ' ∈ orders J e e' 1 48, b γ * K γ γ' * b γ' ≤
            C * ∑ γ ∈ orders J e e' 1 48, t ^ (Finsupp.degree γ - 1) * b γ ^ 2) ∧
      ∀ γ ∈ orders J e e' 1 48, ∀ γ' ∈ orders J e e' 1 48, K γ γ' = K γ' γ ∧
        |K γ γ'| ≤ C * t ^ (max (Finsupp.degree γ) (Finsupp.degree γ') - 1) ∧
        (Finsupp.degree γ = Finsupp.degree γ' → |K γ γ' - t ^ (Finsupp.degree γ - 1) *
          ∑ α ∈ ofOrder (Bx J e e' ⊕ Unit) (Finsupp.degree γ), s.chg α γ * s.chg α γ' / fact α| ≤
            C * t ^ Finsupp.degree γ)) ∧
    ∀ δ : Ix J e e' → ℝ, (∀ α ∈ orders J e e' 1 48, m α = ∑ γ ∈ orders J e e' 1 48, s.chg α γ * δ γ) →
      (∀ γ ∈ orders J e e' 1 48, ∑ α ∈ orders J e e' 1 48, s.chg α γ * D.calBD t α m =
        ∑ γ' ∈ orders J e e' 1 48, (∫ r in (0 : ℝ)..1, s.K t (r • m) γ γ') * δ γ') ∧
      c * ∑ γ ∈ orders J e e' 1 48, t ^ (Finsupp.degree γ - 1) * δ γ ^ 2 ≤ D.calB t m ∧
      D.calB t m ≤ C * ∑ γ ∈ orders J e e' 1 48, t ^ (Finsupp.degree γ - 1) * δ γ ^ 2 := by sorry
end Data
end
end SGF.SlowText
end
section
open scoped ContDiff Nat
namespace SGF.EndText
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the statement of Lemma C.10 (`SGF.startup`) -/
def StartupText : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] {B θ₀ K c₀ K₀ t₁ : ℝ} (hB : 0 < B) (hB1 : 1 < B ^ 2) (hB2 : B ^ 2 < 1.05)
      (hθ : 0 ≤ θ₀) (hc₀ : 0 < c₀) (ht₁ : 0 < t₁) {p : ℝ → PTwo (EuclideanSpace ℝ (ι ⊕ Unit))}
      {r : ℝ → EuclideanSpace ℝ (ι ⊕ Unit) → ℝ} (hp : ∀ t ∈ Ioo 0 t₁, IsStartTarget B θ₀ c₀ K₀ t (p t) (r t)),
      ∃ C t₀ α₀ : ℝ, 0 < C ∧ 0 < t₀ ∧ 0 < α₀ ∧ ∀ t, 0 < t → t < t₀ → t < t₁ → ∀ α, 0 < α → α < α₀ →
        ∀ W : PTwo (EuclideanSpace ℝ ι), W.meas.support.Finite → ∫ w, w ∂W.meas = 0 →
          (∀ w ∈ W.meas.support, ‖w‖ ≤ K) → ∀ δ > 0,
          ∃ (p' : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))) (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
            (m : ℝ → EuclideanSpace ℝ ι),
            let r' : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ := fun z => r t z + ⟪A (firstPart z), m (lastPart z / B)⟫
            HasDensity p'.meas (fun z => r' z * splitDensity B z) ∧ AnalyticOnNhd ℝ r' univ ∧ (∀ z, 0 < r' z) ∧
            (∀ x, m (-x) = m x) ∧ Integrable m (gaussianReal 0 1) ∧ ∫ x, m x ∂gaussianReal 0 1 = 0 ∧
            p'.meas.map firstPart = (p t).meas.map firstPart ∧ p'.meas.map lastPart = (p t).meas.map lastPart ∧
            covarianceBilin p'.meas = covarianceBilin (p t).meas ∧
            (∀ k ≤ 2, ∀ z, ‖iteratedFDeriv ℝ k (fun z => Real.log (r' z / r t z)) z‖ < δ) ∧
            HessianGE 0.91 (fun z => -Real.log (r' z * splitDensity B z)) ∧
            ∀ ε : Coeff, ε.1 = t⁻¹ → ∀ goal : PTwo (EuclideanSpace ℝ (ι ⊕ Unit)),
              goal.meas = (W.meas.prod (lineGaussian B)).map (fun w => withLast (α • w.1) w.2) →
              ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ q, IsFlow (fun _ => ε) p' q →
                (q 0).meas = (stdGaussian (EuclideanSpace ℝ (ι ⊕ Unit))).map (fun z => σ • z) →
                ∃ T ≥ 0, dist (q T) goal ≤ C * α ^ (1.4 : ℝ) ∧
                  ∀ u ∈ Icc 0 T, √(∫ z, ‖firstPart z‖ ^ 2 ∂(q u).meas) ≤ C * α ^ (0.95 : ℝ)
/-- the statement of Proposition C.11 (`SGF.slow_confinement`) -/
def SlowConfinementText : Prop :=
  ∀ {J e e' : ℕ} [NeZero J] {v : ZMod J → E (J - 1)} {B η : ℝ} {h : ZMod J → ℝ}
      {S : SiteArray J e} {S' : SiteArray J e'} (H : IsCodePair v B η h S S') {δ θ₀ t₁ c₀ : ℝ} {Ck : ℕ → ℝ}
      (hδ : 0 < δ) (hδ1 : δ ≤ 0.01) (hθ : 0 < θ₀) (ht₁ : 0 < t₁) (hc₀ : 0 < c₀)
      {p₁ : ℝ → PTwo (Blk J e)} {r₁ : ℝ → Blk J e → ℝ} {p₂ : ℝ → PTwo (Blk J e')} {r₂ : ℝ → Blk J e' → ℝ}
      (h₁ : IsBlockFamily S δ θ₀ t₁ c₀ Ck p₁ r₁) (h₂ : IsBlockFamily S' δ θ₀ t₁ c₀ Ck p₂ r₂)
      (hf₁ : IsFlat S t₁ p₁) (hf₂ : IsFlat S' t₁ p₂)
      {C c₁ : ℝ} {Ck' : ℕ → ℝ} (hc₁ : 0 < c₁)
      {p : ℝ → PTwo (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e'))} {r : ℝ → _ → ℝ}
      (hp : ∀ t ∈ Ioo 0 t₁, IsJointTarget v B η θ₀ t h S S' (r₁ t) (r₂ t) C c₁ Ck' (p t) (r t)),
      ∃ Cc : ℝ, ∀ Ccut ≥ Cc, ∃ t₀ > 0, ∀ t L : ℝ, 0 < t → t < t₀ → t < t₁ → L = Ccut * √(Real.log (1 / t)) →
        ∀ ε : Coeff, ε.1 = t⁻¹ →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (lab : Ω → (Fin S.n × Fin S'.n) × ℝ), HasLaw lab (labelMeasure B S S') P →
        ∀ (T : ℝ) (X err : ℝ → Ω → Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')) (q : ℝ → PTwo (Joint _ _)),
          Measurable (Function.uncurry X) → Measurable (Function.uncurry err) →
          (∀ u ∈ Ico 0 T, (q u).meas = P.map (X u) ∧ ∃ M : ℝ≥0, ∀ s ∈ Icc 0 u, eLpNorm (X s) ⊤ P ≤ M ∧ eLpNorm (err s) ⊤ P ≤ M) →
          (∀ᵐ w ∂P, ∀ u ∈ Ico 0 T,
            IntervalIntegrable (fun s => velocity ε (q s) (p t) (X s w) + err s w) volume 0 u ∧
            X u w = X 0 w + ∫ s in (0 : ℝ)..u, (velocity ε (q s) (p t) (X s w) + err s w)) →
          let ζ (u : ℝ) (w : Ω) := blocks (X u w) - joinE (S.x (lab w).1.1) (S'.x (lab w).1.2)
          let Inside (u : ℝ) : Prop := eLpNorm (ζ u) ⊤ P < ENNReal.ofReal (t ^ (17 / 4 : ℝ)) ∧
            eLpNorm (fun w => lastCoord (X u w)) ⊤ P < ENNReal.ofReal (2 * L)
          eLpNorm (ζ 0) ⊤ P + eLpNorm (fun w => lastCoord (X 0 w) - max (-L) (min (lab w).2 L)) ⊤ P ≤
            ENNReal.ofReal (t ^ 26) →
          (∀ u ∈ Ico 0 T, (∀ s ∈ Icc 0 u, Inside s) → eLpNorm (err u) ⊤ P ≤ ENNReal.ofReal (t ^ 50)) →
          ∀ u ∈ Ico 0 T, Inside u
end SGF.EndText
end
namespace SGF.EndText
variable {J e e' : ℕ} [NeZero J]
-- N403, l. 18660
theorem confine_polygon_of (HC : SlowConfinementText) (D : Setup J e e') {a₀ : ℝ} (ha : 0 < a₀) (C₀ K : ℝ) :
    ∃ Λ₀ : ℝ, ∀ Λ ≥ Λ₀, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ε : Coeff, ε.1 = t⁻¹ →
      ∀ pt : PTwo (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')), dist pt (D.p t) ≤ t ^ 30000 →
      ∃ δ₀ > 0, ∃ h₀ > 0, h₀ ≤ 1 ∧ ∀ p' : PTwo (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')), dist p' pt < δ₀ →
        GaussianMomentLE a₀ C₀ p'.meas → ∀ h : ℕ → ℝ, (∀ j, 0 < h j ∧ h j ≤ h₀) →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (lab : Ω → (Fin D.S.n × Fin D.S'.n) × ℝ)
          (X : ℕ → Lp (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')) 2 P)
          (Xb : Lp (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')) 2 P),
          HasLaw lab (labelMeasure D.B D.S D.S') P →
          (∀ k, X (k + 1) =ᵐ[P] fun w => X k w + h k • velocity ε (lawOf (X k)) p' (X k w)) →
          (∀ k, ∀ F : Set Ω, MeasurableSet F → eLpNorm (F.indicator (X k)) 2 P ≤
            ENNReal.ofReal (δ₀ + K * t ^ (-(1 / 2) : ℝ) * P.real F ^ (1 / 4 : ℝ))) →
          ‖X 0 - Xb‖ ≤ 3 * t ^ 900 →
          eLpNorm (fun w => Xb w - D.goal (cutL Λ t) (lab w)) ⊤ P ≤ ENNReal.ofReal (t ^ 27) →
          P.real {w | t ^ 27 < ‖X 0 w - Xb w‖} ≤ t ^ 1700 ∧
          ∀ k, P.real {w | t ^ (17 / 4 : ℝ) ≤ ‖blockOne (X k w) - D.S.x (lab w).1.1‖} ≤ t ^ 1700 := by sorry
end SGF.EndText
section
open scoped ContDiff
namespace SGF
section
open EndText
-- N403, l. 18660
theorem small_initial_variance_of (HS : StartupText) (HC : SlowConfinementText) :
    ∀ᶠ d : ℕ in atTop, ∀ δ > 0, ∃ (m₀ : ℝ) (C : ℕ) (I : Finset (Fin d)),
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
end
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
