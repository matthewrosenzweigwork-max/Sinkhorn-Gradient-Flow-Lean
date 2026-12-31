module

public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Stability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry
public import Mathlib

/-!
# The Sinkhorn gradient flow from Gaussian initial laws, part 5 of 11

Statements from M. Rosenzweig, *Convergence and nonconvergence of the Wasserstein gradient flow of the Sinkhorn
divergence*, manuscript dated December 26, 2026. Lemma C.3: Two targets with equal moments through degree 48, and
with equal moments of degree at most 47 in z against bounded functions of the last coordinate H, give velocities that
differ by at most C t^48 (1+L)^C for sources and observations of norm at most L, with an additional factor delta^47
if their first two blocks have norm at most delta. Lemma C.6: The moments of the joint source through degree 49
differ from those of the product in a single family of coefficients. Lemma C.8: A rank property of the restrictions
of polynomials to the pairs of sites, uniform in the coupling parameter. Proposition C.11: Confinement of the two
blocks and the last coordinate for all time under a small error. The last sentence of the printed proposition is
proved with one additional hypothesis, that the error is locally bounded; without it that sentence is false, which is
proved as well.

It also states 13 further claims of the text, the proofs and the appendices (l. 17566 to 18587 of the manuscript),
for example: local existence in L^infinity for the perturbed equation, with a time of existence uniform for fixed t;
bounded comparison trajectory; a perturbed target with W_2 distance to p_t at most t^{30000} and Hessian of the log
ratio at most xi/4; L^2 distance of pi_1 X(u) from Gamma_t for u <= T_2; deterministic hypotheses on the inputs,
under which confinement is proved.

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
/-- restrictions to the site pairs of polynomials in `z` of total degree at most `m` -/
def siteSpace (S : SiteArray J e) (S' : SiteArray J e') (m : ℕ) : Submodule ℝ (Fin S.n × Fin S'.n → ℝ) :=
  (MvPolynomial.restrictTotalDegree ((Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e')) ℝ m).map
    (LinearMap.pi fun ij => (MvPolynomial.aeval (R := ℝ) (joinE (S.x ij.1) (S'.x ij.2) : _ → ℝ)).toLinearMap)
end
/-- `Z` solves `dZ_i/dτ = t⁻¹ (B_{q_Z,p}(Z_i) - B_{q_Z,q_Z}(Z_i))`, `q_Z = Σ a_i δ_{Z_i}`, on all of `ℝ`; `t⁻¹ = ε` -/
def IsSiteOrbit {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {κ : Type} [Fintype κ] (ε : Coeff) (p : PTwo V) (a : κ → ℝ)
    (Z : ℝ → κ → V) : Prop :=
  ∃ q : ℝ → PTwo V, (∀ τ, (q τ).meas = ∑ i, ENNReal.ofReal (a i) • Measure.dirac (Z τ i)) ∧
    ∀ τ i, HasDerivAt (fun s => Z s i) (ε.1 • velocity ε (q τ) p (Z τ i)) τ
end SGF
end
section
open Metric
open scoped ContDiff Nat
namespace SGF.Bnd
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- partial sums -/
def Ks (K : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ Finset.range (n + 1), K i
variable {K K₁ K₂ : ℕ → ℕ}
/-- the exponents for a bounded bilinear operation -/
def Kmul (K₁ K₂ : ℕ → ℕ) (n : ℕ) : ℕ := n + (Ks K₁ n + Ks K₂ n)
/-- the exponents for a composition -/
def Kcomp (Kg Kf : ℕ → ℕ) (n : ℕ) : ℕ := n ! + Ks Kg n + n * Ks Kf n
end SGF.Bnd
end
section
open Metric Asymptotics
open scoped ContDiff Nat
namespace SGF.Bnd
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- exponents `K` in the bounds `‖D^n f‖ ≤ M^(K n)` for the solution `u` of a linear equation `u = r + B(a, u)`, from those for `r` and `a` -/
def Klin (Kr Ka : ℕ → ℕ) (n : ℕ) : ℕ :=
  n + 2 + Kr n + Ks Ka n + ∑ i ∈ (Finset.range n).attach, Klin Kr Ka i.1
termination_by n
decreasing_by exact Finset.mem_range.1 i.2
/-- an auxiliary exponent for `Kimp`: `KT` bounds the derivatives of `T`, and `S` is the sum of the exponents already found -/
def Rimp (KT : ℕ → ℕ) (n S : ℕ) : ℕ := 2 + n ! + ∑ j ∈ Finset.range (n + 1), KT (j + 1) + n * (2 + S)
/-- exponents `K` in the bounds `‖D^n f‖ ≤ M^(K n)` for the solution `v` of an equation `v = T(z, v)`, by recursion in `n` -/
def Kimp (K0 : ℕ) (KT : ℕ → ℕ) : ℕ → ℕ
  | 0 => K0
  | n + 1 =>
    let S := ∑ j ∈ (Finset.range (n + 1)).attach, Kimp K0 KT j.1
    Klin (fun _ => Rimp KT n S) (fun _ => Rimp KT n S) n
termination_by n => n
decreasing_by exact Finset.mem_range.1 j.2
end SGF.Bnd
end
section
open Metric
open scoped ContDiff Nat
section
set_option maxSynthPendingDepth 3
namespace SGF.Pot
section
open SGF.Bnd
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- exponents `K` in the bounds `‖D^n f‖ ≤ M^(K n)` for a product of three factors -/
def Ktri : ℕ → ℕ := fun n => Kmul (fun _ => 1) (Kmul (fun _ => 1) (fun _ => 1)) n
/-- exponents for the exponent `b Y·y - v` -/
def Kex : ℕ → ℕ := fun n => Ktri n + 1 + 1
/-- exponents `K` in the bounds `‖D^n f‖ ≤ M^(K n)` for the exponential function -/
def Kexp : ℕ → ℕ := fun _ => 6
/-- exponents for `S` -/
def KS : ℕ → ℕ := fun n => Kcomp Kexp Kex n + 1
/-- exponents `K` in the bounds `‖D^n f‖ ≤ M^(K n)` for `x ↦ 1/x` at points `x ≥ M^(-4)` -/
def Kinv : ℕ → ℕ := fun n => n ! + 4 * (n + 1)
/-- exponents for `b x·y` -/
def Ke : ℕ → ℕ := Ktri
/-- exponents for `G` -/
def KG : ℕ → ℕ := Kmul (Kcomp Kexp Ke) (Kcomp Kinv KS)
/-- exponents `K` in the bounds `‖D^n f‖ ≤ M^(K n)` for the integral operator with kernel `exp(b Y·y - v)` -/
def KLam : ℕ → ℕ := fun n => Kcomp Kexp Kex n + 1
/-- exponents `K` in the bounds `‖D^n f‖ ≤ M^(K n)` for the operator `BS` -/
def KBS : ℕ → ℕ := KLam
/-- exponents `K` in the bounds `‖D^n f‖ ≤ M^(K n)` for a product of two factors -/
def KMhy : ℕ → ℕ := Kmul (fun _ => 1) (fun _ => 1)
/-- exponents `K` in the bounds `‖D^n f‖ ≤ M^(K n)` for the operator `CS` -/
def KCS : ℕ → ℕ := Kmul KLam KMhy
/-- exponents `K` in the bounds `‖D^n f‖ ≤ M^(K n)` for the coefficient `G/S` -/
def Kco : ℕ → ℕ := Kmul KG (Kcomp Kinv KS)
/-- exponents `K` in the bounds `‖D^n f‖ ≤ M^(K n)` for the operator `BG = -(G/S) BS` -/
def KBG : ℕ → ℕ := Kmul Kco KBS
/-- exponents `K` in the bounds `‖D^n f‖ ≤ M^(K n)` for the operator `CG = -(G/S) CS` -/
def KCG : ℕ → ℕ := Kmul Kco KCS
end
section
open SGF.Bnd
variable {Ω : Type} [MeasurableSpace Ω] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- exponents after integration -/
def Kint (a C₁ : ℝ) (K : ℕ → ℕ) (n : ℕ) : ℕ :=
  K n + ⌈Real.exp ((K n : ℝ) ^ 2 / (4 * a)) * C₁⌉₊
end
section
variable {a C₁ : ℝ}
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the constant `exp(5²/(4a)) C₁`; it bounds exponential moments when `∫ exp(a|y|²) dp ≤ C₁` -/
def Mo (a C₁ : ℝ) : ℝ := Real.exp (((5 : ℕ) : ℝ) ^ 2 / (4 * a)) * C₁
end
end
section
open SGF.Bnd
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- exponents `K` in the bounds `‖D^n f‖ ≤ M^(K n)` for the logarithm at points between `M^(-a)` and `M^b` -/
def Klog (a b : ℕ) : ℕ → ℕ := fun n => n ! + a * n + a + b
/-- exponents `K` in the bounds `‖D^n f‖ ≤ M^(K n)` for `log U` -/
def KlU (K : ℕ → ℕ) (m : ℕ) : ℕ → ℕ := Kcomp (Klog m (K 0)) K
/-- exponents `K` in the bounds `‖D^n f‖ ≤ M^(K n)` for `W(u) = log U(u) - log U(u₀)`, where `u₀` is `u` with the position replaced by 0 -/
def KW (K : ℕ → ℕ) (m : ℕ) : ℕ → ℕ := fun n => KlU K m n + KlU K m n + 1
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- exponents `K` in the bounds `‖D^n f‖ ≤ M^(K n)` for the solution `v(b, Y)` of the fixed point equation -/
def Kv (K : ℕ → ℕ) (m : ℕ) : ℕ → ℕ := Kimp 0 (KW K m)
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- exponents `K` in the bounds `‖D^n f‖ ≤ M^(K n)` for the parameter `(b, Y, v(b, Y))` -/
def Kz (K : ℕ → ℕ) (m : ℕ) : ℕ → ℕ := fun n => 1 + (Kv K m n + 1) + 1
/-- exponents `K` in the bounds `‖D^n f‖ ≤ M^(K n)` for the parameter `(b, Y, v(b, Y))` together with the position -/
def Kzm (K : ℕ → ℕ) (m : ℕ) : ℕ → ℕ := fun n => (Kz K m n + 1) + 1 + 1
/-- exponents `K` in the bounds `‖D^n f‖ ≤ M^(K n)` for `W` at the solution `v(b, Y)` -/
def Kw (K : ℕ → ℕ) (m : ℕ) : ℕ → ℕ := Kcomp (KW K m) (Kzm K m)
end
end SGF.Pot
end
section
set_option maxSynthPendingDepth 3
set_option maxRecDepth 4000
namespace SGF.Ident
open SGF.Pot SGF.Bnd
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the universal exponents of the cross problem -/
def Kc0 (a C₁ : ℝ) : ℕ → ℕ := fun n => Kint a C₁ KG n + Kint a C₁ KBG n + Kint a C₁ KCG n
/-- an integer above `Mo a C₁`, increased by 5 -/
def mc0 (a C₁ : ℝ) : ℕ := 5 + ⌈Mo a C₁⌉₊
end SGF.Ident
end
end
section
open Metric
open scoped ContDiff Nat
open Finset (range)
namespace SGF.Change
open SGF.Pot SGF.Bnd SGF.Ident
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the potential exponent of a derivative of order `m` -/
def Ec (a C₁ : ℝ) (m : ℕ) : ℕ :=
  Kw (Kc0 a C₁) (mc0 a C₁) (m + 49) + Kw (Kc0 a C₁) (mc0 a C₁) (m + 50)
end SGF.Change
end
section
open scoped ContDiff Nat
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- Lemma C.3, l. 15774–15792
theorem target_change (ι₁ ι₂ : Type) [Fintype ι₁] [Fintype ι₂] (C₀ a C₁ : ℝ) (ha : 0 < a) :
    let Ok (t L : ℝ) (ε : Coeff) (q p p' : PTwo (Joint ι₁ ι₂)) (x : Joint ι₁ ι₂) : Prop :=
      L = C₀ * √(Real.log (1 / t)) ∧ 1 ≤ L ∧ ε.1 = t⁻¹ ∧
      GaussianMomentLE a C₁ p.meas ∧ GaussianMomentLE a C₁ p'.meas ∧
      (∀ α, Finsupp.degree α ≤ 48 → rawMoment p.meas α = rawMoment p'.meas α) ∧
      (∀ α : (ι₁ ⊕ ι₂) →₀ ℕ, Finsupp.degree α ≤ 47 → ∀ f : ℝ → ℝ, Measurable f → (∃ K, ∀ h, |f h| ≤ K) →
        ∫ z, monomialAt α (blocks z) * f (lastCoord z) ∂p.meas =
          ∫ z, monomialAt α (blocks z) * f (lastCoord z) ∂p'.meas) ∧
      (∀ z ∈ q.meas.support, ‖z‖ ≤ L) ∧ ‖x‖ ≤ L
    ∃ t₀ > 0,
      (∃ C : ℝ, ∀ (t L δ : ℝ) (ε : Coeff) (q p p' : PTwo (Joint ι₁ ι₂)) (x : Joint ι₁ ι₂), 0 < t → t < t₀ →
        Ok t L ε q p p' x → 0 < δ → δ ≤ 1 →
        (∀ z ∈ insert x q.meas.support, ‖blockOne z‖ ≤ δ ∧ ‖blockTwo z‖ ≤ δ) →
        ‖condMean ε q p x - condMean ε q p' x‖ ≤ C * t ^ 48 * (1 + L) ^ C * δ ^ 47) ∧
      ∀ K : ℝ, ∃ C : ℝ, ∀ (t L : ℝ) (ε : Coeff) (q p p' : PTwo (Joint ι₁ ι₂)) (x : Joint ι₁ ι₂),
        0 < t → t < t₀ → Ok t L ε q p p' x →
        (∀ z ∈ insert x q.meas.support, ‖blockOne z‖ ≤ K ∧ ‖blockTwo z‖ ≤ K) →
        ‖condMean ε q p x - condMean ε q p' x‖ ≤ C * t ^ 48 * (1 + L) ^ C := by sorry
end SGF
end
section
open Finset
open scoped Nat
namespace SGF.CodePair
section
variable {J e e' : ℕ} [NeZero J]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the three parts of a multi-index of the ambient space -/
def a1 (α : (((Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e')) ⊕ Unit) →₀ ℕ) : (Fin (J - 1) ⊕ Fin e) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun s => α (.inl (.inl s))
/-- the part of a multi-index of the ambient space that belongs to the second block -/
def a2 (α : (((Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e')) ⊕ Unit) →₀ ℕ) : (Fin (J - 1) ⊕ Fin e') →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun s => α (.inl (.inr s))
/-- the exponent of the last coordinate in a multi-index of the ambient space -/
def a3 (α : (((Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e')) ⊕ Unit) →₀ ℕ) : ℕ := α (.inr ())
end
end SGF.CodePair
namespace SGF
open CodePair
variable {J e e' : ℕ} [NeZero J]
-- Lemma C.6, l. 16514–16530; N366, l. 16527
/-- **Lemma C.6** (`ng:lem:code-moments`) -/
theorem code_moments {v : ZMod J → E (J - 1)} {B η : ℝ} {h : ZMod J → ℝ} {S : SiteArray J e} {S' : SiteArray J e'}
    (H : IsCodePair v B η h S S') :
    mixLaw B h S S' 0 = ((S.law.prod S'.law).prod (lineGaussian B)).map (fun w => joint w.1.1 w.1.2 w.2) ∧
    (∀ ρ ∈ Icc (0 : ℝ) 1,
      (∀ a b, rawMoment (mixLaw B h S S' ρ) (specialIndex e e' a b) -
        rawMoment (mixLaw B h S S' 0) (specialIndex e e' a b) = ρ * codeD v η h S S' a b) ∧
      ∀ α, Finsupp.degree α ≤ 49 → (∀ a b, α ≠ specialIndex e e' a b) →
        rawMoment (mixLaw B h S S' ρ) α - rawMoment (mixLaw B h S S' 0) α = 0) ∧
    ∀ i j, ((24 ! : ℝ) ^ 2)⁻¹ * ∑ a, ∑ b, codeD v η h S S' a b * hermite24 (S.x i (.inl a)) *
      hermite24 (S'.x j (.inl b)) = η ^ 4 / (24 ! : ℝ) ^ 2 * nodeF h S S' (i, j) := by sorry
end SGF
end
section
open Finset
namespace SGF
variable {J e e' : ℕ} [NeZero J]
-- Lemma C.8, l. 16654–16668
/-- **Lemma C.8** (`ng:lem:code-rank`) -/
theorem code_rank {v} {B η : ℝ} {h : ZMod J → ℝ} {S : SiteArray J e} {S' : SiteArray J e'}
    (H : IsCodePair v B η h S S') :
    (∀ ρ ∈ Icc (0 : ℝ) 1, ∀ P : Fin 48 → Fin S.n × Fin S'.n → ℝ, (∀ l : Fin 48, P l ∈ siteSpace S S' (48 - (l + 1))) →
      (∀ᵐ w ∂labelMeasure B S S', ∑ l : Fin 48, ((l : ℝ) + 1) * mixY h S S' ρ w ^ (l : ℕ) * P l w.1 = 0) → P = 0) ∧
    ∀ (κ : Fin 48 → Type) [∀ l, Fintype (κ l)] (b : ∀ l : Fin 48, Module.Basis (κ l) ℝ (siteSpace S S' (48 - (l + 1)))),
      ∃ c > 0, ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ a : ∀ l, κ l → ℝ, ∑ l, ∑ k, a l k ^ 2 = 1 →
        c ≤ ∫ w, (∑ l : Fin 48, ∑ k, a l k * ((l : ℝ) + 1) * mixY h S S' ρ w ^ (l : ℕ) *
          (b l k : Fin S.n × Fin S'.n → ℝ) w.1) ^ 2 ∂labelMeasure B S S' := by sorry
end SGF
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
/-- `A = 5000 log(1/t)`, l. 18365 -/
def timeA (t : ℝ) : ℝ := 5000 * Real.log (1 / t)
/-- `D = 16 log(1/t)`, l. 18365 -/
def timeD (t : ℝ) : ℝ := 16 * Real.log (1 / t)
section
variable {J e e' : ℕ} [NeZero J]
/-- the two one-block orbits of Lemma C.9 with constant `K` -/
structure Setup.OrbitPair (D : Setup J e e') (K t : ℝ) (ε : Coeff) (Z : ℝ → Fin D.S.n → Blk J e)
    (Z' : ℝ → Fin D.S'.n → Blk J e') : Prop where
  orbit₁ : IsSiteOrbit ε (D.p₁ t) D.S.a Z
  orbit₂ : IsSiteOrbit ε (D.p₂ t) D.S'.a Z'
  centered₁ : ∀ τ, ∑ i, D.S.a i • Z τ i = 0
  centered₂ : ∀ τ, ∑ j, D.S'.a j • Z' τ j = 0
  ends₁ : ∀ T ≥ 0, ∀ i, ‖Z (-T) i‖ ≤ K * Real.exp (-0.98 * T) ∧ ‖Z T i - D.S.x i‖ ≤ K * Real.exp (-1.85 * T)
  ends₂ : ∀ T ≥ 0, ∀ j, ‖Z' (-T) j‖ ≤ K * Real.exp (-0.98 * T) ∧ ‖Z' T j - D.S'.x j‖ ≤ K * Real.exp (-1.85 * T)
/-- `R(τ) = (Z_i(τ), Z_j(τ), G_L)`, l. 18370, as a function of the label `((i,j),G)` -/
def Setup.path (D : Setup J e e') (Z : ℝ → Fin D.S.n → Blk J e) (Z' : ℝ → Fin D.S'.n → Blk J e') (L τ : ℝ)
    (w : (Fin D.S.n × Fin D.S'.n) × ℝ) : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') :=
  joint (Z τ w.1.1) (Z' τ w.1.2) (clip L w.2)
/-- `(z_*, G_L)` as a function of the label -/
def Setup.goal (D : Setup J e e') (L : ℝ) (w : (Fin D.S.n × Fin D.S'.n) × ℝ) :
    Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') := joint (D.S.x w.1.1) (D.S'.x w.1.2) (clip L w.2)
-- N398, l. 18514; N400, l. 18540
/-- `Γ_t = ⋃_i ({0, x_i} ∪ Z_i(ℝ))`, l. 18518 -/
def Setup.tube (D : Setup J e e') (Z : ℝ → Fin D.S.n → Blk J e) : Set (Blk J e) :=
  ⋃ i, ({0, D.S.x i} ∪ range fun τ => Z τ i)
end
end SGF.EndText
section
open Finset
namespace SGF.EndText
variable {J e e' : ℕ} [NeZero J]
-- N399, l. 18527
/-- **l. 18520–18524**: the field of (ng:eq:fast-exp) vanishes at `0` and at `x` and is Lipschitz on bounded sets of
centred tuples, uniformly in `t`; the norm is `|W|_a = (Σ a_i |W_i|²)^{1/2}` -/
theorem field_speed (D : Setup J e e') (ρ : ℝ) : ∃ K : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ε : Coeff, ε.1 = t⁻¹ →
    ∀ (z : Fin D.S.n → Blk J e) (q : PTwo (Blk J e)), (∀ i, ‖z i‖ ≤ ρ) → ∑ i, D.S.a i • z i = 0 →
      q.meas = ∑ i, ENNReal.ofReal (D.S.a i) • Measure.dirac (z i) →
        √(∑ i, D.S.a i * ‖ε.1 • velocity ε q (D.p₁ t) (z i)‖ ^ 2) ≤
          K * min (√(∑ i, D.S.a i * ‖z i‖ ^ 2)) (√(∑ i, D.S.a i * ‖z i - D.S.x i‖ ^ 2)) := by sorry
end SGF.EndText
end
section
open scoped Nat
namespace SGF.SlowText
section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- the ambient space of `(z, H)` -/
abbrev Jt (J e e' : ℕ) : Type := Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')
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
variable {J e e' : ℕ} [NeZero J]
namespace Data
/-- `L = C_cut √log(1/t)` -/
abbrev L (_D : Data J e e') (Ccut t : ℝ) : ℝ := EndText.cutL Ccut t
end Data
end
section
variable {J e e' : ℕ} [NeZero J]
namespace Data
-- N380, l. 17804
/-- **l. 17789–17790**: the choice of `C_cut` -/
theorem cut_tail (D : Data J e e') : ∃ Cc : ℝ, ∀ Ccut ≥ Cc, Tendsto (fun t : ℝ =>
    (t ^ 120)⁻¹ * ∫ g in {g : ℝ | D.L Ccut t < |g|}, (1 + |g| ^ 400) ∂lineGaussian D.B) (𝓝[>] 0) (𝓝 0) := by sorry
end Data
end
end SGF.SlowText
end
namespace SGF.EndText
variable {J e e' : ℕ} [NeZero J]
-- N394, l. 18375
/-- **l. 18380–18399**: the residual of `R` in the scaled time at `p_t` -/
theorem path_residual (D : Setup J e e') {Λ : ℝ} (hΛ : 1000 ≤ Λ) (K : ℝ) :
    ∃ Kr : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ε : Coeff, ε.1 = t⁻¹ →
    ∀ Z Z', D.OrbitPair K t ε Z Z' → ∀ τ : ℝ, ∀ q : PTwo (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')),
      q.meas = (labelMeasure D.B D.S D.S').map (D.path Z Z' (cutL Λ t) τ) → ∀ i j, ∀ x ∈ Icc (-cutL Λ t) (cutL Λ t),
        ‖ε.1 • velocity ε q (D.p t) (joint (Z τ i) (Z' τ j) x) -
            joint (deriv (fun s => Z s i) τ) (deriv (fun s => Z' s j) τ) 0‖ ≤
          t ^ 20000 + Kr * t ^ 47 * (1 + cutL Λ t) ^ Kr * min 1 (Real.exp (47 * 0.98 * τ)) := by sorry
-- N399, l. 18527
/-- **l. 18525–18530** (announced in l. 15310): the total length of the curves is bounded uniformly in `t` -/
theorem orbit_length (D : Setup J e e') (K : ℝ) : ∃ Kl : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ε : Coeff, ε.1 = t⁻¹ →
    ∀ Z Z', D.OrbitPair K t ε Z Z' →
      ∑ i, ∫⁻ τ, ENNReal.ofReal ‖deriv (fun s => Z s i) τ‖ ≤ ENNReal.ofReal Kl := by sorry
-- N394, l. 18375
/-- **l. 18361–18378 and 18380–18442, (ng:eq:comparison)**: the exact solution `X^b` for `p_t` that starts
at `R(-A)`, in the scaled time `τ = t u - A`, stays within `t^28` of `R` on `[-A, D]` and is within `t^27` of
`(z_*, G_L)` at `τ = D` -/
theorem comparison (D : Setup J e e') {Λ : ℝ} (hΛ : 1000 ≤ Λ) (K : ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ε : Coeff, ε.1 = t⁻¹ →
    ∀ Z Z', D.OrbitPair K t ε Z Z' → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (lab : Ω → (Fin D.S.n × Fin D.S'.n) × ℝ), HasLaw lab (labelMeasure D.B D.S D.S') P →
      ∀ X : ℝ → Lp (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')) 2 P,
        IsCharacteristicCurve (fun _ => ε) (D.p t) X →
        (X 0 =ᵐ[P] fun w => D.path Z Z' (cutL Λ t) (-timeA t) (lab w)) →
        (∀ τ ∈ Icc (-timeA t) (timeD t),
          eLpNorm (fun w => X ((τ + timeA t) / t) w - D.path Z Z' (cutL Λ t) τ (lab w)) ⊤ P ≤ ENNReal.ofReal (t ^ 28)) ∧
        eLpNorm (fun w => X ((timeD t + timeA t) / t) w - D.goal (cutL Λ t) (lab w)) ⊤ P ≤ ENNReal.ofReal (t ^ 27) := by sorry
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- N396, l. 18455
/-- the target `p̃_t` of l. 18454–18472 and 18565–18568, with its curvature, covariance and distance to `p_t` -/
structure Setup.IsPerturbed (D : Setup J e e') (ξ t : ℝ)
    (p' : PTwo (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e'))) : Prop where
  curvature : p' ∈ targetClass ⊤ (1 - 3 * ξ / 4) (1 + 3 * ξ / 4)
  analytic : HasAnalyticDensity p'.meas
  centered : ∫ z, z ∂p'.meas = 0
  covariance : ∀ u w, covarianceBilin p'.meas u w =
    (1 - D.θ₀ * t ^ 30) * ⟪blocks u, blocks w⟫ + D.B ^ 2 * (lastCoord u * lastCoord w)
  close : dist p' (D.p t) ≤ t ^ 30000
-- N396, l. 18455
/-- **l. 18446–18495**, with the bound of l. 18456 for the Hessian of the log ratio -/
theorem start_stage_ratio (D : Setup J e e') {Λ : ℝ} (hΛ : 1000 ≤ Λ) {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ < 0.01)
    (hD : ∀ t ∈ Ioo 0 D.t₁, HessianGE (1 - ξ / 2) (fun z => -Real.log (D.r t z)) ∧
      HessianLE (1 + ξ / 2) fun z => -Real.log (D.r t z)) (K : ℝ) :
    ∃ Ks : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ε : Coeff, ε.1 = t⁻¹ → ∀ Z Z', D.OrbitPair K t ε Z Z' →
      ∀ start : PTwo (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')),
        start.meas = (labelMeasure D.B D.S D.S').map (D.path Z Z' (cutL Λ t) (-timeA t)) →
      ∃ p', D.IsPerturbed ξ t p' ∧ (∃ ρ, HasDensity p'.meas ρ ∧ AnalyticOnNhd ℝ ρ univ ∧ (∀ z, 0 < ρ z) ∧
        ∀ z, ‖iteratedFDeriv ℝ 2 (fun z => Real.log (ρ z / D.r t z)) z‖ ≤ ξ / 4) ∧ ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ q, IsFlow (fun _ => ε) p' q →
        (q 0).meas = (stdGaussian (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e'))).map (fun z => σ • z) →
        ∃ T₁ ≥ 0, dist (q T₁) start ≤ Ks * t ^ 6860 + t ^ 50000 ∧
          ∀ u ∈ Icc 0 T₁, √(∫ z, ‖blocks z‖ ^ 2 ∂(q u).meas) ≤ Ks * t ^ 4655 := by sorry
-- N395, l. 18444; N396, l. 18455
/-- **l. 18446–18495**: the perturbation of the target, and the flow of `p̃_t` from `N(0,σ²I)` up to the time `T₁` at
which it is close to the law of `R(-A)`; here `α = t^4900`, `α^1.4 = t^6860` and `α^0.95 = t^4655` -/
theorem start_stage (D : Setup J e e') {Λ : ℝ} (hΛ : 1000 ≤ Λ) {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ < 0.01)
    (hD : ∀ t ∈ Ioo 0 D.t₁, HessianGE (1 - ξ / 2) (fun z => -Real.log (D.r t z)) ∧
      HessianLE (1 + ξ / 2) fun z => -Real.log (D.r t z)) (K : ℝ) :
    ∃ Ks : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ε : Coeff, ε.1 = t⁻¹ → ∀ Z Z', D.OrbitPair K t ε Z Z' →
      ∀ start : PTwo (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')),
        start.meas = (labelMeasure D.B D.S D.S').map (D.path Z Z' (cutL Λ t) (-timeA t)) →
      ∃ p', D.IsPerturbed ξ t p' ∧ ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ q, IsFlow (fun _ => ε) p' q →
        (q 0).meas = (stdGaussian (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e'))).map (fun z => σ • z) →
        ∃ T₁ ≥ 0, dist (q T₁) start ≤ Ks * t ^ 6860 + t ^ 50000 ∧
          ∀ u ∈ Icc 0 T₁, √(∫ z, ‖blocks z‖ ^ 2 ∂(q u).meas) ≤ Ks * t ^ 4655 := by sorry
-- N398, l. 18514; N400, l. 18540
/-- **l. 18514–18541**: the flow from `N(0,σ²I)` up to `T₂ = T₁ + (A+D)/t`. The first block stays near `Γ_t` in `L²`,
and at `T₂` the flow is within `t^1000` in `L²` of positions `X^b` that are uniformly within `t^27` of `(z_*, G_L)` -/
theorem flow_stage (D : Setup J e e') {Λ : ℝ} (hΛ : 1000 ≤ Λ) {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ < 0.01)
    (hD : ∀ t ∈ Ioo 0 D.t₁, HessianGE (1 - ξ / 2) (fun z => -Real.log (D.r t z)) ∧
      HessianLE (1 + ξ / 2) fun z => -Real.log (D.r t z)) (K : ℝ) :
    ∃ Ks : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ε : Coeff, ε.1 = t⁻¹ → ∀ Z Z', D.OrbitPair K t ε Z Z' →
      ∃ p', D.IsPerturbed ξ t p' ∧ ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ q, IsFlow (fun _ => ε) p' q →
        (q 0).meas = (stdGaussian (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e'))).map (fun z => σ • z) →
        ∃ T₁ T₂ : ℝ, 0 ≤ T₁ ∧ T₂ = T₁ + (timeA t + timeD t) / t ∧
          (∀ u ∈ Icc 0 T₁, √(∫ z, Metric.infDist (blockOne z) (D.tube Z) ^ 2 ∂(q u).meas) ≤ Ks * t ^ 4655) ∧
          (∀ u ∈ Icc T₁ T₂, √(∫ z, Metric.infDist (blockOne z) (D.tube Z) ^ 2 ∂(q u).meas) ≤ t ^ 28 + t ^ 1000) ∧
          ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
            (lab : Ω → (Fin D.S.n × Fin D.S'.n) × ℝ)
            (X Xb : Lp (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')) 2 P),
            HasLaw lab (labelMeasure D.B D.S D.S') P ∧ lawOf X = q T₂ ∧ ‖X - Xb‖ ≤ t ^ 1000 ∧
            eLpNorm (fun w => Xb w - D.goal (cutL Λ t) (lab w)) ⊤ P ≤ ENNReal.ofReal (t ^ 27) := by sorry
end SGF.EndText
section
open scoped ContDiff Nat
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
-- Proposition C.11, l. 17566–17587
theorem slow_confinement {J e e' : ℕ} [NeZero J] {v : ZMod J → E (J - 1)} {B η : ℝ} {h : ZMod J → ℝ}
    {S : SiteArray J e} {S' : SiteArray J e'} (H : IsCodePair v B η h S S') {δ θ₀ t₁ c₀ : ℝ} {Ck : ℕ → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 0.01) (hθ : 0 < θ₀) (ht₁ : 0 < t₁) (hc₀ : 0 < c₀)
    {p₁ : ℝ → PTwo (Blk J e)} {r₁ : ℝ → Blk J e → ℝ} {p₂ : ℝ → PTwo (Blk J e')} {r₂ : ℝ → Blk J e' → ℝ}
    (h₁ : IsBlockFamily S δ θ₀ t₁ c₀ Ck p₁ r₁) (h₂ : IsBlockFamily S' δ θ₀ t₁ c₀ Ck p₂ r₂)
    (hf₁ : IsFlat S t₁ p₁) (hf₂ : IsFlat S' t₁ p₂)
    {C c₁ : ℝ} {Ck' : ℕ → ℝ} (hc₁ : 0 < c₁)
    {p : ℝ → PTwo (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e'))} {r : ℝ → _ → ℝ}
    (hp : ∀ t ∈ Ioo 0 t₁, IsJointTarget v B η θ₀ t h S S' (r₁ t) (r₂ t) C c₁ Ck' (p t) (r t)) :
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
        ∀ u ∈ Ico 0 T, Inside u := by sorry
end SGF
end
section
open scoped ContDiff
namespace SGF.EndText
variable {J e e' : ℕ} [NeZero J]
-- N401, l. 18587; N403, l. 18660
/-- **l. 18622–18626 and 18660–18710**: from the first mesh point after `T₂` on, the first block stays within `t^{17/4}`
of the designated site outside a set of labels of mass `t^1700`, for every finite number of steps. The hypothesis
`tail` is (ng:eq:ng-tail) -/
theorem confine_polygon {J e e' : ℕ} [NeZero J] (D : Setup J e e') {a₀ : ℝ} (ha : 0 < a₀) (C₀ K : ℝ) :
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
end
section
open scoped Nat
namespace SGF.SlowText
namespace Data
variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}
-- N374, l. 17611
variable (D) in
/-- **l. 17602–17621**: for fixed `t` the field is bounded and Lipschitz in the supremum norm on the ball of radius `3L`, and the
perturbed equation in physical time has exactly one solution there, on an interval whose length depends on `t` only -/
theorem local_existence {Ccut : ℝ} (hCcut : 0 < Ccut) : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ ε : Coeff, ε.1 = t⁻¹ →
    ∃ Ct a : ℝ, 0 < a ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P],
      (∀ (X X' : Ω → Jt J e e') (q q' : PTwo (Jt J e e')), Measurable X → Measurable X' → q.meas = P.map X → q'.meas = P.map X' →
        (∀ᵐ w ∂P, ‖X w‖ ≤ 3 * D.L Ccut t) → (∀ᵐ w ∂P, ‖X' w‖ ≤ 3 * D.L Ccut t) →
          (∀ᵐ w ∂P, ‖velocity ε q (D.p t) (X w)‖ ≤ Ct) ∧ ∀ r, (∀ᵐ w ∂P, ‖X w - X' w‖ ≤ r) →
            ∀ᵐ w ∂P, ‖velocity ε q (D.p t) (X w) - velocity ε q' (D.p t) (X' w)‖ ≤ Ct * r) ∧
      ∀ (X₀ : Ω → Jt J e e') (err : ℝ → Ω → Jt J e e'), Measurable X₀ → Measurable (Function.uncurry err) →
        (∀ᵐ w ∂P, ‖X₀ w‖ ≤ 5 / 2 * D.L Ccut t) → (∀ u ∈ Icc 0 a, ∀ᵐ w ∂P, ‖err u w‖ ≤ t ^ 50) →
        let Sol : (ℝ → Ω → Jt J e e') → Prop := fun X => Measurable (Function.uncurry X) ∧
          (∀ u ∈ Icc 0 a, ∀ᵐ w ∂P, ‖X u w‖ ≤ 3 * D.L Ccut t) ∧ ∃ q : ℝ → PTwo (Jt J e e'),
            (∀ u ∈ Icc 0 a, (q u).meas = P.map (X u)) ∧ ∀ᵐ w ∂P, ∀ u ∈ Icc 0 a,
              IntervalIntegrable (fun u => velocity ε (q u) (D.p t) (X u w) + err u w) volume 0 u ∧
              X u w = X₀ w + ∫ u' in (0 : ℝ)..u, (velocity ε (q u') (D.p t) (X u' w) + err u' w)
        (∃ X, Sol X) ∧ ∀ X X', Sol X → Sol X' → ∀ᵐ w ∂P, ∀ u ∈ Icc 0 a, X u w = X' u w := by sorry
end Data
end SGF.SlowText
end
section
open scoped ContDiff Nat
section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
namespace SGF
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- The statement of `SGF.slow_confinement` without the hypothesis that the error is locally bounded -/
def FirstContactAsPrinted : Prop :=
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
        (∀ u ∈ Ico 0 T, (q u).meas = P.map (X u) ∧ ∃ M : ℝ≥0, ∀ s ∈ Icc 0 u, eLpNorm (X s) ⊤ P ≤ M) →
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
-- erratum to Proposition C.11, l. 17584–17586
/-- The last sentence of Proposition C.11, read literally, is false: the error bound is asked only as long as the positions are inside the
boundaries, and positions that are locally bounded in `L^∞` can leave at once. The label space is enlarged by a uniform variable `y`, and a
label moves with speed `1 / y` during the time `y`. -/
theorem not_firstContactAsPrinted : ¬ FirstContactAsPrinted := by sorry
end SGF
end
end

end

end
