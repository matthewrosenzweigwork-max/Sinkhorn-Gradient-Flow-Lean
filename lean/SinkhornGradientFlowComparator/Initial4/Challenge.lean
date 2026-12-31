module

public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Stability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry
public import Mathlib

/-!
# The Sinkhorn gradient flow from Gaussian initial laws, part 4 of 11

Statements from M. Rosenzweig, *Convergence and nonconvergence of the Wasserstein gradient flow of the Sinkhorn
divergence*, manuscript dated December 26, 2026. Lemma C.2: Expansion of the velocity potential in moments through
degree 49, with a bound for the remainder. Lemma C.5: The finite stationary array: grouped sites with prescribed
moments, a target close to a Gaussian, and a strictly stable equilibrium. Lemma C.7: The joint target: a positive
analytic density with controlled Hessian, conditional moments and moments through degree 49. Lemma C.9: An orbit that
leaves the origin and converges rapidly to the prescribed sites. Lemma C.10: From a small isotropic Gaussian the flow
for a slightly modified target reaches a prescribed discrete law of the blocks.

It also states 14 further claims of the text, the proofs and the appendices (l. 9003 to 17375 of the manuscript), for
example: set of initial ranks retained for all times; moments of the joint target through degree 49; perturbation
realised in the Hermite basis; the perturbed joint law keeps both marginals, E_m[Y given V] = m(V), E_m[Y Y^T given
V] = b I_D, E_m[Y B V] = 0; estimate of the rescaled velocity F(X)/t against its linear response.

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
/-- `m I ⪯ D²U` -/
def HessianGE (m : ℝ) (U : V → ℝ) : Prop := ∀ x v, m * ‖v‖ ^ 2 ≤ iteratedFDeriv ℝ 2 U x ![v, v]
/-- `D²U ≤ L · Id` as quadratic forms at every point -/
def HessianLE (L : ℝ) (U : V → ℝ) : Prop := ∀ x v, iteratedFDeriv ℝ 2 U x ![v, v] ≤ L * ‖v‖ ^ 2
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
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {l₁ : Measure Ω₁} {l₂ : Measure Ω₂} [IsProbabilityMeasure l₁] [IsProbabilityMeasure l₂] {ε ε' : Coeff} {q ν q' ν' : PTwo V} {X X' : Ω₁ → V}
section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
theorem memLp_condMean_comp (ε : Coeff) (ν : PTwo V) (X : Lp V 2 P) :
    MemLp (fun w => condMean ε (lawOf X) ν (X w)) 2 P := by sorry
/-- `N_ν(X) = B_{q_X,ν}(X)` as an element of `L²` -/
def condMeanLp (ε : Coeff) (ν : PTwo V) (X : Lp V 2 P) : Lp V 2 P := (memLp_condMean_comp ε ν X).toLp _
/-- `F_p(X) = N_p(X) - M(X)`, the velocity on the space of labels -/
def drift (ε : Coeff) (p : PTwo V) (X : Lp V 2 P) : Lp V 2 P := condMeanLp ε p X - condMeanLp ε (lawOf X) X
end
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
/-- all absolute moments of `μ` are finite -/
def HasAllMoments (μ : Measure (EuclideanSpace ℝ ι)) : Prop := ∀ k : ℕ, Integrable (fun x => ‖x‖ ^ k) μ
open Classical in

/-- multi-indices of order `n` -/
def ofOrder (ι : Type) [Fintype ι] (n : ℕ) : Finset (ι →₀ ℕ) := Finset.finsuppAntidiag Finset.univ n
/-- `A^μ_α(x) = [v^α] e^{x·v} / ∫ e^{z·v} dμ(z)`, a formal coefficient -/
def genCoeff (μ : Measure (EuclideanSpace ℝ ι)) (α : ι →₀ ℕ) (x : EuclideanSpace ℝ ι) : ℝ :=
  MvPowerSeries.coeff α ((show MvPowerSeries ι ℝ from fun β => monomialAt β x / β.prod fun _ k => (k ! : ℝ)) *
    (show MvPowerSeries ι ℝ from fun β => rawMoment μ β / β.prod fun _ k => (k ! : ℝ))⁻¹)
/-- the moments of `q` (left) and of `p` (right) as independent variables -/
abbrev MomentVar (ι : Type) := (ι →₀ ℕ) ⊕ (ι →₀ ℕ)
/-- the order `|α|` of the moment that the variable stands for -/
def MomentVar.order (v : MomentVar ι) : ℕ := v.elim Finsupp.degree Finsupp.degree
/-- the values of the moment variables for the pair `(q, p)` -/
def momentPoint (q p : Measure (EuclideanSpace ℝ ι)) : MomentVar ι → ℝ := Sum.elim (rawMoment q) (rawMoment p)
-- N363, l. 15522
/-- `J_n(x) = Σ_{1 ≤ |α| ≤ n} (∂E_n/∂m_α(q)) x^α` -/
def momentJ (En : MvPolynomial (MomentVar ι) ℝ) (n : ℕ) (q p : Measure (EuclideanSpace ℝ ι))
    (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, ∑ α ∈ ofOrder ι k,
    MvPolynomial.eval (momentPoint q p) (MvPolynomial.pderiv (Sum.inl α) En) * monomialAt α x
/-- `(x, H)` as one vector -/
def joinE (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) : EuclideanSpace ℝ (ι ⊕ κ) :=
  WithLp.toLp 2 (Sum.elim x y)
/-- law of an independent pair -/
def prodLaw (μ : Measure (EuclideanSpace ℝ ι)) (ν : Measure (EuclideanSpace ℝ κ)) :
    Measure (EuclideanSpace ℝ (ι ⊕ κ)) := (μ.prod ν).map fun z => joinE z.1 z.2
end
/-- `w` is the logarithm of the forward partition function `∫ e^{(x·y - g(y))/ε} dν(y)` with `w(0) = 0` -/
def IsLogPartition (ε : Coeff) (q ν : PTwo V) (w : V → ℝ) : Prop :=
  ∃ f g, IsDualPair ε q ν f g ∧ ∀ x, w x = Real.log
    ((∫ y, Real.exp ((⟪x, y⟫ - g y) / ε.1) ∂ν.meas) / ∫ y, Real.exp ((⟪(0 : V), y⟫ - g y) / ε.1) ∂ν.meas)
-- existence statement behind a definition
theorem existsUnique_logPartition (ε : Coeff) (q ν : PTwo V) : ∃! w, IsLogPartition ε q ν w := by sorry
/-- the logarithm of the partition function, whose gradient, times `ε`, is the conditional mean: the unique function given by `existsUnique_logPartition` -/
def logPartition (ε : Coeff) (q ν : PTwo V) : V → ℝ := (existsUnique_logPartition ε q ν).choose
/-- `J(x) = t⁻¹ (w_{q,q}(x) - w_{q,p}(x))`, `t⁻¹ = ε` -/
def energyJ (ε : Coeff) (q p : PTwo V) (x : V) : ℝ := ε.1 * (logPartition ε q q x - logPartition ε q p x)
/-- law of an essentially bounded variable -/
def lawOfBdd {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (X : Lp V ⊤ P) : PTwo V :=
  lawOf (((Lp.memLp X).mono_exponent le_top).toLp X : Lp V 2 P)
-- N363, l. 15522
/-- the remainder `𝓡 = J - Σ_{n ≤ 49} t^{n-1} J_n` -/
def remainderJ {ι : Type} [Fintype ι] (En : ℕ → MvPolynomial (MomentVar ι) ℝ) (ε : Coeff)
    (q p : PTwo (EuclideanSpace ℝ ι)) (x : EuclideanSpace ℝ ι) : ℝ :=
  energyJ ε q p x - ∑ n ∈ Finset.Icc 1 49, ε.1⁻¹ ^ (n - 1) * momentJ (En n) n q.meas p.meas x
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
/-- `F = h_{c(i)+c(j)}` -/
def nodeF (h : ZMod J → ℝ) (S : SiteArray J e) (S' : SiteArray J e') (ij : Fin S.n × Fin S'.n) : ℝ :=
  h (S.c ij.1 + S'.c ij.2)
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
/-- `Z` solves `dZ_i/dτ = t⁻¹ (B_{q_Z,p}(Z_i) - B_{q_Z,q_Z}(Z_i))`, `q_Z = Σ a_i δ_{Z_i}`, on all of `ℝ`; `t⁻¹ = ε` -/
def IsSiteOrbit {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {κ : Type} [Fintype κ] (ε : Coeff) (p : PTwo V) (a : κ → ℝ)
    (Z : ℝ → κ → V) : Prop :=
  ∃ q : ℝ → PTwo V, (∀ τ, (q τ).meas = ∑ i, ENNReal.ofReal (a i) • Measure.dirac (Z τ i)) ∧
    ∀ τ i, HasDerivAt (fun s => Z s i) (ε.1 • velocity ε (q τ) p (Z τ i)) τ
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
-- Lemma C.2, l. 15502–15552; N363, l. 15522; N364, l. 15526
theorem moment_expansion :
    ∃ (En : (ι : Type) → [Fintype ι] → ℕ → MvPolynomial (MomentVar ι) ℝ)
      (Rl : (ι : Type) → [Fintype ι] → ℕ → MvPolynomial (MomentVar ι ⊕ ι) ℝ),
    (∀ (ι : Type) [Fintype ι], ∀ n ∈ Finset.Icc 1 49,
      (∀ v ∈ (En ι n).vars, 1 ≤ v.order ∧ v.order ≤ n) ∧ (∀ v, Sum.inl v ∈ (Rl ι n).vars → v.order < n) ∧
      (∀ q p : PTwo (EuclideanSpace ℝ ι), HasAllMoments q.meas → HasAllMoments p.meas → ∀ x,
        momentJ (En ι n) n q.meas p.meas x =
          ∑ α ∈ ofOrder ι n, (rawMoment q.meas α - rawMoment p.meas α) *
            (genCoeff q.meas α x - genCoeff q.meas α 0) +
          MvPolynomial.eval (Sum.elim (momentPoint q.meas p.meas) x) (Rl ι n)) ∧
      (∀ α ∈ ofOrder ι n,
        MvPolynomial.pderiv (Sum.inl α) (MvPolynomial.pderiv (Sum.inl α) (En ι n)) =
          MvPolynomial.C (α.prod fun _ k => (k ! : ℝ))⁻¹ ∧
        ∀ β ∈ ofOrder ι n, α ≠ β →
          MvPolynomial.pderiv (Sum.inl α) (MvPolynomial.pderiv (Sum.inl β) (En ι n)) = 0)) ∧
    (∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∀ n ∈ Finset.Icc 1 49, ∀ (q p : PTwo (EuclideanSpace ℝ ι))
      (γ : PTwo (EuclideanSpace ℝ κ)), HasAllMoments q.meas → HasAllMoments p.meas → IsGaussian γ.meas → ∀ x H,
        momentJ (En (ι ⊕ κ) n) n (prodLaw q.meas γ.meas) (prodLaw p.meas γ.meas) (joinE x H) =
          momentJ (En ι n) n q.meas p.meas x) ∧
    ∀ (ι : Type) [Fintype ι] (C₀ a C₁ : ℝ), 0 < a → ∃ t₀ > 0,
      (∀ t, 0 < t → t < t₀ → 1 ≤ C₀ * √(Real.log (1 / t)) → ∀ ε : Coeff, ε.1 = t⁻¹ →
        ∀ q p : PTwo (EuclideanSpace ℝ ι), GaussianMomentLE a C₁ p.meas →
          (∀ x ∈ q.meas.support, ‖x‖ ≤ C₀ * √(Real.log (1 / t))) →
          ContDiff ℝ ∞ (energyJ ε q p) ∧ ∀ x, velocity ε q p x = -gradient (energyJ ε q p) x) ∧
      ∀ j : ℕ, ∃ C : ℝ, ∀ t L : ℝ, 0 < t → t < t₀ → L = C₀ * √(Real.log (1 / t)) → 1 ≤ L →
        ∀ ε : Coeff, ε.1 = t⁻¹ → ∀ p : PTwo (EuclideanSpace ℝ ι), GaussianMomentLE a C₁ p.meas →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X X' : Lp (EuclideanSpace ℝ ι) ⊤ P), ‖X‖ ≤ L → ‖X'‖ ≤ L →
        ∀ (v : Fin j → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι), ‖x‖ ≤ L →
          let G : Lp (EuclideanSpace ℝ ι) ⊤ P → ℝ := fun Y =>
            iteratedFDeriv ℝ j (remainderJ (En ι) ε (lawOfBdd Y) p) x v
          ContDiffAt ℝ 2 G X ∧
          (∀ k ≤ 2, ∀ h : Fin k → Lp (EuclideanSpace ℝ ι) ⊤ P,
            |iteratedFDeriv ℝ k G X h| ≤ C * t ^ 49 * (1 + L) ^ C * (∏ i, ‖h i‖) * ∏ i, ‖v i‖) ∧
          |G X - G X'| ≤ C * t ^ 49 * (1 + L) ^ C * dist (lawOfBdd X) (lawOfBdd X') * ∏ i, ‖v i‖ := by sorry
end SGF
end
namespace SGF
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- l. 8986–8998: `f` is strictly increasing on `[-r, r]`, exceeds `r/2` to the right and is below `-r/2` to the left -/
structure IsRankUpdate (r : ℝ) (f : ℝ → ℝ) : Prop where
  continuous : Continuous f
  strictMonoOn : StrictMonoOn f (Icc (-r) r)
  right : ∀ s, r ≤ s → r / 2 < f s
  left : ∀ s, s ≤ -r → f s < -(r / 2)
variable {r : ℝ} {f : ℝ → ℝ} {μ : Measure ℝ}
/-- the laws of the one-dimensional variable along a sequence of updates -/
def rankLaw (f : ℕ → ℝ → ℝ) (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => μ
  | j + 1 => (rankLaw f μ j).map (f j)
/-- the position after `j` updates -/
def rankIter (f : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => id
  | j + 1 => fun s => f j (rankIter f j s)
-- N179, l. 9003
/-- l. 9029–9036: the positions of retained ranks stay in `(-r/2, r/2)` at every step -/
theorem rankIter_quantile {f : ℕ → ℝ → ℝ} (hf : ∀ j, IsRankUpdate r (f j)) (hr : 0 < r) [IsProbabilityMeasure μ] {η u : ℝ}
    (hη : 0 ≤ η) (h1 : ∀ j, (rankLaw f μ j).real (Ici (r / 2)) ≤ η) (h2 : ∀ j, (rankLaw f μ j).real (Iic (-(r / 2))) ≤ η)
    (hu : u ∈ Ioo η (1 - η)) (j : ℕ) :
    rankIter f j (μ.quantile u) = (rankLaw f μ j).quantile u ∧ |rankIter f j (μ.quantile u)| < r / 2 := by sorry
end SGF
section
open scoped ContDiff Nat
namespace SGF
-- Lemma C.5, l. 15969–16046
theorem code_array (J : ℕ) [NeZero J] (hJ : 2 ≤ J) :
    (∃ v : ZMod J → E (J - 1), IsCodeFrame J v) ∧
    ∀ v : ZMod J → E (J - 1), IsCodeFrame J v →
      (∑ c, v c = 0 ∧ ∀ u w, (J : ℝ)⁻¹ * ∑ c, ⟪v c, u⟫ * ⟪v c, w⟫ = ⟪u, w⟫) ∧
      ∀ᶠ e : ℕ in atTop, ∀ δ, 0 < δ → δ < 1 → ∃ (c₀ : ℝ) (Ck : ℕ → ℝ) (η₀ : ℝ), 0 < c₀ ∧ 0 < η₀ ∧
        ∀ η, 0 < η → η < η₀ → ∃ S : SiteArray J e, S.IsCode v η ∧ ∃ θ₁ > 0, ∀ θ₀, 0 < θ₀ → θ₀ < θ₁ →
          ∃ t₁ > 0, ∃ p r, IsBlockFamily S δ θ₀ t₁ c₀ Ck p r ∧ IsFlat S t₁ p := by sorry
end SGF
end
section
open Finset
open scoped ContDiff
namespace SGF
variable {J : ℕ} [NeZero J]
-- Lemma C.7, l. 16571–16596; N367, l. 16591
/-- **Lemma C.7** (`ng:lem:code-target`) -/
theorem code_target (e e' : ℕ) (v : ZMod J → E (J - 1)) (B : ℝ) (h : ZMod J → ℝ) (δ c₀ : ℝ) (Ck : ℕ → ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 0.01) (hc₀ : 0 < c₀) :
    ∃ (C c₁ : ℝ) (Ck' : ℕ → ℝ) (η₀ : ℝ), 0 < c₁ ∧ 0 < η₀ ∧ ∀ η < η₀, ∀ (S : SiteArray J e) (S' : SiteArray J e'),
      IsCodePair v B η h S S' → ∀ θ₀ t₁ : ℝ, 0 < θ₀ → 0 < t₁ → ∀ p₁ r₁ p₂ r₂,
        IsBlockFamily S δ θ₀ t₁ c₀ Ck p₁ r₁ → IsBlockFamily S' δ θ₀ t₁ c₀ Ck p₂ r₂ →
        ∃ t₀ > 0, ∀ t, 0 < t → t < t₀ → t < t₁ →
          ∃ p r, IsJointTarget v B η θ₀ t h S S' (r₁ t) (r₂ t) C c₁ Ck' p r := by sorry
-- companion of Lemma C.7, used at l. 18388
/-- **Lemma C.7 with the clause of lines 16643-16644**: `∫ x^α (x')^β g(H) d(p_t - p_t⁰) = 0` for `|α| + |β| ≤ 47`
and bounded measurable `g` -/
theorem code_target_cond (e e' : ℕ) (v : ZMod J → E (J - 1)) (B : ℝ) (h : ZMod J → ℝ) (δ c₀ : ℝ) (Ck : ℕ → ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 0.01) (hc₀ : 0 < c₀) :
    ∃ (C c₁ : ℝ) (Ck' : ℕ → ℝ) (η₀ : ℝ), 0 < c₁ ∧ 0 < η₀ ∧ ∀ η < η₀, ∀ (S : SiteArray J e) (S' : SiteArray J e'),
      IsCodePair v B η h S S' → ∀ θ₀ t₁ : ℝ, 0 < θ₀ → 0 < t₁ → ∀ p₁ r₁ p₂ r₂,
        IsBlockFamily S δ θ₀ t₁ c₀ Ck p₁ r₁ → IsBlockFamily S' δ θ₀ t₁ c₀ Ck p₂ r₂ →
        ∃ t₀ > 0, ∀ t, 0 < t → t < t₀ → t < t₁ →
          ∃ p r, IsJointTarget v B η θ₀ t h S S' (r₁ t) (r₂ t) C c₁ Ck' p r ∧
            ∀ α : ((Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e')) →₀ ℕ, Finsupp.degree α ≤ 47 →
              ∀ g : ℝ → ℝ, Measurable g → (∃ K, ∀ H, |g H| ≤ K) →
                ∫ z, monomialAt α (blocks z) * g (lastCoord z) ∂p.meas =
                  ∫ z, monomialAt α (blocks z) * g (lastCoord z) * (r₁ t (blockOne z) * r₂ t (blockTwo z) *
                    gaussianPDFReal 0 ⟨B ^ 2, sq_nonneg B⟩ (lastCoord z)) := by sorry
end SGF
end
section
open Finset
open scoped ContDiff Nat
namespace SGF
-- Lemma C.9, l. 16749–16771
theorem fast_orbit {J e : ℕ} [NeZero J] {v : ZMod J → E (J - 1)} {η : ℝ} {S : SiteArray J e} (hv : IsCodeFrame J v)
    (hS : S.IsCode v η) {δ θ₀ t₁ c₀ : ℝ} {Ck : ℕ → ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hθ : 0 < θ₀) (ht₁ : 0 < t₁)
    (hc₀ : 0 < c₀) {p : ℝ → PTwo (Blk J e)} {r : ℝ → Blk J e → ℝ} (hp : IsBlockFamily S δ θ₀ t₁ c₀ Ck p r) :
    ∃ (C t₀ : ℝ), 0 < t₀ ∧ ∀ t, 0 < t → t < t₀ → t < t₁ → ∀ ε : Coeff, ε.1 = t⁻¹ →
      ∃ Z : ℝ → Fin S.n → Blk J e, IsSiteOrbit ε (p t) S.a Z ∧ (¬ ∃ z, ∀ τ, Z τ = z) ∧
        (∀ τ, ∑ i, S.a i • Z τ i = 0) ∧ (∀ τ i, Z τ (S.opp i) = -Z τ i) ∧
        (∀ T ≥ 0, ∀ i, ‖Z (-T) i‖ ≤ C * Real.exp (-0.98 * T) ∧ ‖Z T i - S.x i‖ ≤ C * Real.exp (-1.85 * T)) ∧
        ∀ (e' : ℕ) (S' : SiteArray J e') (p' : PTwo (Blk J e')) (pp : PTwo (EuclideanSpace ℝ _))
          (Z' : ℝ → Fin S'.n → Blk J e'), (∀ j, 0 < S'.a j) → ∑ j, S'.a j = 1 → HasGaussianMoment p'.meas →
          IsSiteOrbit ε p' S'.a Z' → pp.meas = prodLaw (p t).meas p'.meas →
          IsSiteOrbit ε pp (fun ij : Fin S.n × Fin S'.n => S.a ij.1 * S'.a ij.2)
            (fun τ ij => joinE (Z τ ij.1) (Z' τ ij.2)) ∧
          ∀ C' : ℝ, (∀ T ≥ 0, ∀ j, ‖Z' (-T) j‖ ≤ C' * Real.exp (-0.98 * T) ∧
              ‖Z' T j - S'.x j‖ ≤ C' * Real.exp (-1.85 * T)) →
            ∀ T ≥ 0, ∀ i j, ‖joinE (Z (-T) i) (Z' (-T) j)‖ ≤ (C + C') * Real.exp (-0.98 * T) ∧
              ‖joinE (Z T i) (Z' T j) - joinE (S.x i) (S'.x j)‖ ≤ (C + C') * Real.exp (-1.85 * T) := by sorry
end SGF
end
namespace SGF.StartText
section
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- a characteristic curve in the scaled time `τ = t u + const`, on `[r, T]`: `X' = t⁻¹ F_p(X)`, `t⁻¹ = ε` -/
def IsScaledCurve (ε : Coeff) (p : PTwo V) (X : ℝ → Lp V 2 P) (r T : ℝ) : Prop :=
  ∀ τ ∈ Icc r T, HasDerivWithinAt X (ε.1 • drift ε p (X τ)) (Icc r T) τ
end
/-- the solution `f(x)` in `(-1,1)` of `f/(1-f²) = x`, l. 16969 -/
def corrF (x : ℝ) : ℝ := 2 * x / (1 + √(1 + 4 * x ^ 2))
/-- `M_ρ v(u) = ∫ v(ρu + √(1-ρ²) z) dγ(z)`, l. 17028 -/
def mehler {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (ρ : ℝ) (v : ℝ → F) (u : ℝ) : F :=
  ∫ z, v (ρ * u + √(1 - ρ ^ 2) * z) ∂gaussianReal 0 1
/-- the scalar trajectory, l. 16981 -/
structure IsScalar (B t : ℝ) (w : ℝ → ℝ) : Prop where
  start : w 0 = B / 2
  mem : ∀ τ, w τ ∈ Ioo 0 B
  deriv : ∀ τ, HasDerivAt w (t⁻¹ * (B * corrF (t * w τ * B) - w τ * corrF (t * w τ ^ 2))) τ
variable {ι : Type} [Fintype ι]
/-- `A(y) = c_D y e^{-|y|²}`, l. 17010; `c_D = 3^{D/2+1}` -/
def pertA (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ((3 : ℝ) ^ ((Fintype.card ι : ℝ) / 2 + 1) * Real.exp (-‖y‖ ^ 2)) • y
/-- an even, centred, analytic `m : ℝ → ℝ^D` with `‖m‖_{C_b²} ≤ κ`, l. 17006 -/
structure IsProfile (m : ℝ → EuclideanSpace ℝ ι) (κ : ℝ) : Prop where
  analytic : AnalyticOnNhd ℝ m univ
  even : ∀ x, m (-x) = m x
  centered : ∫ x, m x ∂gaussianReal 0 1 = 0
  bound : ∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k m x‖ ≤ κ
/-- `r_{t,m}(y,Bv) = r_t(y,Bv) + A(y)·m(v)`, l. 17009 -/
def pertRatio (B : ℝ) (r : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ) (m : ℝ → EuclideanSpace ℝ ι)
    (z : EuclideanSpace ℝ (ι ⊕ Unit)) : ℝ := r z + ⟪pertA (firstPart z), m (lastPart z / B)⟫
/-- `x_* = (v(u), w u)` -/
def pathAt (v : ℝ → EuclideanSpace ℝ ι) (w u : ℝ) : EuclideanSpace ℝ (ι ⊕ Unit) := withLast (v u) (w * u)
/-- `π₀`: the scalar cross plan with correlation `c`, extended by the conditional target; a point is `(U, (Y, BV))`, l. 17039 -/
def basePlan (B c : ℝ) (p : Measure (EuclideanSpace ℝ (ι ⊕ Unit))) : Measure (ℝ × EuclideanSpace ℝ (ι ⊕ Unit)) :=
  (p.prod (gaussianReal 0 1)).map fun s => (c * (lastPart s.1 / B) + √(1 - c ^ 2) * s.2, s.1)
/-- the exponent `x = t (v(U) - M_c v(V))·Y`, l. 17044 -/
def tiltExp (B t c : ℝ) (v : ℝ → EuclideanSpace ℝ ι) (s : ℝ × EuclideanSpace ℝ (ι ⊕ Unit)) : ℝ :=
  t * ⟪v s.1 - mehler c v (lastPart s.2 / B), firstPart s.2⟫
/-- the setting of (ng:eq:start-response) at one time -/
structure IsResponse (B θ₀ c₀ K₀ t w δ κ M : ℝ) (ε : Coeff) (p p' q : PTwo (EuclideanSpace ℝ (ι ⊕ Unit)))
    (r : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ) (m v : ℝ → EuclideanSpace ℝ ι) : Prop where
  coeff : ε.1 = t⁻¹
  start : IsStartTarget B θ₀ c₀ K₀ t p r
  profile : IsProfile m κ
  density : HasDensity p'.meas (fun z => pertRatio B r m z * splitDensity B z)
  bound : ∀ x, ‖m x‖ ≤ M
  mem : w ∈ Ioo 0 B
  meas : Measurable v
  small : ∀ u, ‖v u‖ ≤ δ
  law : q.meas = (gaussianReal 0 1).map (pathAt v w)
section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- the even, centred polynomial `Σ_{1 ≤ j ≤ N} H_{2j} w_j` -/
def hermSum (N : ℕ) (w : ℕ → F) (u : ℝ) : F :=
  ∑ j ∈ Finset.Icc 1 N, (Polynomial.aeval u (Polynomial.hermite (2 * j)) : ℝ) • w j
/-- `𝒜 v = b(I - M_{c²})v - t⁻¹ M_d v`, l. 17029 -/
def opA (b t c d : ℝ) (v : ℝ → F) (u : ℝ) : F := b • (v u - mehler (c ^ 2) v u) - t⁻¹ • mehler d v u
/-- its eigenvalue `λ_n = b(1 - c^{2n}) - t⁻¹ d^n`, l. 17202 -/
def eigen (b t c d : ℝ) (n : ℕ) : ℝ := b * (1 - c ^ (2 * n)) - t⁻¹ * d ^ n
/-- `λ_n(τ)` along the scalar trajectory -/
def eigenAt (θ₀ B t : ℝ) (w : ℝ → ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  eigen (1 - θ₀ * t ^ 30) t (corrF (t * w τ * B)) (corrF (t * w τ ^ 2)) n
/-- `I_n(T) = t⁻¹ ∫_{-∞}^T c(r)^n exp(∫_r^T λ_n) dr`, l. 17208 -/
def respI (θ₀ B t : ℝ) (w : ℝ → ℝ) (n : ℕ) (T : ℝ) : ℝ :=
  t⁻¹ * ∫ r in Iic T, corrF (t * w r * B) ^ n * Real.exp (∫ l in r..T, eigenAt θ₀ B t w n l)
end
/-- `m_T = Σ_j H_{2j} α a_j / I_{2j}(T)`, l. 17205–17213; `Σ_j H_{2j} a_j` is the polynomial `W_N` -/
def inputPoly (θ₀ B t : ℝ) (w : ℝ → ℝ) (N : ℕ) (a : ℕ → EuclideanSpace ℝ ι) (α T : ℝ) : ℝ → EuclideanSpace ℝ ι :=
  hermSum N fun j => (α / respI θ₀ B t w (2 * j) T) • a j
/-- `v(τ) = Σ_j H_{2j} I_{2j}(τ) (m_T)_j` -/
def profile (θ₀ B t : ℝ) (w : ℝ → ℝ) (N : ℕ) (a : ℕ → EuclideanSpace ℝ ι) (α T τ : ℝ) : ℝ → EuclideanSpace ℝ ι :=
  hermSum N fun j => (respI θ₀ B t w (2 * j) τ * (α / respI θ₀ B t w (2 * j) T)) • a j
/-- the right side of the equation for `v`: `𝒜(τ)v + t⁻¹ M_{c(τ)} m` -/
def profileRate (θ₀ B t : ℝ) (w : ℝ → ℝ) (N : ℕ) (a : ℕ → EuclideanSpace ℝ ι) (α T τ : ℝ) (u : ℝ) : EuclideanSpace ℝ ι :=
  opA (1 - θ₀ * t ^ 30) t (corrF (t * w τ * B)) (corrF (t * w τ ^ 2)) (profile θ₀ B t w N a α T τ) u +
    t⁻¹ • mehler (corrF (t * w τ * B)) (inputPoly θ₀ B t w N a α T) u
/-- `ℓ(τ) = α e^{-a(T-τ)} min{1, e^{(2B²-a)τ}}`, `a = 0.99`, l. 17278 -/
def ell (B α T τ : ℝ) : ℝ := α * Real.exp (-0.99 * (T - τ)) * min 1 (Real.exp ((2 * B ^ 2 - 0.99) * τ))
/-- the approximate trajectory `X̂ = (v̂(τ,U), w(τ)U)` with derivative `(v̂₁, w'U)` and residual at most `R` for the target `p'`, on
`(-∞, T]` -/
structure IsApproxPath (ε : Coeff) (p' : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))) (w : ℝ → ℝ) (T : ℝ)
    (vh vh₁ : ℝ → ℝ → EuclideanSpace ℝ ι) (R : ℝ → ℝ) : Prop where
  meas : Measurable (Function.uncurry vh)
  meas₁ : Measurable (Function.uncurry vh₁)
  even : ∀ τ ≤ T, ∀ u, vh τ (-u) = vh τ u
  centered : ∀ τ ≤ T, ∫ u, vh τ u ∂gaussianReal 0 1 = 0
  primitive : ∀ r τ u, r ≤ τ → τ ≤ T → IntervalIntegrable (fun s => vh₁ s u) volume r τ ∧
    vh τ u = vh r u + ∫ s in r..τ, vh₁ s u
  residual : ∀ᵐ τ, τ ≤ T → ∀ q : PTwo (EuclideanSpace ℝ (ι ⊕ Unit)),
    q.meas = (gaussianReal 0 1).map (fun u => withLast (vh τ u) (w τ * u)) →
      eLpNorm (fun u => withLast (vh₁ τ u) (deriv w τ * u) - ε.1 • velocity ε q p' (withLast (vh τ u) (w τ * u))) 2
        (gaussianReal 0 1) ≤ ENNReal.ofReal (R τ)
end
section
variable {ι : Type} [Fintype ι]
-- N371, l. 16969–17003, 17157–17170; N371, l. 17157
/-- **l. 16983–16990**: the rows of the two plans at the law of `(0, wU)`, for a target with last marginal `N(0,B²)` and
conditional mean zero: the cross mean is `(0, BcU)` and the self mean `(0, wdU)` -/
theorem scalar_rows {B θ₀ c₀ K₀ t : ℝ} (hB : 0 < B) (ht : 0 < t) {p : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))}
    {r : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ} (hp : IsStartTarget B θ₀ c₀ K₀ t p r) {ε : Coeff} (hε : ε.1 = t⁻¹) {w : ℝ}
    (hw : 0 < w) {q : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))}
    (hq : q.meas = (gaussianReal 0 1).map fun u => withLast 0 (w * u)) (u : ℝ) :
    condMean ε q p (withLast 0 (w * u)) = withLast 0 (B * corrF (t * w * B) * u) ∧
      condMean ε q q (withLast 0 (w * u)) = withLast 0 (w * corrF (t * w ^ 2) * u) := by sorry
end
end SGF.StartText
section
open scoped ContDiff Nat
namespace SGF.StartText
variable {ι : Type} [Fintype ι]
-- N369, l. 17006–17023; 17257–17267; N369, l. 17016
/-- **l. 17006–17023**: the perturbed target: marginals, the three conditional moments, the log ratio, and the
conditional exponential moment; the constants do not depend on `t`, on the target or on `m` -/
theorem perturbed_target {B θ₀ c₀ K₀ : ℝ} (hB : 0 < B) (hc₀ : 0 < c₀) :
    (∀ u w : EuclideanSpace ℝ ι, ∫ y, ⟪y, u⟫ * ⟪pertA y, w⟫ ∂stdGaussian (EuclideanSpace ℝ ι) = ⟪u, w⟫) ∧
    ∃ C κ₀ : ℝ, 0 < κ₀ ∧ ∀ (t : ℝ) (p : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))) (r : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ),
      IsStartTarget B θ₀ c₀ K₀ t p r → ∀ κ ≤ κ₀, ∀ m, IsProfile m κ → (∀ z, 0 < pertRatio B r m z) ∧
      ∃ p' : PTwo (EuclideanSpace ℝ (ι ⊕ Unit)), HasDensity p'.meas (fun z => pertRatio B r m z * splitDensity B z) ∧
        p'.meas.map firstPart = p.meas.map firstPart ∧ p'.meas.map lastPart = p.meas.map lastPart ∧
        (∀ u, p'.meas[fun z => ⟪firstPart z, u⟫ | MeasurableSpace.comap lastPart inferInstance] =ᵐ[p'.meas]
          fun z => ⟪m (lastPart z / B), u⟫) ∧
        (∀ u w, p'.meas[fun z => ⟪firstPart z, u⟫ * ⟪firstPart z, w⟫ | MeasurableSpace.comap lastPart inferInstance]
          =ᵐ[p'.meas] fun _ => (1 - θ₀ * t ^ 30) * ⟪u, w⟫) ∧
        (∀ u, ∫ z, ⟪firstPart z, u⟫ * lastPart z ∂p'.meas = 0) ∧
        (∀ k ≤ 2, ∀ z, ‖iteratedFDeriv ℝ k (fun z => Real.log (pertRatio B r m z / r z)) z‖ ≤ C * κ) ∧
        Integrable (fun z => Real.exp (‖firstPart z‖ ^ 2 / 4)) p'.meas ∧
        p'.meas[fun z => Real.exp (‖firstPart z‖ ^ 2 / 4) | MeasurableSpace.comap lastPart inferInstance] ≤ᵐ[p'.meas]
          fun _ => C := by sorry
-- N369, l. 17006–17023; 17257–17267; N369, l. 17016
/-- **l. 17257–17267**: the curvature of the perturbed target -/
theorem perturbed_curvature {B θ₀ c₀ K₀ : ℝ} (hB : 0 < B) (hc₀ : 0 < c₀) : ∃ C κ₀ : ℝ, 0 < κ₀ ∧
    ∀ (t : ℝ) (p : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))) (r : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ), IsStartTarget B θ₀ c₀ K₀ t p r →
      ∀ κ ≤ κ₀, ∀ m, IsProfile m κ → AnalyticOnNhd ℝ (pertRatio B r m) univ ∧
        HessianGE (0.92 - C * κ) fun z => -Real.log (pertRatio B r m z * splitDensity B z) := by sorry
end SGF.StartText
end
section
open InformationTheory
namespace SGF.StartText
section
variable {ι : Type} [Fintype ι]
-- N370, l. 17032
/-- **l. 17040–17048**: the cross plan on the labels: marginals, form, rows and minimality relative to the tilt of `π₀` -/
theorem lifted_plan {B θ₀ c₀ K₀ : ℝ} (hB : 0 < B) (hc₀ : 0 < c₀) : ∃ κ₀ > 0, ∀ (t w δ M : ℝ), 0 < t → ∀ ε
    (p p' q : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))) r m v, IsResponse B θ₀ c₀ K₀ t w δ κ₀ M ε p p' q r m v →
      let c := corrF (t * w * B)
      let ρ := (basePlan B c p'.meas).tilted (tiltExp B t c v)
      (basePlan B c p'.meas).map Prod.fst = gaussianReal 0 1 ∧ (basePlan B c p'.meas).map Prod.snd = p'.meas ∧
      ∃ π : Measure (ℝ × EuclideanSpace ℝ (ι ⊕ Unit)), π.map Prod.fst = gaussianReal 0 1 ∧ π.map Prod.snd = p'.meas ∧
        (∃ (a : ℝ → ℝ) (b : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ), Measurable a ∧ Measurable b ∧
          π = ρ.withDensity fun s => ENNReal.ofReal (Real.exp (a s.1 + b s.2))) ∧
        (∀ g : ℝ → ℝ, Measurable g → (∃ K, ∀ u, |g u| ≤ K) →
          ∫ s, g s.1 • s.2 ∂π = ∫ u, g u • condMean ε q p' (pathAt v w u) ∂gaussianReal 0 1) ∧
        ∀ π' : Measure (ℝ × EuclideanSpace ℝ (ι ⊕ Unit)), π'.map Prod.fst = gaussianReal 0 1 → π'.map Prod.snd = p'.meas →
          InformationTheory.klDiv π ρ ≤ InformationTheory.klDiv π' ρ := by sorry
-- N370, l. 17032
/-- **l. 17049–17082**: the trial plan `(1 + x_R) π₀` and its entropy relative to the tilt -/
theorem trial_plan {B θ₀ c₀ K₀ : ℝ} (hB : 0 < B) (hc₀ : 0 < c₀) : ∃ C δ₀ κ₀ : ℝ, 0 < δ₀ ∧ 0 < κ₀ ∧
    ∀ (t w δ M : ℝ), 0 < t → t ≤ 1 → δ ≤ δ₀ → ∀ ε (p p' q : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))) r m v,
      IsResponse B θ₀ c₀ K₀ t w δ κ₀ M ε p p' q r m v →
      let c := corrF (t * w * B)
      let π₀ := basePlan B c p'.meas
      ∃ xR : ℝ × EuclideanSpace ℝ (ι ⊕ Unit) → ℝ, Measurable xR ∧ (∀ s, |xR s| < 1) ∧
        (π₀.withDensity fun s => ENNReal.ofReal (1 + xR s)).map Prod.fst = gaussianReal 0 1 ∧
        (π₀.withDensity fun s => ENNReal.ofReal (1 + xR s)).map Prod.snd = p'.meas ∧
        InformationTheory.klDiv (π₀.withDensity fun s => ENNReal.ofReal (1 + xR s)) (π₀.tilted (tiltExp B t c v)) ≤
          ENNReal.ofReal (C * ((t * δ) ^ 3 + (t * δ) ^ 2 * M ^ 2)) := by sorry
end
section
variable {ι : Type} [Fintype ι] {m : ℝ → EuclideanSpace ℝ ι}
-- N370, l. 17032
/-- **l. 17084–17096 and 17110–17129**: the rows of the tilt of `π₀`: the exponential moments and the means -/
theorem tilted_rows {B θ₀ c₀ K₀ : ℝ} (hB : 0 < B) (hc₀ : 0 < c₀) : ∃ C a δ₀ κ₀ : ℝ, 0 < a ∧ 0 < δ₀ ∧ 0 < κ₀ ∧
    ∀ (t w δ M : ℝ), 0 < t → t ≤ 1 → δ ≤ δ₀ → ∀ ε (p p' q : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))) r m v,
      IsResponse B θ₀ c₀ K₀ t w δ κ₀ M ε p p' q r m v →
      let c := corrF (t * w * B)
      let ρ := (basePlan B c p'.meas).tilted (tiltExp B t c v)
      ∀ᵐ u ∂gaussianReal 0 1,
        ∫⁻ z, ENNReal.ofReal (Real.exp (a * (‖firstPart z‖ ^ 2 + (lastPart z / B - c * u) ^ 2))) ∂ρ.condKernel u ≤
          ENNReal.ofReal C ∧
        ‖∫ z, firstPart z ∂ρ.condKernel u - (mehler c m u + (t * (1 - θ₀ * t ^ 30)) • (v u - mehler (c ^ 2) v u))‖ ≤
          C * ((t * δ) ^ 2 + t * δ * M) ∧
        |∫ z, lastPart z / B ∂ρ.condKernel u - c * u| ≤ C * ((t * δ) ^ 2 + t * δ * M) := by sorry
end
section
variable {ι : Type} [Fintype ι]
-- N370, l. 17032
/-- **l. 17025–17037, (ng:eq:start-response)**: the linear response at `X = (v(U), wU)`, uniformly in `t`, in `w ∈ (0,B)`, in
`v` and in `m`; `𝒜 v = b(I - M_{c²})v - t⁻¹ M_d v`, `b = 1 - θ₀t^30`, `c = f(twB)`, `d = f(tw²)` -/
theorem start_response {B θ₀ c₀ K₀ : ℝ} (hB : 0 < B) (hB1 : 1 < B ^ 2) (hB2 : B ^ 2 < 1.05) (hθ : 0 ≤ θ₀) (hc₀ : 0 < c₀) :
    ∃ C t₀ δ₀ κ₀ : ℝ, 0 < t₀ ∧ 0 < δ₀ ∧ 0 < κ₀ ∧ ∀ t, 0 < t → t < t₀ → ∀ ε : Coeff, ε.1 = t⁻¹ →
      ∀ (p p' : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))) (r : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ), IsStartTarget B θ₀ c₀ K₀ t p r →
      ∀ m, IsProfile m κ₀ → HasDensity p'.meas (fun z => pertRatio B r m z * splitDensity B z) →
      ∀ M, (∀ x, ‖m x‖ ≤ M) → ∀ w ∈ Ioo 0 B, ∀ v : ℝ → EuclideanSpace ℝ ι, Measurable v → ∀ δ ≤ δ₀, (∀ u, ‖v u‖ ≤ δ) →
      ∀ q : PTwo (EuclideanSpace ℝ (ι ⊕ Unit)), q.meas = (gaussianReal 0 1).map (fun u => withLast (v u) (w * u)) →
        let c := corrF (t * w * B)
        let d := corrF (t * w ^ 2)
        √(∫ u, ‖t⁻¹ • velocity ε q p' (withLast (v u) (w * u)) -
            withLast ((1 - θ₀ * t ^ 30) • (v u - mehler (c ^ 2) v u) - t⁻¹ • mehler d v u + t⁻¹ • mehler c m u)
              (t⁻¹ * (B * c - w * d) * u)‖ ^ 2 ∂gaussianReal 0 1) ≤ C * (δ ^ (3 / 2 : ℝ) + δ * M) := by sorry
end
end SGF.StartText
end
section
open Polynomial
open scoped Nat
namespace SGF.StartText
variable {ι : Type} [Fintype ι]
-- N371, l. 17157
/-- **l. 17335–17349**: the residual of `(v̂, wU)`, from (ng:eq:start-response) and the equation for `v`; `M` bounds the
constants of `profile_bounds` and `truncated_profile` at the time `τ` -/
theorem residual_estimate {B θ₀ c₀ K₀ : ℝ} (hB : 0 < B) (hB1 : 1 < B ^ 2) (hB2 : B ^ 2 < 1.05) (hθ : 0 ≤ θ₀) (hc₀ : 0 < c₀) :
    ∃ (C : ℝ → ℝ) (t₀ δ₀ κ₀ : ℝ), 0 < t₀ ∧ 0 < δ₀ ∧ 0 < κ₀ ∧ ∀ t, 0 < t → t < t₀ → ∀ ε : Coeff, ε.1 = t⁻¹ →
      ∀ (p p' : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))) (r : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ), IsStartTarget B θ₀ c₀ K₀ t p r →
      ∀ m Mm, IsProfile m κ₀ → (∀ x, ‖m x‖ ≤ Mm) → HasDensity p'.meas (fun z => pertRatio B r m z * splitDensity B z) →
      ∀ w, IsScalar B t w → ∀ (N : ℕ) (a : ℕ → EuclideanSpace ℝ ι), ∀ α ∈ Ioc (0 : ℝ) 1, ∀ T > 1,
      √(∫ u, ‖m u - inputPoly θ₀ B t w N a α T u‖ ^ 2 ∂gaussianReal 0 1) ≤ Real.exp (-4 * T) →
      ∀ (M τ : ℝ) (vh vh₁ : ℝ → EuclideanSpace ℝ ι), τ ≤ T → Measurable vh → (∀ u, vh (-u) = vh u) →
        ∫ u, vh u ∂gaussianReal 0 1 = 0 → 2 * ell B α T τ ^ (0.95 : ℝ) ≤ δ₀ → (∀ u, ‖vh u‖ ≤ 2 * ell B α T τ ^ (0.95 : ℝ)) →
        eLpNorm (fun u => vh u - profile θ₀ B t w N a α T τ u) 2 (gaussianReal 0 1) +
            eLpNorm (fun u => vh₁ u - profileRate θ₀ B t w N a α T τ u) 2 (gaussianReal 0 1) ≤
          ENNReal.ofReal (M * ell B α T τ ^ (1.95 : ℝ)) →
        ∀ q : PTwo (EuclideanSpace ℝ (ι ⊕ Unit)), q.meas = (gaussianReal 0 1).map (fun u => withLast (vh u) (w τ * u)) →
          eLpNorm (fun u => withLast (vh₁ u) (deriv w τ * u) - ε.1 • velocity ε q p' (withLast (vh u) (w τ * u))) 2
              (gaussianReal 0 1) ≤
            ENNReal.ofReal (C M * (ell B α T τ ^ (1.95 : ℝ) + t⁻¹ * corrF (t * w τ * B) ^ 2 * Real.exp (-4 * T) +
              ell B α T τ ^ (1.425 : ℝ) + ell B α T τ ^ (0.95 : ℝ) * Mm)) := by sorry
-- N371, l. 17157
/-- `approx_trajectory` together with the sign of the residual bound -/
theorem approx_trajectory_nonneg {B θ₀ c₀ K₀ : ℝ} (hB : 0 < B) (hB1 : 1 < B ^ 2) (hB2 : B ^ 2 < 1.05) (hθ : 0 ≤ θ₀) (hc₀ : 0 < c₀)
    (K : ℝ) : ∃ C t₀ α₀ : ℝ, 0 < t₀ ∧ 0 < α₀ ∧ ∀ t, 0 < t → t < t₀ → ∀ ε : Coeff, ε.1 = t⁻¹ →
      ∀ (p : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))) (r : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ), IsStartTarget B θ₀ c₀ K₀ t p r →
      ∀ w, IsScalar B t w → ∀ α, 0 < α → α < α₀ → ∀ Ws : ℝ → EuclideanSpace ℝ ι, Measurable Ws → (∀ u, Ws (-u) = Ws u) →
      ∫ u, Ws u ∂gaussianReal 0 1 = 0 → eLpNorm Ws 40 (gaussianReal 0 1) ≤ ENNReal.ofReal K → ∀ κ > 0, ∀ᶠ T in atTop, ∃ m, IsProfile m κ ∧
        B - w T ≤ α ^ (1.4 : ℝ) ∧ ∀ p' : PTwo (EuclideanSpace ℝ (ι ⊕ Unit)),
          HasDensity p'.meas (fun z => pertRatio B r m z * splitDensity B z) → ∃ vh vh₁ R, IsApproxPath ε p' w T vh vh₁ R ∧ (∀ s, 0 ≤ R s) ∧
            (∀ τ ≤ T, ∀ u, ‖vh τ u‖ ≤ 2 * α ^ (0.95 : ℝ)) ∧
            √(∫ u, ‖vh T u - α • Ws u‖ ^ 2 ∂gaussianReal 0 1) ≤ C * α ^ (1.4 : ℝ) ∧
            IntegrableOn (fun s => Real.exp (0.91⁻¹ * (T - s)) * R s) (Iic T) ∧
            ∫ s in Iic T, Real.exp (0.91⁻¹ * (T - s)) * R s ≤ C * α ^ (1.425 : ℝ) ∧
            ∃ CT, ∀ τ ≤ 0, √(∫ u, ‖vh τ u‖ ^ 2 ∂gaussianReal 0 1) ≤ CT * Real.exp (2 * B ^ 2 * τ) := by sorry
-- N371, l. 17157
/-- **l. 17157–17373 together**: for every even centred `W_*` with `‖W_*‖_40 ≤ K` and every tolerance `κ` there is, for all large
`T`, an input `m` with an approximate trajectory that ends near `(α W_*(U), BU)` and has a small integrated residual -/
theorem approx_trajectory {B θ₀ c₀ K₀ : ℝ} (hB : 0 < B) (hB1 : 1 < B ^ 2) (hB2 : B ^ 2 < 1.05) (hθ : 0 ≤ θ₀) (hc₀ : 0 < c₀)
    (K : ℝ) : ∃ C t₀ α₀ : ℝ, 0 < t₀ ∧ 0 < α₀ ∧ ∀ t, 0 < t → t < t₀ → ∀ ε : Coeff, ε.1 = t⁻¹ →
      ∀ (p : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))) (r : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ), IsStartTarget B θ₀ c₀ K₀ t p r →
      ∀ w, IsScalar B t w → ∀ α, 0 < α → α < α₀ → ∀ Ws : ℝ → EuclideanSpace ℝ ι, Measurable Ws → (∀ u, Ws (-u) = Ws u) →
      ∫ u, Ws u ∂gaussianReal 0 1 = 0 → eLpNorm Ws 40 (gaussianReal 0 1) ≤ ENNReal.ofReal K → ∀ κ > 0, ∀ᶠ T in atTop, ∃ m, IsProfile m κ ∧
        B - w T ≤ α ^ (1.4 : ℝ) ∧ ∀ p' : PTwo (EuclideanSpace ℝ (ι ⊕ Unit)),
          HasDensity p'.meas (fun z => pertRatio B r m z * splitDensity B z) → ∃ vh vh₁ R, IsApproxPath ε p' w T vh vh₁ R ∧
            (∀ τ ≤ T, ∀ u, ‖vh τ u‖ ≤ 2 * α ^ (0.95 : ℝ)) ∧
            √(∫ u, ‖vh T u - α • Ws u‖ ^ 2 ∂gaussianReal 0 1) ≤ C * α ^ (1.4 : ℝ) ∧
            IntegrableOn (fun s => Real.exp (0.91⁻¹ * (T - s)) * R s) (Iic T) ∧
            ∫ s in Iic T, Real.exp (0.91⁻¹ * (T - s)) * R s ≤ C * α ^ (1.425 : ℝ) ∧
            ∃ CT, ∀ τ ≤ 0, √(∫ u, ‖vh τ u‖ ^ 2 ∂gaussianReal 0 1) ≤ CT * Real.exp (2 * B ^ 2 * τ) := by sorry
end SGF.StartText
end
namespace SGF.StartText
variable {ι : Type} [Fintype ι]
-- N372, l. 17375
/-- **l. 17481–17513**: the end of the trajectory, before the product law is realized -/
theorem startup_end {B θ₀ c₀ K₀ : ℝ} (hB : 0 < B) (hB1 : 1 < B ^ 2) (hB2 : B ^ 2 < 1.05) (hθ : 0 ≤ θ₀) (hc₀ : 0 < c₀) (K : ℝ) :
    ∃ C t₀ α₀ : ℝ, 0 < t₀ ∧ 0 < α₀ ∧ ∀ t, 0 < t → t < t₀ → ∀ ε : Coeff, ε.1 = t⁻¹ →
      ∀ (p : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))) (r : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ), IsStartTarget B θ₀ c₀ K₀ t p r →
      ∀ w, IsScalar B t w → ∀ α, 0 < α → α < α₀ → ∀ Ws : ℝ → EuclideanSpace ℝ ι, Measurable Ws → (∀ u, Ws (-u) = Ws u) →
      ∫ u, Ws u ∂gaussianReal 0 1 = 0 → eLpNorm Ws 40 (gaussianReal 0 1) ≤ ENNReal.ofReal K →
      ∀ κ > 0, ∃ m, ∃ T : ℝ, IsProfile m κ ∧
        ∀ p' : PTwo (EuclideanSpace ℝ (ι ⊕ Unit)), HasDensity p'.meas (fun z => pertRatio B r m z * splitDensity B z) →
        ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (lab : Ω → EuclideanSpace ℝ (ι ⊕ Unit)) (X : ℝ → Lp (EuclideanSpace ℝ (ι ⊕ Unit)) 2 P) (τσ : ℝ),
          HasLaw lab (stdGaussian (EuclideanSpace ℝ (ι ⊕ Unit))) P → w τσ = σ → τσ ≤ T ∧ (IsScaledCurve ε p' X τσ T →
            X τσ =ᵐ[P] (fun ω => σ • lab ω) →
            √(∫ ω, ‖X T ω - withLast (α • Ws (lastPart (lab ω))) (B * lastPart (lab ω))‖ ^ 2 ∂P) ≤ C * α ^ (1.4 : ℝ) ∧
            ∀ τ ∈ Icc τσ T, √(∫ ω, ‖firstPart (X τ ω)‖ ^ 2 ∂P) ≤ C * α ^ (0.95 : ℝ)) := by sorry
end SGF.StartText
section
open scoped ContDiff Nat
namespace SGF
variable {ι : Type} [Fintype ι]
-- Lemma C.10, l. 16904–16943
theorem startup [Nonempty ι] {B θ₀ K c₀ K₀ t₁ : ℝ} (hB : 0 < B) (hB1 : 1 < B ^ 2) (hB2 : B ^ 2 < 1.05)
    (hθ : 0 ≤ θ₀) (hc₀ : 0 < c₀) (ht₁ : 0 < t₁) {p : ℝ → PTwo (EuclideanSpace ℝ (ι ⊕ Unit))}
    {r : ℝ → EuclideanSpace ℝ (ι ⊕ Unit) → ℝ} (hp : ∀ t ∈ Ioo 0 t₁, IsStartTarget B θ₀ c₀ K₀ t (p t) (r t)) :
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
                ∀ u ∈ Icc 0 T, √(∫ z, ‖firstPart z‖ ^ 2 ∂(q u).meas) ≤ C * α ^ (0.95 : ℝ) := by sorry
end SGF
end

end

end
