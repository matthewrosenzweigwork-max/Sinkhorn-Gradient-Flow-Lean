module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.DefsB.Rest2
public import SinkhornGradientFlow.DefsB.Rest3
import SinkhornGradientFlow.DefsB.Discrete

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace Nat
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Appendix C: the construction for a standard Gaussian initial law.
`t = 1/ε` is the inverse coefficient; it enters through `ε.1 = t⁻¹`. -/

/-- `∫ e^{a|y|²} dp ≤ C₁` -/
def GaussianMomentLE {V : Type} [NormedAddCommGroup V] [MeasurableSpace V] (a C₁ : ℝ) (p : Measure V) : Prop :=
  ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂p ≤ ENNReal.ofReal C₁

section moments

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- `x^α` -/
def monomialAt (α : ι →₀ ℕ) (x : EuclideanSpace ℝ ι) : ℝ := ∏ i, x i ^ α i

/-- `m_α(μ) = ∫ x^α dμ` -/
def rawMoment (μ : Measure (EuclideanSpace ℝ ι)) (α : ι →₀ ℕ) : ℝ := ∫ x, monomialAt α x ∂μ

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

def MomentVar.order (v : MomentVar ι) : ℕ := v.elim Finsupp.degree Finsupp.degree

def momentPoint (q p : Measure (EuclideanSpace ℝ ι)) : MomentVar ι → ℝ := Sum.elim (rawMoment q) (rawMoment p)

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

end moments

section partition

/-- `w` is the logarithm of the forward partition function `∫ e^{(x·y - g(y))/ε} dν(y)` with `w(0) = 0` -/
def IsLogPartition (ε : Coeff) (q ν : PTwo V) (w : V → ℝ) : Prop :=
  ∃ f g, IsDualPair ε q ν f g ∧ ∀ x, w x = Real.log
    ((∫ y, Real.exp ((⟪x, y⟫ - g y) / ε.1) ∂ν.meas) / ∫ y, Real.exp ((⟪(0 : V), y⟫ - g y) / ε.1) ∂ν.meas)

theorem existsUnique_logPartition (ε : Coeff) (q ν : PTwo V) : ∃! w, IsLogPartition ε q ν w :=
  existsUnique_log_ratio ε q ν

def logPartition (ε : Coeff) (q ν : PTwo V) : V → ℝ := (existsUnique_logPartition ε q ν).choose

/-- `J(x) = t⁻¹ (w_{q,q}(x) - w_{q,p}(x))`, `t⁻¹ = ε` -/
def energyJ (ε : Coeff) (q p : PTwo V) (x : V) : ℝ := ε.1 * (logPartition ε q q x - logPartition ε q p x)

/-- law of an essentially bounded variable -/
def lawOfBdd {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (X : Lp V ⊤ P) : PTwo V :=
  lawOf (((Lp.memLp X).mono_exponent le_top).toLp X : Lp V 2 P)

end partition

/-- the remainder `𝓡 = J - Σ_{n ≤ 49} t^{n-1} J_n` -/
def remainderJ {ι : Type} [Fintype ι] (En : ℕ → MvPolynomial (MomentVar ι) ℝ) (ε : Coeff)
    (q p : PTwo (EuclideanSpace ℝ ι)) (x : EuclideanSpace ℝ ι) : ℝ :=
  energyJ ε q p x - ∑ n ∈ Finset.Icc 1 49, ε.1⁻¹ ^ (n - 1) * momentJ (En n) n q.meas p.meas x

section joint

variable {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]

/-- the ambient space: two blocks and a last scalar coordinate -/
abbrev Joint (ι₁ ι₂ : Type) := EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ Unit)

def joint (x : EuclideanSpace ℝ ι₁) (y : EuclideanSpace ℝ ι₂) (H : ℝ) : Joint ι₁ ι₂ :=
  joinE (joinE x y) (WithLp.toLp 2 fun _ => H)

def blockOne (z : Joint ι₁ ι₂) : EuclideanSpace ℝ ι₁ := WithLp.toLp 2 fun i => z (.inl (.inl i))

def blockTwo (z : Joint ι₁ ι₂) : EuclideanSpace ℝ ι₂ := WithLp.toLp 2 fun i => z (.inl (.inr i))

def blocks (z : Joint ι₁ ι₂) : EuclideanSpace ℝ (ι₁ ⊕ ι₂) := WithLp.toLp 2 fun i => z (.inl i)

def lastCoord (z : Joint ι₁ ι₂) : ℝ := z (.inr ())

end joint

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

section pair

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

/-- (ng:eq:code-D) -/
def codeD (v : ZMod J → E (J - 1)) (η : ℝ) (h : ZMod J → ℝ) (S : SiteArray J e) (S' : SiteArray J e')
    (a b : Fin (J - 1)) : ℝ :=
  η ^ 2 * ∑ i, ∑ j, S.a i * S'.a j * (nodeF h S S' (i, j) * v (S.c i) a * v (S'.c j) b)

/-- the multi-index of `H u_a^24 (u'_b)^24` -/
def specialIndex (e e' : ℕ) (a b : Fin (J - 1)) :
    (((Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e')) ⊕ Unit) →₀ ℕ :=
  Finsupp.single (.inr ()) 1 + Finsupp.single (.inl (.inl (.inl a))) 24 + Finsupp.single (.inl (.inr (.inl b))) 24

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

end pair

/-- `Z` solves `dZ_i/dτ = t⁻¹ (B_{q_Z,p}(Z_i) - B_{q_Z,q_Z}(Z_i))`, `q_Z = Σ a_i δ_{Z_i}`, on all of `ℝ`; `t⁻¹ = ε` -/
def IsSiteOrbit {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {κ : Type} [Fintype κ] (ε : Coeff) (p : PTwo V) (a : κ → ℝ)
    (Z : ℝ → κ → V) : Prop :=
  ∃ q : ℝ → PTwo V, (∀ τ, (q τ).meas = ∑ i, ENNReal.ofReal (a i) • Measure.dirac (Z τ i)) ∧
    ∀ τ i, HasDerivAt (fun s => Z s i) (ε.1 • velocity ε (q τ) p (Z τ i)) τ

section startup

variable {ι : Type} [Fintype ι]

def firstPart (z : EuclideanSpace ℝ (ι ⊕ Unit)) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => z (.inl i)

def lastPart (z : EuclideanSpace ℝ (ι ⊕ Unit)) : ℝ := z (.inr ())

/-- density of `N(0,I_D) ⊗ N(0,B²)` -/
def splitDensity (B : ℝ) (z : EuclideanSpace ℝ (ι ⊕ Unit)) : ℝ :=
  gaussDensity (firstPart z) * gaussianPDFReal 0 ⟨B ^ 2, sq_nonneg B⟩ (lastPart z)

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

end startup

end SGF
