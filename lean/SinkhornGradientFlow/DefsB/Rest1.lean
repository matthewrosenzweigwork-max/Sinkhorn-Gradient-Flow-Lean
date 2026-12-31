module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.DefsB.Keys
import SinkhornGradientFlow.DefsB.Discrete

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- the smoothed midpoint `Z = (X + X' + √ε G)/2` on self plan times standard Gaussian -/
def smoothMidpoint (ε : Coeff) (z : (V × V) × V) : V := (2⁻¹ : ℝ) • (z.1.1 + z.1.2 + √ε.1 • z.2)

/-- `D_{s,i}` in direction `e` with correlation `ρ` -/
def selfDefect (ε : Coeff) (q : PTwo V) (e : V) (ρ : ℝ) : ℝ :=
  let P := (optimalPlan ε q q).prod (stdGaussian V)
  ρ⁻¹ * ∫ z, ((1 + ρ) * (P[fun z => ⟪z.1.1, e⟫ | MeasurableSpace.comap (smoothMidpoint ε) inferInstance]) z
    - 2 * ρ * ⟪smoothMidpoint ε z, e⟫) ^ 2 ∂P

/-- `D_{c,i}` in direction `e`, with the correction `ε ψ / 2` for a non-Gaussian target -/
def crossDefect (ε : Coeff) (q p : PTwo V) (e : V) (ρ : ℝ) (ψ : V → V) : ℝ :=
  let P := optimalPlan ε q p
  ∫ z, (ρ * ⟪z.2, e⟫ - (P[fun z => ⟪z.1, e⟫ | MeasurableSpace.comap Prod.snd inferInstance]) z
    + ε.1 / 2 * ⟪ψ z.2, e⟫) ^ 2 ∂P

/-- `𝒟(q)`: the sum of both squares over an orthonormal basis of axes -/
def defect {ι : Type} [Fintype ι] (ε : Coeff) (q p : PTwo V) (e : OrthonormalBasis ι ℝ V) (ρ : ι → ℝ)
    (ψ : V → V) : ℝ := ∑ i, (selfDefect ε q (e i) (ρ i) + crossDefect ε q p (e i) (ρ i) ψ)

/-- `β_i (1-ρ_i²) = ε ρ_i`, `0 < ρ_i < 1` -/
def IsCorrelation (ε : Coeff) (β ρ : ℝ) : Prop := 0 < ρ ∧ ρ < 1 ∧ β * (1 - ρ ^ 2) = ε.1 * ρ

/-- probability weights -/
abbrev Weights (n : ℕ) := {a : Fin n → ℝ // (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1}

/-- `Σ a_i δ_{u_i}` -/
def discreteMeasure {n : ℕ} (a : Weights n) (u : Fin n → V) : Measure V :=
  ∑ i, ENNReal.ofReal (a.1 i) • Measure.dirac (u i)

theorem isProbabilityMeasure_discreteMeasure {n : ℕ} (a : Weights n) (u : Fin n → V) :
    IsProbabilityMeasure (discreteMeasure a u) := isProbabilityMeasure_sum_dirac a.2.1 a.2.2 u

theorem hasFiniteMoment_discreteMeasure {n : ℕ} (a : Weights n) (u : Fin n → V) :
    HasFiniteMoment 2 (discreteMeasure a u) := hasFiniteMoment_sum_dirac a.1 u

def discrete {n : ℕ} (a : Weights n) (u : Fin n → V) : PTwo V :=
  .mk ⟨discreteMeasure a u, isProbabilityMeasure_discreteMeasure a u⟩ (hasFiniteMoment_discreteMeasure a u)

/-- `𝒱_i(u) = V_{s_u,p}(u_i)` -/
def centerVelocity (ε : Coeff) (p : PTwo V) {n : ℕ} (a : Weights n) (u : Fin n → V) (i : Fin n) : V :=
  velocity ε (discrete a u) p (u i)

/-- `|b|_a` -/
def weightedNorm {n : ℕ} (a : Weights n) (b : Fin n → V) : ℝ := √(∑ i, a.1 i * ‖b i‖ ^ 2)

/-- `Λ_* = max {‖-J‖_{a→a}, max_i ‖-D_x V_{s,p}(z_i)‖}` -/
def forceBound (ε : Coeff) (p : PTwo V) {n : ℕ} (a : Weights n) (z : Fin n → V) : ℝ :=
  max (sSup {c | ∃ b : Fin n → V, weightedNorm a b ≤ 1 ∧
      c = weightedNorm a (fderiv ℝ (centerVelocity ε p a) z b)})
    (⨆ i, ‖fderiv ℝ (velocity ε (discrete a z) p) (z i)‖)

/-- `u` is real, bounded below by a positive constant, with finite Fourier measure of compact support;
the complex measure is written as a bounded density against a finite measure -/
def IsFactor (u : V → ℝ) : Prop :=
  (∃ c > 0, ∀ w, c ≤ u w) ∧ ∃ (ν : Measure V) (θ : V → ℂ) (K : ℝ), IsFiniteMeasure ν ∧ Measurable θ ∧
    (∀ x, ‖θ x‖ ≤ 1) ∧ ν (Metric.closedBall 0 K)ᶜ = 0 ∧
    ∀ w, (u w : ℂ) = ∫ x, Complex.exp (Complex.I * (⟪x, w⟫ : ℝ)) * θ x ∂ν

/-- convolution with the centred Gaussian of variance `a` -/
def heat (a : ℝ) (u : V → ℝ) (x : V) : ℝ := ∫ g, u (x + √a • g) ∂stdGaussian V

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

/-- the conclusion of Theorem 2.11 with initial law `γ` and gap `κ` -/
def GaussianStartFailure {d : ℕ} (ε : Coeff) (δ κ : ℝ) (γ : PTwo (E d)) : Prop :=
  ∃ (p : PTwo (E d)) (U φ : E d → ℝ) (h₀ m : ℝ), HasPotential p U ∧ AnalyticOnNhd ℝ U univ ∧
    ∫ x, x ∂p.meas = 0 ∧ IsTest φ ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ 0 < m ∧ HessianGE m U ∧
    HessianLE ((1 + δ) * m) U ∧
    ∃ 𝒱 𝒰 : Set (PTwo (E d)), IsOpen 𝒱 ∧ γ ∈ 𝒱 ∧ IsOpen 𝒰 ∧ p ∈ 𝒰 ∧
      ∀ q₀ ∈ 𝒱, ∀ p' ∈ 𝒰 ∩ targetClass ⊤ m ((1 + δ) * m),
        (∀ q, IsFlow (fun _ => ε) p' q → q 0 = q₀ → ∀ t ≥ 0, κ ≤ gap φ (q t) p') ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (ξ ζ : ℕ → Ω → E d), IsSampling P q₀ p' ξ ζ → ∀ᵐ w ∂P, ∃ n₀ : ℕ,
          ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M → ∀ h : ℕ → ℝ,
          (∀ j, 0 < h j ∧ h j ≤ h₀) → ∀ k, κ ≤ gap φ (particleLaw ε h ξ ζ N M k w) p'

/-- standing assumptions (s2:matched) of Section 7.2 -/
structure IsMatchedTarget {d : ℕ} (ε : Coeff) (p : PTwo (E d)) (U : E d → ℝ) : Prop where
  analytic : AnalyticOnNhd ℝ U univ
  potential : HasPotential p U
  lower : HessianGE (1 / 2) U
  upper : HessianLE 2 U
  centred : ∫ x, x ∂p.meas = 0
  cov : ∀ v : E d, 1 / 2 * ‖v‖ ^ 2 ≤ covarianceBilin p.meas v v ∧ covarianceBilin p.meas v v ≤ 2 * ‖v‖ ^ 2
  coeff : ε.1 ≤ 1 ∧ ∀ v : E d, ε.1 * ‖v‖ ^ 2 ≤ covarianceBilin p.meas v v

/-- `e` diagonalises the covariance of `p` with eigenvalues `β` -/
def IsEigenbasis {ι : Type} [DecidableEq ι] [Fintype ι] (p : PTwo V) (e : OrthonormalBasis ι ℝ V) (β : ι → ℝ) : Prop :=
  ∀ i j, covarianceBilin p.meas (e i) (e j) = if i = j then β i else 0

/-- `ψ = ∇ log (p/γ)` for the centred Gaussian `γ` of the same covariance -/
def relativeScore {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℝ V) (β : ι → ℝ) (U : V → ℝ) (y : V) : V :=
  ∑ i, (⟪e i, y⟫ / β i) • e i - gradient U y

/-- `v` is bounded below by a positive constant and `v - 1` is Schwartz with compact Fourier support -/
def IsBandLimitedFactor {d : ℕ} (v : E d → ℝ) : Prop :=
  (∃ c > 0, ∀ x, c ≤ v x) ∧ ∃ (g : SchwartzMap (E d) ℂ) (R : ℝ), (∀ x, (v x : ℂ) = 1 + g x) ∧
    ∀ ξ, R < ‖ξ‖ → FourierTransform.fourier (g : E d → ℂ) ξ = 0

/-- the density (sh:background) with precision `lam`, `1 - α² = ε lam α` -/
def IsScaledBackground {d : ℕ} (ε : Coeff) (lam α : ℝ) (v : E d → ℝ) (b : PTwo (E d)) : Prop :=
  b.meas = (multivariateGaussian 0 (lam⁻¹ • 1)).tilted fun y => Real.log (v y * heat (α * ε.1) v (α • y))

end SGF
