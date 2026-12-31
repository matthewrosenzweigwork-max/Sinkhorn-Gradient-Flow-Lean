module

public import SinkhornGradientFlow.DefsB.Rest4
public import SinkhornGradientFlow.Flow.LabelPlan
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! # The definitions of the steps of Lemma C.10 -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.StartText

section comparison

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- a characteristic curve in the scaled time `τ = t u + const`, on `[r, T]`: `X' = t⁻¹ F_p(X)`, `t⁻¹ = ε` -/
def IsScaledCurve (ε : Coeff) (p : PTwo V) (X : ℝ → Lp V 2 P) (r T : ℝ) : Prop :=
  ∀ τ ∈ Icc r T, HasDerivWithinAt X (ε.1 • drift ε p (X τ)) (Icc r T) τ

end comparison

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

section response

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

end response

section hermite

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

end hermite

section profile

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

end profile

/-- the hypotheses on the fixed perturbed target in the first stage -/
structure IsStageTarget (B b a C₁ : ℝ) (p : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))) : Prop where
  moment : GaussianMomentLE a C₁ p.meas
  centered : ∫ y, y ∂p.meas = 0
  cov : ∀ u w, covarianceBilin p.meas u w = b * ⟪firstPart u, firstPart w⟫ + B ^ 2 * (lastPart u * lastPart w)
  curvature : IsStronglyLogConcave 0.91 p

end SGF.StartText

