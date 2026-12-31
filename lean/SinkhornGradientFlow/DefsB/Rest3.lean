module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.DefsB.Rest2

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Appendix B: the estimate on ranks -/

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

/-- quadratic error of the cell between two extended reals -/
def cellError (p : Measure ℝ) (a b : EReal) : ℝ :=
  ∫ y in {y : ℝ | a < y ∧ (y : EReal) < b}, (y - cellMean p a b) ^ 2 ∂p

/-- `a = x_0 ≤ x_1 ≤ ⋯ ≤ x_N = b` -/
def IsPartition (a b : EReal) (N : ℕ) (x : ℕ → EReal) : Prop :=
  x 0 = a ∧ x N = b ∧ ∀ j < N, x j ≤ x (j + 1)

/-- a partition of `[a,b]` into `N` cells of least total quadratic error -/
def IsOptimalPartition (p : Measure ℝ) (a b : EReal) (N : ℕ) (x : ℕ → EReal) : Prop :=
  IsPartition a b N x ∧ ∀ y, IsPartition a b N y →
    ∑ j ∈ Finset.range N, cellError p (x j) (x (j + 1)) ≤ ∑ j ∈ Finset.range N, cellError p (y j) (y (j + 1))

/-- the residual inequalities `𝓡₁(a,b) ≥ 0`, `𝓡₂(a,b) ≤ 0` for the optimal partition `x` of `[a,b]` into
`n - 1` cells -/
def ResidualsHold (p : Measure ℝ) (n : ℕ) (a b : ℝ) (x : ℕ → EReal) : Prop :=
  IsOptimalPartition p a b (n - 1) x ∧ 0 ≤ cellMean p ⊥ a + cellMean p a (x 1) - 2 * a ∧
    cellMean p (x (n - 2)) b + cellMean p b ⊤ - 2 * b ≤ 0

/-- the rank coordinate `g : [0,1] → [0,n]`: an increasing homeomorphism with `g(Φ_p(x_j)) = j + θ` for the
cuts `x_0 = a < ⋯ < x_{n-1} = b(a)`, where `a < z_1`, `θ = Φ_p(a)/Φ_p(z_1)`, `z` is the optimal partition of
the line into `n` cells and `b(a) ≥ z_{n-1}` is least with `𝓡₁ ≥ 0 ≥ 𝓡₂` -/
structure IsRankCoordinate (p : Measure ℝ) (n : ℕ) (z : ℕ → EReal) (g : ℝ → ℝ) : Prop where
  cuts : IsOptimalPartition p ⊥ ⊤ n z
  continuousOn : ContinuousOn g (Icc 0 1)
  strictMonoOn : StrictMonoOn g (Icc 0 1)
  zero : g 0 = 0
  one : g 1 = n
  moving : ∀ (a b : ℝ) (x : ℕ → EReal), (a : EReal) < z 1 → z (n - 1) ≤ b → ResidualsHold p n a b x →
    (∀ b' x', z (n - 1) ≤ (b' : ℝ) → ResidualsHold p n a b' x' → b ≤ b') → ∀ j ≤ n - 1,
      g (p.real {y : ℝ | (y : EReal) ≤ x j}) = j + p.real (Iic a) / p.real {y : ℝ | (y : EReal) ≤ z 1}

/-- the data `(p, U, P, n, τ, z, g)` of Appendix B; `K = 1/(nτ)` -/
structure RankData where
  U : ℝ → ℝ
  p : PTwo ℝ
  P : PTwo ℝ
  n : ℕ
  τ : ℝ
  z : ℕ → EReal
  g : ℝ → ℝ

namespace RankData

variable (S : RankData)

def K : ℝ := 1 / (S.n * S.τ)

structure Valid : Prop where
  target : IsRankTarget S.U S.p
  three_le : 3 ≤ S.n
  tau_pos : 0 < S.τ
  tau_le : S.τ ^ 2 ≤ min 1 (totalVar S.p)
  rescaled : IsRescaled S.τ S.p S.P
  coordinate : IsRankCoordinate S.p.meas S.n S.z S.g

/-- `g⁻¹` -/
def ginv : ℝ → ℝ := Function.invFunOn S.g (Icc 0 1)

/-- `F(s) = g⁻¹(min(n, g(s)+1))` -/
def F (s : ℝ) : ℝ := S.ginv (min S.n (S.g s + 1))

/-- `F_-(s) = g⁻¹(max(0, g(s)-1))` -/
def Fm (s : ℝ) : ℝ := S.ginv (max 0 (S.g s - 1))

def A (s : ℝ) : ℝ := rankMean S.P.meas s (S.F s)

def Am (s : ℝ) : ℝ := rankMean S.P.meas (S.Fm s) s

/-- the integer cuts `s_j` -/
def cut (j : ℕ) : ℝ := S.ginv j

/-- `P̂(s) = P(Y(max(s_1, min(s, s_{n-1}))))`, with `P(y) = τ p(τ y)` -/
def density (s : ℝ) : ℝ :=
  S.τ * lineDensity S.U (S.τ * S.P.meas.quantile (max (S.cut 1) (min s (S.cut (S.n - 1)))))

/-- `L(s) = K (P̂(s)/τ)^{-1/3}` -/
def L (s : ℝ) : ℝ := S.K * (S.density s / S.τ) ^ (-(1 / 3) : ℝ)

/-- `μ(s) = P̂(s) L(s)` -/
def mu (s : ℝ) : ℝ := S.density s * S.L s

/-- (sc:modulus) with exponents `D`, `β` and constants `C`, `δ₀` -/
def HasModulus (D β C δ₀ : ℝ) : Prop := ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
  |t - s| ≤ δ * S.mu s → |S.F t - S.F s| + |S.Fm t - S.Fm s| ≤ C * S.L s ^ D * S.mu s * δ ^ β

/-- (sc:test) and its reflection. `w` is the essential diameter of `X_q` on `(u,v)`, which for the
left-continuous quantile is the diameter of its image. `high` selects the second line -/
def ShortIntervals (high : Prop) (b₀ R₀ : ℝ) (P₂ : ℕ) (q : Measure ℝ) : Prop :=
  ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∀ w : ℝ, 0 ≤ w → Metric.ediam (q.quantile '' Ioo u v) = ENNReal.ofReal w →
    (¬ high → w ≤ b₀ → v ≤ S.F u ∧ S.Fm v ≤ u) ∧
    (high → (w ≤ R₀ * S.L u → v ≤ S.F u + S.mu u * S.L u ^ (-(P₂ : ℤ)) * w) ∧
      (w ≤ R₀ * S.L v → S.Fm v - S.mu v * S.L v ^ (-(P₂ : ℤ)) * w ≤ u))

/-- the simultaneous inequalities (sc:terminal-ranks) fail, and so do the reflected ones -/
def TerminalRanks (bₑ κ₀ : ℝ) (H₁ : ℕ) (q : Measure ℝ) : Prop :=
  (let sₑ := S.cut (S.n - 1); let Lₑ := S.L 1; let η := (1 - sₑ) * Lₑ ^ (-(H₁ : ℤ))
   ¬ (Metric.ediam (q.quantile '' Ioo sₑ (1 - 4 * η)) ≤ ENNReal.ofReal (bₑ / Lₑ) ∧
      q.quantile (1 - η) ≤ S.A sₑ + bₑ * κ₀ * Lₑ)) ∧
  (let s₁ := S.cut 1; let L₁ := S.L 0; let η := s₁ * L₁ ^ (-(H₁ : ℤ))
   ¬ (Metric.ediam (q.quantile '' Ioo (4 * η) s₁) ≤ ENNReal.ofReal (bₑ / L₁) ∧
      S.Am s₁ - bₑ * κ₀ * L₁ ≤ q.upperQuantile η))

/-- admissible laws for the population, at step `h`; both regimes are required at `h = 1/2` -/
def AdmissiblePop (ρ κ₀ : ℝ) (H₁ P₁ : ℕ) (h : ℝ) (q : Measure ℝ) : Prop :=
  (h ≤ 1 / 2 → S.ShortIntervals False 1 ρ (P₁ + 1) q) ∧
  (1 / 2 ≤ h → S.ShortIntervals True 1 ρ (P₁ + 1) q ∧ S.TerminalRanks 2 κ₀ H₁ q)

/-- admissible laws for the samples, at step `h` -/
def AdmissibleEmp (ρ κ₀ : ℝ) (H₁ P₁ : ℕ) (h : ℝ) (q : Measure ℝ) : Prop :=
  (h ≤ 1 / 2 → S.ShortIntervals False (1 / 2) (ρ / 2) P₁ q) ∧
  (1 / 2 < h → S.ShortIntervals True (1 / 2) (ρ / 2) P₁ q ∧ S.TerminalRanks 1 κ₀ H₁ q)

end RankData

end SGF
