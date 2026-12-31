module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import TauCeti.Probability.BrownianMotion.Bridge.Standard
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace unitInterval
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Appendix A: an expanding atom at a stationary law on the line -/

/-- regularization one -/
def unitCoeff : Coeff := ⟨1, one_pos⟩

/-- standing assumptions of Appendix A after the dilation to `ε = 1` -/
structure IsLineStationary (U : ℝ → ℝ) (s p : PTwo ℝ) : Prop where
  contDiff : ContDiff ℝ 2 U
  bounds : ∃ m L : ℝ, 0 < m ∧ HessianGE m U ∧ HessianLE L U
  potential : HasPotential p U
  stationary : IsStationary unitCoeff s p
  ne : s ≠ p

/-- centred Gaussian density of variance `τ` -/
def heatKernel (τ x : ℝ) : ℝ := (√(2 * Real.pi * τ))⁻¹ * Real.exp (-x ^ 2 / (2 * τ))

/-- `B(y) = e^{y²/2} β(y)`, where `p = A β` and `A(y) = ∫ e^{xy} dα(x)`, `α = e^{-f} s`; `f` is the first
potential of the cross plan -/
def crossB (U : ℝ → ℝ) (s : PTwo ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  Real.exp (y ^ 2 / 2) * (Real.exp (-U y) / ∫ x, Real.exp (-U x)) / ∫ x, Real.exp (x * y - f x) ∂s.meas

/-- `u_τ = g_τ * B`, `u_0 = B` -/
def heatU (U : ℝ → ℝ) (s : PTwo ℝ) (f : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  if τ = 0 then crossB U s f x else ∫ r, heatKernel τ (x - r) * crossB U s f r

/-- `b_τ = (log u_τ)'` -/
def heatB (U : ℝ → ℝ) (s : PTwo ℝ) (f : ℝ → ℝ) (τ : ℝ) : ℝ → ℝ :=
  deriv fun x => Real.log (heatU U s f τ x)

/-- `𝒱_τ = b_τ'` -/
def heatV (U : ℝ → ℝ) (s : PTwo ℝ) (f : ℝ → ℝ) (τ : ℝ) : ℝ → ℝ := deriv (heatB U s f τ)

/-- (sc:D) and the bounds before it: `D` is continuous on `[0,1] × ℝ`, bounded above by `C`,
`D_τ(x) ≥ -C min{1 + x², 1/τ}` with `1/0 = ∞`, and has integrated variation at most `C L` on `[-L,L]` -/
structure IsBridgePotential (C : ℝ) (D : ℝ → ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn (Function.uncurry D) (Icc 0 1 ×ˢ univ)
  le : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, D τ x ≤ C
  ge_sq : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, -(C * (1 + x ^ 2)) ≤ D τ x
  ge_inv : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ x, -(C / τ) ≤ D τ x
  variation : ∀ L ≥ (1 : ℝ), ∫⁻ τ in Icc (0 : ℝ) 1, eVariationOn (D τ) (Icc (-L) L) ≤ ENNReal.ofReal (C * L)

/-- `K^D(x,y) = g₁(x-y) E_{y→x} exp(∫₀¹ D_τ(ω_τ) dτ)`; the bridge from `y` to `x` is
`(1-τ) y + τ x + w_τ` with `w` a standard bridge from `0` to `0` -/
def bridgeKernel (D : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  heatKernel 1 (x - y) * ∫ w : C(I, ℝ),
    Real.exp (∫ τ : I, D τ ((1 - (τ : ℝ)) * y + τ * x + w τ)) ∂standardBrownianBridgeMeasure

/-- `∂_x^r ∂_y^c K` -/
def mixedDeriv (K : ℝ → ℝ → ℝ) (r c : ℕ) (x y : ℝ) : ℝ :=
  iteratedDeriv r (fun x' => iteratedDeriv c (K x') y) x

/-- the derivatives `∂_x^{r'} ∂_y^{c'} K`, `r' ≤ r`, `c' ≤ c`, exist and are continuous near `(x,y)` -/
def HasMixedDerivs (K : ℝ → ℝ → ℝ) (r c : ℕ) (x y : ℝ) : Prop :=
  ∀ᶠ z in 𝓝 (x, y), (∀ c' < c, DifferentiableAt ℝ (iteratedDeriv c' (K z.1)) z.2) ∧
    (∀ c' ≤ c, ∀ r' < r, DifferentiableAt ℝ (fun x' => mixedDeriv K r' c' x' z.2) z.1) ∧
    ∀ c' ≤ c, ∀ r' ≤ r, ContinuousAt (Function.uncurry (mixedDeriv K r' c')) z

open Classical in

/-- position of the `i`-th entry within its run of equal entries of an ordered list -/
def runIndex (X : List ℝ) (i : ℕ) : ℕ := (X.take i).count (X.getD i 0)

/-- the matrix `K(X,Y)`, with successive derivatives in runs of equal arguments -/
def listKernel (K : ℝ → ℝ → ℝ) (X Y : List ℝ) : Matrix (Fin X.length) (Fin X.length) ℝ :=
  .of fun i j => mixedDeriv K (runIndex X i) (runIndex Y j) (X.getD i 0) (Y.getD j 0)

/-- two increasing lists of equal length at which the matrix `K(X,Y)` is defined -/
def IsListPair (K : ℝ → ℝ → ℝ) (X Y : List ℝ) : Prop :=
  X.length = Y.length ∧ X.Pairwise (· ≤ ·) ∧ Y.Pairwise (· ≤ ·) ∧
    ∀ i < X.length, ∀ j < Y.length, HasMixedDerivs K (runIndex X i) (runIndex Y j) (X.getD i 0) (Y.getD j 0)

/-- `Z_D(X,Y)` -/
def detRatio (D : ℝ → ℝ → ℝ) (X Y : List ℝ) : ℝ :=
  (listKernel (bridgeKernel D) X Y).det / (listKernel (fun x y => heatKernel 1 (x - y)) X Y).det

/-- the second pair arises by inserting one entry into each list, or by changing one entry of one list -/
def IsOneStep (X Y X' Y' : List ℝ) : Prop :=
  (∃ a b, X'.Perm (a :: X) ∧ Y'.Perm (b :: Y)) ∨
    (∃ l a a', X.Perm (a :: l) ∧ X'.Perm (a' :: l) ∧ Y' = Y) ∨
    ∃ l b b', Y.Perm (b :: l) ∧ Y'.Perm (b' :: l) ∧ X' = X

/-- `a(dy) = e^{y²/2} σ(dy)`, with `σ = e^{-f} s` the factor of the self plan -/
def selfA (s : PTwo ℝ) (f : ℝ → ℝ) : Measure ℝ := selfFactor unitCoeff s f

/-- `v_1 = g_1 * a` -/
def heatOne (a : Measure ℝ) (x : ℝ) : ℝ := ∫ y, heatKernel 1 (x - y) ∂a

/-- `z_1 = v_1' - b_1 v_1` -/
def heatZ (U : ℝ → ℝ) (s : PTwo ℝ) (f fs : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (heatOne (selfA s fs)) x - heatB U s f 1 x * heatOne (selfA s fs) x

end SGF
