module
public import SinkhornGradientFlow.Plans.Step

/-! # Labelled particles and laws of samples -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- one step of (eq:iteration) on labelled positions -/
def particleStep (ε : Coeff) (p : PTwo V) (h : ℝ) {N : ℕ} [NeZero N] (x : Fin N → V) : Fin N → V :=
  fun i => x i + h • velocity ε (empirical x) p (x i)
/-- labelled positions of (eq:iteration) after `k` steps -/
def particles (ε : Coeff) (p : PTwo V) (h : ℕ → ℝ) {N : ℕ} [NeZero N] (x : Fin N → V) : ℕ → Fin N → V
  | 0 => x
  | k + 1 => particleStep ε p (h k) (particles ε p h x k)

/-- `q_k^{N,M}` from the first `N` initial and the first `M` target samples -/
def particleLaw {Ω : Type*} (ε : Coeff) (h : ℕ → ℝ) (ξ ζ : ℕ → Ω → V) (N M : ℕ) [NeZero N] [NeZero M] (k : ℕ) (w : Ω) : PTwo V :=
  iterate ε (empirical fun j : Fin M => ζ j w) h (empirical fun i : Fin N => ξ i w) k

end SGF
