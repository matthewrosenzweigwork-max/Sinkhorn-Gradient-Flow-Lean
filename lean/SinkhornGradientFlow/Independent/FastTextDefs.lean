module

public import SinkhornGradientFlow.DefsB.Rest4

/-! # The definitions of the steps of Lemma `ng:lem:fast`, lines 16774 to 16824 -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.FastText

/-! ### Tuples of positions with weights, l. 16774–16788 -/

section tuple

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {n : ℕ}

/-- `F_t(Z)_i = t⁻¹ (B_{q_Z,p}(Z_i) - B_{q_Z,q_Z}(Z_i))`, `ε = 1/t` -/
def field (ε : Coeff) (p : PTwo V) (a : Weights n) (Z : Fin n → V) (i : Fin n) : V := ε.1 • centerVelocity ε p a Z i

/-- `⟨U, W⟩_a` -/
def tupleInner (a : Weights n) (U W : Fin n → V) : ℝ := ∑ i, a.1 i * ⟪U i, W i⟫

/-- `|W|_a` -/
def tupleNorm (a : Weights n) (W : Fin n → V) : ℝ := √(tupleInner a W W)

def Centered (a : Weights n) (Z : Fin n → V) : Prop := ∑ i, a.1 i • Z i = 0

/-- `Σ(Z) = Σ a_i Z_i Z_iᵀ` -/
def tupleCov (a : Weights n) (Z : Fin n → V) : V →L[ℝ] V := ∑ i, a.1 i • (innerSL ℝ (Z i)).smulRight (Z i)

/-- `F₀(Z) = (I - Σ(Z)) Z` -/
def limitField (a : Weights n) (Z : Fin n → V) (i : Fin n) : V := Z i - tupleCov a Z (Z i)

/-- `P W = ½ DΣ_x[W] x`; this is the orthogonal projection onto `{A x : A = Aᵀ}` if `Σ(x) = I` -/
def symPart (a : Weights n) (x W : Fin n → V) (i : Fin n) : V :=
  (1 / 2 : ℝ) • ∑ j, a.1 j • (⟪x j, x i⟫ • W j + ⟪W j, x i⟫ • x j)

/-- `Σ ≺ c I` -/
def CovLT (a : Weights n) (Z : Fin n → V) (c : ℝ) : Prop := ∀ u, u ≠ 0 → ⟪tupleCov a Z u, u⟫ < c * ‖u‖ ^ 2

end tuple

/-! ### The field at a site array, l. 16783–16842 -/

/-- the data of Lemma C.9 -/
structure BlockData (J e : ℕ) [NeZero J] where
  (v : ZMod J → E (J - 1)) (η : ℝ) (S : SiteArray J e) (δ θ₀ t₁ c₀ : ℝ) (Ck : ℕ → ℝ)
  (p : ℝ → PTwo (Blk J e)) (r : ℝ → Blk J e → ℝ) (a : Weights S.n)
  frame : IsCodeFrame J v
  code : S.IsCode v η
  delta_pos : 0 < δ
  delta_lt : δ < 1
  theta_pos : 0 < θ₀
  time_pos : 0 < t₁
  low_pos : 0 < c₀
  block : IsBlockFamily S δ θ₀ t₁ c₀ Ck p r
  weights : a.1 = S.a

variable {J e : ℕ} [NeZero J]

/-- `N_t(W) = F_t(x + W) + 2 P W`, l. 16815 -/
def BlockData.rest (D : BlockData J e) (ε : Coeff) (t : ℝ) (W : Fin D.S.n → Blk J e) : Fin D.S.n → Blk J e :=
  field ε (D.p t) D.a (D.S.x + W) + (2 : ℝ) • symPart D.a D.S.x W

/-- the two integral equations l. 16819–16824 in the ball `‖W‖_* ≤ 2κ|x|_a`; `κ` is the `δ` of the source -/
structure BlockData.IsApproach (D : BlockData J e) (ε : Coeff) (t κ : ℝ) (W : ℝ → Fin D.S.n → Blk J e) : Prop where
  continuousOn : ContinuousOn W (Ici 0)
  centered : ∀ τ ≥ 0, Centered D.a (W τ)
  bound : ∀ τ ≥ 0, Real.exp (1.9 * τ) * tupleNorm D.a (W τ) ≤ 2 * κ * tupleNorm D.a D.S.x
  eqP : ∀ τ ≥ 0, symPart D.a D.S.x (W τ) = (-κ * Real.exp (-2 * τ)) • D.S.x +
    ∫ u in (0 : ℝ)..τ, Real.exp (-2 * (τ - u)) • symPart D.a D.S.x (D.rest ε t (W u))
  eqQ : ∀ τ ≥ 0, W τ - symPart D.a D.S.x (W τ) =
    -∫ u in Ioi τ, (D.rest ε t (W u) - symPart D.a D.S.x (D.rest ε t (W u)))

end SGF.FastText
