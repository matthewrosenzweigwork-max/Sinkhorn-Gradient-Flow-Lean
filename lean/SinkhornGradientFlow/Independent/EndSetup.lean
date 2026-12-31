module

public import SinkhornGradientFlow.DefsB.Rest4

/-! # The data of the final assembly, lines 18338 to 18380 and 18518

Shared by all its lemmas. -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.EndText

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

section setup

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

/-- `Γ_t = ⋃_i ({0, x_i} ∪ Z_i(ℝ))`, l. 18518 -/
def Setup.tube (D : Setup J e e') (Z : ℝ → Fin D.S.n → Blk J e) : Set (Blk J e) :=
  ⋃ i, ({0, D.S.x i} ∪ range fun τ => Z τ i)

end setup


end SGF.EndText
