module

public import SinkhornGradientFlow.Independent.EndSetup
public import SinkhornGradientFlow.Independent.MomentExpansionAlg

/-! # Slow motion near a pair of code arrays (Proposition C.11, l. 17548 to 18326): the shared definitions

Shared by all its lemmas. -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText

/-! ### The data of Proposition C.11 and the index sets -/

/-- the block variables `z = (x, x')` -/
abbrev Bx (J e e' : ℕ) : Type := (Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e')

/-- the ambient space of `(z, H)` -/
abbrev Jt (J e e' : ℕ) : Type := Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')

/-- multi-indices of `(z, H)` -/
abbrev Ix (J e e' : ℕ) : Type := (Bx J e e' ⊕ Unit) →₀ ℕ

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

section indices

variable {J e e' : ℕ}

/-- the block part of a multi-index -/
def zPart (α : Ix J e e') : Bx J e e' →₀ ℕ := Finsupp.equivFunOnFinite.symm fun s => α (.inl s)

/-- the exponent of `H` -/
def hPart (α : Ix J e e') : ℕ := α (.inr ())

/-- multi-indices of order between `a` and `b` -/
def orders (J e e' a b : ℕ) : Finset (Ix J e e') := by
  classical exact (Finset.Icc a b).biUnion (ofOrder (Bx J e e' ⊕ Unit))

/-- `∂_H x^α`, taken before evaluation -/
def dLast (α : Ix J e e') (x : Jt J e e') : ℝ :=
  hPart α * monomialAt (zPart α) (blocks x) * lastCoord x ^ (hPart α - 1)

/-- `α!` -/
def fact (α : Ix J e e') : ℝ := α.prod fun _ k => (k ! : ℝ)

end indices

variable {J e e' : ℕ} [NeZero J]

namespace Data

variable (D : Data J e e')

/-- the labels `((i,j),G)` -/
abbrev Lb : Type := (Fin D.S.n × Fin D.S'.n) × ℝ

/-- `z_*` -/
def site (ij : Fin D.S.n × Fin D.S'.n) : EuclideanSpace ℝ (Bx J e e') := joinE (D.S.x ij.1) (D.S'.x ij.2)

/-- `(z_*, H)` -/
def at' (ij : Fin D.S.n × Fin D.S'.n) (H : ℝ) : Jt J e e' := joint (D.S.x ij.1) (D.S'.x ij.2) H

/-- `F = h_{c(i)+c(j)}` -/
def F (w : D.Lb) : ℝ := nodeF D.h D.S D.S' w.1

/-- `Y_ρ` -/
def Y (ρ : ℝ) (w : D.Lb) : ℝ := mixY D.h D.S D.S' ρ w

/-- `Y^L = ρF + √(1-ρ²) G_L`, l. 18125 -/
def YL (L ρ : ℝ) (w : D.Lb) : ℝ := ρ * D.F w + √(1 - ρ ^ 2) * EndText.clip L w.2

/-- `Law(X_*)`, `X_* = (z_*, G)` -/
def star : Measure (Jt J e e') := mixLaw D.B D.h D.S D.S' 0

/-- `p_t⁰`, the product of the two block targets and `N(0,B²)` -/
def p0 (t : ℝ) : Measure (Jt J e e') := volume.withDensity fun z =>
  ENNReal.ofReal (D.r₁ t (blockOne z) * D.r₂ t (blockTwo z) * gaussianPDFReal 0 ⟨D.B ^ 2, sq_nonneg D.B⟩ (lastCoord z))

/-- `κ = η⁴/(24!)²` -/
def kappa : ℝ := D.η ^ 4 / (24 ! : ℝ) ^ 2

/-- `d_α^F = E[(z_*,F)^α - X_*^α]`, l. 17731 -/
def dF (α : Ix J e e') : ℝ := rawMoment (mixLaw D.B D.h D.S D.S' 1) α - rawMoment D.star α

/-- `sup_ρ ‖Y_ρ‖_400` -/
def top400 : ℝ := ⨆ ρ : Icc (0 : ℝ) 1, (eLpNorm (D.Y ρ) 400 (labelMeasure D.B D.S D.S')).toReal

/-- a probability space with the labels -/
structure Space where
  Ω : Type
  [ms : MeasurableSpace Ω]
  P : Measure Ω
  [prob : IsProbabilityMeasure P]
  lab : Ω → D.Lb
  law : HasLaw lab (labelMeasure D.B D.S D.S') P

attribute [instance] Space.ms Space.prob

/-- `L = C_cut √log(1/t)` -/
abbrev L (_D : Data J e e') (Ccut t : ℝ) : ℝ := EndText.cutL Ccut t

/-! ### The polynomial basis, l. 17627–17668 -/

/-- the selected monomials in `z`, and the coefficients of the replacements -/
structure Selection where
  sel : Finset (Bx J e e' →₀ ℕ)
  c : (Bx J e e' →₀ ℕ) → (Bx J e e' →₀ ℕ) → ℝ
  deg_le : ∀ β ∈ sel, Finsupp.degree β ≤ 48
  zero_mem : 0 ∈ sel
  indep : LinearIndependent ℝ fun (β : sel) (ij : Fin D.S.n × Fin D.S'.n) => monomialAt (β : Bx J e e' →₀ ℕ) (D.site ij)
  repl : ∀ α, α ∉ sel → Finsupp.degree α ≤ 48 → ∀ ij, monomialAt α (D.site ij) =
    ∑ β ∈ sel with Finsupp.degree β ≤ Finsupp.degree α, c α β * monomialAt β (D.site ij)

variable {D}

namespace Selection

variable (s : D.Selection)

open Classical in
/-- the basis polynomial with index `α = (β, l)`: `z^β H^l` if `β` is selected, and otherwise the replacement of `z^β` times
`H^l` -/
def bas (α : Ix J e e') (x : Jt J e e') : ℝ :=
  if zPart α ∈ s.sel then monomialAt α x else monomialAt α x -
    (∑ β ∈ s.sel with Finsupp.degree β ≤ Finsupp.degree (zPart α), s.c (zPart α) β * monomialAt β (blocks x)) *
      lastCoord x ^ hPart α

open Classical in
/-- the list `R` -/
def idxR : Finset (Ix J e e') := (orders J e e' 1 48).filter fun α => zPart α ∈ s.sel ∧ 1 ≤ hPart α

open Classical in
/-- the list `A` -/
def idxA : Finset (Ix J e e') := (orders J e e' 1 48).filter fun α => ¬(zPart α ∈ s.sel ∧ 1 ≤ hPart α)

/-- `A_0`: the entries of `A` of degree below 24 -/
def idxA0 : Finset (Ix J e e') := s.idxA.filter fun α => Finsupp.degree α < 24

/-- `A_1`: the other entries of `A` -/
def idxA1 : Finset (Ix J e e') := s.idxA.filter fun α => 24 ≤ Finsupp.degree α

open Classical in
/-- the matrix of the change of basis: `x^α = Σ_γ chg α γ · bas_γ` up to a constant -/
def chg (α γ : Ix J e e') : ℝ :=
  if α = γ then 1 else if zPart α ∉ s.sel ∧ zPart γ ∈ s.sel ∧ hPart γ = hPart α ∧
    Finsupp.degree (zPart γ) ≤ Finsupp.degree (zPart α) then s.c (zPart α) (zPart γ) else 0

end Selection

variable (D)

variable {D}

/-- `2c_* ≤ min_ρ λ_min(M(Y_ρ))`, `c_* > 0` -/
def IsGramBound (s : D.Selection) (cs : ℝ) : Prop := 0 < cs ∧ ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ b : Ix J e e' → ℝ,
  2 * cs * ∑ γ ∈ s.idxR, b γ ^ 2 ≤
    ∫ w, (∑ γ ∈ s.idxR, b γ * dLast γ (D.at' w.1 (D.Y ρ w))) ^ 2 ∂labelMeasure D.B D.S D.S'

/-! ### Scalar positions on the labels: the columns, the Gram matrix and the projected field, l. 18006–18027 -/

section last

variable (Λ : D.Space)

/-- `(z_*, H)` for a scalar position `H` -/
def Space.pos (H : Λ.Ω → ℝ) (w : Λ.Ω) : Jt J e e' := D.at' (Λ.lab w).1 (H w)

/-- the column `r_α(H) = ∂_H (z_*,H)^α` -/
def Space.col (H : Λ.Ω → ℝ) (α : Ix J e e') (w : Λ.Ω) : ℝ := dLast α (Λ.pos H w)

/-- `d_α(H) = E[(z_*,H)^α - X_*^α]` -/
def Space.dAt (H : Λ.Ω → ℝ) (α : Ix J e e') : ℝ := ∫ w, monomialAt α (Λ.pos H w) ∂Λ.P - rawMoment D.star α

/-- `U(H)`; only the orders `|α| = 49` enter -/
def Space.U (H : Λ.Ω → ℝ) (w : Λ.Ω) : ℝ :=
  ∑ α ∈ orders J e e' 49 49, (2 * D.dF α - Λ.dAt H α) / fact α * Λ.col H α w

/-- the Gram matrix `M(H) = C(H)^* C(H)` -/
def Space.gram (s : D.Selection) (H : Λ.Ω → ℝ) : Matrix s.idxR s.idxR ℝ :=
  fun γ γ' => ∫ w, Λ.col H γ w * Λ.col H γ' w ∂Λ.P

/-- `C(H) b` -/
def Space.colMap (s : D.Selection) (H : Λ.Ω → ℝ) (b : s.idxR → ℝ) (w : Λ.Ω) : ℝ := ∑ γ, b γ * Λ.col H γ w

/-- `C(H)^* g` -/
def Space.colAdj (s : D.Selection) (H g : Λ.Ω → ℝ) (γ : s.idxR) : ℝ := ∫ w, Λ.col H γ w * g w ∂Λ.P

open Classical in
/-- `P(H) g = C(H) M(H)⁻¹ C(H)^* g` -/
def Space.proj (s : D.Selection) (H g : Λ.Ω → ℝ) : Λ.Ω → ℝ :=
  Λ.colMap s H ((Λ.gram s H)⁻¹.mulVec (Λ.colAdj s H g))

/-- `f(H) = (I - P(H)) U(H)` -/
def Space.f (s : D.Selection) (H : Λ.Ω → ℝ) (w : Λ.Ω) : ℝ := Λ.U H w - Λ.proj s H (Λ.U H) w

/-- `m(H) = E[R(z_*,H) - R(X_*)]`, l. 18049 -/
def Space.m (s : D.Selection) (H : Λ.Ω → ℝ) (γ : s.idxR) : ℝ := Λ.dAt H γ

/-- the bounds on the last coordinate up to first contact: `‖H‖_∞ ≤ 2L` and the two of l. 17587–17591 -/
structure IsLast (s : D.Selection) (cs Ccut t : ℝ) (H : Λ.Ω → ℝ) : Prop where
  meas : Measurable H
  sup : ∀ᵐ w ∂Λ.P, |H w| ≤ 2 * D.L Ccut t
  norm400 : eLpNorm H 400 Λ.P ≤ ENNReal.ofReal (1 + D.top400)
  gram : ∀ b : s.idxR → ℝ, cs * ∑ γ, b γ ^ 2 ≤ ∫ w, Λ.colMap s H b w ^ 2 ∂Λ.P

end last

/-! ### The energy, l. 17672–17755 -/

variable (D)

/-- the point `(m(Law X_*) + m, m(p_t))` at which the polynomials `E_n` are evaluated -/
def point (t : ℝ) (m : Ix J e e' → ℝ) : MomentVar (Bx J e e' ⊕ Unit) → ℝ :=
  Sum.elim (fun α => rawMoment D.star α + m α) (rawMoment (D.p t).meas)

/-- the base point `(m(Law X_*), m(p_t⁰))` -/
def base (t : ℝ) : MomentVar (Bx J e e' ⊕ Unit) → ℝ := Sum.elim (rawMoment D.star) (rawMoment (D.p0 t))

/-- `𝓑_n`, l. 17692, as a function of the differences `m_α = E[X^α - X_*^α]` -/
def breg (t : ℝ) (n : ℕ) (m : Ix J e e' → ℝ) : ℝ :=
  MvPolynomial.eval (D.point t m) (Mom.EnU _ n) - MvPolynomial.eval (D.base t) (Mom.EnU _ n) -
    ∑ α ∈ orders J e e' 1 n, MvPolynomial.eval (D.base t) (MvPolynomial.pderiv (Sum.inl α) (Mom.EnU _ n)) * m α

/-- `∂𝓑_n/∂m_α` -/
def bregD (t : ℝ) (n : ℕ) (α : Ix J e e') (m : Ix J e e' → ℝ) : ℝ :=
  MvPolynomial.eval (D.point t m) (MvPolynomial.pderiv (Sum.inl α) (Mom.EnU _ n)) -
    MvPolynomial.eval (D.base t) (MvPolynomial.pderiv (Sum.inl α) (Mom.EnU _ n))

/-- `∂²𝓑_n/∂m_α∂m_β` -/
def bregH (t : ℝ) (n : ℕ) (α β : Ix J e e') (m : Ix J e e' → ℝ) : ℝ :=
  MvPolynomial.eval (D.point t m) (MvPolynomial.pderiv (Sum.inl α) (MvPolynomial.pderiv (Sum.inl β) (Mom.EnU _ n)))

/-- `𝓑 = Σ_{n ≤ 48} t^{n-1} 𝓑_n`; `Q` is `breg t 49` -/
def calB (t : ℝ) (m : Ix J e e' → ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 48, t ^ (n - 1) * D.breg t n m

/-- `∂𝓑/∂m_α` -/
def calBD (t : ℝ) (α : Ix J e e') (m : Ix J e e' → ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 48, t ^ (n - 1) * D.bregD t n α m

/-- `J_0`, l. 17672: the sum of the frozen first variations of the two arrays, as a function of `(z, H)` -/
def J0 (ε : Coeff) (t : ℝ) (x : Jt J e e') : ℝ :=
  energyJ ε D.q₁ (D.p₁ t) (blockOne x) + energyJ ε D.q₂ (D.p₂ t) (blockTwo x)

variable {D}

/-- the entry `(γ,γ')` of the Hessian of `𝓑` in the new coordinates -/
def Selection.K (s : D.Selection) (t : ℝ) (m : Ix J e e' → ℝ) (γ γ' : Ix J e e') : ℝ :=
  ∑ α ∈ orders J e e' 1 48, ∑ α' ∈ orders J e e' 1 48, s.chg α γ * s.chg α' γ' *
    ∑ n ∈ Finset.Icc 1 48, t ^ (n - 1) * D.bregH t n α α' m

section energy

variable (Λ : D.Space)

/-- `E[X^α - X_*^α]` for a position `X` of the labels -/
def Space.dRaw (X : Λ.Ω → Jt J e e') (α : Ix J e e') : ℝ := ∫ w, monomialAt α (X w) ∂Λ.P - rawMoment D.star α

/-- the auxiliary energy (ng:eq:energy) -/
def Space.energy (ε : Coeff) (t : ℝ) (X : Λ.Ω → Jt J e e') : ℝ :=
  ∫ w, (D.J0 ε t (X w) - D.J0 ε t (D.at' (Λ.lab w).1 0)) ∂Λ.P + D.calB t (Λ.dRaw X) + t ^ 48 * D.breg t 49 (Λ.dRaw X)

/-- `∇𝓔(X)` as a function of the label -/
def Space.gradE (ε : Coeff) (t : ℝ) (X : Λ.Ω → Jt J e e') (w : Λ.Ω) : Jt J e e' :=
  gradient (D.J0 ε t) (X w) + ∑ α ∈ orders J e e' 1 48, D.calBD t α (Λ.dRaw X) • gradient (monomialAt α) (X w) +
    t ^ 48 • ∑ α ∈ orders J e e' 1 49, D.bregD t 49 α (Λ.dRaw X) • gradient (monomialAt α) (X w)

end energy

/-- `𝒫 = C(1+L)^C` -/
def cP (Ccut t C : ℝ) : ℝ := C * (1 + EndText.cutL Ccut t) ^ C

/-! ### Estimates at one time, l. 17789–17951 -/

/-- the positions and velocities at one time before first contact, in the time `s = t^48 u`: `ζ` and `H` in the region, and
`Ẋ = t^{-48} F_{p_t}(X)` up to `t²` -/
structure State (s : D.Selection) (cs Ccut t : ℝ) (Λ : D.Space) where
  X : Λ.Ω → Jt J e e'
  V : Λ.Ω → Jt J e e'
  q : PTwo (Jt J e e')
  ε : Coeff
  coeff : ε.1 = t⁻¹
  measX : Measurable X
  measV : Measurable V
  law : q.meas = Λ.P.map X
  block : ∀ᵐ w ∂Λ.P, ‖blocks (X w) - D.site (Λ.lab w).1‖ ≤ t ^ (17 / 4 : ℝ)
  last : IsLast Λ s cs Ccut t fun w => lastCoord (X w)
  vel : ∀ᵐ w ∂Λ.P, ‖V w - (t ^ 48)⁻¹ • velocity ε q (D.p t) (X w)‖ ≤ t ^ 2

namespace State

variable {s : D.Selection} {cs Ccut t : ℝ} {Λ : D.Space} (Z : State s cs Ccut t Λ)

/-- `H` -/
def H (w : Λ.Ω) : ℝ := lastCoord (Z.X w)

/-- `ζ = Z - z_*` -/
def zeta (w : Λ.Ω) : EuclideanSpace ℝ (Bx J e e') := blocks (Z.X w) - D.site (Λ.lab w).1

/-- `a = ‖ζ‖_2` -/
def a : ℝ := √(∫ w, ‖Z.zeta w‖ ^ 2 ∂Λ.P)

/-- `v = ‖Ẋ‖_2` -/
def v : ℝ := √(∫ w, ‖Z.V w‖ ^ 2 ∂Λ.P)

/-- `δ_γ` -/
def del (γ : Ix J e e') : ℝ := ∫ w, s.bas γ (Z.X w) ∂Λ.P - ∫ x, s.bas γ x ∂D.star

/-- `|D δ|` over a set of indices -/
def dn (I : Finset (Ix J e e')) : ℝ := √(∑ γ ∈ I, t ^ (Finsupp.degree γ - 1) * Z.del γ ^ 2)

/-- `λ = ∇𝓑` in the new coordinates -/
def lam (γ : Ix J e e') : ℝ := ∑ α ∈ orders J e e' 1 48, s.chg α γ * D.calBD t α (Λ.dRaw Z.X)

/-- `|λ|` over a set of indices -/
def ln (I : Finset (Ix J e e')) : ℝ := √(∑ γ ∈ I, Z.lam γ ^ 2)

/-- `t^{-48} 𝓔(X)` -/
def en : ℝ := (t ^ 48)⁻¹ * Λ.energy Z.ε t Z.X

/-- `Q(δ,d)` -/
def Q : ℝ := D.breg t 49 (Λ.dRaw Z.X)

/-- `β_R = -t^{-48} λ_R - ∇_{δ_R} Q`, l. 18026 -/
def beta (γ : s.idxR) : ℝ :=
  -(t ^ 48)⁻¹ * Z.lam γ - ∑ α ∈ orders J e e' 1 48, s.chg α γ * D.bregD t 49 α (Λ.dRaw Z.X)

/-- the error `E` of (ng:eq:vertical) -/
def err (w : Λ.Ω) : ℝ := lastCoord (Z.V w) - Λ.U Z.H w - Λ.colMap s Z.H Z.beta w

end State

variable (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs)

include hcs

/-! ### The evolution in the time `s = t^48 u`: energy, speed, block positions, l. 17745–17760 and 17952–18004 -/

/-- an evolution on `[0,T]` before first contact, from the initial positions of the proposition -/
structure Run (s : D.Selection) (cs Ccut t : ℝ) (Λ : D.Space) (T : ℝ) where
  st : ℝ → State s cs Ccut t Λ
  time : 0 ≤ T
  measX : Measurable (Function.uncurry fun u w => (st u).X w)
  measV : Measurable (Function.uncurry fun u w => (st u).V w)
  eqn : ∀ᵐ w ∂Λ.P, ∀ u ∈ Icc 0 T, IntervalIntegrable (fun u => (st u).V w) volume 0 u ∧
    (st u).X w = (st 0).X w + ∫ u' in (0 : ℝ)..u, (st u').V w
  start : ∀ᵐ w ∂Λ.P, ‖(st 0).zeta w‖ ≤ t ^ 26 ∧ |(st 0).H w - EndText.clip (D.L Ccut t) (Λ.lab w).2| ≤ t ^ 26

/-! ### Projection of the equation for the last coordinate, l. 18005–18087 -/

/-! ### The approach from a Gaussian, l. 18089–18215 -/

variable (D) in
/-- `T_0(z_*)`, l. 18099 -/
def T0 (ij : Fin D.S.n × Fin D.S'.n) : ℝ := ((24 ! : ℝ) ^ 2)⁻¹ * ∑ a, ∑ b, codeD D.v D.η D.h D.S D.S' a b *
  (D.S.x ij.1 (.inl a) ^ 24 * D.S'.x ij.2 (.inl b) ^ 24 -
    hermite24 (D.S.x ij.1 (.inl a)) * hermite24 (D.S'.x ij.2 (.inl b)))

variable (D) in
/-- the scalar equation `ρ' = κ(2-ρ)(1-ρ²)`, `ρ(0) = 0` -/
def IsRho (ρ : ℝ → ℝ) : Prop :=
  ρ 0 = 0 ∧ ∀ u ≥ 0, HasDerivAt ρ (D.kappa * (2 - ρ u) * (1 - ρ u ^ 2)) u

open Classical in
/-- `ξ(H) = M(H)⁻¹ C(H)^* U(H)` -/
def Space.xi (Λ : D.Space) (s : D.Selection) (H : Λ.Ω → ℝ) : s.idxR → ℝ := (Λ.gram s H)⁻¹.mulVec (Λ.colAdj s H (Λ.U H))

/-! ### Confinement for all later times, l. 18217–18326 -/

open Classical in
/-- the damped field `g(H) = f(H) - κ C(H) M(H)⁻¹ m(H)` -/
def Space.g (Λ : D.Space) (s : D.Selection) (H : Λ.Ω → ℝ) (w : Λ.Ω) : ℝ :=
  Λ.f s H w - D.kappa * Λ.colMap s H ((Λ.gram s H)⁻¹.mulVec (Λ.m s H)) w

/-- `F` as a position of the labels -/
def Space.F (Λ : D.Space) (w : Λ.Ω) : ℝ := D.F (Λ.lab w)

/-- `K_F x = Σ_{|α|=49} r_α(F) ⟨r_α(F), x⟩ / α!` -/
def Space.KF (Λ : D.Space) (x : Λ.Ω → ℝ) (w : Λ.Ω) : ℝ :=
  ∑ α ∈ orders J e e' 49 49, Λ.col Λ.F α w * (∫ w', Λ.col Λ.F α w' * x w' ∂Λ.P) / fact α

/-- `Dg(F) x = -κ x - (I - P(F)) K_F x`, l. 18259 -/
def Space.Dg (Λ : D.Space) (s : D.Selection) (x : Λ.Ω → ℝ) (w : Λ.Ω) : ℝ :=
  -D.kappa * x w - (Λ.KF x w - Λ.proj s Λ.F (Λ.KF x) w)

/-- a solution on `[0,T]` of `Φ' = A(Φ)` on almost every label, bounded and jointly measurable -/
structure Space.IsSol (Λ : D.Space) (A : (Λ.Ω → ℝ) → Λ.Ω → ℝ) (T : ℝ) (Φ : ℝ → Λ.Ω → ℝ) : Prop where
  meas : Measurable (Function.uncurry Φ)
  bound : ∃ K, ∀ u ∈ Icc 0 T, ∀ᵐ w ∂Λ.P, |Φ u w| ≤ K
  eqn : ∀ᵐ w ∂Λ.P, ∀ u ∈ Icc 0 T, IntervalIntegrable (fun u => A (Φ u) w) volume 0 u ∧
    Φ u w = Φ 0 w + ∫ u' in (0 : ℝ)..u, A (Φ u') w

/-! ### Local existence, l. 17592–17621 -/

end Data

end SGF.SlowText
