module
public import SinkhornGradientFlow.Background.CutDefs
public import SinkhornGradientFlow.DefsB.Thms

/-! # The array of Section 8.2: definitions

Manuscript, l. 9985-10262 (Lemma 8.3, rows N216-N219). `g`, `IsSymbol`, `ker` and
`HasBand` of the same namespace are in `Background/CutDefs`. `Along` states a property for all small `ε` with
`a⁻² = K log (1/ε)` and `1 - α² = ελα`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.MeshText

/-- the constants of l. 10025–10048, chosen before `ε` and `v` -/
structure Par (d N : ℕ) where
  𝓛 : Submodule ℤ (E d)
  w : Fin N → E d
  om : Fin N → ℝ
  wt : ℝ → Fin N → E d
  P : ℝ → E d → ℝ
  Mg : ℝ
  n₀ : ℝ
  c : ℝ
  C : ℝ
  J : ℕ
  α₀ : ℝ
  δ : ℝ
  θ₀ : ℝ
  θ₁ : ℝ
  θ₂ : ℝ
  B : ℝ
  L₁ : ℝ
  b : ℝ
  B₀ : ℝ

variable {d N : ℕ}
namespace Par
variable (D : Par d N)
/-- `u_* = √n₀ / α₀ + δ` -/
def us : ℝ := √D.n₀ / D.α₀ + D.δ
def t (a : ℝ) : ℝ := Real.exp (-(D.b / a ^ 2))
def r (a : ℝ) : ℝ := D.t a ^ D.L₁
def l (a : ℝ) : ℝ := Real.exp (-(D.us ^ 2 / (2 * a ^ 2))) * D.t a ^ D.B
/-- `R = B₀ / (ε a)` -/
def R (e a : ℝ) : ℝ := D.B₀ / (e * a)
def pos0 (a : ℝ) (j : Fin N × D.𝓛) : E d := a • (D.wt (D.t a) j.1 + (j.2 : E d))
/-- the box `[-R,R]^d` -/
def Q (e a : ℝ) : Set (E d) := {z | ∀ i, |z i| ≤ D.R e a}
/-- the retained points -/
def ret (e a : ℝ) : Set (Fin N × D.𝓛) := {j | D.pos0 a j ∈ D.Q e a}
def mass (a : ℝ) (j : Fin N × D.𝓛) : ℝ := a ^ d * ZLattice.covolume D.𝓛 * D.om j.1
/-- the independent motions; the omitted sites stay in place -/
def IsMotion (e a : ℝ) (X : Fin N × D.𝓛 → E d) : Prop := (∀ j, ‖X j‖ ≤ D.r a) ∧ ∀ j ∉ D.ret e a, X j = 0
def pos (a : ℝ) (X : Fin N × D.𝓛 → E d) (j : Fin N × D.𝓛) : E d := D.pos0 a j + X j
/-- `∫ f dμ_X` -/
def S (a : ℝ) (X : Fin N × D.𝓛 → E d) (f : E d → ℝ) : ℝ := ∑' j, D.mass a j * f (D.pos a X j)
/-- `∫ f dμ_X^R` -/
def SR (e a : ℝ) (X : Fin N × D.𝓛 → E d) (f : E d → ℝ) : ℝ := ∑' j : D.ret e a, D.mass a j.1 * f (D.pos a X j.1)
/-- the box `|z|_∞ ≤ R + 2 r_a` -/
def box (e a : ℝ) : Set (E d) := {z | ∀ i, |z i| ≤ D.R e a + 2 * D.r a}
/-- the same constants with another `B₀` -/
def withB (B₀ : ℝ) : Par d N := { D with B₀ := B₀ }
/-- `η = b/2`, `M_k = max{d,k} + k/2`, `K_k = (M_k + 2)/η`, l. 10104–10107 -/
def KK (k : ℕ) : ℝ := (max (d : ℝ) k + k / 2 + 2) / (D.b / 2)

/-- l. 10025–10039 -/
structure OK : Prop where
  dim : 0 < d
  discrete : DiscreteTopology D.𝓛
  span : Submodule.span ℝ (D.𝓛 : Set (E d)) = ⊤
  cubature : IsCubature D.𝓛 D.Mg D.w D.om
  n₀_nonneg : 0 ≤ D.n₀
  c_pos : 0 < D.c
  C_pos : 0 < D.C
  interp : ∀ᶠ t in 𝓝[>] (0 : ℝ), IsTrigPoly D.𝓛 D.n₀ (D.C * t⁻¹ ^ D.J) (D.P t) ∧ ∀ i, ‖D.wt t i - D.w i‖ ≤ D.C * t ∧
    gradient (D.P t) (D.wt t i) = 0 ∧ ∀ v, iteratedFDeriv ℝ 2 (D.P t) (D.wt t i) ![v, v] ≤ -D.c * ‖v‖ ^ 2
  α₀_pos : 0 < D.α₀
  α₀_lt : D.α₀ < 1
  δ_pos : 0 < D.δ
  us_lt : D.us < D.θ₀
  θ₀_lt : D.θ₀ < D.θ₁
  θ₁_lt : D.θ₁ < D.θ₂
  θ₂_lt : D.θ₂ < √D.Mg
  B_gt : D.J + 2 < D.B
  L₁_gt : D.J + 2 < D.L₁
  b_pos : 0 < D.b
  b_low : (D.B + 2 * D.L₁) * D.b < (D.θ₀ ^ 2 - D.us ^ 2) / 2
  b_high : (D.J + 2 * D.L₁ + 1) * D.b < D.δ ^ 2 / 16
  B₀_pos : 0 < D.B₀
end Par

/-- `Q` holds for all small `ε`, with `a⁻² = K log (1/ε)` and `1 - α² = ελα` -/
def Along (K lam : ℝ) (Q : ℝ → ℝ → ℝ → Prop) : Prop :=
  ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e α : ℝ, 0 < e → e < e₀ → 0 < α → α < 1 → 1 - α ^ 2 = e * lam * α → Q e (√(K * Real.log (1 / e)))⁻¹ α

/-- `u(w) = v(√(αε) w)` -/
def uu (e α : ℝ) (v : E d → ℝ) (w : E d) : ℝ := v (√(α * e) • w)

namespace Par
variable (D : Par d N) (ϑ χ : E d → ℝ) (e a α : ℝ) (v : E d → ℝ) (X : Fin N × D.𝓛 → E d)
/-- `ρ_X = H(u μ_X)` -/
def ρ (y : E d) : ℝ := D.S a X fun z => uu e α v z * g (y - z)
/-- `ρ_R = H(u μ_X^R)` -/
def ρR (y : E d) : ℝ := D.SR e a X fun z => uu e α v z * g (y - z)
/-- `T_a μ_X` -/
def Tμ (y : E d) : ℝ := D.S a X fun z => ker ϑ a (y - z)
/-- `Ψ_X` -/
def Ψ (y : E d) : ℝ := ∫ x, ker χ a (y - x) * D.ρ e a α v X x
/-- the correction `f = H⁻¹[Ψ_X P_t(· / (α a))]` -/
def IsInverse (f : E d → ℝ) : Prop := (∃ K m, HasBand K m f) ∧ ∀ y, heat 1 f y = D.Ψ χ e a α v X y * D.P (D.t a) ((α * a)⁻¹ • y)
/-- the factor `c_X`, l. 10085–10088 -/
def cX (f : E d → ℝ) (w : E d) : ℝ := uu e α v w * D.Tμ ϑ a X w + D.l a * f w
/-- the second density -/
def βd (f : E d → ℝ) (w : E d) : ℝ := g w * D.cX ϑ e a α v X f w * (D.ρ e a α v X (α • w) / D.ρR e a α v X (α • w))
/-- `G(Dz)`, `D = √(αε)` -/
def GD (z : E d) : ℝ := D.SR e a X fun w => g w * uu e α v w * Real.exp ⟪α • z, w⟫
/-- `F(Dz)` -/
def FD (f : E d → ℝ) (z : E d) : ℝ := ∫ w, D.βd ϑ e a α v X f w * Real.exp ⟪α • z, w⟫
/-- `𝓡_a(z)`, l. 10208 -/
def Rem (f : E d → ℝ) (z : E d) : ℝ := (D.FD ϑ e a α v X f z - D.GD e a α v X z) / D.GD e a α v X z - D.l a * D.P (D.t a) (a⁻¹ • z)
/-- `f_X(z) = log (F/G)(Dz)` -/
def fX (f : E d → ℝ) (z : E d) : ℝ := Real.log (D.FD ϑ e a α v X f z / D.GD e a α v X z)
/-- the two sums in (eq:physical-target) -/
def L₀ (w : E d) : ℝ := D.SR e a X fun z => g z * uu e α v z * Real.exp ⟪α • z, w⟫
def Lsum (f : E d → ℝ) (w : E d) : ℝ := D.SR e a X fun z => g z * uu e α v z * (D.GD e a α v X z / D.FD ϑ e a α v X f z) * Real.exp ⟪α • z, w⟫
/-- the first factor `σ` -/
def sig : Measure (E d) := (Measure.sum fun j : D.ret e a => ENNReal.ofReal (D.mass a j.1 * (g (D.pos a X j.1) * uu e α v (D.pos a X j.1))) •
  Measure.dirac (D.pos a X j.1)).map fun z => √(α * e) • z
/-- the second factor `β` -/
def bet (f : E d → ℝ) : Measure (E d) := ((volume : Measure (E d)).withDensity fun w => ENNReal.ofReal (D.βd ϑ e a α v X f w)).map fun z => √(α * e) • z
end Par
/-- (eq:density-inverse) in the form of integrals -/
def IsPair (ε : Coeff) (σ β : Measure (E d)) (s p : PTwo (E d)) : Prop :=
  s.meas = σ.withDensity (fun x => ENNReal.ofReal ((∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂σ) / ∫ x, ∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂σ ∂σ)) ∧
    p.meas = β.withDensity fun y => ENNReal.ofReal (∫ x, (∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂σ) / (∫ x, ∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂σ ∂σ) /
      (∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂β) * Real.exp (⟪x, y⟫ / ε.1) ∂σ)

/-- the constants and the two symbols -/
structure Full (D : Par d N) (ϑ χ : E d → ℝ) : Prop where
  ok : D.OK
  symϑ : IsSymbol ϑ D.θ₁ D.θ₂
  symχ : IsSymbol χ (D.δ / 2) D.δ

/-- the conclusion of `truncated_transform` for the constant `B₀` of `D` -/
def IsLarge (D : Par d N) (ϑ χ : E d → ℝ) (lam : ℝ) (k : ℕ) : Prop := ∀ v : E d → ℝ, IsBandLimitedFactor v → ∃ C : ℝ, Along (D.KK k) lam fun e a α =>
  ∀ X, D.IsMotion e a X → ∀ f, D.IsInverse χ e a α v X f → ∀ z ∈ D.box e a, ∀ i ≤ 2,
    ‖iteratedFDeriv ℝ i (fun z => Real.exp (-‖α • z‖ ^ 2 / 2) * D.FD ϑ e a α v X f z - heat 1 (D.cX ϑ e a α v X f) (α • z)) z‖ +
      ‖iteratedFDeriv ℝ i (fun z => D.ρ e a α v X (α • z) - D.ρR e a α v X (α • z)) z‖ ≤ C * a⁻¹ ^ d * Real.exp (-(D.θ₀ ^ 2 / (2 * a ^ 2)))

end SGF.MeshText
