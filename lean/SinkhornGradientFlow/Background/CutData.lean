module
public import SinkhornGradientFlow.Background.CutDefs
public import SinkhornGradientFlow.Background.CutPair

/-! # The array of Section 5.4: definitions

Manuscript, l. 6294-6685 and 7825-7867 (N138-N143, N153). `g`, `IsSymbol`, `ker` and `HasBand` are in CutDefs. At the end: the identification with the shared array of CutDefs, and the finiteness of the
retained sites. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Arr

/-- `diag (a_i)` on `ℝ^d` -/
def dg {d : ℕ} (a : Fin d → ℝ) (x : E d) : E d := WithLp.toLp 2 fun i => a i * x i

/-- the data of Proposition 5.5 and the parameters of l. 6301–6319: the lattice, the cubature `(w_i, ω_i)`, the displaced nodes `w_i(t)`, the
polynomials `P_t`, the matrix `A = diag α`, the factor `u`, and the numbers chosen in the proof -/
structure Data (d N : ℕ) where
  𝓛 : Submodule ℤ (E d)
  w : Fin N → E d
  om : Fin N → ℝ
  wt : ℝ → Fin N → E d
  P : ℝ → E d → ℝ
  α : Fin d → ℝ
  u : E d → ℝ
  Mg : ℝ
  n₀ : ℝ
  c : ℝ
  C : ℝ
  J : ℕ
  δ : ℝ
  θ₀ : ℝ
  θ₁ : ℝ
  θ₂ : ℝ
  B : ℝ
  L₁ : ℝ
  b : ℝ
  B₀ : ℝ

variable {d N : ℕ}
namespace Data
variable (D : Data d N)

/-- `u_* = √n₀ / α_- + δ` -/
def us : ℝ := √D.n₀ / (⨅ i, D.α i) + D.δ
/-- the displacement `t` on the torus -/
def t (a : ℝ) : ℝ := Real.exp (-(D.b / a ^ 2))
/-- the radius `r_a = t^{L₁}` -/
def r (a : ℝ) : ℝ := D.t a ^ D.L₁
/-- the amplitude `ℓ_a` -/
def l (a : ℝ) : ℝ := Real.exp (-(D.us ^ 2 / (2 * a ^ 2))) * D.t a ^ D.B
/-- the truncation radius -/
def R (a : ℝ) : ℝ := D.B₀ / a
/-- the points `a (w_i(t) + m)`, l. 6339 -/
def pos0 (a : ℝ) (j : Fin N × D.𝓛) : E d := a • (D.wt (D.t a) j.1 + (j.2 : E d))
/-- the retained points: those in `[-R,R]^d` -/
def ret (a : ℝ) : Set (Fin N × D.𝓛) := {j | ∀ i, |D.pos0 a j i| ≤ D.R a}
/-- the masses `a^d |Ω| ω_i` -/
def mass (a : ℝ) (j : Fin N × D.𝓛) : ℝ := a ^ d * ZLattice.covolume D.𝓛 * D.om j.1
/-- the independent motions `X`, l. 6343–6348; the other points stay fixed -/
def IsMotion (a : ℝ) (X : Fin N × D.𝓛 → E d) : Prop := (∀ j, ‖X j‖ ≤ D.r a) ∧ ∀ j ∉ D.ret a, X j = 0
/-- the points `z_i` after the motions -/
def pos (a : ℝ) (X : Fin N × D.𝓛 → E d) (j : Fin N × D.𝓛) : E d := D.pos0 a j + X j
/-- `∫ f dμ_X` -/
def S (a : ℝ) (X : Fin N × D.𝓛 → E d) (f : E d → ℝ) : ℝ := ∑' j, D.mass a j * f (D.pos a X j)
/-- `∫ f dμ_X^R` -/
def SR (a : ℝ) (X : Fin N × D.𝓛 → E d) (f : E d → ℝ) : ℝ := ∑' j : D.ret a, D.mass a j.1 * f (D.pos a X j.1)
/-- the box `|z|_∞ ≤ R + 2 r_a` -/
def box (a : ℝ) : Set (E d) := {z | ∀ i, |z i| ≤ D.R a + 2 * D.r a}
/-- the same data with another constant `B₀` -/
def withB (B₀ : ℝ) : Data d N := { D with B₀ := B₀ }

/-- the hypotheses of Proposition 5.5 and the inequalities of l. 6303–6331 -/
structure OK : Prop where
  discrete : DiscreteTopology D.𝓛
  span : Submodule.span ℝ (D.𝓛 : Set (E d)) = ⊤
  cubature : IsCubature D.𝓛 D.Mg D.w D.om
  factor : IsFactor D.u
  α_mem : ∀ i, 0 < D.α i ∧ D.α i < 1
  n₀_nonneg : 0 ≤ D.n₀
  c_pos : 0 < D.c
  C_pos : 0 < D.C
  interp : ∀ᶠ t in 𝓝[>] (0 : ℝ), IsTrigPoly D.𝓛 D.n₀ (D.C * t⁻¹ ^ D.J) (D.P t) ∧ ∀ i, ‖D.wt t i - D.w i‖ ≤ D.C * t ∧
    gradient (D.P t) (D.wt t i) = 0 ∧ ∀ v, iteratedFDeriv ℝ 2 (D.P t) (D.wt t i) ![v, v] ≤ -D.c * ‖v‖ ^ 2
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
end Data

namespace Data
variable (D : Data d N) (ϑ χ : E d → ℝ)

/-- `ρ_X = H(u μ_X)` -/
def ρ (a : ℝ) (X : Fin N × D.𝓛 → E d) (y : E d) : ℝ := D.S a X fun z => D.u z * g (y - z)
/-- `ρ_R = H(u μ_X^R)` -/
def ρR (a : ℝ) (X : Fin N × D.𝓛 → E d) (y : E d) : ℝ := D.SR a X fun z => D.u z * g (y - z)
/-- `T_a μ_X` -/
def Tμ (a : ℝ) (X : Fin N × D.𝓛 → E d) (y : E d) : ℝ := D.S a X fun z => ker ϑ a (y - z)
/-- `Ψ_X`, l. 6425–6427 -/
def Ψ (a : ℝ) (X : Fin N × D.𝓛 → E d) (y : E d) : ℝ := ∫ x, ker χ a (y - x) * D.ρ a X x
/-- the bracket in l. 6467, `Ψ_X P_t(A⁻¹ · / a)` -/
def bracket (a : ℝ) (X : Fin N × D.𝓛 → E d) (y : E d) : ℝ := D.Ψ χ a X y * D.P (D.t a) (a⁻¹ • dg (fun i => (D.α i)⁻¹) y)
/-- `e = H⁻¹[Ψ_X P_t(A⁻¹ · / a)]`: `e` has a finite Fourier measure of compact support and `H e` is the bracket -/
def IsInverse (a : ℝ) (X : Fin N × D.𝓛 → E d) (e : E d → ℝ) : Prop := (∃ K m, HasBand K m e) ∧ ∀ y, heat 1 e y = D.bracket χ a X y
/-- the factor `c_X`, l. 6466–6468 -/
def cX (a : ℝ) (X : Fin N × D.𝓛 → E d) (e : E d → ℝ) (w : E d) : ℝ := D.u w * D.Tμ ϑ a X w + D.l a * e w
end Data

/-- the array, the cubature and the two symbols as in the preceding statements -/
structure Full (D : Data d N) (ϑ χ : E d → ℝ) : Prop where
  ok : D.OK
  dim : 0 < d
  symϑ : IsSymbol ϑ D.θ₁ D.θ₂
  symχ : IsSymbol χ (D.δ / 2) D.δ

namespace Data
variable (D : Data d N) (ϑ χ : E d → ℝ)
/-- `A z` -/
def Az (z : E d) : E d := dg D.α z
/-- `D z = (ε A)^{1/2} z` -/
def Dz (ε : Coeff) (z : E d) : E d := dg (fun i => √(ε.1 * D.α i)) z
/-- the second density of l. 6494 -/
def βd (a : ℝ) (X : Fin N × D.𝓛 → E d) (e : E d → ℝ) (w : E d) : ℝ := g w * D.cX ϑ a X e w * (D.ρ a X (D.Az w) / D.ρR a X (D.Az w))
/-- `σ`, l. 6491–6498 -/
def sig (ε : Coeff) (a : ℝ) (X : Fin N × D.𝓛 → E d) : Measure (E d) :=
  (Measure.sum fun j : D.ret a => ENNReal.ofReal (D.mass a j.1 * (g (D.pos a X j.1) * D.u (D.pos a X j.1))) • Measure.dirac (D.pos a X j.1)).map (D.Dz ε)
/-- `β`, l. 6491–6495 -/
def bet (ε : Coeff) (a : ℝ) (X : Fin N × D.𝓛 → E d) (e : E d → ℝ) : Measure (E d) :=
  ((volume : Measure (E d)).withDensity fun w => ENNReal.ofReal (D.βd ϑ a X e w)).map (D.Dz ε)
/-- `G(Dz)` -/
def GD (a : ℝ) (X : Fin N × D.𝓛 → E d) (z : E d) : ℝ := D.SR a X fun w => g w * D.u w * Real.exp ⟪D.Az z, w⟫
/-- `F(Dz)` -/
def FD (a : ℝ) (X : Fin N × D.𝓛 → E d) (e : E d → ℝ) (z : E d) : ℝ := ∫ w, D.βd ϑ a X e w * Real.exp ⟪D.Az z, w⟫
/-- `h(z) = ((F - G)/G)(Dz)`, l. 6586 -/
def hX (a : ℝ) (X : Fin N × D.𝓛 → E d) (e : E d → ℝ) (z : E d) : ℝ := (D.FD ϑ a X e z - D.GD a X z) / D.GD a X z
/-- `f_X(z) = log (F/G)(Dz)`, l. 6580 -/
def fX (a : ℝ) (X : Fin N × D.𝓛 → E d) (e : E d → ℝ) (z : E d) : ℝ := Real.log (D.FD ϑ a X e z / D.GD a X z)
/-- `P_t(z/a)` -/
def Pa (a : ℝ) (z : E d) : ℝ := D.P (D.t a) (a⁻¹ • z)
end Data

/-- the conclusion of the preceding theorem for the constant `B₀` of `D` -/
def SmallResidual (D : Data d N) (ϑ χ : E d → ℝ) : Prop := ∀ η : ℝ, 0 < η → ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e →
  ∀ z ∈ D.box a, ∀ i ≤ 2, ‖iteratedFDeriv ℝ i (fun z => D.hX ϑ a X e z - D.l a * D.Pa a z) z‖ ≤ η * (D.l a * D.r a ^ 2)

/-- (eq:density-inverse) for two measures `σ`, `β`, l. 6151, in the form of integrals -/
def IsPair (ε : Coeff) (σ β : Measure (E d)) (s p : PTwo (E d)) : Prop :=
  s.meas = σ.withDensity (fun x => ENNReal.ofReal ((∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂σ) / ∫ x, ∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂σ ∂σ)) ∧
    p.meas = β.withDensity fun y => ENNReal.ofReal (∫ x, (∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂σ) / (∫ x, ∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂σ ∂σ) /
      (∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂β) * Real.exp (⟪x, y⟫ / ε.1) ∂σ)

namespace Data
variable (D : Data d N) (ϑ : E d → ℝ)
/-- `L₀(w)`, the denominator in (eq:physical-target) -/
def L₀ (a : ℝ) (X : Fin N × D.𝓛 → E d) (w : E d) : ℝ := D.SR a X fun z => g z * D.u z * Real.exp ⟪z, D.Az w⟫
/-- `L(w)`, the numerator in (eq:physical-target) -/
def L (a : ℝ) (X : Fin N × D.𝓛 → E d) (e : E d → ℝ) (w : E d) : ℝ :=
  D.SR a X fun z => g z * D.u z * (D.GD a X z / D.FD ϑ a X e z) * Real.exp ⟪z, D.Az w⟫
end Data

/-! ### the shared array of CutDefs, and first properties -/

variable {D : Data d N} {ϑ χ : E d → ℝ}

theorem isPair_iff {ε : Coeff} {σ β : Measure (E d)} {s p : PTwo (E d)} : IsPair ε σ β s p ↔ Cut.IsPair ε σ β s p := Iff.rfl

theorem dg_apply (a : Fin d → ℝ) (x : E d) (i : Fin d) : dg a x i = a i * x i := rfl

namespace Data

theorem pos0_eq (a : ℝ) : D.pos0 a = Cut.pos D.𝓛 (D.wt (D.t a)) a := rfl
theorem mass_eq (a : ℝ) : D.mass a = Cut.mass D.𝓛 D.om a := rfl
theorem pos_eq (a : ℝ) (X : Fin N × D.𝓛 → E d) (j : Fin N × D.𝓛) : D.pos a X j = Cut.pos D.𝓛 (D.wt (D.t a)) a j + X j := rfl
theorem Tμ_eq (a : ℝ) (X : Fin N × D.𝓛 → E d) : D.Tμ ϑ a X = Cut.smooth ϑ D.om (D.wt (D.t a)) a X := rfl
theorem ρ_eq (a : ℝ) (X : Fin N × D.𝓛 → E d) : D.ρ a X = Cut.heatSum D.u D.om (D.wt (D.t a)) a X := rfl

theorem t_pos (a : ℝ) : 0 < D.t a := Real.exp_pos _
theorem r_pos (a : ℝ) : 0 < D.r a := Real.rpow_pos_of_pos (D.t_pos a) _
theorem l_pos (a : ℝ) : 0 < D.l a := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (D.t_pos a) _)

theorem isMotion_zero (a : ℝ) : D.IsMotion a 0 := ⟨fun j => by simpa using (D.r_pos a).le, fun _ _ => rfl⟩

/-- the retained sites lie in a ball -/
theorem norm_pos0_le {a : ℝ} {j : Fin N × D.𝓛} (h : j ∈ D.ret a) : ‖D.pos0 a j‖ ≤ √d * |D.R a| := by
  rw [EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => (sq_le_sq' (by linarith [norm_nonneg (D.pos0 a j i), abs_nonneg (D.R a)])
    ((h i).trans (le_abs_self _)) : ‖D.pos0 a j i‖ ^ 2 ≤ |D.R a| ^ 2))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (abs_nonneg _)]

namespace OK
variable (hD : D.OK)
include hD

theorem isZLattice : ∃ _ : DiscreteTopology D.𝓛, IsZLattice ℝ D.𝓛 := by
  have := hD.discrete
  exact ⟨this, ⟨hD.span⟩⟩

theorem covolume_pos : 0 < ZLattice.covolume D.𝓛 := by
  obtain ⟨_, _⟩ := hD.isZLattice
  exact ZLattice.covolume_pos D.𝓛 volume

theorem mass_pos {a : ℝ} (ha : 0 < a) (j : Fin N × D.𝓛) : 0 < D.mass a j := mul_pos (mul_pos (pow_pos ha d) hD.covolume_pos) (hD.cubature.pos _)

theorem factor_pos (w : E d) : 0 < D.u w := by obtain ⟨⟨c, hc, h⟩, -⟩ := hD.factor; exact hc.trans_le (h w)

/-- there are finitely many retained sites -/
theorem finite_ret {a : ℝ} (ha : 0 < a) : (D.ret a).Finite := by
  obtain ⟨_, _⟩ := hD.isZLattice
  have hcl : IsClosed (D.𝓛 : Set (E d)) := AddSubgroup.isClosed_of_discreteTopology (U := D.𝓛.toAddSubgroup)
  have h1 (k : Fin N) : {l : D.𝓛 | (k, l) ∈ D.ret a}.Finite := by
    have h2 := Metric.finite_isBounded_inter_isClosed (s := (D.𝓛 : Set (E d))) ⟨‹DiscreteTopology D.𝓛›⟩
      (Metric.isBounded_closedBall (x := -D.wt (D.t a) k) (r := √d * |D.R a| / a)) hcl
    refine (h2.preimage (f := fun l : D.𝓛 => (l : E d)) Subtype.val_injective.injOn).subset fun l hl => ⟨?_, l.2⟩
    have h3 := D.norm_pos0_le hl
    rw [pos0, norm_smul, Real.norm_of_nonneg ha.le] at h3
    rwa [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add, add_comm, le_div_iff₀' ha]
  exact (Set.finite_iUnion fun k => (h1 k).image fun l => (k, l)).subset fun j hj => mem_iUnion.2 ⟨j.1, j.2, hj, rfl⟩

/-- the integral over the retained sites is a finite sum -/
theorem SR_eq_sum {a : ℝ} (ha : 0 < a) (X : Fin N × D.𝓛 → E d) (f : E d → ℝ) :
    D.SR a X f = ∑ j ∈ (hD.finite_ret ha).toFinset, D.mass a j * f (D.pos a X j) := by
  rw [SR, tsum_subtype (D.ret a) fun j => D.mass a j * f (D.pos a X j), tsum_eq_sum (s := (hD.finite_ret ha).toFinset)]
  · exact Finset.sum_congr rfl fun j hj => indicator_of_mem ((hD.finite_ret ha).mem_toFinset.1 hj) _
  · exact fun j hj => indicator_of_notMem (fun h => hj ((hD.finite_ret ha).mem_toFinset.2 h)) _
end OK

theorem OK.withB {B₀ : ℝ} (hD : D.OK) (hB : 0 < B₀) : (D.withB B₀).OK := { hD with B₀_pos := hB }
end Data

theorem Full.withB {B₀ : ℝ} (hF : Full D ϑ χ) (hB : 0 < B₀) : Full (D.withB B₀) ϑ χ := ⟨hF.ok.withB hB, hF.dim, hF.symϑ, hF.symχ⟩
end SGF.Arr
