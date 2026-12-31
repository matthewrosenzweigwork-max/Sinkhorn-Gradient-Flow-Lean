module

public import SinkhornGradientFlow.Slow.StateBasic
public import SinkhornGradientFlow.Slow.PolyBounds
public import SinkhornGradientFlow.Slow.Energy
public import SinkhornGradientFlow.Slow.HessBounds

/-! # Proposition C.11: the moments of a state in the new basis, and the quadratic part of `J₀` (l. 17798–17807) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.SlowText

theorem rpow_sq {t : ℝ} (ht : 0 ≤ t) {a : ℝ} {n : ℕ} (h : a * 2 = n) : (t ^ a) ^ 2 = t ^ n := by
  rw [← Real.rpow_natCast (t ^ a) 2, ← Real.rpow_mul ht, Nat.cast_two, h, Real.rpow_natCast]

theorem le_of_sq_le_mul {x K t a : ℝ} {n : ℕ} (ht : 0 ≤ t) (hK : 0 ≤ K) (h : a * 2 = n) (hx : x ^ 2 ≤ K * t ^ n) : |x| ≤ √K * t ^ a := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg ht _))
  rwa [mul_pow, Real.sq_sqrt hK, rpow_sq ht h]

theorem integral_sum_sub {Ω A : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (I : Finset A) (c d : A → ℝ) {f : A → Ω → ℝ} (hf : ∀ α, Integrable (f α) P) :
    ∫ w, ∑ α ∈ I, c α * (f α w - d α) ∂P = ∑ α ∈ I, c α * (∫ w, f α w ∂P - d α) := by
  have i : ∀ α, Integrable (fun w => f α w - d α) P := fun α => (hf α).sub (integrable_const _)
  rw [integral_finsetSum _ fun α _ => (i α).const_mul _]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [integral_const_mul, integral_sub (hf α) (integrable_const _)]
  simp

variable {J e e' : ℕ} [NeZero J]

namespace Data

variable {D : Data J e e'}

/-- `Σ_{γ ∈ I} t^{|γ|-1} b_γ²` -/
@[expose] def wsq (t : ℝ) (I : Finset (Ix J e e')) (b : Ix J e e' → ℝ) : ℝ := ∑ γ ∈ I, t ^ (Finsupp.degree γ - 1) * b γ ^ 2

/-- the quadratic form of `K` on the entries in `I` -/
@[expose] def qf (I : Finset (Ix J e e')) (K : Ix J e e' → Ix J e e' → ℝ) (b : Ix J e e' → ℝ) : ℝ := ∑ γ ∈ I, ∑ γ' ∈ I, b γ * K γ γ' * b γ'

omit [NeZero J] in
theorem wsq_nonneg {t : ℝ} (ht : 0 ≤ t) (I : Finset (Ix J e e')) (b : Ix J e e' → ℝ) : 0 ≤ wsq t I b := Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg ht _) (sq_nonneg _)

/-- polynomials are integrable for the law of `(z_*, G)` -/
theorem integrable_star_eval (p : MvPolynomial (Bx J e e' ⊕ Unit) ℝ) : Integrable (fun x : Jt J e e' => MvPolynomial.eval (fun i => x i) p) D.star := by
  obtain ⟨M, hM⟩ := D.moments_bounded p.support
  have ht : D.t₁ / 2 ∈ Ioo 0 D.t₁ := ⟨half_pos D.time_pos, half_lt_self D.time_pos⟩
  simp only [MvPolynomial.eval_eq']
  exact integrable_finsetSum _ fun α hα => (hM _ ht α hα).1.const_mul _

section state

variable {s : D.Selection} {cs Ccut t : ℝ} {Λ : D.Space} (Z : State s cs Ccut t Λ)

theorem State.bounded : ∃ R, ∀ᵐ w ∂Λ.P, ‖Z.X w‖ ≤ R := by
  refine ⟨D.Kz + t ^ (17 / 4 : ℝ) + 2 * D.L Ccut t, ?_⟩
  filter_upwards [Z.block, Z.last.sup] with w h1 h2
  have e : blocks (Z.X w) = D.site (Λ.lab w).1 + (blocks (Z.X w) - D.site (Λ.lab w).1) := by rw [add_sub_cancel]
  refine (norm_le_blocks_add _).trans (add_le_add ?_ h2)
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (norm_site_le _) h1)

theorem State.integrable_comp {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] {f : Jt J e e' → F} (hf : Continuous f) : Integrable (fun w => f (Z.X w)) Λ.P := by
  obtain ⟨R, hR⟩ := Z.bounded
  exact integrable_comp_bounded hf Z.measX hR

/-- the moments through the differences of the basis functions -/
theorem State.dRaw_eq : ∀ α ∈ orders J e e' 1 48, Λ.dRaw Z.X α = ∑ γ ∈ orders J e e' 1 48, s.chg α γ * Z.del γ := fun α hα => by
  have ib : ∀ γ, Integrable (s.bas γ) D.star := fun γ => by
    obtain ⟨p, hp⟩ := s.bas_poly γ
    rw [hp]
    exact integrable_star_eval p
  have h := (basis_change s).1 α hα
  have e1 : ∫ w, monomialAt α (Z.X w) ∂Λ.P - monomialAt α (0 : Jt J e e') = ∑ γ ∈ orders J e e' 1 48, s.chg α γ * (∫ w, s.bas γ (Z.X w) ∂Λ.P - s.bas γ 0) := by
    calc _ = ∫ w, (monomialAt α (Z.X w) - monomialAt α (0 : Jt J e e')) ∂Λ.P := by
          rw [integral_sub (Z.integrable_comp (continuous_monomialAt α)) (integrable_const _)]; simp
      _ = ∫ w, ∑ γ ∈ orders J e e' 1 48, s.chg α γ * (s.bas γ (Z.X w) - s.bas γ 0) ∂Λ.P := by simp only [h]
      _ = _ := integral_sum_sub _ _ _ fun γ => Z.integrable_comp (s.contDiff_bas γ (n := 0)).continuous
  have im : Integrable (monomialAt α : Jt J e e' → ℝ) D.star := by
    rw [monomialAt_eq_eval]
    exact integrable_star_eval _
  have e2 : ∫ x, monomialAt α x ∂D.star - monomialAt α (0 : Jt J e e') = ∑ γ ∈ orders J e e' 1 48, s.chg α γ * (∫ x, s.bas γ x ∂D.star - s.bas γ 0) := by
    calc _ = ∫ x, (monomialAt α x - monomialAt α (0 : Jt J e e')) ∂D.star := by
          rw [integral_sub im (integrable_const _)]; simp
      _ = ∫ x, ∑ γ ∈ orders J e e' 1 48, s.chg α γ * (s.bas γ x - s.bas γ 0) ∂D.star := by simp only [h]
      _ = _ := integral_sum_sub _ _ _ ib
  have e3 : Λ.dRaw Z.X α = (∫ w, monomialAt α (Z.X w) ∂Λ.P - monomialAt α (0 : Jt J e e')) - (∫ x, monomialAt α x ∂D.star - monomialAt α (0 : Jt J e e')) := by
    rw [Space.dRaw, rawMoment]; ring
  rw [e3, e1, e2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun γ _ => by rw [State.del]; ring

/-- the part of the energy from `J₀` -/
@[expose] def State.kin : ℝ := ∫ w, (D.J0 Z.ε t (Z.X w) - D.J0 Z.ε t (D.at' (Λ.lab w).1 0)) ∂Λ.P

theorem State.en_eq (ht : 0 < t) : t ^ 48 * (Z.en - Z.Q) = Z.kin + D.calB t (Λ.dRaw Z.X) := by
  rw [State.en, State.Q, Space.energy, State.kin, mul_sub, ← mul_assoc, mul_inv_cancel₀ (pow_pos ht 48).ne', one_mul]
  ring

theorem State.a_sq : Z.a ^ 2 = ∫ w, ‖Z.zeta w‖ ^ 2 ∂Λ.P := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem State.dn_sq (ht : 0 ≤ t) (I : Finset (Ix J e e')) : Z.dn I ^ 2 = wsq t I Z.del :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg ht _) (sq_nonneg _))

theorem State.ln_sq (I : Finset (Ix J e e')) : Z.ln I ^ 2 = ∑ γ ∈ I, Z.lam γ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem State.a_nonneg : 0 ≤ Z.a := Real.sqrt_nonneg _
theorem State.v_nonneg : 0 ≤ Z.v := Real.sqrt_nonneg _
theorem State.dn_nonneg (I : Finset (Ix J e e')) : 0 ≤ Z.dn I := Real.sqrt_nonneg _
theorem State.ln_nonneg (I : Finset (Ix J e e')) : 0 ≤ Z.ln I := Real.sqrt_nonneg _

theorem Space.aemeas_site {F : Type*} [MeasurableSpace F] (Λ : D.Space) (f : Fin D.S.n × Fin D.S'.n → F) : AEMeasurable (fun w => f (Λ.lab w).1) Λ.P :=
  ((measurable_of_countable f).comp measurable_fst).comp_aemeasurable Λ.law.aemeasurable

theorem State.aemeas_zeta : AEMeasurable Z.zeta Λ.P := Z.measZeta.aemeasurable.sub (Λ.aemeas_site D.site)

end state

/-- `J₀` near a site is comparable to `t^31 |ζ|²` -/
theorem J0_quadratic : ∃ r₀ c C t₀ : ℝ, 0 < r₀ ∧ 0 < c ∧ 0 ≤ C ∧ 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ ε : Coeff, ε.1 = t⁻¹ → ∀ ij, ∀ x : Jt J e e', ‖blocks x - D.site ij‖ ≤ r₀ →
    c * t ^ 31 * ‖blocks x - D.site ij‖ ^ 2 ≤ D.J0 ε t x - D.J0 ε t (D.at' ij 0) ∧ D.J0 ε t x - D.J0 ε t (D.at' ij 0) ≤ C * t ^ 31 * ‖blocks x - D.site ij‖ ^ 2 := by
  obtain ⟨r₀, c, C, t₀, r0, c0, t0, h⟩ := old_J (D := D)
  refine ⟨r₀, c / 2, max C 0, t₀, r0, half_pos c0, le_max_right _ _, t0, fun t ht ht₁ ε hε ij x hx => ?_⟩
  have sm := D.contDiff_J0 ⟨ht.1, ht₁⟩ ε
  obtain ⟨h1, h2⟩ := h t ht ht₁ ε hε ij
  set y₀ := D.at' ij (lastCoord x) with hy₀
  set u := x - y₀ with hu
  have ub : blocks u = blocks x - D.site ij := rfl
  have uL : lastCoord u = 0 := sub_self (lastCoord x)
  -- `J₀` does not depend on the last coordinate
  have e0 : D.J0 ε t y₀ = D.J0 ε t (D.at' ij 0) := rfl
  have d1 : ∀ r : ℝ, HasDerivAt (fun r : ℝ => D.J0 ε t (y₀ + r • u) - D.J0 ε t y₀) (fderiv ℝ (D.J0 ε t) (y₀ + r • u) u) r := fun r => by
    have l : HasDerivAt (fun r : ℝ => y₀ + r • u) u r := by simpa using ((hasDerivAt_id r).smul_const u).const_add y₀
    exact ((sm.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r l).sub_const _
  have d2 : ∀ r : ℝ, HasDerivAt (fun r : ℝ => fderiv ℝ (D.J0 ε t) (y₀ + r • u) u) (iteratedFDeriv ℝ 2 (D.J0 ε t) (y₀ + r • u) ![u, u]) r := fun r => by
    have l : HasDerivAt (fun r : ℝ => y₀ + r • u) u r := by simpa using ((hasDerivAt_id r).smul_const u).const_add y₀
    have sm' : ContDiff ℝ 1 (fderiv ℝ (D.J0 ε t)) := sm.fderiv_right (m := 1) (by simp)
    have := ((sm'.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r l).clm_apply (hasDerivAt_const r u)
    rw [iteratedFDeriv_two_apply]
    simpa using this
  have ball : ∀ r ∈ Icc (0 : ℝ) 1, ‖blocks (y₀ + r • u) - D.site ij‖ ≤ r₀ := fun r hr => by
    have : blocks (y₀ + r • u) - D.site ij = r • blocks u := by
      rw [blocks_add, blocks_smul]
      exact add_sub_cancel_left _ _
    rw [this, norm_smul, Real.norm_of_nonneg hr.1, ub]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans hx
  have g0 : fderiv ℝ (D.J0 ε t) (y₀ + (0 : ℝ) • u) u = 0 := by
    rw [zero_smul, add_zero, (sm.differentiable (by simp) y₀).hasGradientAt.hasFDerivAt.fderiv, h1 (lastCoord x), map_zero]; rfl
  have f0 : D.J0 ε t (y₀ + (0 : ℝ) • u) - D.J0 ε t y₀ = 0 := by rw [zero_smul, add_zero, sub_self]
  have lo := taylor_lower d1 d2 f0 g0 (A := c * t ^ 31 * ‖blocks u‖ ^ 2) fun r hr => ((h2 _ (ball r hr)).2.2.1 u).1
  have up := taylor_upper d1 d2 f0 g0 (A := C * t ^ 31 * ‖blocks u‖ ^ 2) fun r hr => ((h2 _ (ball r hr)).2.2.1 u).2.1
  have e1 : y₀ + (1 : ℝ) • u = x := by rw [one_smul, hu, add_sub_cancel]
  rw [e1, e0, ub] at lo up
  have p : 0 ≤ t ^ 31 * ‖blocks x - D.site ij‖ ^ 2 := mul_nonneg (pow_nonneg ht.1.le _) (sq_nonneg _)
  refine ⟨by linarith, up.trans ?_⟩
  have : C ≤ max C 0 := le_max_left _ _
  have h0 : 0 ≤ max C 0 := le_max_right _ _
  nlinarith

end Data

end SGF.SlowText
