module

public import SinkhornGradientFlow.Slow.Force

/-! # Proposition C.11: the equation for the last coordinate bounds `λ_R`, (ng:eq:R) (l. 17815–17827) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.SlowText.Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

/-- the three parts of the index set -/
theorem sum_parts (s : D.Selection) {M : Type*} [AddCommMonoid M] (f : Ix J e e' → M) :
    ∑ γ ∈ orders J e e' 1 48, f γ = ∑ γ ∈ s.idxR, f γ + (∑ γ ∈ s.idxA0, f γ + ∑ γ ∈ s.idxA1, f γ) := by
  classical
  have h1 : ∑ γ ∈ s.idxA, f γ = ∑ γ ∈ s.idxA0, f γ + ∑ γ ∈ s.idxA1, f γ := by
    refine (Finset.sum_filter_add_sum_filter_not s.idxA (fun α => Finsupp.degree α < 24) f).symm.trans (congrArg₂ (· + ·) ?_ ?_)
    · refine Finset.sum_congr (Finset.ext fun γ => ?_) fun _ _ => rfl
      rw [Finset.mem_filter, s.mem_idxA0]
    · refine Finset.sum_congr (Finset.ext fun γ => ?_) fun _ _ => rfl
      rw [Finset.mem_filter, s.mem_idxA1, not_lt]
  rw [← h1]
  refine (Finset.sum_filter_add_sum_filter_not (orders J e e' 1 48) (fun α => zPart α ∈ s.sel ∧ 1 ≤ hPart α) f).symm.trans (congrArg₂ (· + ·) ?_ ?_)
  · refine Finset.sum_congr (Finset.ext fun γ => ?_) fun _ _ => rfl
    rw [Finset.mem_filter, s.mem_idxR]
  · refine Finset.sum_congr (Finset.ext fun γ => ?_) fun _ _ => rfl
    rw [Finset.mem_filter, s.mem_idxA]

omit [NeZero J] in
/-- a combination with one argument replaced by another -/
theorem abs_split {A : Type*} (R B : Finset A) (l x y : A → ℝ) {F q : ℝ} (hF : |∑ γ ∈ R, l γ * x γ + ∑ γ ∈ B, l γ * x γ| ≤ F) (q0 : 0 ≤ q)
    (hR : ∀ γ ∈ R, |x γ - y γ| ≤ q) (hB : ∀ γ ∈ B, |x γ| ≤ q) :
    |∑ γ ∈ R, l γ * y γ| ≤ F + (√R.card * √(∑ γ ∈ R, l γ ^ 2) + √B.card * √(∑ γ ∈ B, l γ ^ 2)) * q := by
  have key : ∀ (I : Finset A) (z : A → ℝ), (∀ γ ∈ I, |z γ| ≤ q) → |∑ γ ∈ I, l γ * z γ| ≤ √I.card * √(∑ γ ∈ I, l γ ^ 2) * q := fun I z hz => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (sum_abs_le_card I l) q0))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun γ hγ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hz γ hγ) (abs_nonneg _)
  have a1 := key R (fun γ => x γ - y γ) hR
  have a2 := key B x hB
  have e : ∑ γ ∈ R, l γ * (x γ - y γ) = ∑ γ ∈ R, l γ * x γ - ∑ γ ∈ R, l γ * y γ := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun γ _ => mul_sub _ _ _
  rw [e] at a1
  rw [abs_le] at a1 a2 hF ⊢
  constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2, hF.1, hF.2]

/-- positions of a state and the points `(z_*, H)` in a common ball -/
theorem state_near {s : D.Selection} {cs : ℝ} (hcs : 0 < cs) (Ccut : ℝ) : ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ t ∈ Ioo 0 t₀, ∀ (Λ : D.Space) (Z : State s cs Ccut t Λ),
    1 ≤ EndText.cutL Ccut t ∧ ∀ᵐ w ∂Λ.P, ‖Z.X w‖ ≤ 4 * EndText.cutL Ccut t ∧ ‖Λ.pos Z.H w‖ ≤ 4 * EndText.cutL Ccut t ∧ ‖Z.X w - Λ.pos Z.H w‖ = ‖Z.zeta w‖ ∧ ‖Z.zeta w‖ ≤ 1 := by
  obtain ⟨t₀, t0, t1, h⟩ := state_ball (s := s) hcs Ccut
  refine ⟨t₀, t0, t1, fun t ht Λ Z => ?_⟩
  obtain ⟨L1, ball⟩ := h t ht Λ Z
  refine ⟨L1, ball.mono fun w hw => ?_⟩
  have e : ‖Z.X w - Λ.pos Z.H w‖ = ‖Z.zeta w‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    have h1 : blocks (Z.X w - Λ.pos Z.H w) = Z.zeta w := rfl
    have h2 : lastCoord (Z.X w - Λ.pos Z.H w) = 0 := sub_self (lastCoord (Z.X w))
    rw [norm_sq_eq, h1, h2]
    ring
  have h3 : ‖Λ.pos Z.H w‖ ≤ ‖Z.X w‖ + ‖Z.X w - Λ.pos Z.H w‖ := by
    have := norm_sub_le (Z.X w) (Z.X w - Λ.pos Z.H w)
    rwa [sub_sub_cancel] at this
  rw [e] at h3
  exact ⟨by linarith [hw.1], by linarith [hw.1, hw.2.1], e, hw.2.1⟩

section state

variable {s : D.Selection} {cs Ccut t : ℝ} {Λ : D.Space} (Z : State s cs Ccut t Λ)

theorem State.v_sq : Z.v ^ 2 = ∫ w, ‖Z.V w‖ ^ 2 ∂Λ.P := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem State.integrable_zeta_sq : Integrable (fun w => ‖Z.zeta w‖ ^ 2) Λ.P := by
  refine Integrable.of_bound (Z.aemeas_zeta.norm.pow_const 2).aestronglyMeasurable ((t ^ (17 / 4 : ℝ)) ^ 2) (Z.block.mono fun w hw => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hw 2

theorem State.integrable_V_sq {R : ℝ} (hR : ∀ᵐ w ∂Λ.P, ‖Z.V w‖ ≤ R) : Integrable (fun w => ‖Z.V w‖ ^ 2) Λ.P := by
  refine Integrable.of_bound (Z.measV.norm.pow_const 2).aestronglyMeasurable (R ^ 2) (hR.mono fun w hw => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hw 2

theorem Space.aemeas_col (Λ : D.Space) {H : Λ.Ω → ℝ} (hH : Measurable H) (α : Ix J e e') : AEMeasurable (Λ.col H α) Λ.P := by
  have h : Λ.col H α = fun w => hPart α * monomialAt (zPart α) (D.site (Λ.lab w).1) * H w ^ (hPart α - 1) := rfl
  rw [h]
  exact ((Λ.aemeas_site fun ij => monomialAt (zPart α) (D.site ij)).const_mul _).mul (hH.pow_const _).aemeasurable

theorem Space.aemeas_colMap (Λ : D.Space) {H : Λ.Ω → ℝ} (hH : Measurable H) (b : s.idxR → ℝ) : AEMeasurable (Λ.colMap s H b) Λ.P := by
  have h : Λ.colMap s H b = fun w => ∑ γ, b γ * Λ.col H γ w := rfl
  rw [h]
  exact Finset.aemeasurable_fun_sum _ fun γ _ => (Λ.aemeas_col hH _).const_mul _

end state

/-- the last coordinate of the gradient of a basis function at a site -/
theorem lastCoord_gradient_bas (s : D.Selection) (γ : Ix J e e') (ij : Fin D.S.n × Fin D.S'.n) (H : ℝ) :
    lastCoord (gradient (s.bas γ) (D.at' ij H)) = deriv (fun y => s.bas γ (D.at' ij y)) H := by
  set u : Jt J e e' := joint 0 0 1 with hu
  have h1 : ∀ y : ℝ, D.at' ij y = D.at' ij 0 + y • u := fun y => by
    ext i
    rcases i with (i | i) | i
    · change D.S.x ij.1 i = D.S.x ij.1 i + y * 0
      ring
    · change D.S'.x ij.2 i = D.S'.x ij.2 i + y * 0
      ring
    · change y = 0 + y * 1
      ring
  have h2 : HasDerivAt (fun y : ℝ => D.at' ij y) u H := by
    rw [show (fun y : ℝ => D.at' ij y) = _ from funext h1]
    simpa using ((hasDerivAt_id H).smul_const u).const_add (D.at' ij 0)
  have h3 := ((s.contDiff_bas γ (n := 1)).differentiable one_ne_zero (D.at' ij H)).hasGradientAt.hasFDerivAt.comp_hasDerivAt H h2
  have h4 : ⟪gradient (s.bas γ) (D.at' ij H), u⟫ = lastCoord (gradient (s.bas γ) (D.at' ij H)) := by
    have hb : blocks u = 0 := by
      ext i
      rcases i with i | i <;> rfl
    rw [inner_eq, hb, inner_zero_right, zero_add]
    exact mul_one _
  rw [InnerProductSpace.toDual_apply_apply, h4] at h3
  exact h3.deriv.symm

theorem lastCoord_gradient_bas_A (s : D.Selection) {γ : Ix J e e'} (hγ : γ ∈ s.idxA) (ij H) : lastCoord (gradient (s.bas γ) (D.at' ij H)) = 0 := by
  rw [lastCoord_gradient_bas]
  exact ((a_entries s).1 γ hγ).2.1 ij H

theorem bas_eq_of_sel (s : D.Selection) {γ : Ix J e e'} (h : zPart γ ∈ s.sel) : s.bas γ = monomialAt γ := funext fun x => s.bas_of_mem h x

theorem lastCoord_gradient_bas_A0 (s : D.Selection) {γ : Ix J e e'} (hγ : γ ∈ s.idxA0) (x : Jt J e e') : lastCoord (gradient (s.bas γ) x) = 0 := by
  have h := s.idxA0_spec (s.mem_idxA0.1 hγ).1 (s.mem_idxA0.1 hγ).2
  rw [bas_eq_of_sel s h.2.1, lastCoord_gradient_monomialAt, dLast, h.1]
  simp

theorem lastCoord_gradient_bas_R (s : D.Selection) {γ : Ix J e e'} (hγ : γ ∈ s.idxR) (x : Jt J e e') : lastCoord (gradient (s.bas γ) x) = dLast γ x := by
  rw [bas_eq_of_sel s (s.mem_idxR.1 hγ).2.1, lastCoord_gradient_monomialAt]

variable (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs)

include hcs

/-- the combination of the columns with the coefficients `λ_R` on almost every label -/
theorem columns_lam (Ccut : ℝ) : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (Z : State s cs Ccut t Λ), ∀ᵐ w ∂Λ.P,
    |Λ.colMap s Z.H (fun γ => Z.lam γ) w| ≤ t ^ 48 * ‖Z.V w‖ + cP Ccut t C * (Z.ln s.idxR + Z.ln s.idxA1) * ‖Z.zeta w‖ + t ^ 48 * cP Ccut t C := by
  obtain ⟨C₁, t₁, t10, h1⟩ := force_bound s hcs Ccut
  obtain ⟨t₂, t20, t21, h2⟩ := state_near (s := s) hcs.1 Ccut
  obtain ⟨C₂, C₂1, N, hN⟩ := bas_bounds s (orders J e e' 1 48)
  obtain ⟨C, -, hC⟩ : Pl Ccut fun t => |cP Ccut t C₁| + (√s.idxR.card + √s.idxA1.card) * (C₂ * (4 * EndText.cutL Ccut t) ^ N) := by
    refine Pl.add ((Pl.self C₁).mono fun t _ => (abs_abs _).le) ?_
    pl
  refine ⟨C, min t₁ t₂, lt_min t10 t20, fun t ht ht₁ Λ Z => ?_⟩
  obtain ⟨L1, ball⟩ := h2 t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩ Λ Z
  have hL : 0 ≤ EndText.cutL Ccut t := by linarith
  have hc := (le_abs_self _).trans (hC t hL)
  have p := (pow_pos ht.1 48).le
  have Q0 : 0 ≤ C₂ * (4 * EndText.cutL Ccut t) ^ N := mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
  have memR : ∀ γ ∈ s.idxR, γ ∈ orders J e e' 1 48 := fun γ hγ => (s.mem_idxR.1 hγ).1
  have memA : ∀ γ ∈ s.idxA1, γ ∈ orders J e e' 1 48 := fun γ hγ => (s.mem_idxA.1 (s.mem_idxA1.1 hγ).1).1
  filter_upwards [h1 t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩ ht₁ Λ Z, ball] with w hw hb
  have bd : ∀ γ ∈ orders J e e' 1 48, |lastCoord (gradient (s.bas γ) (Z.X w)) - lastCoord (gradient (s.bas γ) (Λ.pos Z.H w))| ≤ C₂ * (4 * EndText.cutL Ccut t) ^ N * ‖Z.zeta w‖ := fun γ hγ => by
    rw [← lastCoord_sub, ← hb.2.2.1]
    exact (abs_lastCoord_le _).trans ((hN γ hγ).gradLip _ (by linarith) _ _ hb.1 hb.2.1)
  have hlast := (abs_lastCoord_le _).trans hw
  rw [lastCoord_add, D.lastCoord_gradient_J0 ⟨ht.1, ht₁⟩, zero_add, sum_parts s, lastCoord_add, lastCoord_add, lastCoord_sum, lastCoord_sum, lastCoord_sum,
    Finset.sum_eq_zero (s := s.idxA0) fun γ hγ => by rw [lastCoord_smul, lastCoord_gradient_bas_A0 s hγ, mul_zero], zero_add] at hlast
  simp only [lastCoord_smul] at hlast
  have h3 := abs_split s.idxR s.idxA1 Z.lam _ (fun γ => lastCoord (gradient (s.bas γ) (Λ.pos Z.H w))) hlast (mul_nonneg Q0 (norm_nonneg (Z.zeta w))) (fun γ hγ => bd γ (memR γ hγ)) fun γ hγ => by
    have := bd γ (memA γ hγ)
    rwa [Space.pos, lastCoord_gradient_bas_A s (s.mem_idxA1.1 hγ).1, sub_zero] at this
  have eR : Λ.colMap s Z.H (fun γ => Z.lam γ) w = ∑ γ ∈ s.idxR, Z.lam γ * lastCoord (gradient (s.bas γ) (Λ.pos Z.H w)) := by
    refine (Finset.sum_coe_sort s.idxR fun γ => Z.lam γ * dLast γ (Λ.pos Z.H w)).trans (Finset.sum_congr rfl fun γ hγ => ?_)
    rw [lastCoord_gradient_bas_R s hγ]
  rw [eR]
  refine h3.trans ?_
  change _ + (√s.idxR.card * Z.ln s.idxR + √s.idxA1.card * Z.ln s.idxA1) * _ ≤ _
  have l1 := Z.ln_nonneg s.idxR
  have l2 := Z.ln_nonneg s.idxA1
  have z0 := norm_nonneg (Z.zeta w)
  have r1 := Real.sqrt_nonneg (s.idxR.card : ℝ)
  have r2 := Real.sqrt_nonneg (s.idxA1.card : ℝ)
  have c1 : cP Ccut t C₁ ≤ cP Ccut t C := (le_abs_self _).trans ((le_add_of_nonneg_right (mul_nonneg (add_nonneg r1 r2) Q0)).trans hc)
  have c2 : (√s.idxR.card + √s.idxA1.card) * (C₂ * (4 * EndText.cutL Ccut t) ^ N) ≤ cP Ccut t C := (le_add_of_nonneg_left (abs_nonneg _)).trans hc
  have c3 : √s.idxR.card * (C₂ * (4 * EndText.cutL Ccut t) ^ N) ≤ cP Ccut t C := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right r2) Q0).trans c2
  have c4 : √s.idxA1.card * (C₂ * (4 * EndText.cutL Ccut t) ^ N) ≤ cP Ccut t C := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left r1) Q0).trans c2
  have k1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c3 l1) z0
  have k2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c4 l2) z0
  have k3 := mul_le_mul_of_nonneg_left c1 p
  linarith

/-- **l. 17815–17827, (ng:eq:R)** -/
theorem lambda_R (Ccut K₀ : ℝ) : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (Z : State s cs Ccut t Λ),
    Z.en ≤ K₀ → Z.ln s.idxR ≤ cP Ccut t C * (t ^ 48 * (1 + Z.v) + Z.ln s.idxA1 * Z.a) := by
  obtain ⟨C₁, t₁, t10, h1⟩ := columns_lam s hcs Ccut
  obtain ⟨t₂, t20, t21, h2⟩ := state_near (s := s) hcs.1 Ccut
  obtain ⟨t₃, t30, h3⟩ := velocity_bounded s hcs Ccut
  obtain ⟨_, C₄, t₄, _, t40, h4⟩ := rough s hcs Ccut K₀
  set k := √(3 / cs) with hk
  obtain ⟨t₅, t50, h5⟩ := Pl.small_nat (Ccut := Ccut) (f := fun t => k * cP Ccut t C₁ * C₄) (by pl) (n := 8) (by norm_num) (K := 1 / 2) (by norm_num)
  obtain ⟨C, -, hC⟩ : Pl Ccut fun t => 2 * k * (1 + |cP Ccut t C₁|) := by
    refine Pl.mul (by pl) (Pl.add (by pl) ((Pl.self C₁).mono fun t _ => (abs_abs _).le))
  refine ⟨C, min (min t₁ t₂) (min t₃ (min t₄ t₅)), lt_min (lt_min t10 t20) (lt_min t30 (lt_min t40 t50)), fun t ht ht₁ Λ Z hen => ?_⟩
  have g1 := ht.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have g2 := ht.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have g3 := ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have g4 := ht.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have g5 := ht.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨L1, -⟩ := h2 t ⟨ht.1, g2⟩ Λ Z
  have hL : 0 ≤ EndText.cutL Ccut t := by linarith
  have t0 := ht.1.le
  have p := (pow_pos ht.1 48).le
  obtain ⟨R, hR⟩ := h3 t ⟨ht.1, g3⟩ ht₁ Λ Z
  have ha := ((h4 t ⟨ht.1, g4⟩ ht₁ Λ Z).2.2 hen).1
  have l1 := Z.ln_nonneg s.idxR
  have l2 := Z.ln_nonneg s.idxA1
  have v0 := Z.v_nonneg
  have a0 := Z.a_nonneg
  have k0 : 0 ≤ k := Real.sqrt_nonneg _
  set q := |cP Ccut t C₁| with hq
  have q0 : 0 ≤ q := abs_nonneg _
  have sm : k * q * Z.a ≤ 1 / 2 := by
    have e1 : t ^ (17 / 2 : ℝ) ≤ t ^ 8 := by
      rw [← Real.rpow_natCast t 8]
      exact Real.rpow_le_rpow_of_exponent_ge ht.1 (g2.trans_le t21).le (by norm_num)
    have e2 : Z.a ≤ |C₄| * t ^ 8 := ha.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg t0 _)).trans (mul_le_mul_of_nonneg_left e1 (abs_nonneg _)))
    have e3 := h5 t ⟨ht.1, g5⟩ hL
    rw [abs_mul, abs_mul, abs_of_nonneg k0] at e3
    calc _ ≤ k * q * (|C₄| * t ^ 8) := mul_le_mul_of_nonneg_left e2 (mul_nonneg k0 q0)
      _ = k * q * |C₄| * t ^ 8 := by ring
      _ ≤ _ := e3
  have m := sq_integral_three (h := Λ.colMap s Z.H fun γ => Z.lam γ) (f := fun w => ‖Z.V w‖) (g := fun w => ‖Z.zeta w‖) (A := t ^ 48) (B := q * (Z.ln s.idxR + Z.ln s.idxA1)) (K := t ^ 48 * q)
    (Λ.aemeas_colMap Z.measH _).aestronglyMeasurable (Z.integrable_V_sq hR) Z.integrable_zeta_sq p (mul_nonneg q0 (add_nonneg l1 l2)) (mul_nonneg p q0) v0 a0 Z.v_sq.symm Z.a_sq.symm
    ((h1 t ⟨ht.1, g1⟩ ht₁ Λ Z).mono fun w hw => hw.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (add_nonneg l1 l2)) (norm_nonneg _)))
      (mul_le_mul_of_nonneg_left (le_abs_self _) p)))
  have gr := (Z.last.gram fun γ => Z.lam γ).trans m.2
  rw [Finset.sum_coe_sort s.idxR fun γ => Z.lam γ ^ 2, ← Z.ln_sq] at gr
  set T := t ^ 48 * Z.v + q * (Z.ln s.idxR + Z.ln s.idxA1) * Z.a + t ^ 48 * q with hT
  have T0 : 0 ≤ T := by positivity
  have h6 : Z.ln s.idxR ≤ k * T := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (mul_nonneg k0 T0))
    rw [mul_pow, hk, Real.sq_sqrt (div_nonneg (by norm_num) hcs.1.le), div_mul_eq_mul_div, le_div_iff₀ hcs.1]
    linarith
  have h7 : Z.ln s.idxR ≤ 2 * (k * (t ^ 48 * Z.v + q * Z.ln s.idxA1 * Z.a + t ^ 48 * q)) := by
    refine absorb l1 sm (h6.trans (le_of_eq ?_))
    rw [hT]; ring
  have hc := (le_abs_self _).trans (hC t hL)
  refine h7.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity)))
  have n1 : 0 ≤ k * (t ^ 48 * Z.v) * q := by positivity
  have n2 : 0 ≤ k * (Z.ln s.idxA1 * Z.a) := by positivity
  have n3 : 0 ≤ k * t ^ 48 := by positivity
  linarith

end SGF.SlowText.Data
