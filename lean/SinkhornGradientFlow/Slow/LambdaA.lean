module

public import SinkhornGradientFlow.Slow.LambdaR

/-! # Proposition C.11: the equation for the block variables bounds `λ_{A_0}`, (ng:eq:A0) (l. 17828–17847) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.SlowText.Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

/-- the gradient of an entry of `A₀` does not depend on `H` -/
theorem gradient_bas_A0 (s : D.Selection) {γ : Ix J e e'} (hγ : γ ∈ s.idxA0) (ij : Fin D.S.n × Fin D.S'.n) (H : ℝ) :
    gradient (s.bas γ) (D.at' ij H) = gradient (s.bas γ) (D.at' ij 0) := by
  have h := s.idxA0_spec (s.mem_idxA0.1 hγ).1 (s.mem_idxA0.1 hγ).2
  have eb : ∀ x y : Jt J e e', blocks x = blocks y → s.bas γ x = s.bas γ y := fun x y hxy => by
    rw [bas_eq_of_sel s h.2.1, monomialAt_eq, monomialAt_eq, hxy, h.1, pow_zero, pow_zero]
  set u : Jt J e e' := D.at' ij H - D.at' ij 0 with hu
  have hb : blocks u = 0 := sub_self (D.site ij)
  have tr : ∀ x, s.bas γ x = s.bas γ (x + u) := fun x => eb _ _ (by rw [blocks_add, hb, add_zero])
  have d := ((s.contDiff_bas γ (n := 1)).differentiable one_ne_zero)
  have h3 : D.at' ij 0 + u = D.at' ij H := by rw [hu, add_sub_cancel]
  have h2 : HasGradientAt (fun x => s.bas γ (x + u)) (gradient (s.bas γ) (D.at' ij 0 + u)) (D.at' ij 0) := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := (d (D.at' ij 0 + u)).hasGradientAt.hasFDerivAt.comp (D.at' ij 0) ((hasFDerivAt_id (D.at' ij 0)).add_const u)
    rw [ContinuousLinearMap.comp_id] at h1
    exact h1
  rw [← funext tr] at h2
  rw [← h3]
  exact h2.gradient.symm

/-- `t^s` is small -/
theorem rpow_small {s : ℝ} (hs : 0 < s) {K : ℝ} (hK : 0 < K) : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t ^ s ≤ K := by
  have l : Tendsto (fun t : ℝ => t ^ s) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const (0 : ℝ) s (.inr hs.le)).tendsto
    rw [Real.zero_rpow hs.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t₂, h0, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (l.eventually_le_const hK)
  exact ⟨t₂, h0, fun t ht => h1 ht⟩

/-- the gradient of `J₀` along a state -/
theorem state_J0 (s : D.Selection) (cs Ccut : ℝ) : ∃ c C t₀ : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (Z : State s cs Ccut t Λ), ∀ᵐ w ∂Λ.P,
    c * t ^ 31 * ‖Z.zeta w‖ ^ 2 ≤ ⟪blocks (gradient (D.J0 Z.ε t) (Z.X w)), Z.zeta w⟫ ∧ ‖gradient (D.J0 Z.ε t) (Z.X w)‖ ≤ C * t ^ 31 * ‖Z.zeta w‖ := by
  obtain ⟨r₀, c, C, t₀, r0, c0, t0, h⟩ := old_J (D := D)
  obtain ⟨t₂, t20, h2⟩ := rpow_small (s := 17 / 4) (by norm_num) r0
  refine ⟨c, max C 0, min t₀ t₂, c0, le_max_right _ _, lt_min t0 t20, fun t ht ht₁ Λ Z => Z.block.mono fun w hw => ?_⟩
  obtain ⟨-, -, -, h3, h4⟩ := (h t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩ ht₁ Z.ε Z.coeff (Λ.lab w).1).2 (Z.X w) (hw.trans (h2 t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩))
  exact ⟨h3, h4.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht.1.le _)) (norm_nonneg _))⟩

omit [NeZero J] in
/-- a combination of vectors, with one part at another point -/
theorem norm_split {A : Type*} (R B B' : Finset A) (l : A → ℝ) (x y : A → Jt J e e') (F j : Jt J e e') {q M : ℝ} (hF : F = j + (∑ γ ∈ R, l γ • x γ + (∑ γ ∈ B, l γ • x γ + ∑ γ ∈ B', l γ • x γ)))
    (q0 : 0 ≤ q) (M0 : 0 ≤ M) (hB : ∀ γ ∈ B, ‖x γ - y γ‖ ≤ q) (hR : ∀ γ ∈ R, ‖x γ‖ ≤ M) (hB' : ∀ γ ∈ B', ‖x γ‖ ≤ M) :
    ‖∑ γ ∈ B, l γ • y γ‖ ≤ ‖F‖ + ‖j‖ + √B.card * √(∑ γ ∈ B, l γ ^ 2) * q + (√R.card * √(∑ γ ∈ R, l γ ^ 2) * M + √B'.card * √(∑ γ ∈ B', l γ ^ 2) * M) := by
  have key : ∀ (I : Finset A) (z : A → Jt J e e') (p : ℝ), 0 ≤ p → (∀ γ ∈ I, ‖z γ‖ ≤ p) → ‖∑ γ ∈ I, l γ • z γ‖ ≤ √I.card * √(∑ γ ∈ I, l γ ^ 2) * p := fun I z p p0 hz => by
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (sum_abs_le_card I l) p0))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun γ hγ => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hz γ hγ) (abs_nonneg _)
  have a1 := key B (fun γ => x γ - y γ) q q0 hB
  have a2 := key R x M M0 hR
  have a3 := key B' x M M0 hB'
  have ex : ∑ γ ∈ B, l γ • y γ = F - j - ∑ γ ∈ B, l γ • (x γ - y γ) - (∑ γ ∈ R, l γ • x γ + ∑ γ ∈ B', l γ • x γ) := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [hF]; abel
  rw [ex]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) a1)) ((norm_add_le _ _).trans (add_le_add a2 a3)))

theorem State.ln_def {s : D.Selection} {cs Ccut t : ℝ} {Λ : D.Space} (Z : State s cs Ccut t Λ) (I : Finset (Ix J e e')) : Z.ln I = √(∑ γ ∈ I, Z.lam γ ^ 2) := rfl

theorem grads_algebra {lA lR l1 rA rR r1 Q c C₃ P z V T T' n j : ℝ} (hA : 0 ≤ lA) (hR : 0 ≤ lR) (h1 : 0 ≤ l1) (rA0 : 0 ≤ rA) (rR0 : 0 ≤ rR) (r10 : 0 ≤ r1) (Q0 : 0 ≤ Q) (C0 : 0 ≤ C₃) (z0 : 0 ≤ z)
    (p : 0 ≤ T) (p' : 0 ≤ T') (hn : n ≤ T * (V + c)) (hj : j ≤ C₃ * T' * z) (hc : |c| + C₃ + (rR + rA + r1) * Q ≤ P) :
    n + j + rA * lA * (Q * z) + (rR * lR * Q + r1 * l1 * Q) ≤ T * V + P * (T' + lA) * z + P * (T + lR + l1) := by
  have m1 := mul_nonneg rR0 Q0
  have m2 := mul_nonneg rA0 Q0
  have m3 := mul_nonneg r10 Q0
  have q0 := abs_nonneg c
  have q1 := le_abs_self c
  have hc' : |c| + C₃ + (rR * Q + rA * Q + r1 * Q) ≤ P := by rwa [← add_mul, ← add_mul]
  have k1 := mul_le_mul_of_nonneg_left (show c ≤ P by linarith) p
  have k2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show C₃ ≤ P by linarith) p') z0
  have k3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show rA * Q ≤ P by linarith) hA) z0
  have k4 := mul_le_mul_of_nonneg_right (show rR * Q ≤ P by linarith) hR
  have k5 := mul_le_mul_of_nonneg_right (show r1 * Q ≤ P by linarith) h1
  linarith

omit [NeZero J] in
/-- the bound for one part of a force of size `T (V + c)` -/
theorem part_le {A : Type*} (R B B' : Finset A) (l : A → ℝ) (x y : A → Jt J e e') (j : Jt J e e') {Q c C₃ P z v T T' : ℝ} (Q0 : 0 ≤ Q) (C0 : 0 ≤ C₃) (z0 : 0 ≤ z) (p : 0 ≤ T) (p' : 0 ≤ T')
    (hn : ‖j + (∑ γ ∈ R, l γ • x γ + (∑ γ ∈ B, l γ • x γ + ∑ γ ∈ B', l γ • x γ))‖ ≤ T * (v + c)) (hj : ‖j‖ ≤ C₃ * T' * z) (hc : |c| + C₃ + (√R.card + √B.card + √B'.card) * Q ≤ P)
    (hB : ∀ γ ∈ B, ‖x γ - y γ‖ ≤ Q * z) (hR : ∀ γ ∈ R, ‖x γ‖ ≤ Q) (hB' : ∀ γ ∈ B', ‖x γ‖ ≤ Q) :
    ‖∑ γ ∈ B, l γ • y γ‖ ≤ T * v + P * (T' + √(∑ γ ∈ B, l γ ^ 2)) * z + P * (T + √(∑ γ ∈ R, l γ ^ 2) + √(∑ γ ∈ B', l γ ^ 2)) :=
  (norm_split R B B' l x y _ j rfl (mul_nonneg Q0 z0) Q0 hB hR hB').trans
    (grads_algebra (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) Q0 C0 z0 p p' hn hj hc)

variable (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs)

include hcs

omit hcs in
/-- the basis functions near the site -/
theorem state_bas (hcs : 0 < cs) (Ccut : ℝ) : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, ∀ (Λ : D.Space) (Z : State s cs Ccut t Λ), 1 ≤ EndText.cutL Ccut t ∧ 0 ≤ cP Ccut t C ∧ ∀ᵐ w ∂Λ.P, ∀ γ ∈ orders J e e' 1 48,
    ‖gradient (s.bas γ) (Z.X w) - gradient (s.bas γ) (Λ.pos Z.H w)‖ ≤ cP Ccut t C * ‖Z.zeta w‖ ∧ ‖gradient (s.bas γ) (Z.X w)‖ ≤ cP Ccut t C ∧
      |s.bas γ (Z.X w) - s.bas γ (Λ.pos Z.H w) - ⟪gradient (s.bas γ) (Z.X w), Z.X w - Λ.pos Z.H w⟫| ≤ cP Ccut t C * ‖Z.zeta w‖ ^ 2 := by
  obtain ⟨t₂, t20, t21, h2⟩ := state_near (s := s) hcs Ccut
  obtain ⟨C₂, C₂1, N, hN⟩ := bas_bounds s (orders J e e' 1 48)
  obtain ⟨C, -, hC⟩ : Pl Ccut fun t => C₂ * (4 * EndText.cutL Ccut t) ^ N := by pl
  refine ⟨C, t₂, t20, fun t ht Λ Z => ?_⟩
  obtain ⟨L1, ball⟩ := h2 t ht Λ Z
  have hc := (le_abs_self _).trans (hC t (by linarith))
  have Q0 : 0 ≤ C₂ * (4 * EndText.cutL Ccut t) ^ N := mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
  refine ⟨L1, Q0.trans hc, ball.mono fun w hw γ hγ => ?_⟩
  have z0 := norm_nonneg (Z.zeta w)
  rw [← hw.2.2.1] at z0 ⊢
  refine ⟨((hN γ hγ).gradLip _ (by linarith) _ _ hw.1 hw.2.1).trans (mul_le_mul_of_nonneg_right hc z0), ((hN γ hγ).grad _ (by linarith) _ hw.1).trans hc, ?_⟩
  have h := ((hN γ hγ).taylor _ (by linarith) _ _ hw.1 hw.2.1).trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  refine le_trans (le_of_eq ?_) h
  have e1 : ⟪gradient (s.bas γ) (Z.X w), Λ.pos Z.H w - Z.X w⟫ = -⟪gradient (s.bas γ) (Z.X w), Z.X w - Λ.pos Z.H w⟫ := by rw [← inner_neg_right, neg_sub]
  rw [e1, ← abs_neg]
  congr 1
  ring

/-- the combination of the gradients in `A₀` at the site on almost every label -/
theorem grads_lam (Ccut : ℝ) : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (Z : State s cs Ccut t Λ), ∀ᵐ w ∂Λ.P,
    ‖∑ γ ∈ s.idxA0, Z.lam γ • gradient (s.bas γ) (D.at' (Λ.lab w).1 0)‖ ≤ t ^ 48 * ‖Z.V w‖ + cP Ccut t C * (t ^ 31 + Z.ln s.idxA0) * ‖Z.zeta w‖ +
      cP Ccut t C * (t ^ 48 + Z.ln s.idxR + Z.ln s.idxA1) := by
  obtain ⟨C₁, t₁, t10, h1⟩ := force_bound s hcs Ccut
  obtain ⟨C₂, t₂, t20, h2⟩ := state_bas s hcs.1 Ccut
  obtain ⟨_, C₃, t₃, _, C₃0, t30, h3⟩ := state_J0 s cs Ccut
  obtain ⟨C, -, hC⟩ : Pl Ccut fun t => |cP Ccut t C₁| + C₃ + (√s.idxR.card + √s.idxA0.card + √s.idxA1.card) * cP Ccut t C₂ := by
    refine Pl.add (Pl.add ((Pl.self C₁).mono fun t _ => (abs_abs _).le) (Pl.const _)) ?_
    pl
  refine ⟨C, min t₁ (min t₂ t₃), lt_min t10 (lt_min t20 t30), fun t ht ht₁ Λ Z => ?_⟩
  obtain ⟨L1, Q0, ball⟩ := h2 t ⟨ht.1, ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩ Λ Z
  have hc := (le_abs_self _).trans (hC t (by linarith))
  filter_upwards [h1 t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩ ht₁ Λ Z, ball, h3 t ⟨ht.1, ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩ ht₁ Λ Z] with w hw hb hj
  rw [sum_parts s] at hw
  rw [State.ln_def, State.ln_def, State.ln_def]
  refine part_le s.idxR s.idxA0 s.idxA1 Z.lam (fun γ => gradient (s.bas γ) (Z.X w)) _ _ Q0 C₃0 (norm_nonneg (Z.zeta w)) (pow_pos ht.1 48).le (pow_pos ht.1 31).le hw hj.2 hc (fun γ hγ => ?_)
    (fun γ hγ => (hb γ (s.mem_idxR.1 hγ).1).2.1) (fun γ hγ => (hb γ (s.mem_idxA.1 (s.mem_idxA1.1 hγ).1).1).2.1)
  have := (hb γ (s.mem_idxA.1 (s.mem_idxA0.1 hγ).1).1).1
  rwa [Space.pos, gradient_bas_A0 s hγ] at this

/-- the square mean of the gradients in `A₀` -/
theorem grads_lower : ∃ c : ℝ, 0 < c ∧ ∀ (Λ : D.Space) (b : Ix J e e' → ℝ), c * ∑ γ ∈ s.idxA0, b γ ^ 2 ≤ ∫ w, ‖∑ γ ∈ s.idxA0, b γ • gradient (s.bas γ) (D.at' (Λ.lab w).1 0)‖ ^ 2 ∂Λ.P := by
  obtain ⟨c, c0, h⟩ := (a_entries s).2
  refine ⟨c, c0, fun Λ b => (h b).trans (le_of_eq ?_)⟩
  rw [Λ.integral_site fun ij => ‖∑ γ ∈ s.idxA0, b γ • gradient (s.bas γ) (D.at' ij 0)‖ ^ 2, Fintype.sum_prod_type]
  rfl

/-- **l. 17828–17847, (ng:eq:A0)** -/
theorem lambda_A0 (Ccut K₀ : ℝ) : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (Z : State s cs Ccut t Λ),
    Z.en ≤ K₀ → Z.ln s.idxA0 ≤
      cP Ccut t C * (t ^ 48 * (1 + Z.v) + t ^ 31 * Z.a + Z.ln s.idxA1 + Z.ln s.idxR) := by
  obtain ⟨C₁, t₁, t10, h1⟩ := grads_lam s hcs Ccut
  obtain ⟨t₂, t20, t21, h2⟩ := state_near (s := s) hcs.1 Ccut
  obtain ⟨t₃, t30, h3⟩ := velocity_bounded s hcs Ccut
  obtain ⟨_, C₄, t₄, _, t40, h4⟩ := rough s hcs Ccut K₀
  obtain ⟨c, c0, hlow⟩ := grads_lower s hcs
  set k := √(3 / c) with hk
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
  have p' := (pow_pos ht.1 31).le
  obtain ⟨R, hR⟩ := h3 t ⟨ht.1, g3⟩ ht₁ Λ Z
  have ha := ((h4 t ⟨ht.1, g4⟩ ht₁ Λ Z).2.2 hen).1
  have l0 := Z.ln_nonneg s.idxA0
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
  have m := sq_integral_three (h := fun w => ‖∑ γ ∈ s.idxA0, Z.lam γ • gradient (s.bas γ) (D.at' (Λ.lab w).1 0)‖) (f := fun w => ‖Z.V w‖) (g := fun w => ‖Z.zeta w‖) (A := t ^ 48) (B := q * (t ^ 31 + Z.ln s.idxA0))
    (K := q * (t ^ 48 + Z.ln s.idxR + Z.ln s.idxA1))
    (Λ.aemeas_site fun ij => ‖∑ γ ∈ s.idxA0, Z.lam γ • gradient (s.bas γ) (D.at' ij 0)‖).aestronglyMeasurable (Z.integrable_V_sq hR) Z.integrable_zeta_sq p (by positivity) (by positivity) v0 a0 Z.v_sq.symm Z.a_sq.symm
    ((h1 t ⟨ht.1, g1⟩ ht₁ Λ Z).mono fun w hw => by
      rw [abs_of_nonneg (norm_nonneg _)]
      exact hw.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (norm_nonneg _)))
        (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))))
  have gr := (hlow Λ Z.lam).trans m.2
  rw [← Z.ln_sq] at gr
  set T := t ^ 48 * Z.v + q * (t ^ 31 + Z.ln s.idxA0) * Z.a + q * (t ^ 48 + Z.ln s.idxR + Z.ln s.idxA1) with hT
  have T0 : 0 ≤ T := by positivity
  have h6 : Z.ln s.idxA0 ≤ k * T := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (mul_nonneg k0 T0))
    rw [mul_pow, hk, Real.sq_sqrt (div_nonneg (by norm_num) c0.le), div_mul_eq_mul_div, le_div_iff₀ c0]
    linarith
  have h7 : Z.ln s.idxA0 ≤ 2 * (k * (t ^ 48 * Z.v + q * t ^ 31 * Z.a + q * (t ^ 48 + Z.ln s.idxR + Z.ln s.idxA1))) := by
    refine absorb l0 sm (h6.trans (le_of_eq ?_))
    rw [hT]; ring
  have hc := (le_abs_self _).trans (hC t hL)
  refine h7.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity)))
  have n1 : 0 ≤ k * (t ^ 48 * Z.v) * q := by positivity
  have n2 : 0 ≤ k * (t ^ 31 * Z.a) := by positivity
  have n3 : 0 ≤ k * t ^ 48 := by positivity
  have n4 : 0 ≤ k * Z.ln s.idxR := by positivity
  have n5 : 0 ≤ k * Z.ln s.idxA1 := by positivity
  linarith

end SGF.SlowText.Data
