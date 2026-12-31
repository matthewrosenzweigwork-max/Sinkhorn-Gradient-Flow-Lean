module

public import SinkhornGradientFlow.Slow.Schur
import SinkhornGradientFlow.Iteration.RowBounds

/-! # Proposition C.11: the equation for the block variables paired with `ζ` (l. 17882–17907) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.SlowText

theorem integral_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {f g : Ω → ℝ} (hf : AEStronglyMeasurable f P) (hg : AEStronglyMeasurable g P)
    (hf2 : Integrable (fun w => f w ^ 2) P) (hg2 : Integrable (fun w => g w ^ 2) P) {n m : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m) (en : ∫ w, f w ^ 2 ∂P = n ^ 2) (em : ∫ w, g w ^ 2 ∂P = m ^ 2) :
    Integrable (fun w => f w * g w) P ∧ ∫ w, f w * g w ∂P ≤ n * m := by
  have mf := (memLp_two_iff_integrable_sq hf).2 hf2
  have mg := (memLp_two_iff_integrable_sq hg).2 hg2
  refine ⟨mf.integrable_mul mg, ?_⟩
  have h := integral_mul_sq_le_of_memLp mf mg
  rw [en, em, ← mul_pow] at h
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq h (mul_nonneg hn hm))

/-- the pairing of the coefficients with their approximate values -/
theorem pair_low {A : Type*} (I I' : Finset A) (K' : I → I → ℝ) (T : I → I' → ℝ) (δ l p : A → ℝ) {c C q a W : ℝ} (C0 : 0 ≤ C) (qa : 0 ≤ q * a) (hl : ∀ γ : I, l γ = ∑ γ', K' γ γ' * δ γ' + ∑ γ', T γ γ' * l γ') (hT : ∀ γ γ', |T γ γ'| ≤ C)
    (low : c * W ≤ ∑ γ : I, ∑ γ' : I, δ γ * K' γ γ' * δ γ') (hp : ∀ γ ∈ I, |p γ - δ γ| ≤ q * a ^ 2) (hδ : ∀ γ ∈ I, |δ γ| ≤ q * a) (hR : ∀ γ ∈ I', |p γ| ≤ q * a) :
    c * W ≤ ∑ γ ∈ I, l γ * p γ + ∑ γ ∈ I', l γ * p γ + √I'.card * √(∑ γ ∈ I', l γ ^ 2) * ((1 + I.card * C) * (q * a)) + √I.card * √(∑ γ ∈ I, l γ ^ 2) * (q * a ^ 2) := by
  have b1 : |∑ γ ∈ I', l γ * p γ| ≤ √I'.card * √(∑ γ ∈ I', l γ ^ 2) * (q * a) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (sum_abs_le_card I' l) qa))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun γ hγ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hR γ hγ) (abs_nonneg _)
  have b2 : |∑ γ ∈ I, l γ * (p γ - δ γ)| ≤ √I.card * √(∑ γ ∈ I, l γ ^ 2) * (q * a ^ 2) := by
    rcases I.eq_empty_or_nonempty with rfl | ⟨γ₀, h₀⟩
    · simp
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (sum_abs_le_card I l) ((abs_nonneg _).trans (hp γ₀ h₀))))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun γ hγ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hp γ hγ) (abs_nonneg _)
  have b3 : |∑ γ : I, δ γ * ∑ γ', T γ γ' * l γ'| ≤ √I'.card * √(∑ γ ∈ I', l γ ^ 2) * (I.card * C * (q * a)) := by
    have r : ∀ γ : I, |δ γ * ∑ γ', T γ γ' * l γ'| ≤ (q * a) * (C * (√I'.card * √(∑ γ ∈ I', l γ ^ 2))) := fun γ => by
      rw [abs_mul]
      refine mul_le_mul (hδ γ γ.2) ?_ (abs_nonneg _) qa
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (sum_abs_le_card I' l) C0))
      rw [← Finset.sum_coe_sort I' fun γ => |l γ|, Finset.mul_sum]
      refine Finset.sum_le_sum fun γ' _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hT γ γ') (abs_nonneg _)
    have s := (Finset.abs_sum_le_sum_abs (fun γ : I => δ γ * ∑ γ', T γ γ' * l γ') Finset.univ).trans (Finset.sum_le_sum fun γ _ => r γ)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at s
    refine s.trans (le_of_eq ?_)
    ring
  have e : ∑ γ ∈ I, l γ * δ γ = ∑ γ : I, ∑ γ' : I, δ γ * K' γ γ' * δ γ' + ∑ γ : I, δ γ * ∑ γ', T γ γ' * l γ' := by
    rw [← Finset.sum_coe_sort I fun γ => l γ * δ γ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [hl γ, add_mul, Finset.sum_mul, mul_comm (δ γ)]
    refine congrArg₂ (fun a b : ℝ => a + b) (Finset.sum_congr rfl fun γ' _ => by ring) rfl
  have e2 : ∑ γ ∈ I, l γ * (p γ - δ γ) = ∑ γ ∈ I, l γ * p γ - ∑ γ ∈ I, l γ * δ γ := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun γ _ => mul_sub _ _ _
  rw [e2, e] at b2
  rw [abs_le] at b1 b2 b3
  linarith [b1.1, b2.1, b3.1]

namespace Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

theorem measurable_at' : Measurable fun w : D.Lb => D.at' w.1 w.2 :=
  measurable_joint.comp (((measurable_of_countable fun p : Fin D.S.n × Fin D.S'.n => (D.S.x p.1, D.S'.x p.2)).comp measurable_fst).prodMk measurable_snd)

/-- `Law(X_*)` through the labels -/
theorem star_map : D.star = (labelMeasure D.B D.S D.S').map fun w : D.Lb => D.at' w.1 w.2 := by
  rw [star, mixLaw]
  congr 1
  funext w
  have : mixY D.h D.S D.S' 0 w = w.2 := by simp [mixY]
  rw [this]
  rfl

/-- integrals under `Law(X_*)` on a space with labels -/
theorem Space.integral_star (Λ : D.Space) {f : Jt J e e' → ℝ} (hf : Measurable f) : ∫ x, f x ∂D.star = ∫ w, f (D.at' (Λ.lab w).1 (Λ.lab w).2) ∂Λ.P := by
  rw [star_map, integral_map measurable_at'.aemeasurable hf.aestronglyMeasurable]
  exact (Λ.law.integral_comp (f := fun w : D.Lb => f (D.at' w.1 w.2)) (hf.comp measurable_at').aestronglyMeasurable).symm

/-- the entries of `A` have the same mean for `(z_*, G)` and at `(z_*, H)` -/
theorem star_bas_A (s : D.Selection) {γ : Ix J e e'} (hγ : γ ∈ s.idxA) (Λ : D.Space) (H : Λ.Ω → ℝ) : ∫ x, s.bas γ x ∂D.star = ∫ w, s.bas γ (Λ.pos H w) ∂Λ.P := by
  have h0 := ((a_entries s).1 γ hγ).1
  rw [Λ.integral_star (s.contDiff_bas γ (n := 0)).continuous.measurable]
  exact integral_congr_ae (.of_forall fun w => h0 _ _ _)

section state

variable {s : D.Selection} {cs Ccut t : ℝ} {Λ : D.Space} (Z : State s cs Ccut t Λ)

theorem State.integrable_pair {g : Jt J e e' → Jt J e e'} (hg : Continuous g) : Integrable (fun w => ⟪blocks (g (Z.X w)), Z.zeta w⟫) Λ.P := by
  obtain ⟨R, hR⟩ := Z.bounded
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Jt J e e') R).exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.of_bound (((continuous_blocks.comp hg).measurable.comp Z.measX).aemeasurable.inner Z.aemeas_zeta).aestronglyMeasurable (M * t ^ (17 / 4 : ℝ)) ?_
  filter_upwards [hR, Z.block] with w h1 h2
  have h3 := hM (Z.X w) (by simpa using h1)
  exact (norm_inner_le_norm _ _).trans (mul_le_mul ((norm_blocks_le _).trans h3) h2 (norm_nonneg _) ((norm_nonneg _).trans h3))

theorem State.a_le_one (h : ∀ᵐ w ∂Λ.P, ‖Z.zeta w‖ ≤ 1) : Z.a ≤ 1 := by
  refine Real.sqrt_le_one.2 ?_
  have := integral_mono_ae Z.integrable_zeta_sq (integrable_const (1 : ℝ)) (h.mono fun w hw => pow_le_one₀ (norm_nonneg _) hw)
  simpa using this

theorem State.integral_zeta_le : Integrable (fun w => ‖Z.zeta w‖) Λ.P ∧ ∫ w, ‖Z.zeta w‖ ∂Λ.P ≤ Z.a := by
  have := integral_mul_le (P := Λ.P) (f := fun w => ‖Z.zeta w‖) (g := fun _ => 1) Z.aemeas_zeta.norm.aestronglyMeasurable aestronglyMeasurable_const Z.integrable_zeta_sq (by simp) Z.a_nonneg zero_le_one Z.a_sq.symm (by simp)
  simpa using this

theorem State.inner_pos (w : Λ.Ω) (x : Jt J e e') : ⟪x, Z.X w - Λ.pos Z.H w⟫ = ⟪blocks x, Z.zeta w⟫ := by
  have h1 : blocks (Z.X w - Λ.pos Z.H w) = Z.zeta w := rfl
  have h2 : lastCoord (Z.X w - Λ.pos Z.H w) = 0 := sub_self (lastCoord (Z.X w))
  rw [inner_eq, h1, h2, mul_zero, add_zero]

end state

variable (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs)

include hcs

/-- the entries of `δ_A` and the linearised entries -/
theorem pair_entries (Ccut : ℝ) : ∃ C t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ t ∈ Ioo 0 t₀, ∀ (Λ : D.Space) (Z : State s cs Ccut t Λ), 1 ≤ EndText.cutL Ccut t ∧ 0 ≤ cP Ccut t C ∧ Z.a ≤ 1 ∧
    (∀ γ ∈ s.idxA, |∫ w, ⟪blocks (gradient (s.bas γ) (Z.X w)), Z.zeta w⟫ ∂Λ.P - Z.del γ| ≤ cP Ccut t C * Z.a ^ 2 ∧ |Z.del γ| ≤ cP Ccut t C * Z.a) ∧
      ∀ γ ∈ orders J e e' 1 48, |∫ w, ⟪blocks (gradient (s.bas γ) (Z.X w)), Z.zeta w⟫ ∂Λ.P| ≤ cP Ccut t C * Z.a := by
  obtain ⟨C₁, t₁, t10, h1⟩ := state_bas s hcs.1 Ccut
  obtain ⟨t₂, t20, t21, h2⟩ := state_near (s := s) hcs.1 Ccut
  obtain ⟨C, -, hC⟩ : Pl Ccut fun t => 2 * cP Ccut t C₁ := by pl
  refine ⟨C, min t₁ t₂, lt_min t10 t20, (min_le_right _ _).trans t21, fun t ht Λ Z => ?_⟩
  obtain ⟨L1, Q0, b⟩ := h1 t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩ Λ Z
  have hc := (le_abs_self _).trans (hC t (by linarith))
  have a1 := Z.a_le_one ((h2 t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩ Λ Z).2.mono fun w hw => hw.2.2.2)
  have a0 := Z.a_nonneg
  have le1 : cP Ccut t C₁ ≤ cP Ccut t C := by linarith
  have ig : ∀ γ, Integrable (fun w => ⟪blocks (gradient (s.bas γ) (Z.X w)), Z.zeta w⟫) Λ.P := fun γ => Z.integrable_pair (continuous_gradient_bas s γ)
  obtain ⟨iz, hz⟩ := Z.integral_zeta_le
  have i3 : ∀ γ ∈ orders J e e' 1 48, |∫ w, ⟪blocks (gradient (s.bas γ) (Z.X w)), Z.zeta w⟫ ∂Λ.P| ≤ cP Ccut t C₁ * Z.a := fun γ hγ => by
    refine (abs_integral_le_integral_abs).trans ((integral_mono_ae (ig γ).abs (iz.const_mul (cP Ccut t C₁)) (b.mono fun w hw => ?_)).trans ?_)
    · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ((norm_blocks_le _).trans (hw γ hγ).2.1) (norm_nonneg _))
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hz Q0
  have i4 : ∀ γ ∈ s.idxA, |∫ w, ⟪blocks (gradient (s.bas γ) (Z.X w)), Z.zeta w⟫ ∂Λ.P - Z.del γ| ≤ cP Ccut t C₁ * Z.a ^ 2 := fun γ hγ => by
    have ib : Integrable (fun w => s.bas γ (Z.X w)) Λ.P := Z.integrable_comp (s.contDiff_bas γ (n := 0)).continuous
    have ip : Integrable (fun w => s.bas γ (Λ.pos Z.H w)) Λ.P := by
      have e1 : (fun w => s.bas γ (Λ.pos Z.H w)) = fun w => s.bas γ (D.at' (Λ.lab w).1 0) := funext fun w => ((a_entries s).1 γ hγ).1 _ _ _
      rw [e1]
      exact integrable_site Λ (s.bas γ)
    have e : ∫ w, ⟪blocks (gradient (s.bas γ) (Z.X w)), Z.zeta w⟫ ∂Λ.P - Z.del γ = -∫ w, (s.bas γ (Z.X w) - s.bas γ (Λ.pos Z.H w) - ⟪gradient (s.bas γ) (Z.X w), Z.X w - Λ.pos Z.H w⟫) ∂Λ.P := by
      simp only [Z.inner_pos]
      rw [integral_sub (f := fun w => s.bas γ (Z.X w) - s.bas γ (Λ.pos Z.H w)) (ib.sub ip) (ig γ), integral_sub ib ip, State.del, star_bas_A s hγ Λ Z.H]
      ring
    rw [e, abs_neg, Z.a_sq, ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae ?_ (Z.integrable_zeta_sq.const_mul _) (b.mono fun w hw => (hw γ ((s.mem_idxA.1 hγ).1)).2.2))
    simp only [Z.inner_pos]
    exact ((ib.sub ip).sub (ig γ)).abs
  refine ⟨L1, Q0.trans le1, a1, fun γ hγ => ⟨(i4 γ hγ).trans (mul_le_mul_of_nonneg_right le1 (sq_nonneg _)), ?_⟩, fun γ hγ => (i3 γ hγ).trans (mul_le_mul_of_nonneg_right le1 a0)⟩
  have h3 := i3 γ (s.mem_idxA.1 hγ).1
  have h4 := i4 γ hγ
  have h5 : cP Ccut t C₁ * Z.a ^ 2 ≤ cP Ccut t C₁ * Z.a := mul_le_mul_of_nonneg_left (by nlinarith) Q0
  have h6 := mul_le_mul_of_nonneg_right hc a0
  rw [abs_le] at h3 h4 ⊢
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

/-- the pairing of the force with `ζ` -/
theorem pair_force (Ccut : ℝ) : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (Z : State s cs Ccut t Λ),
    ∫ w, ⟪blocks (gradient (D.J0 Z.ε t) (Z.X w)), Z.zeta w⟫ ∂Λ.P + ∑ γ ∈ orders J e e' 1 48, Z.lam γ * ∫ w, ⟪blocks (gradient (s.bas γ) (Z.X w)), Z.zeta w⟫ ∂Λ.P ≤
      t ^ 48 * (Z.v + cP Ccut t C) * Z.a := by
  obtain ⟨C, t₁, t10, h1⟩ := force_bound s hcs Ccut
  obtain ⟨t₂, t20, h2⟩ := velocity_bounded s hcs Ccut
  obtain ⟨t₃, t30, t31, h3⟩ := state_near (s := s) hcs.1 Ccut
  obtain ⟨C', -, hC⟩ : Pl Ccut fun t => |cP Ccut t C| := (Pl.self C).mono fun t _ => (abs_abs _).le
  refine ⟨C', min t₁ (min t₂ t₃), lt_min t10 (lt_min t20 t30), fun t ht ht₁ Λ Z => ?_⟩
  obtain ⟨L1, -⟩ := h3 t ⟨ht.1, ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩ Λ Z
  have hc := (le_abs_self _).trans (hC t (by linarith))
  obtain ⟨R, hR⟩ := h2 t ⟨ht.1, ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩ ht₁ Λ Z
  have p := (pow_pos ht.1 48).le
  have i0 := Z.integrable_pair (continuous_gradient ((D.contDiff_J0 ⟨ht.1, ht₁⟩ Z.ε).of_le (m := 1) (by simp)))
  have ig : ∀ γ, Integrable (fun w => ⟪blocks (gradient (s.bas γ) (Z.X w)), Z.zeta w⟫) Λ.P := fun γ => Z.integrable_pair (continuous_gradient_bas s γ)
  obtain ⟨iz, hz⟩ := Z.integral_zeta_le
  obtain ⟨iv, hv⟩ := integral_mul_le (P := Λ.P) (f := fun w => ‖Z.V w‖) (g := fun w => ‖Z.zeta w‖) Z.measV.norm.aestronglyMeasurable Z.aemeas_zeta.norm.aestronglyMeasurable (Z.integrable_V_sq hR) Z.integrable_zeta_sq Z.v_nonneg Z.a_nonneg Z.v_sq.symm Z.a_sq.symm
  have e1 : ∑ γ ∈ orders J e e' 1 48, Z.lam γ * ∫ w, ⟪blocks (gradient (s.bas γ) (Z.X w)), Z.zeta w⟫ ∂Λ.P = ∫ w, ∑ γ ∈ orders J e e' 1 48, Z.lam γ * ⟪blocks (gradient (s.bas γ) (Z.X w)), Z.zeta w⟫ ∂Λ.P := by
    rw [integral_finsetSum _ fun γ _ => (ig γ).const_mul _]
    exact Finset.sum_congr rfl fun γ _ => (integral_const_mul _ _).symm
  rw [e1, ← integral_add i0 (integrable_finsetSum _ fun γ _ => (ig γ).const_mul _)]
  have pt : ∀ᵐ w ∂Λ.P, ⟪blocks (gradient (D.J0 Z.ε t) (Z.X w)), Z.zeta w⟫ + ∑ γ ∈ orders J e e' 1 48, Z.lam γ * ⟪blocks (gradient (s.bas γ) (Z.X w)), Z.zeta w⟫ ≤ t ^ 48 * (‖Z.V w‖ * ‖Z.zeta w‖ + |cP Ccut t C| * ‖Z.zeta w‖) := by
    filter_upwards [h1 t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩ ht₁ Λ Z] with w hw
    have e2 : ⟪blocks (gradient (D.J0 Z.ε t) (Z.X w)), Z.zeta w⟫ + ∑ γ ∈ orders J e e' 1 48, Z.lam γ * ⟪blocks (gradient (s.bas γ) (Z.X w)), Z.zeta w⟫ =
        ⟪blocks (gradient (D.J0 Z.ε t) (Z.X w) + ∑ γ ∈ orders J e e' 1 48, Z.lam γ • gradient (s.bas γ) (Z.X w)), Z.zeta w⟫ := by
      rw [blocks_add, blocks_sum, inner_add_left, sum_inner]
      simp only [blocks_smul, real_inner_smul_left]
    rw [e2]
    refine (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right ((norm_blocks_le _).trans hw) (norm_nonneg _)).trans ?_)
    rw [mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (add_le_add le_rfl (le_abs_self _)) (norm_nonneg _)) p
  refine (integral_mono_ae (i0.add (integrable_finsetSum _ fun γ _ => (ig γ).const_mul _)) ((iv.add (iz.const_mul _)).const_mul _) pt).trans ?_
  rw [integral_const_mul, integral_add' iv (iz.const_mul _), integral_const_mul, mul_assoc, add_mul]
  have h4 := mul_le_mul_of_nonneg_left hz (abs_nonneg (cP Ccut t C))
  have h5 := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hC t (by linarith))) Z.a_nonneg
  exact mul_le_mul_of_nonneg_left (by linarith) p

omit hcs [NeZero J] in
/-- the algebra of the paired equation -/
theorem pair_algebra {c c' w T T' q a lR l0 l1 lA v r r' n G I S1 S2 : ℝ} (hc : c' ≤ c) (T0 : 0 ≤ T) (T0' : 0 ≤ T') (q0 : 1 ≤ q) (a0 : 0 ≤ a) (a1 : a ≤ 1) (l10 : 0 ≤ l1) (v0 : 0 ≤ v) (r0 : 0 ≤ r) (r0' : 0 ≤ r') (n0 : 0 ≤ n)
    (w0 : 0 ≤ w) (hG : G * T' * a ^ 2 ≤ I) (hGc : c' ≤ G) (h1 : I + (S1 + S2) ≤ T * (v + q) * a) (h2 : c * w ≤ S1 + S2 + r * lR * (n * (q * a)) + r' * lA * (q * a ^ 2)) (hA : lA ≤ l0 + l1)
    (hR : lR ≤ q * (T * (1 + v) + l1 * a)) (h0 : l0 ≤ q * (T * (1 + v) + T' * a + l1 + lR)) :
    c' * (T' * a ^ 2 + w) ≤ (q + r * n * q ^ 2 + 3 * r' * q ^ 3) * (T * (1 + v) * a + (l1 + T' * a) * a ^ 2) := by
  have q00 : 0 ≤ q := by linarith
  set V := T * (1 + v) with hV
  have V0 : 0 ≤ V := by positivity
  set X := V * a + (l1 + T' * a) * a ^ 2 with hX
  have x1 : 0 ≤ V * a := by positivity
  have x2 : 0 ≤ l1 * a ^ 2 := by positivity
  have x3 : 0 ≤ T' * a * a ^ 2 := by positivity
  have eX : X = V * a + l1 * a ^ 2 + T' * a * a ^ 2 := by rw [hX]; ring
  have k1 : T * (v + q) * a ≤ q * X := by
    have : v + q ≤ q * (1 + v) := by nlinarith
    calc _ ≤ T * (q * (1 + v)) * a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this T0) a0
      _ = q * (V * a) := by rw [hV]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) q00
  have k2 : lR * a ≤ q * X := by
    calc _ ≤ q * (V + l1 * a) * a := mul_le_mul_of_nonneg_right hR a0
      _ = q * (V * a + l1 * a ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) q00
  have sq1 : a ^ 2 ≤ a := by nlinarith
  have k3 : lA * a ^ 2 ≤ 3 * q ^ 2 * X := by
    have y1 : V * a ^ 2 ≤ V * a := mul_le_mul_of_nonneg_left sq1 V0
    have y2 : lR * a ^ 2 ≤ q * X := by
      calc _ ≤ q * (V + l1 * a) * a ^ 2 := mul_le_mul_of_nonneg_right hR (sq_nonneg _)
        _ = q * (V * a ^ 2 + l1 * a ^ 2 * a) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) q00
    have y3 : l0 * a ^ 2 ≤ q * (X + q * X) := by
      calc _ ≤ q * (V + T' * a + l1 + lR) * a ^ 2 := mul_le_mul_of_nonneg_right h0 (sq_nonneg _)
        _ = q * (V * a ^ 2 + T' * a * a ^ 2 + l1 * a ^ 2 + lR * a ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) q00
    have X0 : 0 ≤ X := by linarith
    have y4 : lA * a ^ 2 ≤ l0 * a ^ 2 + l1 * a ^ 2 := (mul_le_mul_of_nonneg_right hA (sq_nonneg _)).trans (le_of_eq (add_mul _ _ _))
    have y5 : X ≤ q ^ 2 * X := le_mul_of_one_le_left X0 (one_le_pow₀ q0)
    have y6 : q * X ≤ q ^ 2 * X := mul_le_mul_of_nonneg_right (by nlinarith) X0
    nlinarith
  have k4 : r * lR * (n * (q * a)) ≤ r * n * q ^ 2 * X := by
    calc _ = r * n * q * (lR * a) := by ring
      _ ≤ r * n * q * (q * X) := mul_le_mul_of_nonneg_left k2 (by positivity)
      _ = _ := by ring
  have k5 : r' * lA * (q * a ^ 2) ≤ 3 * r' * q ^ 3 * X := by
    calc _ = r' * q * (lA * a ^ 2) := by ring
      _ ≤ r' * q * (3 * q ^ 2 * X) := mul_le_mul_of_nonneg_left k3 (by positivity)
      _ = _ := by ring
  have k6 : c' * (T' * a ^ 2) ≤ I := (mul_le_mul_of_nonneg_right hGc (by positivity)).trans (le_trans (le_of_eq (by ring)) hG)
  have k7 : c' * w ≤ c * w := mul_le_mul_of_nonneg_right hc w0
  rw [mul_add, add_mul, add_mul]
  linarith

omit hcs in
theorem State.ln_A_le {Ccut t : ℝ} {Λ : D.Space} (Z : State s cs Ccut t Λ) : Z.ln s.idxA ≤ Z.ln s.idxA0 + Z.ln s.idxA1 := by
  have e : Z.ln s.idxA ^ 2 = Z.ln s.idxA0 ^ 2 + Z.ln s.idxA1 ^ 2 := by
    rw [Z.ln_sq, Z.ln_sq, Z.ln_sq]
    refine (Finset.sum_filter_add_sum_filter_not s.idxA (fun α => Finsupp.degree α < 24) fun γ => Z.lam γ ^ 2).symm.trans (congrArg₂ (fun a b : ℝ => a + b) ?_ ?_)
    · refine Finset.sum_congr (Finset.ext fun γ => ?_) fun _ _ => rfl
      rw [Finset.mem_filter, s.mem_idxA0]
    · refine Finset.sum_congr (Finset.ext fun γ => ?_) fun _ _ => rfl
      rw [Finset.mem_filter, s.mem_idxA1, not_lt]
  have h0 := Z.ln_nonneg s.idxA0
  have h1 := Z.ln_nonneg s.idxA1
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (add_nonneg h0 h1))
  rw [e]
  nlinarith [mul_nonneg h0 h1]

/-- the coefficients paired with the linearised entries -/
theorem pair_coeff (Ccut : ℝ) : ∃ c C C' t₀ : ℝ, 0 < c ∧ 0 ≤ C' ∧ 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (Z : State s cs Ccut t Λ), 1 ≤ EndText.cutL Ccut t ∧ 0 ≤ cP Ccut t C ∧ Z.a ≤ 1 ∧
    c * Z.dn s.idxA ^ 2 ≤ ∑ γ ∈ orders J e e' 1 48, Z.lam γ * ∫ w, ⟪blocks (gradient (s.bas γ) (Z.X w)), Z.zeta w⟫ ∂Λ.P +
      √s.idxR.card * Z.ln s.idxR * ((1 + s.idxA.card * C') * (cP Ccut t C * Z.a)) + √s.idxA.card * Z.ln s.idxA * (cP Ccut t C * Z.a ^ 2) := by
  obtain ⟨c, C', t₁, c0, C0, t10, t11, h1⟩ := schur_raw s hcs Ccut
  obtain ⟨C, t₂, t20, t21, h2⟩ := pair_entries s hcs Ccut
  refine ⟨c, C, C', min t₁ t₂, c0, C0, lt_min t10 t20, fun t ht ht₁ Λ Z => ?_⟩
  obtain ⟨K', T, e1, bT, low, -, -⟩ := h1 t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩ ht₁ Λ Z
  obtain ⟨L1, q0, a1, hA, hO⟩ := h2 t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩ Λ Z
  refine ⟨L1, q0, a1, ?_⟩
  have lo := (low fun γ => Z.del γ).1
  rw [← Z.dn_sq_coe ht.1.le] at lo
  have h := pair_low s.idxA s.idxR K' T Z.del Z.lam (fun γ => ∫ w, ⟪blocks (gradient (s.bas γ) (Z.X w)), Z.zeta w⟫ ∂Λ.P) C0 (mul_nonneg q0 Z.a_nonneg) e1 bT lo (fun γ hγ => (hA γ hγ).1) (fun γ hγ => (hA γ hγ).2)
    fun γ hγ => hO γ (s.mem_idxR.1 hγ).1
  rw [sum_AR s, Finset.sum_coe_sort s.idxA fun γ => Z.lam γ * ∫ w, ⟪blocks (gradient (s.bas γ) (Z.X w)), Z.zeta w⟫ ∂Λ.P, Finset.sum_coe_sort s.idxR fun γ => Z.lam γ * ∫ w, ⟪blocks (gradient (s.bas γ) (Z.X w)), Z.zeta w⟫ ∂Λ.P]
  exact h

/-- **l. 17882–17907**: the equation for `Z` paired with `ζ` -/
theorem pairing (Ccut K₀ : ℝ) : ∃ c C t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ →
    ∀ (Λ : D.Space) (Z : State s cs Ccut t Λ),
      (∀ γ ∈ s.idxA, |∫ w, ⟪blocks (gradient (s.bas γ) (Z.X w)), Z.zeta w⟫ ∂Λ.P - Z.del γ| ≤ cP Ccut t C * Z.a ^ 2 ∧
        |Z.del γ| ≤ cP Ccut t C * Z.a) ∧
      c * t ^ 31 * Z.a ^ 2 ≤ ∫ w, ⟪blocks (gradient (D.J0 Z.ε t) (Z.X w)), Z.zeta w⟫ ∂Λ.P ∧
      (Z.en ≤ K₀ → c * (t ^ 31 * Z.a ^ 2 + Z.dn s.idxA ^ 2) ≤ cP Ccut t C *
        (t ^ 48 * (1 + Z.v) * Z.a + (Z.ln s.idxA1 + t ^ 31 * Z.a) * Z.a ^ 2)) := by
  obtain ⟨C₁, t₁, t10, -, h1⟩ := pair_entries s hcs Ccut
  obtain ⟨c₂, C₂, C₂', t₂, c20, C₂0, t20, h2⟩ := pair_coeff s hcs Ccut
  obtain ⟨c₃, _, t₃, c30, _, t30, h3⟩ := state_J0 s cs Ccut
  obtain ⟨C₄, t₄, t40, h4⟩ := pair_force s hcs Ccut
  obtain ⟨C₅, t₅, t50, h5⟩ := lambda_R s hcs Ccut K₀
  obtain ⟨C₆, t₆, t60, h6⟩ := lambda_A0 s hcs Ccut K₀
  obtain ⟨q, hq⟩ : ∃ q : ℝ → ℝ, q = fun t => 1 + |cP Ccut t C₂| + |cP Ccut t C₄| + |cP Ccut t C₅| + |cP Ccut t C₆| := ⟨_, rfl⟩
  have pa : ∀ C, Pl Ccut fun t => |cP Ccut t C| := fun C => (Pl.self C).mono fun t _ => (abs_abs _).le
  have pq : Pl Ccut q := by rw [hq]; exact Pl.add (Pl.add (Pl.add (Pl.add (Pl.const _) (pa _)) (pa _)) (pa _)) (pa _)
  obtain ⟨C, C1, hC⟩ : Pl Ccut fun t => cP Ccut t C₁ + (q t + √s.idxR.card * (1 + s.idxA.card * C₂') * q t ^ 2 + 3 * √s.idxA.card * q t ^ 3) :=
    Pl.add (Pl.self _) (Pl.add (Pl.add pq (Pl.mul (Pl.const _) (pq.pow 2))) (Pl.mul (Pl.const _) (pq.pow 3)))
  refine ⟨min c₂ c₃, C, min (min t₁ t₂) (min (min t₃ t₄) (min t₅ t₆)), lt_min c20 c30, lt_min (lt_min t10 t20) (lt_min (lt_min t30 t40) (lt_min t50 t60)), fun t ht ht₁ Λ Z => ?_⟩
  have g1 := ht.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have g2 := ht.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have g3 := ht.2.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have g4 := ht.2.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have g5 := ht.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have g6 := ht.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨L1, q10, a1, hA, -⟩ := h1 t ⟨ht.1, g1⟩ Λ Z
  obtain ⟨-, q20, -, hw⟩ := h2 t ⟨ht.1, g2⟩ ht₁ Λ Z
  have hf := h4 t ⟨ht.1, g4⟩ ht₁ Λ Z
  have hc := (le_abs_self _).trans (hC t (by linarith))
  have t0 := ht.1.le
  have p31 := pow_nonneg t0 31
  have p48 := pow_nonneg t0 48
  have a0 := Z.a_nonneg
  have v0 := Z.v_nonneg
  have q1 : 1 ≤ q t ∧ |cP Ccut t C₂| ≤ q t ∧ |cP Ccut t C₄| ≤ q t ∧ |cP Ccut t C₅| ≤ q t ∧ |cP Ccut t C₆| ≤ q t := by
    rw [hq]
    have b2 := abs_nonneg (cP Ccut t C₂)
    have b4 := abs_nonneg (cP Ccut t C₄)
    have b5 := abs_nonneg (cP Ccut t C₅)
    have b6 := abs_nonneg (cP Ccut t C₆)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
  obtain ⟨q1, b2, b4, b5, b6⟩ := q1
  have q00 : 0 ≤ q t := by linarith
  have r1 := Real.sqrt_nonneg (s.idxR.card : ℝ)
  have r2 := Real.sqrt_nonneg (s.idxA.card : ℝ)
  have n0 : 0 ≤ 1 + (s.idxA.card : ℝ) * C₂' := by positivity
  have S0 : 0 ≤ q t + √s.idxR.card * (1 + s.idxA.card * C₂') * q t ^ 2 + 3 * √s.idxA.card * q t ^ 3 := by positivity
  have c1 : cP Ccut t C₁ ≤ cP Ccut t C := by linarith
  have hI : c₃ * t ^ 31 * Z.a ^ 2 ≤ ∫ w, ⟪blocks (gradient (D.J0 Z.ε t) (Z.X w)), Z.zeta w⟫ ∂Λ.P := by
    rw [Z.a_sq, ← integral_const_mul]
    exact integral_mono_ae (Z.integrable_zeta_sq.const_mul _) (Z.integrable_pair (continuous_gradient ((D.contDiff_J0 ⟨ht.1, ht₁⟩ Z.ε).of_le (m := 1) (by simp)))) ((h3 t ⟨ht.1, g3⟩ ht₁ Λ Z).mono fun w hw => hw.1)
  refine ⟨fun γ hγ => ⟨((hA γ hγ).1).trans (mul_le_mul_of_nonneg_right c1 (sq_nonneg _)), ((hA γ hγ).2).trans (mul_le_mul_of_nonneg_right c1 a0)⟩, ?_, fun hen => ?_⟩
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) p31) (sq_nonneg _)).trans hI
  have lR := Z.ln_nonneg s.idxR
  have l0 := Z.ln_nonneg s.idxA0
  have l1 := Z.ln_nonneg s.idxA1
  have lA := Z.ln_nonneg s.idxA
  have hR := (h5 t ⟨ht.1, g5⟩ ht₁ Λ Z hen).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans b5) (by positivity))
  have h0 := (h6 t ⟨ht.1, g6⟩ ht₁ Λ Z hen).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans b6) (by positivity))
  have key := pair_algebra (c := c₂) (c' := min c₂ c₃) (w := Z.dn s.idxA ^ 2) (T := t ^ 48) (T' := t ^ 31) (q := q t) (n := 1 + (s.idxA.card : ℝ) * C₂') (G := c₃) (S1 := ∑ γ ∈ orders J e e' 1 48, Z.lam γ * ∫ w, ⟪blocks (gradient (s.bas γ) (Z.X w)), Z.zeta w⟫ ∂Λ.P) (S2 := 0)
    (min_le_left _ _) p48 p31 q1 a0 a1 l1 v0 r1 r2 n0 (sq_nonneg _) hI (min_le_right _ _)
    (by
      rw [add_zero]
      exact hf.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl ((le_abs_self _).trans b4)) p48) a0))
    (by
      rw [add_zero]
      have b2' := (le_abs_self _).trans b2
      exact hw.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b2' a0) n0) (mul_nonneg r1 lR)))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b2' (sq_nonneg _)) (mul_nonneg r2 lA))))
    Z.ln_A_le hR h0
  exact key.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end Data

end SGF.SlowText
