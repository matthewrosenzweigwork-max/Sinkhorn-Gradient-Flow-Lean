module

public import SinkhornGradientFlow.Slow.Rough
public import SinkhornGradientFlow.Slow.GradFlow
import SinkhornGradientFlow.Independent.PairMoments

/-! # Proposition C.11: the force `∇J₀ + Σ λ_γ ∇b_γ` along a state (l. 17815–17847) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.SlowText

/-- the square integral of a function dominated by three terms -/
theorem sq_integral_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h f g : Ω → ℝ} {A B K n m : ℝ}
    (hh : AEStronglyMeasurable h P) (hf : Integrable (fun w => f w ^ 2) P) (hg : Integrable (fun w => g w ^ 2) P) (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K) (hn : 0 ≤ n) (hm : 0 ≤ m)
    (en : ∫ w, f w ^ 2 ∂P = n ^ 2) (em : ∫ w, g w ^ 2 ∂P = m ^ 2) (b : ∀ᵐ w ∂P, |h w| ≤ A * f w + B * g w + K) :
    Integrable (fun w => h w ^ 2) P ∧ ∫ w, h w ^ 2 ∂P ≤ 3 * (A * n + B * m + K) ^ 2 := by
  have i : Integrable (fun w => 3 * (A ^ 2 * f w ^ 2 + B ^ 2 * g w ^ 2 + K ^ 2)) P := (((hf.const_mul _).add (hg.const_mul _)).add (integrable_const _)).const_mul 3
  have le : ∀ᵐ w ∂P, h w ^ 2 ≤ 3 * (A ^ 2 * f w ^ 2 + B ^ 2 * g w ^ 2 + K ^ 2) := b.mono fun w hw => by
    have h1 : h w ^ 2 ≤ (A * f w + B * g w + K) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2
    nlinarith [sq_nonneg (A * f w - B * g w), sq_nonneg (A * f w - K), sq_nonneg (B * g w - K)]
  have ih : Integrable (fun w => h w ^ 2) P := i.mono' (hh.pow 2) (le.mono fun w hw => by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨ih, (integral_mono_ae ih i le).trans ?_⟩
  have e : ∫ w, 3 * (A ^ 2 * f w ^ 2 + B ^ 2 * g w ^ 2 + K ^ 2) ∂P = 3 * (A ^ 2 * n ^ 2 + B ^ 2 * m ^ 2 + K ^ 2) := by
    rw [integral_const_mul, integral_add (f := fun w => A ^ 2 * f w ^ 2 + B ^ 2 * g w ^ 2) ((hf.const_mul _).add (hg.const_mul _)) (integrable_const _), integral_add (hf.const_mul _) (hg.const_mul _), integral_const_mul, integral_const_mul, en, em]
    simp
  rw [e]
  have := mul_nonneg hA hn
  have := mul_nonneg hB hm
  nlinarith [mul_nonneg (mul_nonneg hA hn) (mul_nonneg hB hm), mul_nonneg (mul_nonneg hA hn) hK, mul_nonneg (mul_nonneg hB hm) hK]

/-- absorbing a small multiple -/
theorem absorb {x y k : ℝ} (hx : 0 ≤ x) (hk : k ≤ 1 / 2) (h : x ≤ y + k * x) : x ≤ 2 * y := by nlinarith

theorem sum_abs_le_card {A : Type*} (I : Finset A) (f : A → ℝ) : ∑ γ ∈ I, |f γ| ≤ √I.card * √(∑ γ ∈ I, f γ ^ 2) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.le_sqrt_of_sq_le ?_
  simpa only [sq_abs] using sq_sum_le_card_mul_sum_sq (s := I) (f := fun γ => |f γ|)

theorem force_algebra {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {T : ℝ} (hT : 0 < T) {v g F G : V} (h : g = F + T • G) : ‖F‖ ≤ T * (‖v + T⁻¹ • g‖ + ‖v‖ + ‖G‖) := by
  have h1 : F = T • ((v + T⁻¹ • g) - v - G) := by
    rw [h, smul_add T⁻¹, smul_smul, inv_mul_cancel₀ hT.ne', one_smul, show v + (T⁻¹ • F + G) - v - G = T⁻¹ • F by abel, smul_smul, mul_inv_cancel₀ hT.ne', one_smul]
  rw [h1, norm_smul, Real.norm_of_nonneg hT.le]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)) hT.le

namespace Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

/-- integrals of functions of the site pair -/
theorem Space.integral_site (Λ : D.Space) (f : Fin D.S.n × Fin D.S'.n → ℝ) : ∫ w, f (Λ.lab w).1 ∂Λ.P = ∑ ij, D.wt ij * f ij := by
  have h1 := Λ.law.integral_comp (f := fun w : D.Lb => f w.1) ((measurable_of_countable f).comp measurable_fst).aestronglyMeasurable
  have : IsProbabilityMeasure (lineGaussian D.B) := by rw [CodePair.line_eq]; infer_instance
  have h2 := CodePair.integral_label D.pair (F := fun w => f w.1) ((measurable_of_countable f).comp measurable_fst) fun ij => (integrable_const (f ij) : Integrable (fun _ : ℝ => f ij) (lineGaussian D.B))
  refine h1.trans (h2.2.trans ?_)
  simp [wt, Fintype.sum_prod_type]

/-- the gradients of the monomials in the new basis -/
theorem gradient_basis (s : D.Selection) {α : Ix J e e'} (hα : α ∈ orders J e e' 1 48) (x : Jt J e e') :
    gradient (monomialAt α) x = ∑ γ ∈ orders J e e' 1 48, s.chg α γ • gradient (s.bas γ) x := by
  have h : (monomialAt α : Jt J e e' → ℝ) = fun x => monomialAt α 0 + ∑ γ ∈ orders J e e' 1 48, s.chg α γ * (s.bas γ x - s.bas γ 0) := funext fun x => by
    rw [← (basis_change s).1 α hα x 0]; ring
  rw [h]
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  refine (HasFDerivAt.fun_sum fun γ _ => ?_).const_add _
  rw [map_smul]
  exact ((((s.contDiff_bas γ (n := 1)).differentiable one_ne_zero x).hasGradientAt.hasFDerivAt).sub_const _).const_mul _

section state

variable {s : D.Selection} {cs Ccut t : ℝ} {Λ : D.Space} (Z : State s cs Ccut t Λ)

theorem State.sum_lam (x : Jt J e e') : ∑ α ∈ orders J e e' 1 48, D.calBD t α (Λ.dRaw Z.X) • gradient (monomialAt α) x = ∑ γ ∈ orders J e e' 1 48, Z.lam γ • gradient (s.bas γ) x := by
  rw [Finset.sum_congr rfl fun α hα => by rw [gradient_basis s hα x]]
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [State.lam, Finset.sum_smul]
  exact Finset.sum_congr rfl fun α _ => by rw [mul_comm]

theorem continuous_gradient_bas (s : D.Selection) (γ : Ix J e e') : Continuous (gradient (s.bas γ)) := continuous_gradient (s.contDiff_bas γ)

omit [NeZero J] in
theorem continuous_combo (I : Finset (Ix J e e')) (c : Ix J e e' → ℝ) : Continuous fun x : Jt J e e' => ∑ α ∈ I, c α • gradient (monomialAt α) x :=
  continuous_finsetSum _ fun α _ => (continuous_gradient (contDiff_monomialAt α)).fun_const_smul _

/-- the gradient of the energy as a function of the position is continuous -/
theorem State.exists_gradE (ht : t ∈ Ioo 0 D.t₁) : ∃ g : Jt J e e' → Jt J e e', Continuous g ∧ ∀ w, Λ.gradE Z.ε t Z.X w = g (Z.X w) := by
  have h0 := continuous_gradient ((D.contDiff_J0 ht Z.ε).of_le (m := 1) (by simp))
  have h1 := continuous_combo (orders J e e' 1 48) fun α => D.calBD t α (Λ.dRaw Z.X)
  have h2 := (continuous_combo (orders J e e' 1 49) fun α => D.bregD t 49 α (Λ.dRaw Z.X)).const_smul (t ^ 48)
  exact ⟨_, (h0.add h1).add h2, fun _ => rfl⟩

end state

variable (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs)

include hcs

/-- the velocities are bounded on almost every label (with a bound that depends on `t`) -/
theorem velocity_bounded (Ccut : ℝ) : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (Z : State s cs Ccut t Λ), ∃ R, ∀ᵐ w ∂Λ.P, ‖Z.V w‖ ≤ R := by
  obtain ⟨C, t₀, t0, h⟩ := gradient_flow s hcs Ccut
  refine ⟨t₀, t0, fun t ht ht₁ Λ Z => ?_⟩
  obtain ⟨g, hg, eg⟩ := Z.exists_gradE ⟨ht.1, ht₁⟩
  obtain ⟨R, hR⟩ := Z.bounded
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Jt J e e') R).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨cP Ccut t C * t + (t ^ 48)⁻¹ * M, ?_⟩
  filter_upwards [h t ht ht₁ Λ Z, hR] with w h1 h2
  have p := pow_pos ht.1 48
  have h3 : ‖(t ^ 48)⁻¹ • Λ.gradE Z.ε t Z.X w‖ ≤ (t ^ 48)⁻¹ * M := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 p.le), eg w]
    exact mul_le_mul_of_nonneg_left (hM _ (by simpa using h2)) (inv_nonneg.2 p.le)
  calc ‖Z.V w‖ = ‖(Z.V w + (t ^ 48)⁻¹ • Λ.gradE Z.ε t Z.X w) - (t ^ 48)⁻¹ • Λ.gradE Z.ε t Z.X w‖ := by rw [add_sub_cancel_right]
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h1 h3)

/-- the equation of motion for the force from `J₀` and `𝓑` -/
theorem force_bound (Ccut : ℝ) : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (Z : State s cs Ccut t Λ), ∀ᵐ w ∂Λ.P,
    ‖gradient (D.J0 Z.ε t) (Z.X w) + ∑ γ ∈ orders J e e' 1 48, Z.lam γ • gradient (s.bas γ) (Z.X w)‖ ≤ t ^ 48 * (‖Z.V w‖ + cP Ccut t C) := by
  obtain ⟨C₁, t₁, t10, h1⟩ := gradient_flow s hcs Ccut
  obtain ⟨t₂, t20, t21, h2⟩ := state_ball (s := s) hcs.1 Ccut
  obtain ⟨M, t₃, t30, h3⟩ := state_moments s hcs Ccut
  obtain ⟨M', hM'⟩ := top_bounded (D := D) M
  obtain ⟨C₂, C₂1, N, hN⟩ := monomial_bounds (orders J e e' 1 49)
  obtain ⟨C, -, hC⟩ : Pl Ccut fun t => cP Ccut t C₁ + (orders J e e' 1 49).card * (|M'| * (C₂ * (3 * EndText.cutL Ccut t) ^ N)) := by pl
  refine ⟨C, min (min t₁ t₂) t₃, lt_min (lt_min t10 t20) t30, fun t ht ht₁ Λ Z => ?_⟩
  have g1 := ht.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have g2 := ht.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have g3 := ht.2.trans_le (min_le_right _ _)
  obtain ⟨L1, ball⟩ := h2 t ⟨ht.1, g2⟩ Λ Z
  have hL : 0 ≤ EndText.cutL Ccut t := by linarith
  have m := (h3 t ⟨ht.1, g3⟩ ht₁ Λ Z).1
  have b := (hM' t ⟨ht.1, ht₁⟩ _ m).2
  have t0 := ht.1.le
  have p := pow_pos ht.1 48
  filter_upwards [h1 t ⟨ht.1, g1⟩ ht₁ Λ Z, ball] with w hw hb
  have hG : ‖∑ α ∈ orders J e e' 1 49, D.bregD t 49 α (Λ.dRaw Z.X) • gradient (monomialAt α) (Z.X w)‖ ≤ (orders J e e' 1 49).card * (|M'| * (C₂ * (3 * EndText.cutL Ccut t) ^ N)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α hα => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (((b α hα).1).trans (le_abs_self _)) ((hN α hα).grad _ (by linarith) _ hb.1) (norm_nonneg _) (abs_nonneg _)
  refine (force_algebra (v := Z.V w) p (show Λ.gradE Z.ε t Z.X w = _ from by rw [Space.gradE, Z.sum_lam])).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ p.le
  have hc := (le_abs_self _).trans (hC t hL)
  have t1 : t ≤ 1 := (g2.trans_le t21).le
  have h4 : cP Ccut t C₁ * t ≤ cP Ccut t C₁ := by
    have : 0 ≤ cP Ccut t C₁ * t := (norm_nonneg _).trans hw
    have : 0 ≤ cP Ccut t C₁ := nonneg_of_mul_nonneg_left this ht.1
    exact mul_le_of_le_one_right this t1
  linarith

end Data

end SGF.SlowText
