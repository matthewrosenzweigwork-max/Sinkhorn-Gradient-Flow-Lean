module

public import SinkhornGradientFlow.Slow.Chain

/-! # Proposition C.11: the energy along the evolution (l. 17746–17760) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.SlowText.Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

section run

variable {s : D.Selection} {cs Ccut t : ℝ} {Λ : D.Space} {T : ℝ} (R : Run s cs Ccut t Λ T)

/-- `𝓑_n` along absolutely continuous moments -/
theorem ac_breg (t : ℝ) (n : ℕ) {m : ℝ → Ix J e e' → ℝ} {b c : ℝ} (hm : ∀ α, AbsolutelyContinuousOnInterval (fun u => m u α) b c) :
    AbsolutelyContinuousOnInterval (fun u => D.breg t n (m u)) b c := by
  have const : ∀ k : ℝ, AbsolutelyContinuousOnInterval (fun _ => k) b c := fun k => (LipschitzWith.const k).lipschitzOnWith.absolutelyContinuousOnInterval
  have h1 := ac_eval (x := fun u => D.point t (m u)) (b := b) (c := c) (fun v => by
    rcases v with α | α
    · exact (const _).add (hm α)
    · exact const _) (Mom.EnU _ n)
  have h2 : AbsolutelyContinuousOnInterval (fun u => ∑ α ∈ orders J e e' 1 n, MvPolynomial.eval (D.base t) (MvPolynomial.pderiv (Sum.inl α) (Mom.EnU _ n)) * m u α) b c := by
    classical
    induction orders J e e' 1 n using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using const 0
    | insert α I hα ih => simp only [Finset.sum_insert hα]; exact ((hm α).const_mul _).add ih
  exact (h1.sub (const _)).sub h2

theorem ac_calB (t : ℝ) {m : ℝ → Ix J e e' → ℝ} {b c : ℝ} (hm : ∀ α, AbsolutelyContinuousOnInterval (fun u => m u α) b c) :
    AbsolutelyContinuousOnInterval (fun u => D.calB t (m u)) b c := by
  have const : ∀ k : ℝ, AbsolutelyContinuousOnInterval (fun _ => k) b c := fun k => (LipschitzWith.const k).lipschitzOnWith.absolutelyContinuousOnInterval
  unfold calB
  induction Finset.Icc 1 48 using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const 0
  | insert n I hn ih => simp only [Finset.sum_insert hn]; exact ((ac_breg t n hm).const_mul _).add ih

/-- the energy is the integral of its derivative -/
theorem Run.energy_ftc (ht : t ∈ Ioo 0 D.t₁) (hV : ∀ u, ∃ R', ∀ᵐ w ∂Λ.P, ‖(R.st u).V w‖ ≤ R') {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ T) :
    IntervalIntegrable (fun u => ∫ w, ⟪Λ.gradE (R.st u).ε t (R.st u).X w, (R.st u).V w⟫ ∂Λ.P) volume b c ∧
      ∫ u in b..c, (∫ w, ⟪Λ.gradE (R.st u).ε t (R.st u).X w, (R.st u).V w⟫ ∂Λ.P) = Λ.energy (R.st c).ε t (R.st c).X - Λ.energy (R.st b).ε t (R.st b).X := by
  obtain ⟨ε, hε⟩ : ∃ ε, ∀ u, (R.st u).ε = ε := ⟨(R.st 0).ε, fun u => Subtype.ext ((R.st u).coeff.trans (R.st 0).coeff.symm)⟩
  simp only [hε]
  have cJ : ContDiff ℝ 1 (D.J0 ε t) := (D.contDiff_J0 ht ε).of_le (by simp)
  have key : ∀ f : Jt J e e' → ℝ, ContDiff ℝ 1 f → AbsolutelyContinuousOnInterval (fun u => ∫ w, f ((R.st u).X w) ∂Λ.P) b c ∧
      ∀ᵐ u, u ∈ uIcc b c → HasDerivAt (fun u => ∫ w, f ((R.st u).X w) ∂Λ.P) (∫ w, ⟪gradient f ((R.st u).X w), (R.st u).V w⟫ ∂Λ.P) u := fun f hf => by
    have h1 := (R.chain hb hbc hc hf).1
    have h2 : ∀ u ∈ Icc b c, ∫ w, f ((R.st u).X w) ∂Λ.P = ∫ w, f ((R.st b).X w) ∂Λ.P + ∫ v in b..u, (∫ w, ⟪gradient f ((R.st v).X w), (R.st v).V w⟫ ∂Λ.P) := fun u hu => by
      rw [← (R.chain hb hu.1 (hu.2.trans hc) hf).2, add_sub_cancel]
    refine ⟨ac_of_dist_le (ac_integral h1) fun x hx y hy => ?_, hasDerivAt_of_eq_integral (X := fun u => ∫ w, f ((R.st u).X w) ∂Λ.P) hbc h1 h2⟩
    rw [uIcc_of_le hbc] at hx hy
    rw [h2 x hx, h2 y hy, dist_add_left]
  have k0 := key _ cJ
  have k1 := fun α : Ix J e e' => key _ (contDiff_monomialAt α)
  have const : ∀ k : ℝ, AbsolutelyContinuousOnInterval (fun _ => k) b c := fun k => (LipschitzWith.const k).lipschitzOnWith.absolutelyContinuousOnInterval
  have acm : ∀ α, AbsolutelyContinuousOnInterval (fun u => Λ.dRaw (R.st u).X α) b c := fun α => (k1 α).1.sub (const _)
  have e : (fun u => Λ.energy ε t (R.st u).X) = fun u => ∫ w, D.J0 ε t ((R.st u).X w) ∂Λ.P - ∫ w, D.J0 ε t (D.at' (Λ.lab w).1 0) ∂Λ.P +
      D.calB t (Λ.dRaw (R.st u).X) + t ^ 48 * D.breg t 49 (Λ.dRaw (R.st u).X) := funext fun u => by
    rw [Space.energy, integral_sub (f := fun w => D.J0 ε t ((R.st u).X w)) ((R.st u).integrable_comp cJ.continuous) (integrable_site Λ _)]
  refine ftc_of_ac (F := fun u => Λ.energy ε t (R.st u).X) ?_ ?_
  · rw [e]
    exact ((k0.1.sub (const _)).add (ac_calB t acm)).add ((ac_breg t 49 acm).const_mul _)
  · rw [e]
    filter_upwards [k0.2, ae_all_iff.2 fun α => (k1 α).2] with u h0 h1 hu
    have h2 := fun α => (h1 α hu).sub_const (rawMoment D.star α)
    have h3 := hasDerivAt_calB_curve (D := D) t (m := fun u => Λ.dRaw (R.st u).X) (r := u) fun α _ => h2 α
    have h4 := hasDerivAt_breg_curve (D := D) t 49 (m := fun u => Λ.dRaw (R.st u).X) (r := u) fun α _ => h2 α
    refine ((((h0 hu).sub_const _).fun_add h3).fun_add (h4.const_mul (t ^ 48))).congr_deriv ?_
    obtain ⟨R₀, hR⟩ := (R.st u).bounded
    obtain ⟨R₁, hR₁⟩ := hV u
    exact (integral_gradE Λ ht ε (R.st u).measX (R.st u).measV hR hR₁).2.symm

theorem State.v_sq_le {K : ℝ≥0} (Z : State s cs Ccut t Λ) (hK : eLpNorm Z.V 2 Λ.P ≤ K) : Z.v ^ 2 ≤ K ^ 2 := by
  have e1 : Z.v ^ 2 = ∫ w, ‖Z.V w‖ ^ 2 ∂Λ.P := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have e2 : ∫⁻ w, ENNReal.ofReal (‖Z.V w‖ ^ 2) ∂Λ.P = eLpNorm Z.V 2 Λ.P ^ 2 := by
    rw [TauCeti.eLpNorm_two_sq_eq_lintegral Z.measV.aestronglyMeasurable]
    exact lintegral_congr fun w => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [e1, integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _) (Z.measV.norm.pow_const 2).aestronglyMeasurable, e2]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((pow_le_pow_left₀ (by positivity) hK 2).trans (le_of_eq ?_))
  rw [ENNReal.ofReal_pow (NNReal.coe_nonneg K), ENNReal.ofReal_coe_nnreal]

theorem Run.integrable_v_sq (b c : ℝ) : IntervalIntegrable (fun u => (R.st u).v ^ 2) volume b c := by
  obtain ⟨K, hK⟩ := speed_uniform D Ccut t
  have m : AEStronglyMeasurable (fun u => ∫ w, ‖(R.st u).V w‖ ^ 2 ∂Λ.P) (volume.restrict (uIoc b c)) :=
    ((R.measV.norm.pow_const 2).stronglyMeasurable.integral_prod_right' (f := fun z : ℝ × Λ.Ω => ‖(R.st z.1).V z.2‖ ^ 2)).aestronglyMeasurable
  have e : (fun u => (R.st u).v ^ 2) = fun u => ∫ w, ‖(R.st u).V w‖ ^ 2 ∂Λ.P := funext fun u => Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  rw [intervalIntegrable_iff]
  have : IsFiniteMeasure (volume.restrict (uIoc b c)) := isFiniteMeasure_restrict.2 (by simp [uIoc])
  refine Integrable.of_bound (by rw [e]; exact m) (K ^ 2) (.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (R.st u).v_sq_le (hK s cs Λ _)

end run

variable (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs)

include hcs

omit hcs in
/-- the pairing of the gradient with the velocity -/
theorem State.dissipation {Ccut t r : ℝ} {Λ : D.Space} (Z : State s cs Ccut t Λ) (i : Integrable (fun w => ⟪Λ.gradE Z.ε t Z.X w, Z.V w⟫) Λ.P)
    (h : ∀ᵐ w ∂Λ.P, ‖Z.V w + (t ^ 48)⁻¹ • Λ.gradE Z.ε t Z.X w‖ ≤ r) :
    ∫ w, ⟪Λ.gradE Z.ε t Z.X w, Z.V w⟫ ∂Λ.P ≤ t ^ 48 * (-(1 / 2) * Z.v ^ 2 + 1 / 2 * r ^ 2) := by
  have p : 0 < t ^ 48 := pow_pos Z.time_pos 48
  have e1 : Z.v ^ 2 = ∫ w, ‖Z.V w‖ ^ 2 ∂Λ.P := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have i2 : Integrable (fun w => ‖Z.V w‖ ^ 2) Λ.P := Z.memLp_speed.integrable_norm_pow (by norm_num)
  have i3 : Integrable (fun w => t ^ 48 * (-(1 / 2) * ‖Z.V w‖ ^ 2 + 1 / 2 * r ^ 2)) Λ.P := ((i2.const_mul _).add (integrable_const _)).const_mul _
  refine (integral_mono_ae i i3 (h.mono fun w hw => ?_)).trans (le_of_eq ?_)
  · have e2 : Λ.gradE Z.ε t Z.X w = t ^ 48 • ((Z.V w + (t ^ 48)⁻¹ • Λ.gradE Z.ε t Z.X w) - Z.V w) := by
      rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ p.ne', one_smul]
    dsimp only
    rw [e2, real_inner_smul_left]
    refine mul_le_mul_of_nonneg_left ?_ p.le
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    have h3 := (real_inner_le_norm (Z.V w + (t ^ 48)⁻¹ • Λ.gradE Z.ε t Z.X w) (Z.V w)).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
    nlinarith [sq_nonneg (r - ‖Z.V w‖)]
  · rw [integral_const_mul, integral_add (i2.const_mul _) (integrable_const _), integral_const_mul, e1, integral_const, probReal_univ, one_smul]

/-- **l. 17746–17760, (ng:eq:energy-ineq), second formula**, integrated in time -/
theorem energy_decay (Ccut : ℝ) : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (T : ℝ)
    (R : Run s cs Ccut t Λ T), IntervalIntegrable (fun u => (R.st u).v ^ 2) volume 0 T ∧ ∀ b c, 0 ≤ b → b ≤ c → c ≤ T →
      (R.st c).en - (R.st b).en ≤ ∫ u in b..c, (-(1 / 2) * (R.st u).v ^ 2 + cP Ccut t C * t ^ 2) := by
  obtain ⟨C, t₁, t10, h1⟩ := gradient_flow s hcs Ccut
  obtain ⟨t₂, t20, h2⟩ := velocity_bounded s hcs Ccut
  obtain ⟨t₃, t30, -, h3⟩ := state_ball (s := s) hcs.1 Ccut
  obtain ⟨C', -, hP⟩ : Pl Ccut fun t => 1 / 2 * cP Ccut t C ^ 2 := by pl
  refine ⟨C', min t₁ (min t₂ t₃), lt_min t10 (lt_min t20 t30), fun t ht ht₁ Λ T R => ⟨R.integrable_v_sq 0 T, fun b c hb hbc hc => ?_⟩⟩
  simp only [mem_Ioo, lt_min_iff] at ht
  obtain ⟨t0, g1, g2, g3⟩ := ht
  have p : 0 < t ^ 48 := pow_pos t0 48
  have hL := (h3 t ⟨t0, g3⟩ Λ (R.st 0)).1
  have hc' := (le_abs_self _).trans (hP t (by linarith))
  obtain ⟨i1, e1⟩ := R.energy_ftc ⟨t0, ht₁⟩ (fun u => h2 t ⟨t0, g2⟩ ht₁ Λ (R.st u)) hb hbc hc
  have e2 : (R.st c).en - (R.st b).en = ∫ u in b..c, (t ^ 48)⁻¹ * (∫ w, ⟪Λ.gradE (R.st u).ε t (R.st u).X w, (R.st u).V w⟫ ∂Λ.P) := by
    rw [intervalIntegral.integral_const_mul, e1, State.en, State.en, mul_sub]
  rw [e2]
  refine intervalIntegral.integral_mono_on hbc (i1.const_mul _) (((R.integrable_v_sq b c).const_mul _).add intervalIntegrable_const) fun u _ => ?_
  obtain ⟨R₀, hR⟩ := (R.st u).bounded
  obtain ⟨R₁, hR₁⟩ := h2 t ⟨t0, g2⟩ ht₁ Λ (R.st u)
  have d := (R.st u).dissipation s (integral_gradE Λ ⟨t0, ht₁⟩ _ (R.st u).measX (R.st u).measV hR hR₁).1 (h1 t ⟨t0, g1⟩ ht₁ Λ (R.st u))
  have h4 := mul_le_mul_of_nonneg_left d (inv_nonneg.2 p.le)
  rw [inv_mul_cancel_left₀ p.ne'] at h4
  have h5 := mul_le_mul_of_nonneg_right hc' (sq_nonneg t)
  rw [mul_pow] at h4
  linarith

end SGF.SlowText.Data
