module

public import SinkhornGradientFlow.Slow.Force
public import SinkhornGradientFlow.Slow.CurveCalculus
import SinkhornGradientFlow.Plans.RowLaw

/-! # Proposition C.11: the chain rule for the moments along the evolution (l. 17617–17627) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.SlowText.Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

theorem State.time_pos {s : D.Selection} {cs Ccut t : ℝ} {Λ : D.Space} (Z : State s cs Ccut t Λ) : 0 < t := by
  have h := Z.ε.2
  rw [Z.coeff] at h
  exact inv_pos.1 h

/-- one ball for the positions of all states at the time `t` -/
theorem bounded_uniform (D : Data J e e') (Ccut t : ℝ) : ∃ R : ℝ, 0 ≤ R ∧ ∀ (s : D.Selection) (cs : ℝ) (Λ : D.Space) (Z : State s cs Ccut t Λ), ∀ᵐ w ∂Λ.P, ‖Z.X w‖ ≤ R := by
  refine ⟨|D.Kz + t ^ (17 / 4 : ℝ) + 2 * D.L Ccut t|, abs_nonneg _, fun s cs Λ Z => ?_⟩
  filter_upwards [Z.block, Z.last.sup] with w h1 h2
  have e : blocks (Z.X w) = D.site (Λ.lab w).1 + (blocks (Z.X w) - D.site (Λ.lab w).1) := by rw [add_sub_cancel]
  refine (norm_le_blocks_add _).trans ((add_le_add ?_ h2).trans (le_abs_self _))
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (norm_site_le _) h1)

theorem eLpNorm_condMean_le {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (ε : Coeff) (q ν : PTwo V) :
    eLpNorm (condMean ε q ν) 2 q.meas ≤ eLpNorm (fun y : V => y) 2 ν.meas := by
  have h := lintegral_enorm_condMean_sq_le ε q ν
  rw [← TauCeti.eLpNorm_two_sq_eq_lintegral (measurable_condMean ε q ν).aestronglyMeasurable,
    ← TauCeti.eLpNorm_two_sq_eq_lintegral (f := fun y : V => y) aestronglyMeasurable_id] at h
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h

/-- one bound for the speed of all states at the time `t`; it uses only the second moment of the target -/
theorem speed_uniform (D : Data J e e') (Ccut t : ℝ) : ∃ K : ℝ≥0, ∀ (s : D.Selection) (cs : ℝ) (Λ : D.Space) (Z : State s cs Ccut t Λ), eLpNorm Z.V 2 Λ.P ≤ K := by
  obtain ⟨R, R0, hR⟩ := bounded_uniform D Ccut t
  have fin : eLpNorm (fun y : Jt J e e' => y) 2 (D.p t).meas ≠ ⊤ := (D.p t).memLp_id.eLpNorm_ne_top
  have fin' : ENNReal.ofReal (t ^ 2) + ‖(t ^ 48)⁻¹‖ₑ * (eLpNorm (fun y : Jt J e e' => y) 2 (D.p t).meas + ENNReal.ofReal R) ≠ ⊤ := by finiteness
  refine ⟨(ENNReal.ofReal (t ^ 2) + ‖(t ^ 48)⁻¹‖ₑ * (eLpNorm (fun y : Jt J e e' => y) 2 (D.p t).meas + ENNReal.ofReal R)).toNNReal, fun s cs Λ Z => ?_⟩
  rw [ENNReal.coe_toNNReal fin']
  have mv : Measurable fun w => (t ^ 48)⁻¹ • velocity Z.ε Z.q (D.p t) (Z.X w) := ((measurable_velocity _ _ _).comp Z.measX).const_smul (t ^ 48)⁻¹
  have h1 : eLpNorm (fun w => Z.V w - (t ^ 48)⁻¹ • velocity Z.ε Z.q (D.p t) (Z.X w)) 2 Λ.P ≤ ENNReal.ofReal (t ^ 2) :=
    (eLpNorm_le_of_ae_bound (Z.measV.sub mv).aestronglyMeasurable Z.vel).trans (by simp)
  have h2 : eLpNorm (fun w => velocity Z.ε Z.q (D.p t) (Z.X w)) 2 Λ.P ≤ eLpNorm (fun y : Jt J e e' => y) 2 (D.p t).meas + ENNReal.ofReal R := by
    have e1 : eLpNorm (fun w => velocity Z.ε Z.q (D.p t) (Z.X w)) 2 Λ.P = eLpNorm (velocity Z.ε Z.q (D.p t)) 2 Z.q.meas := by
      rw [Z.law]
      exact (eLpNorm_map_measure (measurable_velocity _ _ _).aestronglyMeasurable Z.measX.aemeasurable).symm
    have h3 : eLpNorm (fun y : Jt J e e' => y) 2 Z.q.meas ≤ ENNReal.ofReal R := by
      have : ∀ᵐ x ∂Z.q.meas, ‖x‖ ≤ R := by
        rw [Z.law]
        exact (ae_map_iff Z.measX.aemeasurable (measurableSet_le measurable_norm measurable_const)).2 (hR s cs Λ Z)
      exact (eLpNorm_le_of_ae_bound (f := fun y : Jt J e e' => y) aestronglyMeasurable_id this).trans (by simp)
    rw [e1]
    exact (eLpNorm_sub_le (f := condMean Z.ε Z.q (D.p t)) (g := condMean Z.ε Z.q Z.q) (by norm_num)).trans (add_le_add (eLpNorm_condMean_le _ _ _) ((eLpNorm_condMean_le _ _ _).trans h3))
  have h4 := eLpNorm_add_le (f := fun w => Z.V w - (t ^ 48)⁻¹ • velocity Z.ε Z.q (D.p t) (Z.X w)) (g := fun w => (t ^ 48)⁻¹ • velocity Z.ε Z.q (D.p t) (Z.X w)) (p := 2) (μ := Λ.P) (by norm_num)
  have e2 : ((fun w => Z.V w - (t ^ 48)⁻¹ • velocity Z.ε Z.q (D.p t) (Z.X w)) + fun w => (t ^ 48)⁻¹ • velocity Z.ε Z.q (D.p t) (Z.X w)) = Z.V := funext fun w => sub_add_cancel _ _
  rw [e2] at h4
  refine h4.trans (add_le_add h1 ?_)
  rw [show (fun w => (t ^ 48)⁻¹ • velocity Z.ε Z.q (D.p t) (Z.X w)) = (t ^ 48)⁻¹ • fun w => velocity Z.ε Z.q (D.p t) (Z.X w) from rfl, eLpNorm_const_smul]
  exact mul_le_mul_right h2 _

theorem State.memLp_speed {s : D.Selection} {cs Ccut t : ℝ} {Λ : D.Space} (Z : State s cs Ccut t Λ) : MemLp Z.V 2 Λ.P := by
  obtain ⟨K, hK⟩ := speed_uniform D Ccut t
  exact (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 ((hK s cs Λ Z).trans_lt ENNReal.coe_lt_top)

section run

variable {s : D.Selection} {cs Ccut t : ℝ} {Λ : D.Space} {T : ℝ} (R : Run s cs Ccut t Λ T)

/-- the equation from any starting time -/
theorem Run.eqn' {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ T) : ∀ᵐ w ∂Λ.P, IntervalIntegrable (fun u => (R.st u).V w) volume b c ∧
    ∀ u ∈ Icc b c, (R.st u).X w = (R.st b).X w + ∫ v in b..u, (R.st v).V w := by
  filter_upwards [R.eqn] with w hw
  have i0 := fun u (hu : u ∈ Icc b c) => hw u ⟨hb.trans hu.1, hu.2.trans hc⟩
  have ib := i0 b ⟨le_rfl, hbc⟩
  refine ⟨ib.1.symm.trans (i0 c ⟨hbc, le_rfl⟩).1, fun u hu => ?_⟩
  rw [(i0 u hu).2, ib.2, add_assoc, intervalIntegral.integral_add_adjacent_intervals ib.1 (ib.1.symm.trans (i0 u hu).1)]

theorem Run.integrable_V (b c : ℝ) : Integrable (Function.uncurry fun u w => (R.st u).V w) ((volume.restrict (Ioc b c)).prod Λ.P) := by
  obtain ⟨K, hK⟩ := speed_uniform D Ccut t
  have h1 : ∀ u, eLpNorm (R.st u).V 1 Λ.P ≤ K := fun u => (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)).trans (hK s cs Λ (R.st u))
  have i1 : ∀ u, Integrable (R.st u).V Λ.P := fun u => (R.st u).memLp_speed.integrable (by norm_num)
  refine (integrable_prod_iff R.measV.aestronglyMeasurable).2 ⟨.of_forall fun u => i1 u, ?_⟩
  have m : AEStronglyMeasurable (fun u => ∫ w, ‖Function.uncurry (fun u w => (R.st u).V w) (u, w)‖ ∂Λ.P) (volume.restrict (Ioc b c)) :=
    (R.measV.norm.stronglyMeasurable.integral_prod_right' (f := fun z : ℝ × Λ.Ω => ‖(R.st z.1).V z.2‖)).aestronglyMeasurable
  refine Integrable.of_bound m K (.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  show ∫ w, ‖(R.st u).V w‖ ∂Λ.P ≤ K
  rw [integral_norm_eq_lintegral_eNorm (R.st u).measV.aestronglyMeasurable, ← eLpNorm_one_eq_lintegral_eNorm (R.st u).measV.aestronglyMeasurable]
  exact ENNReal.toReal_le_coe_of_le_coe (h1 u)

/-- the chain rule for the means of a smooth function -/
theorem Run.chain {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ T) {f : Jt J e e' → ℝ} (hf : ContDiff ℝ 1 f) :
    IntervalIntegrable (fun u => ∫ w, ⟪gradient f ((R.st u).X w), (R.st u).V w⟫ ∂Λ.P) volume b c ∧
      ∫ w, f ((R.st c).X w) ∂Λ.P - ∫ w, f ((R.st b).X w) ∂Λ.P = ∫ u in b..c, (∫ w, ⟪gradient f ((R.st u).X w), (R.st u).V w⟫ ∂Λ.P) := by
  obtain ⟨R₀, -, hR⟩ := bounded_uniform D Ccut t
  exact mean_chain hbc R.measX R.measV (fun u _ => hR s cs Λ (R.st u)) (R.integrable_V b c) (R.eqn' hb hbc hc) hf

end run

variable (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs)

include hcs

omit hcs in
/-- **l. 17623–17627**: the chain rule for the moments, integrated in time -/
theorem chain_rule {Ccut t : ℝ} {Λ : D.Space} {T : ℝ} (R : Run s cs Ccut t Λ T) (p : MvPolynomial (Bx J e e' ⊕ Unit) ℝ)
    {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ T) :
    let f : Jt J e e' → ℝ := fun x => MvPolynomial.eval x p
    IntervalIntegrable (fun u => ∫ w, ⟪gradient f ((R.st u).X w), (R.st u).V w⟫ ∂Λ.P) volume b c ∧
      ∫ w, f ((R.st c).X w) ∂Λ.P - ∫ w, f ((R.st b).X w) ∂Λ.P =
        ∫ u in b..c, (∫ w, ⟪gradient f ((R.st u).X w), (R.st u).V w⟫ ∂Λ.P) := by
  exact R.chain hb hbc hc (contDiff_eval p)

end SGF.SlowText.Data
