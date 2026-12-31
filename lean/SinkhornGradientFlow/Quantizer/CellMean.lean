module
public import SinkhornGradientFlow.DefsB.Rest3
import SinkhornGradientFlow.Stationary.LineWeight

/-! # Conditional means of the cells

Manuscript, lines 12612–12659: the conditional mean `m(a,b)` of the target on an interval lies between its endpoints,
is strictly increasing in each of them, and satisfies `m(a+t,b+t) < m(a,b) + t`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF

/-- the open interval between two extended reals -/
@[expose] def cell (a b : EReal) : Set ℝ := {y : ℝ | a < y ∧ (y : EReal) < b}

theorem isOpen_cell (a b : EReal) : IsOpen (cell a b) :=
  (isOpen_lt continuous_const continuous_coe_real_ereal).inter (isOpen_lt continuous_coe_real_ereal continuous_const)

theorem measurableSet_cell (a b : EReal) : MeasurableSet (cell a b) := (isOpen_cell a b).measurableSet

theorem cell_nonempty {a b : EReal} (h : a < b) : (cell a b).Nonempty := by
  obtain ⟨y, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 h
  exact ⟨y, h1, h2⟩

theorem cell_eq_empty {a b : EReal} (h : b ≤ a) : cell a b = ∅ :=
  eq_empty_of_forall_notMem fun _ hy => not_lt.2 h (hy.1.trans hy.2)

theorem cellMean_def (p : Measure ℝ) (a b : EReal) : cellMean p a b = (p.real (cell a b))⁻¹ * ∫ y in cell a b, y ∂p := rfl

variable {p : PTwo ℝ} {U : ℝ → ℝ} (hp : HasPotential p U)
include hp

theorem HasPotential.absolutelyContinuous_line : p.meas ≪ volume := by
  rw [show p.meas = _ from hp]; exact tilted_absolutelyContinuous _ _

theorem HasPotential.nullSingleton_line : NullSingletonClass p.meas := ⟨fun _ => hp.absolutelyContinuous_line Real.volume_singleton⟩

theorem HasPotential.cell_pos {a b : EReal} (h : a < b) : 0 < p.meas.real (cell a b) := by
  rw [measureReal_def, ENNReal.toReal_pos_iff]
  refine ⟨pos_iff_ne_zero.2 fun h0 => ?_, measure_lt_top _ _⟩
  exact ((isOpen_cell a b).measure_pos volume (cell_nonempty h)).ne' (hp.volume_absolutelyContinuous_line h0)

omit hp in
theorem integrable_id_PTwo (p : PTwo ℝ) : Integrable (fun y : ℝ => y) p.meas := p.memLp_id.integrable (by norm_num)

omit hp in
theorem integrable_sq_PTwo (p : PTwo ℝ) (c : ℝ) : Integrable (fun y : ℝ => (y - c) ^ 2) p.meas :=
  (p.memLp_id.sub (memLp_const c)).integrable_sq

/-- the first moment about the conditional mean vanishes -/
theorem HasPotential.integral_sub_cellMean {a b : EReal} (h : a < b) (c : ℝ) :
    ∫ y in cell a b, (y - c) ∂p.meas = p.meas.real (cell a b) * (cellMean p.meas a b - c) := by
  have h0 := hp.cell_pos h
  rw [integral_sub (integrable_id_PTwo p).integrableOn (integrable_const _), setIntegral_const, cellMean_def, mul_sub, mul_inv_cancel_left₀ h0.ne',
    smul_eq_mul]

omit hp in
theorem integrable_sub_PTwo (p : PTwo ℝ) (c : ℝ) : Integrable (fun y : ℝ => y - c) p.meas := (integrable_id_PTwo p).sub (integrable_const c)

theorem HasPotential.lt_cellMean {a : ℝ} {b : EReal} (h : (a : EReal) < b) : a < cellMean p.meas a b := by
  have h0 := hp.cell_pos h
  have h1 := hp.integral_sub_cellMean h a
  have h2 : 0 < ∫ y in cell a b, (y - a) ∂p.meas := by
    rw [integral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' (measurableSet_cell _ _)).2 (ae_of_all _ fun y hy => ?_))
      (integrable_sub_PTwo p a).integrableOn]
    · refine lt_of_lt_of_le (ENNReal.toReal_pos_iff.1 h0).1 ?_
      rw [Measure.restrict_apply' (measurableSet_cell _ _)]
      exact measure_mono fun y hy => ⟨sub_ne_zero.2 (EReal.coe_lt_coe_iff.1 hy.1).ne', hy⟩
    · exact sub_nonneg.2 (EReal.coe_lt_coe_iff.1 hy.1).le
  rw [h1] at h2
  linarith [pos_of_mul_pos_right h2 h0.le]

theorem HasPotential.cellMean_lt {a : EReal} {b : ℝ} (h : a < b) : cellMean p.meas a b < b := by
  have h0 := hp.cell_pos h
  have h1 := hp.integral_sub_cellMean h b
  have hi : Integrable (fun y : ℝ => b - y) p.meas := (integrable_const b).sub (integrable_id_PTwo p)
  have h2 : 0 < ∫ y in cell a b, (b - y) ∂p.meas := by
    rw [integral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' (measurableSet_cell _ _)).2 (ae_of_all _ fun y hy => ?_))
      hi.integrableOn]
    · refine lt_of_lt_of_le (ENNReal.toReal_pos_iff.1 h0).1 ?_
      rw [Measure.restrict_apply' (measurableSet_cell _ _)]
      exact measure_mono fun y hy => ⟨sub_ne_zero.2 (EReal.coe_lt_coe_iff.1 hy.2).ne', hy⟩
    · exact sub_nonneg.2 (EReal.coe_lt_coe_iff.1 hy.2).le
  have h3 : ∫ y in cell a b, (b - y) ∂p.meas = -∫ y in cell a b, (y - b) ∂p.meas := by
    rw [← integral_neg]; simp only [neg_sub]
  rw [h3, h1, ← mul_neg] at h2
  linarith [pos_of_mul_pos_right h2 h0.le]

/-- the conditional mean lies strictly between the endpoints -/
theorem HasPotential.coe_lt_cellMean {a b : EReal} (h : a < b) : a < (cellMean p.meas a b : ℝ) := by
  induction a with
  | bot => exact EReal.bot_lt_coe _
  | coe a => exact EReal.coe_lt_coe_iff.2 (hp.lt_cellMean h)
  | top => exact absurd h not_top_lt

theorem HasPotential.cellMean_lt_coe {a b : EReal} (h : a < b) : (cellMean p.meas a b : ℝ) < b := by
  induction b with
  | bot => exact absurd h not_lt_bot
  | coe b => exact EReal.coe_lt_coe_iff.2 (hp.cellMean_lt h)
  | top => exact EReal.coe_lt_top _

/-- splitting a cell at an interior point -/
theorem HasPotential.setIntegral_cell_split {a c : EReal} {b : ℝ} (hab : a < b) (hbc : b < c) {F : ℝ → ℝ} (hF : Integrable F p.meas) :
    ∫ y in cell a c, F y ∂p.meas = ∫ y in cell a b, F y ∂p.meas + ∫ y in cell b c, F y ∂p.meas := by
  have := hp.nullSingleton_line
  have hd : Disjoint (cell a b) (cell b c) := disjoint_left.2 fun y h1 h2 => lt_asymm h1.2 h2.1
  rw [← setIntegral_union hd (measurableSet_cell _ _) hF.integrableOn hF.integrableOn]
  refine setIntegral_congr_set ?_
  have h1 : (cell a c : Set ℝ) \ {b} = cell a b ∪ cell b c := by
    ext y
    simp only [cell, Set.mem_sdiff, mem_setOf_eq, mem_singleton_iff, mem_union]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases lt_or_gt_of_ne h3 with h | h
      · exact .inl ⟨h1, EReal.coe_lt_coe_iff.2 h⟩
      · exact .inr ⟨EReal.coe_lt_coe_iff.2 h, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨⟨h1, h2.trans hbc⟩, (EReal.coe_lt_coe_iff.1 h2).ne⟩
      · exact ⟨⟨hab.trans h1, h2⟩, (EReal.coe_lt_coe_iff.1 h1).ne'⟩
  rw [← h1]
  exact (sdiff_null_ae_eq_self (measure_singleton b)).symm

theorem HasPotential.real_cell_split {a c : EReal} {b : ℝ} (hab : a < b) (hbc : b < c) :
    p.meas.real (cell a c) = p.meas.real (cell a b) + p.meas.real (cell b c) := by
  have := hp.setIntegral_cell_split hab hbc (integrable_const 1)
  simpa using this

/-- the mean of a cell lies strictly between the means of its two parts -/
theorem HasPotential.cellMean_split {a c : EReal} {b : ℝ} (hab : a < b) (hbc : b < c) :
    cellMean p.meas a b < cellMean p.meas a c ∧ cellMean p.meas a c < cellMean p.meas b c := by
  have h1 := hp.cell_pos hab
  have h2 := hp.cell_pos hbc
  have h3 := hp.cellMean_lt hab
  have h4 := hp.lt_cellMean hbc
  have e := hp.integral_sub_cellMean (hab.trans hbc) (cellMean p.meas a c)
  rw [sub_self, mul_zero, hp.setIntegral_cell_split hab hbc (integrable_sub_PTwo p _), hp.integral_sub_cellMean hab,
    hp.integral_sub_cellMean hbc] at e
  constructor <;> by_contra hc <;> rw [not_lt] at hc
  · nlinarith [mul_nonneg h1.le (sub_nonneg.2 hc), mul_pos h2 (sub_pos.2 (hc.trans_lt (h3.trans h4)))]
  · nlinarith [mul_nonneg h2.le (sub_nonneg.2 hc), mul_pos h1 (sub_pos.2 ((h3.trans h4).trans_le hc))]

/-- the conditional mean increases strictly in each endpoint -/
theorem HasPotential.cellMean_lt_right {a b c : EReal} (hab : a < b) (hbc : b < c) : cellMean p.meas a b < cellMean p.meas a c := by
  induction b with
  | bot => exact absurd hab not_lt_bot
  | coe b => exact (hp.cellMean_split hab hbc).1
  | top => exact absurd hbc not_top_lt

theorem HasPotential.cellMean_lt_left {a b c : EReal} (hab : a < b) (hbc : b < c) : cellMean p.meas a c < cellMean p.meas b c := by
  induction b with
  | bot => exact absurd hab not_lt_bot
  | coe b => exact (hp.cellMean_split hab hbc).2
  | top => exact absurd hbc not_top_lt

theorem HasPotential.cellMean_mono {a b a' b' : EReal} (hab : a < b) (hab' : a' < b') (ha : a ≤ a') (hb : b ≤ b') :
    cellMean p.meas a b ≤ cellMean p.meas a' b' := by
  have h1 : cellMean p.meas a b ≤ cellMean p.meas a b' := by
    rcases hb.eq_or_lt with rfl | h
    · rfl
    · exact (hp.cellMean_lt_right hab h).le
  refine h1.trans ?_
  rcases ha.eq_or_lt with rfl | h
  · rfl
  · exact (hp.cellMean_lt_left h hab').le

theorem HasPotential.cellMean_eq_iff {a b a' b' : EReal} (hab : a < b) (hab' : a' < b') (ha : a ≤ a') (hb : b ≤ b')
    (h : cellMean p.meas a' b' ≤ cellMean p.meas a b) : a = a' ∧ b = b' := by
  constructor
  · by_contra hn
    have h1 := hp.cellMean_lt_left (lt_of_le_of_ne ha hn) hab'
    exact absurd (h.trans (hp.cellMean_mono hab ((lt_of_le_of_ne ha hn).trans hab') le_rfl hb)) (not_le.2 h1)
  · by_contra hn
    have h1 := hp.cellMean_lt_right hab (lt_of_le_of_ne hb hn)
    exact absurd ((hp.cellMean_mono (hab.trans (lt_of_le_of_ne hb hn)) hab' ha le_rfl).trans h) (not_le.2 h1)

/-- the conditional mean by the potential -/
theorem HasPotential.setIntegral_cell (a b : EReal) (F : ℝ → ℝ) :
    ∫ y in cell a b, F y ∂p.meas = (∫ y, Real.exp (-U y))⁻¹ * ∫ y in cell a b, F y * Real.exp (-U y) := by
  rw [show p.meas = _ from hp, setIntegral_tilted, ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_cell _ _) fun y _ => ?_
  simp only [smul_eq_mul]; ring

theorem HasPotential.integrable_mul_exp {F : ℝ → ℝ} (hF : Integrable F p.meas) : Integrable fun y => F y * Real.exp (-U y) := by
  have h1 := hF
  rw [show p.meas = _ from hp, integrable_tilted_iff hp.integrable_exp_neg_line] at h1
  exact h1.congr (ae_of_all _ fun y => by simp only [smul_eq_mul]; ring)

omit hp in
theorem coe_add_lt_coe_add_iff {a b : EReal} (t : ℝ) : a + (t : EReal) < b + t ↔ a < b := by
  refine ⟨fun h => ?_, fun h => EReal.add_lt_add_right_coe h t⟩
  by_contra hn
  exact absurd h (not_lt.2 (add_le_add_left (not_lt.1 hn) _))

/-- the translation inequality `m(a+t, b+t) < m(a,b) + t` -/
theorem HasPotential.cellMean_add_lt (hU : StrictConvexOn ℝ univ U) {a b : EReal} (hab : a < b) {t : ℝ} (ht : 0 < t) :
    cellMean p.meas (a + t) (b + t) < cellMean p.meas a b + t := by
  have hZ := integral_exp_pos hp.integrable_exp_neg_line
  have hab' : a + (t : EReal) < b + t := EReal.add_lt_add_right_coe hab t
  set M := cellMean p.meas a b with hM
  -- the moment of the translated cell
  have h1 := hp.integral_sub_cellMean hab' (M + t)
  have h0 := hp.cell_pos hab'
  suffices h : ∫ y in cell (a + t) (b + t), (y - (M + t)) ∂p.meas < 0 by
    rw [h1] at h
    linarith [neg_of_mul_neg_right h h0.le]
  rw [hp.setIntegral_cell]
  refine mul_neg_of_pos_of_neg (inv_pos.2 hZ) ?_
  have hpre : cell a b = (fun y => y + t) ⁻¹' cell (a + t) (b + t) := by
    ext y
    simp only [cell, mem_setOf_eq, mem_preimage, EReal.coe_add]
    rw [coe_add_lt_coe_add_iff, coe_add_lt_coe_add_iff]
  have h2 : ∫ y in cell (a + t) (b + t), (y - (M + t)) * Real.exp (-U y) = ∫ y in cell a b, (y - M) * Real.exp (-U (y + t)) := by
    rw [hpre, ← (measurePreserving_add_right volume t).setIntegral_preimage_emb (measurableEmbedding_addRight t)]
    refine setIntegral_congr_fun ((measurableSet_cell _ _).preimage (by fun_prop)) fun y _ => ?_
    congr 1; ring
  rw [h2]
  -- the ratio of the densities decreases
  set r : ℝ → ℝ := fun y => Real.exp (U y - U (y + t)) with hr
  have hanti : StrictAnti r := fun y z hyz => by
    refine Real.exp_lt_exp.2 ?_
    have hD : 0 < z + t - y := by linarith
    have hne : y ≠ z + t := by linarith
    have ha : 0 < t / (z + t - y) := by positivity
    have hb : 0 < (z - y) / (z + t - y) := div_pos (by linarith) hD
    have hab1 : t / (z + t - y) + (z - y) / (z + t - y) = 1 := by field_simp; ring
    have k1 := hU.2 (mem_univ y) (mem_univ (z + t)) hne ha hb hab1
    have k2 := hU.2 (mem_univ y) (mem_univ (z + t)) hne hb ha (by rw [add_comm]; exact hab1)
    have e1 : (t / (z + t - y)) • y + ((z - y) / (z + t - y)) • (z + t) = z := by simp only [smul_eq_mul]; field_simp; ring
    have e2 : ((z - y) / (z + t - y)) • y + (t / (z + t - y)) • (z + t) = y + t := by simp only [smul_eq_mul]; field_simp; ring
    rw [e1] at k1; rw [e2] at k2
    simp only [smul_eq_mul] at k1 k2
    have e3 : t / (z + t - y) * U y + (z - y) / (z + t - y) * U y = U y := by rw [← add_mul, hab1, one_mul]
    have e4 : t / (z + t - y) * U (z + t) + (z - y) / (z + t - y) * U (z + t) = U (z + t) := by rw [← add_mul, hab1, one_mul]
    linarith
  have i1 : Integrable fun y => (y - M) * Real.exp (-U y) := hp.integrable_mul_exp (integrable_sub_PTwo p M)
  have i2 : Integrable fun y => (y - M) * Real.exp (-U (y + t)) := by
    have := (hp.integrable_mul_exp (integrable_sub_PTwo p (M + t))).comp_add_right t
    refine this.congr (ae_of_all _ fun y => ?_)
    simp only; congr 1; ring
  have h3 : ∫ y in cell a b, (y - M) * Real.exp (-U y) = 0 := by
    have h4 := hp.integral_sub_cellMean hab M
    rw [← hM, sub_self, mul_zero, hp.setIntegral_cell] at h4
    exact (mul_eq_zero.1 h4).resolve_left (inv_pos.2 hZ).ne'
  have h5 : ∫ y in cell a b, (y - M) * Real.exp (-U (y + t)) = -∫ y in cell a b, (y - M) * (r M - r y) * Real.exp (-U y) := by
    have e (y : ℝ) : (y - M) * (r M - r y) * Real.exp (-U y) = r M * ((y - M) * Real.exp (-U y)) - (y - M) * Real.exp (-U (y + t)) := by
      have : r y * Real.exp (-U y) = Real.exp (-U (y + t)) := by rw [hr, ← Real.exp_add]; congr 1; ring
      rw [← this]; ring
    simp only [e]
    rw [integral_sub (i1.const_mul _).integrableOn i2.integrableOn, integral_const_mul, h3]; ring
  rw [h5, neg_neg_iff_pos]
  have hnn (y : ℝ) : 0 ≤ (y - M) * (r M - r y) * Real.exp (-U y) := by
    refine mul_nonneg ?_ (Real.exp_pos _).le
    rcases le_total y M with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hanti.antitone h])
    · exact mul_nonneg (by linarith) (by linarith [hanti.antitone h])
  have i3 : Integrable fun y => (y - M) * (r M - r y) * Real.exp (-U y) := by
    refine ((i1.const_mul (r M)).sub i2).congr (ae_of_all _ fun y => ?_)
    have : r y * Real.exp (-U y) = Real.exp (-U (y + t)) := by rw [hr, ← Real.exp_add]; congr 1; ring
    simp only [Pi.sub_apply]; rw [← this]; ring
  rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ hnn) i3.integrableOn, Measure.restrict_apply' (measurableSet_cell _ _)]
  have h6 : cell a b \ {M} ⊆ (Function.support fun y => (y - M) * (r M - r y) * Real.exp (-U y)) ∩ cell a b := fun y hy => by
    refine ⟨mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hy.2) (sub_ne_zero.2 fun h => hy.2 (hanti.injective h).symm)) (Real.exp_pos _).ne', hy.1⟩
  refine lt_of_lt_of_le ?_ (measure_mono h6)
  rw [measure_sdiff_null Real.volume_singleton]
  exact (isOpen_cell a b).measure_pos volume (cell_nonempty hab)

end SGF
