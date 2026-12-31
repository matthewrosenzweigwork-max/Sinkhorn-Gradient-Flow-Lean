module
public import SinkhornGradientFlow.Quantizer.CellMean

/-! # The quadratic error of a cell

Manuscript, lines 12606–12628: the error of a cell is continuous in the endpoints, also at an empty cell, so optimal
partitions exist; splitting a cell decreases the error strictly. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF

variable {p : PTwo ℝ} {U : ℝ → ℝ} (hp : HasPotential p U)

theorem cellMean_self (p : Measure ℝ) (a : EReal) : cellMean p a a = 0 := by simp [cellMean_def, cell_eq_empty le_rfl]

theorem cellError_def (p : Measure ℝ) (a b : EReal) : cellError p a b = ∫ y in cell a b, (y - cellMean p a b) ^ 2 ∂p := rfl

theorem cellError_self (p : Measure ℝ) (a : EReal) : cellError p a a = 0 := by simp [cellError_def, cell_eq_empty le_rfl]

theorem cellError_nonneg (p : Measure ℝ) (a b : EReal) : 0 ≤ cellError p a b := integral_nonneg fun _ => sq_nonneg _

include hp

/-- the second moment of a cell about any point -/
theorem HasPotential.setIntegral_sq_sub {a b : EReal} (h : a ≤ b) (c : ℝ) :
    ∫ y in cell a b, (y - c) ^ 2 ∂p.meas = cellError p.meas a b + p.meas.real (cell a b) * (cellMean p.meas a b - c) ^ 2 := by
  rcases h.eq_or_lt with rfl | h
  · simp [cellError_def, cell_eq_empty le_rfl]
  set m := cellMean p.meas a b with hm
  have e (y : ℝ) : (y - c) ^ 2 = (y - m) ^ 2 + (2 * (m - c) * (y - m) + (m - c) ^ 2) := by ring
  have i1 : Integrable (fun y : ℝ => 2 * (m - c) * (y - m)) p.meas := (integrable_sub_PTwo p m).const_mul _
  have i2 : Integrable (fun y : ℝ => 2 * (m - c) * (y - m) + (m - c) ^ 2) p.meas := i1.add (integrable_const _)
  rw [integral_congr_ae (ae_of_all _ e), integral_add (integrable_sq_PTwo p m).integrableOn i2.integrableOn, integral_add i1.integrableOn (integrable_const _), integral_const_mul,
    hp.integral_sub_cellMean h, ← hm, sub_self, mul_zero, mul_zero, zero_add, setIntegral_const, smul_eq_mul]
  rfl

theorem HasPotential.cellError_le {a b : EReal} (h : a ≤ b) (c : ℝ) : cellError p.meas a b ≤ ∫ y in cell a b, (y - c) ^ 2 ∂p.meas := by
  rw [hp.setIntegral_sq_sub h c]
  exact le_add_of_nonneg_right (mul_nonneg measureReal_nonneg (sq_nonneg _))

/-- splitting a cell decreases the error strictly -/
theorem HasPotential.cellError_split_lt {a c : EReal} {b : ℝ} (hab : a < b) (hbc : b < c) :
    cellError p.meas a b + cellError p.meas b c < cellError p.meas a c := by
  have h1 := hp.setIntegral_cell_split hab hbc (integrable_sq_PTwo p (cellMean p.meas a c))
  rw [← cellError_def, hp.setIntegral_sq_sub hab.le, hp.setIntegral_sq_sub hbc.le] at h1
  have h2 := hp.cell_pos hab
  have h3 := hp.cell_pos hbc
  obtain ⟨h4, h5⟩ := hp.cellMean_split hab hbc
  have h6 := mul_pos h2 (pow_pos (sub_pos.2 h4) 2)
  have h7 := mul_pos h3 (pow_pos (sub_pos.2 h5) 2)
  have e : (cellMean p.meas a b - cellMean p.meas a c) ^ 2 = (cellMean p.meas a c - cellMean p.meas a b) ^ 2 := by ring
  rw [e] at h1
  linarith

/-- integrals over the lower cells are continuous in the endpoint -/
theorem HasPotential.continuous_setIntegral_lower {F : ℝ → ℝ} (hF : Integrable F p.meas) :
    Continuous fun a : EReal => ∫ y in cell ⊥ a, F y ∂p.meas := by
  have := hp.nullSingleton_line
  simp only [← integral_indicator (measurableSet_cell _ _)]
  refine continuous_iff_continuousAt.2 fun a₀ => ?_
  refine continuousAt_of_dominated (bound := fun y => ‖F y‖) (Eventually.of_forall fun a => (hF.indicator (measurableSet_cell _ _)).1)
    (Eventually.of_forall fun a => ae_of_all _ fun y => norm_indicator_le_norm_self _ _) hF.norm ?_
  have h1 : ∀ᵐ y : ℝ ∂p.meas, (y : EReal) ≠ a₀ := by
    induction a₀ with
    | bot => exact ae_of_all _ fun y => EReal.coe_ne_bot y
    | coe a => exact (Measure.ae_ne p.meas a).mono fun y hy h => hy (EReal.coe_injective h)
    | top => exact ae_of_all _ fun y => EReal.coe_ne_top y
  filter_upwards [h1] with y hy
  rcases lt_or_gt_of_ne hy with h | h
  · refine (tendsto_const_nhds (x := F y)).congr' ?_ |>.trans (le_of_eq ?_)
    · filter_upwards [lt_mem_nhds h] with a ha
      exact (indicator_of_mem (show y ∈ cell ⊥ a from ⟨EReal.bot_lt_coe y, ha⟩) F).symm
    · simp only; rw [indicator_of_mem (show y ∈ cell ⊥ a₀ from ⟨EReal.bot_lt_coe y, h⟩) F]
  · refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_ |>.trans (le_of_eq ?_)
    · filter_upwards [gt_mem_nhds h] with a ha
      exact (indicator_of_notMem (show y ∉ cell ⊥ a from fun h' => lt_asymm h'.2 ha) F).symm
    · simp only; rw [indicator_of_notMem (show y ∉ cell ⊥ a₀ from fun h' => lt_asymm h'.2 h) F]

theorem HasPotential.setIntegral_cell_eq_sub {F : ℝ → ℝ} (hF : Integrable F p.meas) {a b : EReal} (h : a ≤ b) :
    ∫ y in cell a b, F y ∂p.meas = ∫ y in cell ⊥ b, F y ∂p.meas - ∫ y in cell ⊥ a, F y ∂p.meas := by
  rcases h.eq_or_lt with rfl | h
  · simp [cell_eq_empty le_rfl]
  induction a with
  | bot => simp [cell_eq_empty le_rfl]
  | coe a => rw [hp.setIntegral_cell_split (EReal.bot_lt_coe a) h hF]; ring
  | top => exact absurd h not_top_lt

theorem HasPotential.continuousOn_setIntegral_cell {F : ℝ → ℝ} (hF : Integrable F p.meas) :
    ContinuousOn (fun x : EReal × EReal => ∫ y in cell x.1 x.2, F y ∂p.meas) {x | x.1 ≤ x.2} := by
  refine ContinuousOn.congr ?_ fun x hx => hp.setIntegral_cell_eq_sub hF hx
  exact (((hp.continuous_setIntegral_lower hF).comp continuous_snd).sub ((hp.continuous_setIntegral_lower hF).comp continuous_fst)).continuousOn

theorem HasPotential.continuousOn_real_cell : ContinuousOn (fun x : EReal × EReal => p.meas.real (cell x.1 x.2)) {x | x.1 ≤ x.2} := by
  have := hp.continuousOn_setIntegral_cell (integrable_const (1 : ℝ))
  simpa using this

/-- the conditional mean is continuous on nonempty cells -/
theorem HasPotential.continuousOn_cellMean : ContinuousOn (fun x : EReal × EReal => cellMean p.meas x.1 x.2) {x | x.1 < x.2} := by
  have hs : {x : EReal × EReal | x.1 < x.2} ⊆ {x | x.1 ≤ x.2} := fun x (hx : x.1 < x.2) => show x.1 ≤ x.2 from hx.le
  exact ((hp.continuousOn_real_cell.mono hs).inv₀ fun x hx => (hp.cell_pos hx).ne').mul
    ((hp.continuousOn_setIntegral_cell (integrable_id_PTwo p)).mono hs)

/-- the error of a cell is continuous in the endpoints, also at an empty cell -/
theorem HasPotential.continuousOn_cellError : ContinuousOn (fun x : EReal × EReal => cellError p.meas x.1 x.2) {x | x.1 ≤ x.2} := by
  have h2 := hp.continuousOn_setIntegral_cell (integrable_sq_PTwo p 0)
  rintro ⟨a, b⟩ (h : a ≤ b)
  rcases h.eq_or_lt with rfl | h
  · have h3 := h2 (a, a) (le_refl a)
    simp only [ContinuousWithinAt, cellError_self, cell_eq_empty le_rfl, Measure.restrict_empty, integral_zero_measure] at h3 ⊢
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 (Eventually.of_forall fun x => cellError_nonneg _ _ _) ?_
    exact eventually_mem_nhdsWithin.mono fun x hx => hp.cellError_le hx 0
  · have h4 := (hp.continuousOn_cellMean.continuousAt ((isOpen_lt continuous_fst continuous_snd).mem_nhds (show (a, b) ∈ {x : EReal × EReal | x.1 < x.2} from h))).continuousWithinAt
      (s := {x : EReal × EReal | x.1 ≤ x.2})
    have k (x : EReal × EReal) (hx : x.1 ≤ x.2) : cellError p.meas x.1 x.2 =
        ∫ y in cell x.1 x.2, (y - 0) ^ 2 ∂p.meas - p.meas.real (cell x.1 x.2) * cellMean p.meas x.1 x.2 ^ 2 := by
      rw [hp.setIntegral_sq_sub hx 0]; ring
    refine ((h2 (a, b) h.le).sub ((hp.continuousOn_real_cell (a, b) h.le).mul (h4.pow 2))).congr (fun x hx => k x hx) (k (a, b) h.le)

/-- **l. 12612–12617**: the minimum over ordered partitions is attained -/
theorem HasPotential.exists_isOptimalPartition {a b : EReal} (hab : a ≤ b) {N : ℕ} (hN : 1 ≤ N) : ∃ x, IsOptimalPartition p.meas a b N x := by
  set S : Set (ℕ → EReal) := {x | IsPartition a b N x} with hS
  have hcl : IsClosed S := by
    have : S = {x | x 0 = a} ∩ ({x | x N = b} ∩ ⋂ j, ⋂ (_ : j < N), {x | x j ≤ x (j + 1)}) := by
      ext x; simp [hS, IsPartition]
    rw [this]
    exact (isClosed_eq (continuous_apply 0) continuous_const).inter ((isClosed_eq (continuous_apply N) continuous_const).inter
      (isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_le (continuous_apply j) (continuous_apply (j + 1))))
  have hne : S.Nonempty := by
    refine ⟨fun j => if j = 0 then a else b, by simp, by simp [Nat.one_le_iff_ne_zero.1 hN], fun j _ => ?_⟩
    by_cases h : j = 0 <;> simp [h, hab]
  have hc : ContinuousOn (fun x : ℕ → EReal => ∑ j ∈ Finset.range N, cellError p.meas (x j) (x (j + 1))) S := by
    refine continuousOn_finsetSum _ fun j hj => ?_
    exact hp.continuousOn_cellError.comp (f := fun x : ℕ → EReal => (x j, x (j + 1)))
      ((continuous_apply j).prodMk (continuous_apply (j + 1))).continuousOn fun x hx => hx.2.2 j (Finset.mem_range.1 hj)
  obtain ⟨x, h1, h2⟩ := hcl.isCompact.exists_isMinOn hne hc
  exact ⟨x, h1, fun y hy => h2 hy⟩

end SGF
