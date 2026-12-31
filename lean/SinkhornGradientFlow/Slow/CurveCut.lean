module

public import SinkhornGradientFlow.Slow.Comparison
public import SinkhornGradientFlow.Slow.InitTools
public import SinkhornGradientFlow.Slow.CurveMoments

/-! # Proposition C.11: the cut curve `Y^L` against `Y`, and the Gram matrix near the curve (l. 18170–18182 and 18203–18209) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.SlowText

theorem abs_clip_sub_pow_le {L : ℝ} (hL : 0 ≤ L) (g : ℝ) {N : ℕ} (hN : N ≠ 0) : |EndText.clip L g - g| ^ N ≤ tail N L g := by
  by_cases h : L < |g|
  · rw [tail, indicator_of_mem (show g ∈ {g : ℝ | L < |g|} from h)]
    have h1 : |EndText.clip L g - g| ≤ |g| := by
      rw [EndText.clip]
      rcases le_total 0 g with h0 | h0
      · rw [abs_of_nonneg h0] at h ⊢
        rw [min_eq_right h.le, max_eq_right (by linarith), abs_le]; constructor <;> linarith
      · rw [abs_of_nonpos h0] at h ⊢
        rw [min_eq_left (by linarith), max_eq_left (by linarith), abs_le]; constructor <;> linarith
    linarith [pow_le_pow_left₀ (abs_nonneg _) h1 N]
  · rw [clip_of_le (not_lt.1 h), sub_self, abs_zero, zero_pow hN]
    exact tail_nonneg N L g

theorem eLpNorm_400_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) {η : ℝ} (hη : 0 ≤ η) (i : Integrable (fun w => |f w| ^ 400) P)
    (h : ∫ w, |f w| ^ 400 ∂P ≤ η ^ 400) : MemLp f 400 P ∧ eLpNorm f 400 P ≤ ENNReal.ofReal η := by
  have h2 : ((400 : ℝ≥0∞).toReal) = ((400 : ℕ) : ℝ) := by norm_num
  have m : MemLp f 400 P := by
    refine (memLp_norm_rpow_iff (q := 400) (p := 400) hf (by norm_num) (by norm_num)).1 ?_
    rw [ENNReal.div_self (by norm_num) (by norm_num), memLp_one_iff_integrable]
    refine i.congr (.of_forall fun w => ?_)
    change |f w| ^ 400 = ‖f w‖ ^ (400 : ℝ≥0∞).toReal
    rw [h2, Real.norm_eq_abs]
    exact (Real.rpow_natCast _ _).symm
  refine ⟨m, ?_⟩
  rw [m.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), h2]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [Real.rpow_natCast, Real.norm_eq_abs]
  calc (∫ w, |f w| ^ 400 ∂P) ^ (((400 : ℕ) : ℝ)⁻¹) ≤ (η ^ 400) ^ (((400 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) h (by positivity)
    _ = η := Real.pow_rpow_inv_natCast hη (by norm_num)

namespace Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

theorem measurable_F (D : Data J e e') : Measurable D.F := (measurable_of_countable (nodeF D.h D.S D.S')).comp measurable_fst

theorem abs_F_le (D : Data J e e') (w : D.Lb) : |D.F w| ≤ ∑ ij, |nodeF D.h D.S D.S' ij| :=
  Finset.single_le_sum (f := fun ij => |nodeF D.h D.S D.S' ij|) (fun _ _ => abs_nonneg _) (Finset.mem_univ w.1)

/-- the curve and the cut curve, jointly measurable in the parameter and the label -/
theorem measurable_YL (D : Data J e e') (L : ℝ) : Measurable fun p : ℝ × D.Lb => D.YL L p.1 p.2 :=
  (measurable_fst.mul (D.measurable_F.comp measurable_snd)).add
    (((measurable_fst.pow_const 2).const_sub 1).sqrt.mul ((measurable_clip L).comp (measurable_snd.comp measurable_snd)))

theorem aemeas_curve (Λ : D.Space) (ρ : ℝ) : AEStronglyMeasurable (fun w => D.Y ρ (Λ.lab w)) Λ.P := (Λ.memLp_curve ρ).aestronglyMeasurable

theorem aemeas_YL (Λ : D.Space) (L ρ : ℝ) : AEStronglyMeasurable (fun w => D.YL L ρ (Λ.lab w)) Λ.P :=
  (((D.measurable_YL L).comp (measurable_prodMk_left (x := ρ))).comp_aemeasurable Λ.law.aemeasurable).aestronglyMeasurable

theorem YL_sub_Y (D : Data J e e') {L : ℝ} (hL : 0 ≤ L) (ρ : ℝ) (w : D.Lb) {N : ℕ} (hN : N ≠ 0) : |D.YL L ρ w - D.Y ρ w| ^ N ≤ tail N L w.2 := by
  refine le_trans (pow_le_pow_left₀ (abs_nonneg _) ?_ N) (abs_clip_sub_pow_le hL w.2 hN)
  have e1 : D.YL L ρ w - D.Y ρ w = √(1 - ρ ^ 2) * (EndText.clip L w.2 - w.2) := by
    change ρ * D.F w + √(1 - ρ ^ 2) * EndText.clip L w.2 - (ρ * D.F w + √(1 - ρ ^ 2) * w.2) = _
    ring
  rw [e1, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.sqrt_le_one.2 (by linarith [sq_nonneg ρ]))

/-- **l. 18174**: `Y^L` is close to `Y` in the mean -/
theorem cut_curve (D : Data J e e') (N : ℕ) (hN : N ≠ 0) : ∃ Cc K : ℝ, 0 < Cc ∧ 0 ≤ K ∧ ∀ Ccut ≥ Cc, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ (Λ : D.Space) (ρ : ℝ),
    Integrable (fun w => |D.YL (EndText.cutL Ccut t) ρ (Λ.lab w) - D.Y ρ (Λ.lab w)| ^ N) Λ.P ∧ ∫ w, |D.YL (EndText.cutL Ccut t) ρ (Λ.lab w) - D.Y ρ (Λ.lab w)| ^ N ∂Λ.P ≤ K * t := by
  obtain ⟨Cc, K, Cc0, K0, h⟩ := tail_power D.B N 1
  refine ⟨Cc, K, Cc0, K0, fun Ccut hC t ht Λ ρ => ?_⟩
  obtain ⟨h1, h2⟩ := h Ccut hC t ht
  rw [pow_one] at h2
  have hL : 0 ≤ EndText.cutL Ccut t := mul_nonneg (Cc0.le.trans hC) (Real.sqrt_nonneg _)
  obtain ⟨i1, i2⟩ := Λ.integral_line (measurable_tail N _) h1
  have i3 : Integrable (fun w => |D.YL (EndText.cutL Ccut t) ρ (Λ.lab w) - D.Y ρ (Λ.lab w)| ^ N) Λ.P := by
    refine i1.mono' (((aemeas_YL Λ _ ρ).sub (aemeas_curve Λ ρ)).norm.pow N) (.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact D.YL_sub_Y hL ρ _ hN
  exact ⟨i3, (integral_mono i3 i1 fun w => D.YL_sub_Y hL ρ _ hN).trans (i2.le.trans h2)⟩

theorem norm_curve_le (Λ : D.Space) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) : eLpNorm (fun w => D.Y ρ (Λ.lab w)) 400 Λ.P ≤ ENNReal.ofReal D.top400 := by
  obtain ⟨K, K0, hK⟩ := exists_curve_bound D
  have e1 : ∀ ρ, eLpNorm (fun w => D.Y ρ (Λ.lab w)) 400 Λ.P = eLpNorm (D.Y ρ) 400 (labelMeasure D.B D.S D.S') := fun ρ => by
    rw [← Λ.law.map_eq]
    exact (eLpNorm_map_measure (measurable_Y D ρ).aestronglyMeasurable Λ.law.aemeasurable).symm
  have h0 := le_ciSup (f := fun ρ : Icc (0 : ℝ) 1 => (eLpNorm (D.Y ρ) 400 (labelMeasure D.B D.S D.S')).toReal) ⟨K, by
    rintro _ ⟨ρ, rfl⟩
    refine ENNReal.toReal_le_of_le_ofReal K0 ?_
    rw [← e1]; exact hK ρ ρ.2 Λ⟩ ⟨ρ, hρ⟩
  rw [← ENNReal.ofReal_toReal (Λ.memLp_curve ρ).eLpNorm_ne_top, e1]
  exact ENNReal.ofReal_le_ofReal h0

/-- the Gram matrix under a perturbation of its entries -/
theorem gram_perturb (Λ : D.Space) (s : D.Selection) {H H' : Λ.Ω → ℝ} (hH : MemLp H 400 Λ.P) (hH' : MemLp H' 400 Λ.P) {c c' η : ℝ}
    (h : ∀ b : s.idxR → ℝ, c * ∑ γ, b γ ^ 2 ≤ ∫ w, Λ.colMap s H' b w ^ 2 ∂Λ.P) (hη : ∀ γ γ', |Λ.gram s H γ γ' - Λ.gram s H' γ γ'| ≤ η) (hc : c' + η * Fintype.card s.idxR ≤ c)
    (b : s.idxR → ℝ) : c' * ∑ γ, b γ ^ 2 ≤ ∫ w, Λ.colMap s H b w ^ 2 ∂Λ.P := by
  have h1 := h b
  rw [← Λ.gram_form s hH]
  rw [← Λ.gram_form s hH'] at h1
  have e1 : ∑ γ, b γ * (Λ.gram s H').mulVec b γ - ∑ γ, b γ * (Λ.gram s H).mulVec b γ = ∑ γ, ∑ γ', b γ * b γ' * (Λ.gram s H' γ γ' - Λ.gram s H γ γ') := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ' _ => by ring
  have h2 : ∑ γ, ∑ γ', b γ * b γ' * (Λ.gram s H' γ γ' - Λ.gram s H γ γ') ≤ η * (∑ γ, |b γ|) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun γ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun γ' _ => (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, mul_comm, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (hη γ γ') (by positivity)
  have h3 : (∑ γ, |b γ|) ^ 2 ≤ Fintype.card s.idxR * ∑ γ, b γ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun γ => |b γ|)
    simpa only [sq_abs, Finset.card_univ] using this
  rcases isEmpty_or_nonempty s.idxR with he | ⟨⟨γ₀⟩⟩
  · simp
  have η0 : 0 ≤ η := (abs_nonneg _).trans (hη γ₀ γ₀)
  have S0 : 0 ≤ ∑ γ, b γ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h4 := mul_le_mul_of_nonneg_left h3 η0
  have h5 := mul_le_mul_of_nonneg_right hc S0
  rw [e1.symm] at h2
  linarith

end Data

end SGF.SlowText
