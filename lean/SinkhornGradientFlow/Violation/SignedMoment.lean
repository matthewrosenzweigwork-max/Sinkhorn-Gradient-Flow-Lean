module
public import SinkhornGradientFlow.Admissible.Dense

/-! # The signed moment of the self row

Manuscript, Appendix B, lines 14720–14750, (sc:signed), (sc:roughplus), (sc:gap). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- **l. 14722–14728, (sc:signed)**, for every law -/
theorem signed (q : PTwo ℝ) (y l : ℝ) : l ≤ -selfDisp q y ↔
    ∫ z in Iio (y + l), (l - (z - y)) * wt y z ∂rowFactor q ≤ ∫ z in Ioi (y + l), (z - y - l) * wt y z ∂rowFactor q := by
  obtain ⟨i1, e1⟩ := selfDisp_eq q y
  have g0 := factorSum_pos q y
  have i2 := (integrable_wt (q := q) y).const_mul l
  have i : Integrable (fun z => (l - (z - y)) * wt y z) (rowFactor q) := by
    refine (i2.add i1).congr (ae_of_all _ fun z => ?_)
    simp only [Pi.add_apply]; ring
  have tot : ∫ z, (l - (z - y)) * wt y z ∂rowFactor q = (l + selfDisp q y) * factorSum q y := by
    have e : (fun z => (l - (z - y)) * wt y z) = fun z => l * wt y z + (y - z) * wt y z := by ext z; ring
    have e2 : ∫ z, wt y z ∂rowFactor q = factorSum q y := rfl
    rw [e, integral_add i2 i1, integral_const_mul, e2, e1]; field_simp
  have s1 := integral_add_compl (measurableSet_Iio (a := y + l)) i
  have s2 : ∫ z in (Iio (y + l))ᶜ, (l - (z - y)) * wt y z ∂rowFactor q = -∫ z in Ioi (y + l), (z - y - l) * wt y z ∂rowFactor q := by
    rw [compl_Iio, ← integral_neg, ← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    rcases lt_trichotomy z (y + l) with h | h | h
    · simp [indicator, not_le.2 h, not_lt.2 h.le]
    · subst h; simp [indicator]
    · simp only [indicator, mem_Ici, h.le, mem_Ioi, h, ite_true]; ring
  rw [s2, tot] at s1
  constructor
  · intro h
    have : (l + selfDisp q y) * factorSum q y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) g0.le
    linarith
  · intro h
    have : (l + selfDisp q y) * factorSum q y ≤ 0 := by linarith
    have := nonpos_of_mul_nonpos_left this g0
    linarith

/-- lines 14733–14741: the upper part of the moment in terms of the factor at the sign change -/
theorem upper_moment_le (q : PTwo ℝ) (y : ℝ) {l : ℝ} (hl : 0 < l) :
    ∫ z in Ioi (y + l), (z - y - l) * wt y z ∂rowFactor q ≤ Real.exp (-l ^ 2 / 2) / l * factorSum q (y + l) := by
  have i := (integrable_wt (q := q) (y + l)).const_mul (Real.exp (-l ^ 2 / 2) / l)
  have n (z : ℝ) : 0 ≤ Real.exp (-l ^ 2 / 2) / l * wt (y + l) z := mul_nonneg (by positivity) (wt_pos _ _).le
  have e : Real.exp (-l ^ 2 / 2) / l * factorSum q (y + l) = ∫ z, Real.exp (-l ^ 2 / 2) / l * wt (y + l) z ∂rowFactor q := by
    rw [integral_const_mul]; rfl
  rw [e]
  refine le_trans ?_ (setIntegral_le_integral (s := Ioi (y + l)) i (ae_of_all _ n))
  refine integral_mono_of_nonneg ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun z (hz : y + l < z) => mul_nonneg (by linarith) (wt_pos _ _).le)) i.integrableOn
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun z (hz : y + l < z) => ?_))
  set w := z - y - l with hw
  have w0 : 0 < w := by linarith
  have e1 : wt y z = Real.exp (-l ^ 2 / 2) * Real.exp (-(l * w)) * wt (y + l) z := by
    rw [wt, wt, ← Real.exp_add, ← Real.exp_add]; congr 1; rw [hw]; ring
  have k1 : w * Real.exp (-(l * w)) ≤ 1 / l := by
    rw [le_div_iff₀ hl]
    have a1 := Real.add_one_le_exp (l * w)
    have a2 : Real.exp (l * w) * Real.exp (-(l * w)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-(l * w))]
  change w * wt y z ≤ _
  calc _ = Real.exp (-l ^ 2 / 2) * (w * Real.exp (-(l * w))) * wt (y + l) z := by rw [e1]; ring
    _ ≤ Real.exp (-l ^ 2 / 2) * (1 / l) * wt (y + l) z := by have := (wt_pos (y + l) z).le; gcongr
    _ = _ := by ring

/-- **l. 14729–14741, (sc:roughplus)** -/
theorem rough_plus : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ S in big, ∀ q : PTwo ℝ, S.Spread q.meas 3 → ∀ y r, IsRank q.meas y r → ∀ l : ℝ, 1 ≤ l →
    ∫ z in Ioi (y + l), (z - y - l) * wt y z ∂rowFactor q ≤ C * √(S.mu r) * Real.exp (-l ^ 2 / 2 + C * l) / l := by
  obtain ⟨C, hC, H⟩ := factor_growth
  refine ⟨C, hC, ?_⟩
  filter_upwards [H] with S H q hq y r hr l hl
  have l0 : 0 < l := by linarith
  have k := (H q hq y r hr (y + l)).1
  rw [sub_add_cancel_left, abs_neg, abs_of_pos l0] at k
  calc _ ≤ Real.exp (-l ^ 2 / 2) / l * factorSum q (y + l) := upper_moment_le q y l0
    _ ≤ Real.exp (-l ^ 2 / 2) / l * (C * √(S.mu r) * Real.exp (C * l)) := by gcongr
    _ = _ := by rw [Real.exp_add]; ring

/-- the mass of a set in terms of the factor -/
theorem mass_le_factor (q : PTwo ℝ) {A : Set ℝ} (hA : MeasurableSet A) {M : ℝ} (hM : 0 ≤ M) (h : ∀ z ∈ A, factorSum q z ≤ M) (hf : rowFactor q A ≠ ⊤) :
    q.meas.real A ≤ M * (rowFactor q).real A := by
  rw [measureReal_def, measureReal_def, ← ENNReal.toReal_ofReal hM, ← ENNReal.toReal_mul, meas_eq_setLIntegral]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) ?_
  rw [← setLIntegral_const]
  exact setLIntegral_mono' hA fun z hz => ENNReal.ofReal_le_ofReal (h z hz)

/-- the lower part of the moment bounds the factor mass of a set to the left of the sign change -/
theorem lower_moment_ge (q : PTwo ℝ) {y l κ : ℝ} {A : Set ℝ} (hA : MeasurableSet A) (hAl : A ⊆ Iio (y + l)) (hf : rowFactor q A ≠ ⊤)
    (h : ∀ z ∈ A, κ ≤ (l - (z - y)) * wt y z) : κ * (rowFactor q).real A ≤ ∫ z in Iio (y + l), (l - (z - y)) * wt y z ∂rowFactor q := by
  have i : Integrable (fun z => (l - (z - y)) * wt y z) (rowFactor q) := by
    refine (((integrable_wt (q := q) y).const_mul l).add (selfDisp_eq q y).1).congr (ae_of_all _ fun z => ?_)
    simp only [Pi.add_apply]; ring
  have k1 : ∫ z in A, (l - (z - y)) * wt y z ∂rowFactor q ≤ ∫ z in Iio (y + l), (l - (z - y)) * wt y z ∂rowFactor q :=
    setIntegral_mono_set i.integrableOn ((ae_restrict_iff' measurableSet_Iio).2 (ae_of_all _ fun z (hz : z < y + l) => mul_nonneg (by linarith) (wt_pos _ _).le))
      (Eventually.of_forall hAl)
  refine le_trans ?_ k1
  have k2 := setIntegral_mono_on (μ := rowFactor q) (s := A) (f := fun _ => κ) (integrableOn_const hf) i.integrableOn hA h
  rwa [setIntegral_const, smul_eq_mul, mul_comm] at k2

/-- **l. 14732 and 14741–14750, (sc:gap)**; with `ℓ/2` in place of `ℓ` this is l. 15020 -/
theorem gap : ∃ c C l₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ l₀ ∧ ∀ᶠ S in big, ∀ q : PTwo ℝ, S.Spread q.meas 3 → ∀ y r, IsRank q.meas y r → ∀ l : ℝ, l₀ ≤ l →
    l ≤ -selfDisp q y → q.meas.real (Icc (y - l / 2) (y + l / 2)) ≤ C * S.mu r * Real.exp (-(c * l ^ 2)) := by
  obtain ⟨C, hC, H⟩ := factor_growth
  obtain ⟨D, hD, Hr⟩ := rough_plus
  have C0 : 0 < C := by linarith
  have D0 : 0 < D := by linarith
  refine ⟨1 / 4, 2 * C * D, 8 * (C + D), by norm_num, by positivity, by linarith, ?_⟩
  filter_upwards [H, Hr, big_valid] with S H Hr hS q hq y r hr l hl hs
  have l0 : 0 < l := by linarith
  have l1 : 1 ≤ l := by linarith
  have m0 := hS.mu_pos r
  set G := Icc (y - l / 2) (y + l / 2) with hG
  have mG : MeasurableSet G := measurableSet_Icc
  have near : ∀ z ∈ G, |y - z| ≤ l / 2 := fun z hz => by rw [abs_le]; constructor <;> linarith [hz.1, hz.2]
  have fG : rowFactor q G ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (factor_le_of_near q mG near)
  have k1 : l / 2 * Real.exp (-l ^ 2 / 8) * (rowFactor q).real G ≤ D * √(S.mu r) * Real.exp (-l ^ 2 / 2 + D * l) / l := by
    refine (lower_moment_ge q (y := y) (l := l) mG (fun z hz => mem_Iio.2 (by linarith [hz.2])) fG fun z hz => ?_).trans (((signed q y l).1 hs).trans (Hr q hq y r hr l l1))
    have a1 : Real.exp (-l ^ 2 / 8) ≤ wt y z := by
      rw [wt]; refine Real.exp_le_exp.2 ?_
      have := sq_le_sq' (by linarith [(abs_le.1 (near z hz)).1]) (abs_le.1 (near z hz)).2
      linarith
    exact mul_le_mul (by linarith [hz.2]) a1 (Real.exp_pos _).le (by linarith [hz.2])
  have k2 : q.meas.real G ≤ C * √(S.mu r) * Real.exp (C * (l / 2)) * (rowFactor q).real G := by
    refine mass_le_factor q mG (by positivity) (fun z hz => (H q hq y r hr z).1.trans ?_) fG
    gcongr; exact near z hz
  set b := (rowFactor q).real G with hb
  have b0 : 0 ≤ b := measureReal_nonneg
  have k3 : b ≤ 2 * (D * √(S.mu r) * Real.exp (-l ^ 2 / 2 + D * l) * Real.exp (l ^ 2 / 8)) := by
    have a1 : Real.exp (-l ^ 2 / 8) * Real.exp (l ^ 2 / 8) = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have a2 : D * √(S.mu r) * Real.exp (-l ^ 2 / 2 + D * l) / l ≤ D * √(S.mu r) * Real.exp (-l ^ 2 / 2 + D * l) := div_le_self (by positivity) l1
    have a3 : 1 / 2 * Real.exp (-l ^ 2 / 8) * b ≤ l / 2 * Real.exp (-l ^ 2 / 8) * b := by gcongr
    calc b = 2 * (1 / 2 * Real.exp (-l ^ 2 / 8) * b * Real.exp (l ^ 2 / 8)) := by linear_combination -b * a1
      _ ≤ _ := by
        have a4 := mul_le_mul_of_nonneg_right (a3.trans (k1.trans a2)) (Real.exp_pos (l ^ 2 / 8)).le
        linarith
  calc _ ≤ C * √(S.mu r) * Real.exp (C * (l / 2)) * (2 * (D * √(S.mu r) * Real.exp (-l ^ 2 / 2 + D * l) * Real.exp (l ^ 2 / 8))) := k2.trans (by gcongr)
    _ = 2 * C * D * (√(S.mu r) * √(S.mu r)) * (Real.exp (C * (l / 2)) * Real.exp (-l ^ 2 / 2 + D * l) * Real.exp (l ^ 2 / 8)) := by ring
    _ = 2 * C * D * S.mu r * Real.exp (C * (l / 2) + (-l ^ 2 / 2 + D * l) + l ^ 2 / 8) := by rw [Real.mul_self_sqrt m0.le, ← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := by
        gcongr
        have : 8 * (C + D) * l ≤ l * l := by gcongr
        have hp := mul_pos C0 l0
        have e5 : l * l = l ^ 2 := (sq l).symm
        rw [e5] at this
        linarith

end RankData
end SGF
