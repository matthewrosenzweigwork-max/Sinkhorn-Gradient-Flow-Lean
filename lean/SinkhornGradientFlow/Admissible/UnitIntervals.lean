module
public import SinkhornGradientFlow.Admissible.Ranks
public import SinkhornGradientFlow.Admissible.FactorIntervals

/-! # The mass and the self factor on intervals of length one

Manuscript, Appendix B, lines 13633–13661: the scales at positions at distance at most one, and (sc:localb). The constants do not depend on
the constant `ρ` of the propagated bounds. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- the mass between two ranks within `k` cells -/
theorem CellScales.near_mass_le {S : RankData} {C : ℝ} (hc : S.CellScales C) (hS : S.Valid) {k : ℕ} {s t : ℝ} (h : S.Near k s t) :
    |t - s| ≤ (k + 1) * (C * (C ^ (k + 1)) ^ 2) * S.mu s := by
  have C1 := hc.one_le
  have C0 : 0 < C := by linarith
  have m0 := hS.mu_pos s
  have key {k i j : ℕ} {a b : ℝ} (hi : S.InCell i a) (hj : S.InCell j b) (hij : i ≤ j) (hk : j ≤ i + k) (r : ℝ)
      (hr : ∀ l, i ≤ l → l ≤ j → S.mu (S.cut l) ≤ (C ^ (k + 1)) ^ 2 * S.mu r) : b - a ≤ (k + 1) * (C * (C ^ (k + 1)) ^ 2 * S.mu r) := by
    have e1 : ∑ l ∈ Finset.Ico i (j + 1), (S.cut (l + 1) - S.cut l) = S.cut (j + 1) - S.cut i := Finset.sum_Ico_sub _ (by omega)
    have mr := hS.mu_pos r
    have e2 : ∑ l ∈ Finset.Ico i (j + 1), (S.cut (l + 1) - S.cut l) ≤ (Finset.Ico i (j + 1)).card • (C * (C ^ (k + 1)) ^ 2 * S.mu r) := by
      refine Finset.sum_le_card_nsmul _ _ _ fun l hl => ?_
      have hl := Finset.mem_Ico.1 hl
      have hln : l < S.n := by have := hj.1; omega
      refine (hc.mass l hln (S.cut l) ⟨le_rfl, hS.cut_mono (Nat.le_succ l) hln⟩).2.trans ?_
      calc _ ≤ C * ((C ^ (k + 1)) ^ 2 * S.mu r) := by have := hr l hl.1 (by omega); gcongr
        _ = _ := by ring
    rw [Nat.card_Ico, nsmul_eq_mul] at e2
    have e3 : ((j + 1 - i : ℕ) : ℝ) ≤ k + 1 := by exact_mod_cast (by omega : j + 1 - i ≤ k + 1)
    have e4 : ((j + 1 - i : ℕ) : ℝ) * (C * (C ^ (k + 1)) ^ 2 * S.mu r) ≤ (k + 1) * (C * (C ^ (k + 1)) ^ 2 * S.mu r) := by gcongr
    linarith [hi.2.1, hj.2.2]
  obtain ⟨i, j, hi, hj, h1, h2⟩ := h
  have cutmem {l : ℕ} (hl : l < S.n) : S.InCell l (S.cut l) := ⟨hl, le_rfl, hS.cut_mono (Nat.le_succ l) hl⟩
  have hr (l : ℕ) (hl : l < S.n) (h3 : l ≤ i + k) (h4 : i ≤ l + k) : S.mu (S.cut l) ≤ (C ^ (k + 1)) ^ 2 * S.mu s :=
    hc.near_mu hS ⟨l, i, cutmem hl, hi, h3, h4⟩
  rcases le_total i j with hij | hij
  · have a := key hi hj hij h2 s fun l h3 h4 => hr l (by have := hj.1; omega) (by omega) (by omega)
    rcases le_total s t with hst | hst
    · rw [abs_of_nonneg (sub_nonneg.2 hst)]; linarith
    · have b : s - t ≤ _ := key (i := i) (j := i) (k := k) (a := t) (b := s) (r := s) (by
        have : S.InCell i t := ⟨hi.1, by
          rcases hij.eq_or_lt with rfl | h5
          · exact hj.2
          · have := hS.cut_mono (Nat.succ_le_of_lt h5) hj.1.le
            exact ⟨((hS.cut_mono (Nat.le_succ i) hi.1).trans this).trans hj.2.1, hst.trans hi.2.2⟩⟩
        exact this) hi le_rfl (by omega) fun l h3 h4 => hr l (by have := hi.1; omega) (by omega) (by omega)
      rw [abs_of_nonpos (sub_nonpos.2 hst)]; linarith
  · have a := key hj hi hij h1 s fun l h3 h4 => hr l (by have := hi.1; omega) (by omega) (by omega)
    rcases le_total s t with hst | hst
    · have b : t - s ≤ _ := key (i := i) (j := i) (k := k) (a := s) (b := t) (r := s) hi (by
        have : S.InCell i t := ⟨hi.1, by
          rcases hij.eq_or_lt with rfl | h5
          · exact hj.2
          · have := hS.cut_mono (Nat.succ_le_of_lt h5) hi.1.le
            exact ⟨hi.2.1.trans hst, (hj.2.2.trans this).trans (hS.cut_mono (Nat.le_succ i) hi.1)⟩⟩
        exact this) le_rfl (by omega) fun l h3 h4 => hr l (by have := hi.1; omega) (by omega) (by omega)
      rw [abs_of_nonneg (sub_nonneg.2 hst)]; linarith
    · rw [abs_of_nonpos (sub_nonpos.2 hst)]; linarith

/-- the scales at positions at distance at most `j`, and the mass of the unit intervals -/
theorem exists_unit_masses : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ S in big, ∀ (q : Measure ℝ) [IsProbabilityMeasure q], S.Spread q 3 → ∀ x s, IsRank q x s →
    (∀ (j : ℕ) y t, IsRank q y t → |x - y| ≤ j → S.mu t ≤ C * C ^ j * S.mu s) ∧
    (∀ y t, IsRank q y t → |x - y| ≤ 1 → |t - s| ≤ C * S.mu s) ∧
    ∀ j : ℤ, q.real (Icc (x + j) (x + j + 1)) ≤ C * C ^ j.natAbs * S.mu s := by
  set c := cellConst
  have c1 : 1 ≤ c := one_le_cellConst
  set M : ℝ := ((3 : ℕ) + 1) * (c * (c ^ (3 + 1)) ^ 2) with hM
  have M1 : c ^ 8 ≤ M := by
    have : c ^ 8 ≤ c ^ 9 := pow_le_pow_right₀ c1 (by norm_num)
    have e : M = 4 * c ^ 9 := by rw [hM]; push_cast; ring
    nlinarith [pow_pos (zero_lt_one.trans_le c1) 9]
  have M0 : 1 ≤ M := (one_le_pow₀ c1).trans M1
  have MM : M ≤ M ^ 2 := by nlinarith
  refine ⟨M ^ 2, by nlinarith, ?_⟩
  filter_upwards [big_cells] with S hc q _ hq x s hx
  obtain ⟨hS, hc⟩ := hc
  have mu1 {x y s t : ℝ} (hx : IsRank q x s) (hy : IsRank q y t) (h : |x - y| ≤ 1) : S.mu t ≤ M * S.mu s := by
    refine (hc.near_mu hS (hq x y s t hx hy h).symm).trans (mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) M1) (hS.mu_pos s).le)
    ring
  have mass {x y s t : ℝ} (hx : IsRank q x s) (hy : IsRank q y t) (h : |x - y| ≤ 1) : |t - s| ≤ M * S.mu s :=
    hc.near_mass_le hS (hq x y s t hx hy h)
  have mu2 : ∀ (j : ℕ) y t, IsRank q y t → |x - y| ≤ j → S.mu t ≤ M ^ (j + 1) * S.mu s := by
    intro j
    induction j with
    | zero =>
      intro y t hy h
      have := mu1 hx hy (h.trans (by simp))
      simpa using this
    | succ j ih =>
      intro y t hy h
      push_cast at h
      have hj : (0 : ℝ) < j + 1 := by positivity
      set z := x + j / (j + 1) * (y - x) with hz
      have e1 : |x - z| ≤ j := by
        have : x - z = j / (j + 1) * (x - y) := by rw [hz]; ring
        rw [this, abs_mul, abs_of_nonneg (by positivity)]
        calc _ ≤ (j : ℝ) / (j + 1) * (j + 1) := by gcongr
          _ = _ := by field_simp
      have e2 : |z - y| ≤ 1 := by
        have : z - y = 1 / (j + 1) * (x - y) := by rw [hz]; field_simp; ring
        rw [this, abs_mul, abs_of_nonneg (by positivity)]
        calc _ ≤ (1 : ℝ) / (j + 1) * (j + 1) := by gcongr
          _ = _ := by field_simp
      have hr := isRank_Iic (q := q) z
      calc _ ≤ M * S.mu (q.real (Iic z)) := mu1 hr hy e2
        _ ≤ M * (M ^ (j + 1) * S.mu s) := by have := ih z _ hr e1; gcongr
        _ = _ := by ring
  have ms := hS.mu_pos s
  have pw (j : ℕ) : M ^ j ≤ (M ^ 2) ^ j := pow_le_pow_left₀ (by linarith) MM j
  refine ⟨fun j y t hy h => (mu2 j y t hy h).trans ?_, fun y t hy h => (mass hx hy h).trans (by gcongr), fun j => ?_⟩
  · have := pw j
    rw [pow_succ']; gcongr
  · have h0 := isRank_Iio (q := q) (x + j)
    have h1 := isRank_Iic (q := q) (x + j + 1)
    have e1 : q.real (Icc (x + j) (x + j + 1)) = q.real (Iic (x + j + 1)) - q.real (Iio (x + j)) := by
      rw [← measureReal_diff (fun z hz => (lt_of_lt_of_le hz (by linarith)).le) measurableSet_Iio, ← Ici_inter_Iic, inter_comm]
      congr 1; ext z; simp [and_comm]
    have h2 : |x - (x + j)| ≤ j.natAbs := by
      rw [sub_add_cancel_left, abs_neg, Nat.cast_natAbs, Int.cast_abs]
    have h3 := mu2 _ _ _ h0 h2
    have h4 := (le_abs_self _).trans (mass h0 h1 (by simp))
    rw [e1]
    calc _ ≤ M * (M ^ (j.natAbs + 1) * S.mu s) := h4.trans (by gcongr)
      _ = M ^ 2 * M ^ j.natAbs * S.mu s := by ring
      _ ≤ _ := by have := pw j.natAbs; gcongr

/-- a sum with a Gaussian weight over the unit intervals -/
theorem exists_gauss_sum (Γ : ℝ) (hΓ : 1 ≤ Γ) : ∃ C : ℝ, 0 < C ∧ ∀ (b : Measure ℝ) (x M : ℝ), 0 ≤ M →
    (∀ j : ℤ, b (unitIco x j) ≤ ENNReal.ofReal (M * Γ ^ j.natAbs)) →
    ∫⁻ z, ENNReal.ofReal ((1 + |x - z|) ^ 2 * Real.exp (-(x - z) ^ 2 / 4)) ∂b ≤ ENNReal.ofReal (C * M) := by
  set g := Real.log Γ
  have g0 : 0 ≤ g := Real.log_nonneg hΓ
  set D := Real.exp ((g + 3) ^ 2 + g + 1) with hD
  refine ⟨D * (cellSum.toReal + 1), by positivity, fun b x M hM hb => ?_⟩
  have pt (j : ℤ) (z : ℝ) (hz : z ∈ unitIco x j) : (1 + |x - z|) ^ 2 * Real.exp (-(x - z) ^ 2 / 4) * Γ ^ j.natAbs ≤ D * Real.exp (-|(j : ℝ)|) := by
    simp only [unitIco, mem_Ico] at hz
    have h1 : |(j : ℝ)| ≤ |x - z| + 1 := by
      have := abs_le.1 (le_refl |x - z|)
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
    have h2 : (Γ : ℝ) ^ j.natAbs = Real.exp (g * |(j : ℝ)|) := by
      rw [mul_comm, Real.exp_mul, ← Real.rpow_natCast, Nat.cast_natAbs, Int.cast_abs]
      rw [← Real.exp_mul, mul_comm, Real.exp_mul, Real.exp_log (by linarith)]
    have h3 : (1 + |x - z|) ^ 2 ≤ Real.exp (2 * |x - z|) := by
      rw [two_mul, Real.exp_add, ← sq]
      exact pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) 2
    rw [h2, hD, ← Real.exp_add]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h4 : (x - z) ^ 2 = |x - z| ^ 2 := (sq_abs _).symm
    have h5 : g * |(j : ℝ)| ≤ g * (|x - z| + 1) := by gcongr
    rw [h4]
    nlinarith [sq_nonneg (|x - z| / 2 - (g + 3))]
  rw [lintegral_eq_tsum_unitIco b x]
  calc _ ≤ ∑' j : ℤ, ENNReal.ofReal (D * M) * ENNReal.ofReal (Real.exp (-|(j : ℝ)|)) := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        have hp : (0 : ℝ) < Γ ^ j.natAbs := by positivity
        calc _ ≤ ∫⁻ _z in unitIco x j, ENNReal.ofReal (D * Real.exp (-|(j : ℝ)|) / Γ ^ j.natAbs) ∂b :=
              setLIntegral_mono' (measurableSet_unitIco _ _) fun z hz => ENNReal.ofReal_le_ofReal (by
                rw [le_div_iff₀ hp]; exact pt j z hz)
          _ ≤ ENNReal.ofReal (D * Real.exp (-|(j : ℝ)|) / Γ ^ j.natAbs) * ENNReal.ofReal (M * Γ ^ j.natAbs) := by
              rw [setLIntegral_const]; exact mul_le_mul_right (hb j) _
          _ = _ := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1; field_simp
    _ = ENNReal.ofReal (D * M) * cellSum := by rw [ENNReal.tsum_mul_left]; rfl
    _ = ENNReal.ofReal (D * M * cellSum.toReal) := by
        rw [ENNReal.ofReal_mul (p := D * M) (by positivity), ENNReal.ofReal_toReal cellSum_lt_top]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg (Real.exp_pos ((g + 3) ^ 2 + g + 1)).le hM])

/-- **(sc:localb)** for the masses, the self factor and the sums `g_b` -/
theorem local_factor : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ S in big, ∀ q : PTwo ℝ, S.Spread q.meas 3 → ∀ x s, IsRank q.meas x s →
    (∀ j : ℤ, q.meas.real (Icc (x + j) (x + j + 1)) ≤ C * S.mu s * C ^ j.natAbs) ∧
    (∀ j : ℤ, rowFactor q (Icc (x + j) (x + j + 1)) ≤ ENNReal.ofReal (C * √(S.mu s) * C ^ j.natAbs)) ∧
    factorSum q x ≤ C * √(S.mu s) ∧
    ∫⁻ z, ENNReal.ofReal ((1 + |x - z|) ^ 2 * Real.exp (-(x - z) ^ 2 / 4)) ∂rowFactor q ≤ ENNReal.ofReal (C * √(S.mu s)) := by
  obtain ⟨A, hA, h⟩ := exists_unit_masses
  obtain ⟨G, hG, hg⟩ := exists_gauss_sum (2 * A) (by linarith)
  refine ⟨2 * A * (G + 1), by nlinarith, ?_⟩
  filter_upwards [h, big_valid] with S h hS q hq x s hx
  obtain ⟨-, -, h3⟩ := h q.meas hq x s hx
  have m0 := hS.mu_pos s
  have hAC : 2 * A ≤ 2 * A * (G + 1) := by nlinarith
  have pw (j : ℕ) : (2 * A) ^ j ≤ (2 * A * (G + 1)) ^ j := pow_le_pow_left₀ (by linarith) hAC j
  have pw' (j : ℕ) : A ^ j ≤ (2 * A) ^ j := pow_le_pow_left₀ (by linarith) (by linarith) j
  have hb (j : ℤ) : rowFactor q (Icc (x + j) (x + j + 1)) ≤ ENNReal.ofReal (2 * A * √(S.mu s) * (2 * A) ^ j.natAbs) := by
    have k1 := factor_sq_le q (A := Icc (x + j) (x + j + 1)) measurableSet_Icc fun u hu z hz => by
      rw [abs_le]; constructor <;> linarith [hu.1, hu.2, hz.1, hz.2]
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (k1.trans ?_)
    rw [← ENNReal.ofReal_pow (by positivity), ← ofReal_measureReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : Real.exp (1 / 2) ≤ 2 := by
      have := Real.exp_one_lt_d9
      have k : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    have e2 : A ^ j.natAbs ≤ (A ^ j.natAbs) ^ 2 := by nlinarith [one_le_pow₀ hA (n := j.natAbs)]
    have e3 : (2 * A * √(S.mu s) * (2 * A) ^ j.natAbs) ^ 2 = 4 * A ^ 2 * S.mu s * ((2 * A) ^ j.natAbs) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt m0.le]; ring
    rw [e3]
    calc _ ≤ 2 * (A * A ^ j.natAbs * S.mu s) := mul_le_mul e1 (h3 j) measureReal_nonneg (by norm_num)
      _ ≤ 2 * (A ^ 2 * ((2 * A) ^ j.natAbs) ^ 2 * S.mu s) := by
          have k1 : A ≤ A ^ 2 := by nlinarith
          have k2 : A ^ j.natAbs ≤ ((2 * A) ^ j.natAbs) ^ 2 := e2.trans (pow_le_pow_left₀ (by positivity) (pw' _) 2)
          gcongr
      _ ≤ _ := by
          have : 0 ≤ A ^ 2 * ((2 * A) ^ j.natAbs) ^ 2 * S.mu s := by positivity
          linarith
  have hsum := hg (rowFactor q) x (2 * A * √(S.mu s)) (by positivity) fun j => (measure_mono Ico_subset_Icc_self).trans (hb j)
  have hsum' : ∫⁻ z, ENNReal.ofReal ((1 + |x - z|) ^ 2 * Real.exp (-(x - z) ^ 2 / 4)) ∂rowFactor q ≤ ENNReal.ofReal (2 * A * (G + 1) * √(S.mu s)) :=
    hsum.trans (ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * A) (Real.sqrt_nonneg (S.mu s))]))
  refine ⟨fun j => (h3 j).trans ?_, fun j => (hb j).trans (ENNReal.ofReal_le_ofReal ?_), ?_, hsum'⟩
  · calc _ = A * S.mu s * A ^ j.natAbs := by ring
      _ ≤ _ := by have := (pw' j.natAbs).trans (pw j.natAbs); gcongr; linarith
  · have := pw j.natAbs; gcongr
  · refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (le_trans ?_ hsum')
    rw [ofReal_factorSum]
    refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
    rw [wt]
    have k1 : Real.exp (-(x - z) ^ 2 / 2) ≤ Real.exp (-(x - z) ^ 2 / 4) := Real.exp_le_exp.2 (by nlinarith [sq_nonneg (x - z)])
    have k2 : 1 ≤ (1 + |x - z|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg (x - z)])
    nlinarith [Real.exp_pos (-(x - z) ^ 2 / 4)]

end RankData
end SGF
