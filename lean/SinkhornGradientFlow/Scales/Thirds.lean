module
public import SinkhornGradientFlow.Scales.CellOsc
public import SinkhornGradientFlow.Scales.CellStep

/-! # Every cell carries the same order of `∫ p^{1/3}`

Manuscript, (sc:thirds), lines 12789 and 12874–12910: summation of the errors from cell to cell. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace SGF

/-- the finite cells: `realCut z j` and `realCut z (j+1)` for `0 < j`, `j + 1 < n`, with (sc:cellosc) and lengths at most `1` -/
@[expose] def ShortCells (U : ℝ → ℝ) (n : ℕ) (z : ℕ → EReal) : Prop :=
  ∀ j, 0 < j → j + 1 < n → realCut z j < realCut z (j + 1) ∧ realCut z (j + 1) - realCut z j ≤ 1 ∧
    ∀ y ∈ Icc (realCut z j) (realCut z (j + 1)), (1 + |deriv U y|) * (realCut z (j + 1) - realCut z j) ≤ 50

theorem ShortCells.neg {U : ℝ → ℝ} {n : ℕ} {z : ℕ → EReal} (hs : ShortCells U n z) : ShortCells (fun x => U (-x)) n fun j => -z (n - j) := by
  intro j h0 hj
  have k := hs (n - (j + 1)) (by omega) (by omega)
  rw [show n - (j + 1) + 1 = n - j by omega] at k
  rw [realCut_neg, realCut_neg]
  refine ⟨by linarith [k.1], by linarith [k.2.1], fun y hy => ?_⟩
  have := k.2.2 (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
  rw [deriv_comp_neg', abs_neg]
  convert this using 2; ring

/-- the size of the cell `j` -/
@[expose] def scaledSizeAt (U : ℝ → ℝ) (z : ℕ → EReal) (j : ℕ) : ℝ := scaledSize U (realCut z j) (realCut z (j + 1))

/-- the sizes of the cells above the mode -/
theorem right_chain : ∃ K : ℝ, 0 ≤ K ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsRankTarget U p → ∀ (n : ℕ) (z : ℕ → EReal), 3 ≤ n → IsLloyd p.meas ⊥ ⊤ n z →
    ShortCells U n z → ∀ i j, 0 < i → i ≤ j → j + 1 < n → mode U ≤ realCut z i → |Real.log (scaledSizeAt U z j) - Real.log (scaledSizeAt U z i)| ≤ K := by
  obtain ⟨K, hK, hstep⟩ := IsRankTarget.cut_step 50
  set c := 12 * Real.exp 50 with hc
  refine ⟨K * (c * (2 * Real.exp 3) + 4), by positivity, fun U p h n z hn hz hs i j h0 hij hj hm => ?_⟩
  set m := mode U with hmdef
  set b := deriv U (realCut z (n - 1)) with hb
  have hZ : m ≤ realCut z (n - 1) := hm.trans (realCut_mono hz h0 (by omega) (by omega))
  have hb0 : 0 ≤ b := h.deriv_nonneg hZ
  let δ (k : ℕ) : ℝ := realCut z (k + 1) - realCut z k
  let T (k : ℕ) : ℝ := min (realCut z k) (m + 2)
  -- one step
  have one (k : ℕ) (h0 : 0 < k) (hk : k + 2 < n) (hm : m ≤ realCut z k) :
      |Real.log (scaledSizeAt U z (k + 1)) - Real.log (scaledSizeAt U z k)| ≤ K * (c * b * (δ (k + 1) - δ k) + 2 * (T (k + 1) - T k)) := by
    obtain ⟨a1, a2, a3⟩ := hs k h0 (by omega)
    obtain ⟨b1, b2, b3⟩ := hs (k + 1) (by omega) hk
    have bal := mid_eq hz h0 hk
    refine (hstep U p h _ _ _ a1 b1 a2 b2 a3 b3 bal).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK
    have g := h.length_growth a1 b1 b2 b3 bal hm
    have le1 : δ k ≤ δ (k + 1) := h.length_le_succ hz h0 hk hm
    have ha := h.deriv_nonneg (hm.trans a1.le)
    have hab : deriv U (realCut z (k + 1)) ≤ b := h.deriv_mono (realCut_mono hz (by omega) (by omega) (by omega))
    set a := deriv U (realCut z (k + 1)) with hadef
    have hδ : 0 < δ k := sub_pos.2 a1
    have hT : 0 ≤ T (k + 1) - T k := sub_nonneg.2 (min_le_min a1.le le_rfl)
    have hE := Real.exp_pos 50
    have hgrow : 0 ≤ c * b * (δ (k + 1) - δ k) := by have := sub_nonneg.2 le1; positivity
    change (1 + a ^ 2) * δ k ^ 2 ≤ _
    change a * δ (k + 1) ^ 2 ≤ 6 * Real.exp 50 * (δ (k + 1) - δ k) at g
    have hδ2 : δ k ^ 2 ≤ δ (k + 1) ^ 2 := by gcongr
    rcases le_total 1 a with h1 | h1
    · have e1 : (1 + a ^ 2) * δ k ^ 2 ≤ 2 * a * (a * δ (k + 1) ^ 2) := by
        calc _ ≤ (a ^ 2 + a ^ 2) * δ (k + 1) ^ 2 := by gcongr; nlinarith
          _ = _ := by ring
      have e2 : 2 * a * (a * δ (k + 1) ^ 2) ≤ 2 * b * (6 * Real.exp 50 * (δ (k + 1) - δ k)) := by gcongr
      have e3 : 2 * b * (6 * Real.exp 50 * (δ (k + 1) - δ k)) = c * b * (δ (k + 1) - δ k) := by rw [hc]; ring
      linarith
    · have e1 := (h.deriv_sub (hm.trans a1.le)).1
      rw [h.deriv_mode, sub_zero] at e1
      have t1 : T (k + 1) = realCut z (k + 1) := min_eq_left (by linarith)
      have t2 : T k = realCut z k := min_eq_left (by linarith)
      have e2 : T (k + 1) - T k = δ k := by rw [t1, t2]
      have e3 : (1 + a ^ 2) * δ k ^ 2 ≤ 2 * δ k := by
        have : δ k ≤ 1 := a2
        have : a ^ 2 ≤ 1 := pow_le_one₀ ha h1
        have : δ k ^ 2 ≤ δ k := by nlinarith
        nlinarith [sq_nonneg (δ k)]
      rw [e2]; linarith
  -- summation
  have tot (k : ℕ) (hk : i + k + 1 < n) : |Real.log (scaledSizeAt U z (i + k)) - Real.log (scaledSizeAt U z i)| ≤ K * (c * b * (δ (i + k) - δ i) + 2 * (T (i + k) - T i)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have k1 := ih (by omega)
      have k2 := one (i + k) (by omega) (by omega) (hm.trans (realCut_mono hz h0 (by omega) (by omega)))
      have e : Real.log (scaledSizeAt U z (i + (k + 1))) - Real.log (scaledSizeAt U z i) =
        (Real.log (scaledSizeAt U z (i + k + 1)) - Real.log (scaledSizeAt U z (i + k))) + (Real.log (scaledSizeAt U z (i + k)) - Real.log (scaledSizeAt U z i)) := by
          rw [show i + (k + 1) = i + k + 1 by omega]; ring
      rw [e, show i + (k + 1) = i + k + 1 by omega]
      refine (abs_add_le _ _).trans ((add_le_add k2 k1).trans (le_of_eq (by ring)))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  refine (tot k hj).trans (mul_le_mul_of_nonneg_left ?_ hK)
  have hmk : m ≤ realCut z (i + k) := hm.trans (realCut_mono hz h0 hij (by omega))
  have l1 := (h.length_right hz hn (by omega : 0 < i + k) hj hmk).2
  have l2 : 0 < δ i := sub_pos.2 (hs i h0 (by omega)).1
  have l3 : 0 < δ (i + k) := sub_pos.2 (hs (i + k) (by omega) hj).1
  have l4 : b * (δ (i + k) - δ i) ≤ 2 * Real.exp 3 := by
    change (1 + b) * δ (i + k) ≤ _ at l1
    nlinarith
  have l5 : T (i + k) - T i ≤ 2 := by
    have : T (i + k) ≤ m + 2 := min_le_right _ _
    have : m ≤ T i := le_min hm (by linarith)
    linarith
  have hc0 : 0 < c := by positivity
  calc _ = c * (b * (δ (i + k) - δ i)) + 2 * (T (i + k) - T i) := by ring
    _ ≤ c * (2 * Real.exp 3) + 2 * 2 := by gcongr
    _ = _ := by ring

/-- the sizes of all finite cells are comparable -/
theorem finite_chain : ∃ K : ℝ, 0 ≤ K ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsRankTarget U p → ∀ (n : ℕ) (z : ℕ → EReal), 3 ≤ n → IsLloyd p.meas ⊥ ⊤ n z →
    ShortCells U n z → realCut z 1 ≤ mode U - 4 → mode U + 4 ≤ realCut z (n - 1) → ∃ c₀ : ℝ, ∀ j, 0 < j → j + 1 < n →
      |Real.log (scaledSizeAt U z j) - c₀| ≤ K := by
  obtain ⟨K₁, hK₁, hright⟩ := right_chain
  obtain ⟨K₂, hK₂, hstep⟩ := IsRankTarget.cut_step 50
  refine ⟨K₁ + K₂ * 2500, by positivity, fun U p h n z hn hz hs o1 o2 => ?_⟩
  -- one step anywhere
  have one (k : ℕ) (h0 : 0 < k) (hk : k + 2 < n) : |Real.log (scaledSizeAt U z (k + 1)) - Real.log (scaledSizeAt U z k)| ≤ K₂ * 2500 := by
    obtain ⟨a1, a2, a3⟩ := hs k h0 (by omega)
    obtain ⟨b1, b2, b3⟩ := hs (k + 1) (by omega) hk
    refine (hstep U p h _ _ _ a1 b1 a2 b2 a3 b3 (mid_eq hz h0 hk)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK₂
    have k1 := a3 _ (right_mem_Icc.2 a1.le)
    have k2 : 0 < realCut z (k + 1) - realCut z k := sub_pos.2 a1
    calc _ ≤ ((1 + |deriv U (realCut z (k + 1))|) * (realCut z (k + 1) - realCut z k)) ^ 2 := by
          rw [mul_pow]; gcongr; rw [← sq_abs (deriv U _)]; nlinarith [abs_nonneg (deriv U (realCut z (k + 1)))]
      _ ≤ 50 ^ 2 := by gcongr
      _ = _ := by norm_num
  -- the reflected chain
  obtain ⟨p', e, h'⟩ := h.exists_neg
  have hz' := IsLloyd.neg e hz
  simp only [EReal.neg_top, EReal.neg_bot] at hz'
  have hneg (j : ℕ) (hj : j + 1 < n) : scaledSizeAt (fun x => U (-x)) (fun j => -z (n - j)) (n - (j + 1)) = scaledSizeAt U z j := by
    rw [scaledSizeAt, scaledSizeAt, realCut_neg, realCut_neg, show n - (n - (j + 1)) = j + 1 by omega, show n - (n - (j + 1) + 1) = j by omega, scaledSize_neg]
  have left (i j : ℕ) (h0 : 0 < i) (hij : i ≤ j) (hj : j + 1 < n) (hm : realCut z (j + 1) ≤ mode U) :
      |Real.log (scaledSizeAt U z i) - Real.log (scaledSizeAt U z j)| ≤ K₁ := by
    have := hright _ p' h' n _ hn hz' hs.neg (n - (j + 1)) (n - (i + 1)) (by omega) (by omega) (by omega)
      (by rw [h.mode_neg h', realCut_neg, show n - (n - (j + 1)) = j + 1 by omega]; linarith)
    rwa [hneg i (by omega), hneg j hj] at this
  -- the first cut above the mode
  have hex : ∃ r, 0 < r ∧ r < n ∧ mode U ≤ realCut z r := ⟨n - 1, by omega, by omega, by linarith⟩
  classical
  obtain ⟨r0, rn, rm⟩ := Nat.find_spec hex
  set r := Nat.find hex with hr
  have r1 : 1 < r := by
    by_contra hc
    have : r = 1 := by omega
    rw [this] at rm; linarith
  have rlt : realCut z (r - 1) < mode U := by
    by_contra hc
    exact Nat.find_min hex (show r - 1 < r by omega) ⟨by omega, by omega, not_lt.1 hc⟩
  have r2 : 2 < r := by
    by_contra hc
    have e2 : r = 2 := by omega
    have := (hs 1 one_pos (by omega)).2.1
    rw [e2] at rm
    norm_num at this
    linarith
  have r3 : r + 1 < n := by
    by_contra hc
    have e2 : r = n - 1 := by omega
    have := (hs (r - 1) (by omega) (by omega)).2.1
    rw [show r - 1 + 1 = r by omega] at this
    rw [← e2] at o2
    linarith
  refine ⟨Real.log (scaledSizeAt U z (r - 1)), fun j h0 hj => ?_⟩
  have hp : 0 ≤ K₂ * 2500 := by positivity
  rcases lt_trichotomy j (r - 1) with hlt | rfl | hgt
  · have k1 := left j (r - 2) h0 (by omega) (by omega) (by rw [show r - 2 + 1 = r - 1 by omega]; exact rlt.le)
    have k2 := one (r - 2) (by omega) (by omega)
    rw [show r - 2 + 1 = r - 1 by omega, abs_sub_comm] at k2
    exact (abs_sub_le _ (Real.log (scaledSizeAt U z (r - 2))) _).trans (add_le_add k1 k2)
  · rw [sub_self, abs_zero]; positivity
  · have k1 := hright U p h n z hn hz hs r j r0 (by omega) hj rm
    have k2 := one (r - 1) (by omega) (by omega)
    rw [show r - 1 + 1 = r by omega] at k2
    exact (abs_sub_le _ (Real.log (scaledSizeAt U z r)) _).trans (add_le_add k1 k2)

end SGF
