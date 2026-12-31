module
public import SinkhornGradientFlow.Scales.Excess

/-! # The exterior cuts of the optimal partition of the line

Manuscript, lines 12797–12814: the least error tends to zero uniformly in the target, a cell that contains an interval has
error at least of the order of the cube of its length, and so the two exterior cuts escape. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace SGF

theorem HasPotential.sum_setIntegral_cell {U : ℝ → ℝ} {p : PTwo ℝ} (hp : HasPotential p U) {F : ℝ → ℝ} (hF : Integrable F p.meas) {a b : EReal} {N : ℕ}
    {x : ℕ → EReal} (hx : IsPartition a b N x) :
    ∑ j ∈ Finset.range N, ∫ y in cell (x j) (x (j + 1)), F y ∂p.meas = ∫ y in cell a b, F y ∂p.meas := by
  have key (M : ℕ) (hM : M ≤ N) : ∑ j ∈ Finset.range M, ∫ y in cell (x j) (x (j + 1)), F y ∂p.meas = ∫ y in cell a (x M), F y ∂p.meas := by
    induction M with
    | zero => rw [hx.1, cell_eq_empty le_rfl]; simp
    | succ M ih =>
      have h1 : a ≤ x M := (hx.mem_Icc (by omega)).1
      have h2 : x M ≤ x (M + 1) := hx.2.2 M hM
      rw [Finset.sum_range_succ, ih (by omega), hp.setIntegral_cell_eq_sub hF h1, hp.setIntegral_cell_eq_sub hF h2, hp.setIntegral_cell_eq_sub hF (h1.trans h2)]
      ring
  rw [key N le_rfl, hx.2.1]

namespace IsRankTarget
variable {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsRankTarget U p)
include h

/-- the error of a cell that contains the interval `(c,d)` -/
theorem le_cellError {a b : EReal} {c d κ : ℝ} (hcd : c ≤ d) (hs : Ioo c d ⊆ cell a b) (hκ : 0 ≤ κ) (hd : ∀ y ∈ Ioo c d, κ ≤ lineDensity U y) :
    κ * (d - c) ^ 3 / 12 ≤ cellError p.meas a b := by
  set M := cellMean p.meas a b with hM
  have hc := h.continuous_density
  have h1 : ∫ y in Ioo c d, (y - M) ^ 2 * lineDensity U y ≤ cellError p.meas a b := by
    rw [cellError_def, ← h.potential.setIntegral_density measurableSet_Ioo]
    exact setIntegral_mono_set (integrable_sq_PTwo p M).integrableOn (ae_of_all _ fun y => sq_nonneg _) (ae_of_all _ fun y hy => hs hy)
  refine le_trans ?_ h1
  have h2 : ∫ y in Ioo c d, (y - M) ^ 2 * κ ≤ ∫ y in Ioo c d, (y - M) ^ 2 * lineDensity U y := by
    refine setIntegral_mono_on ?_ ?_ measurableSet_Ioo fun y hy => mul_le_mul_of_nonneg_left (hd y hy) (sq_nonneg _)
    · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
    · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  refine le_trans ?_ h2
  rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hcd,
    intervalIntegral.integral_comp_sub_right (fun y => y ^ 2), integral_pow]
  have : (d - c) ^ 3 / 12 ≤ ((d - M) ^ (2 + 1) - (c - M) ^ (2 + 1)) / ((2 : ℕ) + 1) := by
    have e : ((d - M) ^ (2 + 1) - (c - M) ^ (2 + 1)) / ((2 : ℕ) + 1) = (d - c) ^ 3 / 12 + (d - c) * (d + c - 2 * M) ^ 2 / 4 := by push_cast; ring
    rw [e]; have := mul_nonneg (sub_nonneg.2 hcd) (sq_nonneg (d + c - 2 * M)); linarith
  calc _ = (d - c) ^ 3 / 12 * κ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right this hκ

/-- the second moment outside a long interval about the mode -/
theorem tail_second {R : ℝ} (hR : 0 ≤ R) : ∫ y in {y : ℝ | R ≤ |y - mode U|}, (y - mode U) ^ 2 ∂p.meas ≤ 128 * Real.exp (-(R ^ 2 / 8)) := by
  have hs : MeasurableSet {y : ℝ | R ≤ |y - mode U|} := measurableSet_le measurable_const (by fun_prop)
  rw [h.potential.setIntegral_density hs]
  have g1 : Integrable fun y : ℝ => 16 * Real.exp (-(R ^ 2 / 8)) * Real.exp (-(1 / 16) * (y - mode U) ^ 2) :=
    ((integrable_exp_neg_mul_sq (by norm_num)).comp_sub_right (mode U)).const_mul _
  have g2 := (h.potential.integrable_density_iff _).1 (integrable_sq_PTwo p (mode U))
  calc _ ≤ ∫ y in {y : ℝ | R ≤ |y - mode U|}, 16 * Real.exp (-(R ^ 2 / 8)) * Real.exp (-(1 / 16) * (y - mode U) ^ 2) := by
        refine setIntegral_mono_on g2.integrableOn g1.integrableOn hs fun y hy => ?_
        have hy : R ≤ |y - mode U| := hy
        have k0 : R ^ 2 ≤ (y - mode U) ^ 2 := by rw [← sq_abs (y - mode U)]; gcongr
        have k1 := h.density_le y
        have k2 := Real.add_one_le_exp (1 / 16 * (y - mode U) ^ 2)
        have k3 := (h.density_pos y).le
        calc (y - mode U) ^ 2 * lineDensity U y ≤ 16 * Real.exp (1 / 16 * (y - mode U) ^ 2) * Real.exp (-((y - mode U) ^ 2 / 4)) := by
              gcongr; linarith
          _ = 16 * Real.exp (-(3 / 16) * (y - mode U) ^ 2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ 16 * Real.exp (-(R ^ 2 / 8) + -(1 / 16) * (y - mode U) ^ 2) := by gcongr; linarith
          _ = _ := by rw [Real.exp_add]; ring
    _ ≤ ∫ y : ℝ, 16 * Real.exp (-(R ^ 2 / 8)) * Real.exp (-(1 / 16) * (y - mode U) ^ 2) := by
        exact setIntegral_le_integral g1 (ae_of_all _ fun y => by simp only [Pi.zero_apply]; positivity)
    _ ≤ _ := by
        rw [integral_const_mul, integral_sub_right_eq_self (fun y : ℝ => Real.exp (-(1 / 16) * y ^ 2)), integral_gaussian]
        have : √(Real.pi / (1 / 16)) ≤ 8 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
        nlinarith [Real.exp_pos (-(R ^ 2 / 8))]

/-- line 12797: the least error on the line -/
theorem error_line_le {n : ℕ} (hn : 3 ≤ n) {z : ℕ → EReal} (hz : IsOptimalPartition p.meas ⊥ ⊤ n z) {R : ℝ} (hR : 0 < R) :
    ∑ j ∈ Finset.range n, cellError p.meas (z j) (z (j + 1)) ≤ 4 * R ^ 2 / (n - 2) ^ 2 + 128 * Real.exp (-(R ^ 2 / 8)) := by
  have hn2 : (0 : ℝ) < n - 2 := by have : (3 : ℝ) ≤ n := by exact_mod_cast hn
                                   linarith
  set m := mode U with hm
  set w : ℝ := 2 * R / (n - 2) with hw
  have hw0 : 0 < w := by positivity
  let r (j : ℕ) : ℝ := m - R + (j - 1) * w
  let y (j : ℕ) : EReal := if j = 0 then ⊥ else if j = n then ⊤ else (r j : EReal)
  have y0 : y 0 = ⊥ := by simp [y]
  have yn : y n = ⊤ := by simp only [y, ite_true]; rw [ite_eq_right (by omega)]
  have yj {j : ℕ} (h0 : 0 < j) (h1 : j < n) : y j = (r j : EReal) := by simp only [y]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hy : IsPartition ⊥ ⊤ n y := by
    refine ⟨y0, yn, fun j hj => ?_⟩
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · rw [y0]; exact bot_le
    · rcases Nat.lt_or_ge (j + 1) n with h1 | h1
      · rw [yj h0 hj, yj (by omega) h1, EReal.coe_le_coe_iff]; simp only [r]; push_cast; nlinarith
      · rw [show j + 1 = n by omega, yn]; exact le_top
  refine (hz.2 y hy).trans ?_
  have hs : MeasurableSet {y : ℝ | R ≤ |y - m|} := measurableSet_le measurable_const (by fun_prop)
  set φ : ℝ → ℝ := fun u => w ^ 2 + {y : ℝ | R ≤ |y - m|}.indicator (fun u => (u - m) ^ 2) u with hφ
  have iφ : Integrable φ p.meas := (integrable_const _).add ((integrable_sq_PTwo p m).indicator hs)
  have φ1 (u : ℝ) : w ^ 2 ≤ φ u := by
    simp only [hφ]; have := indicator_nonneg (s := {y : ℝ | R ≤ |y - m|}) (f := fun u => (u - m) ^ 2) (fun u _ => sq_nonneg _) u; linarith
  have φ2 (u : ℝ) (hu : R ≤ |u - m|) : (u - m) ^ 2 ≤ φ u := by
    simp only [hφ]; rw [indicator_of_mem (show u ∈ {y : ℝ | R ≤ |y - m|} from hu)]; linarith [sq_nonneg w]
  have key (j : ℕ) (hj : j < n) : cellError p.meas (y j) (y (j + 1)) ≤ ∫ u in cell (y j) (y (j + 1)), φ u ∂p.meas := by
    have hle := hy.2.2 j hj
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · refine (h.potential.cellError_le hle m).trans (setIntegral_mono_on (integrable_sq_PTwo p m).integrableOn iφ.integrableOn (measurableSet_cell _ _) fun u hu => φ2 u ?_)
      rw [y0, zero_add, yj one_pos (by omega), cell_bot_coe] at hu
      have : u < r 1 := hu
      simp only [r, Nat.cast_one, sub_self, zero_mul, add_zero] at this
      exact le_trans (by linarith) (neg_le_abs _)
    · rcases Nat.lt_or_ge (j + 1) n with h1 | h1
      · refine (h.potential.cellError_le hle (r j)).trans (setIntegral_mono_on (integrable_sq_PTwo p (r j)).integrableOn iφ.integrableOn (measurableSet_cell _ _) fun u hu => le_trans ?_ (φ1 u))
        rw [yj h0 hj, yj (by omega) h1, cell_coe] at hu
        have h3 : r (j + 1) = r j + w := by simp only [r]; push_cast; ring
        rw [h3] at hu
        exact pow_le_pow_left₀ (by linarith [hu.1]) (by linarith [hu.2]) 2
      · refine (h.potential.cellError_le hle m).trans (setIntegral_mono_on (integrable_sq_PTwo p m).integrableOn iφ.integrableOn (measurableSet_cell _ _) fun u hu => φ2 u ?_)
        have e : j + 1 = n := by omega
        rw [e, yn, yj h0 hj, cell_coe_top] at hu
        have h3 : r j < u := hu
        have h4 : r j = m + R := by
          have : (j : ℝ) = n - 1 := by rw [← e]; push_cast; ring
          simp only [r, this, hw]; field_simp; ring
        exact le_trans (by linarith) (le_abs_self _)
  calc _ ≤ ∑ j ∈ Finset.range n, ∫ u in cell (y j) (y (j + 1)), φ u ∂p.meas := Finset.sum_le_sum fun j hj => key j (Finset.mem_range.1 hj)
    _ = ∫ u, φ u ∂p.meas := by
        rw [h.potential.sum_setIntegral_cell iφ hy, show cell ⊥ ⊤ = univ by ext; simp [cell], Measure.restrict_univ]
    _ = w ^ 2 + ∫ u in {y : ℝ | R ≤ |y - m|}, (u - m) ^ 2 ∂p.meas := by
        simp only [hφ]
        rw [integral_add (integrable_const _) ((integrable_sq_PTwo p m).indicator hs), integral_indicator hs]; simp
    _ ≤ w ^ 2 + 128 * Real.exp (-(R ^ 2 / 8)) := by gcongr; exact h.tail_second hR.le
    _ = _ := by rw [hw, div_pow]; ring

end IsRankTarget

/-- line 12812: the two exterior cuts escape, uniformly in the target -/
theorem exists_outer_cuts (A : ℝ) : ∃ N₀ : ℕ, ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsRankTarget U p → ∀ n ≥ N₀, ∀ z : ℕ → EReal,
    IsOptimalPartition p.meas ⊥ ⊤ n z → (z 1).toReal ≤ mode U - A ∧ mode U + A ≤ (z (n - 1)).toReal := by
  set B := |A| with hB
  have hB0 : 0 ≤ B := abs_nonneg A
  set κ : ℝ := 1 / 4 * Real.exp (-(B + 1) ^ 2) with hκ
  have hκ0 : 0 < κ := by positivity
  -- choose the interval, then the number of cells
  have t1 : Tendsto (fun R : ℝ => 128 * Real.exp (-(R ^ 2 / 8))) atTop (𝓝 (128 * 0)) := by
    refine Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_))
    exact (tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num)
  rw [mul_zero] at t1
  obtain ⟨R, hR1, hR⟩ := ((t1.eventually (gt_mem_nhds (show 0 < κ / 24 by positivity))).and (eventually_gt_atTop 0)).exists
  have t2 : Tendsto (fun n : ℕ => 4 * R ^ 2 / ((n : ℝ) - 2) ^ 2) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp ?_)
    exact tendsto_atTop_add_const_right _ (-2) tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1 (t2.eventually (gt_mem_nhds (show 0 < κ / 24 by positivity)))
  refine ⟨max 3 N, fun U p h n hn z hz => ?_⟩
  have h3 : 3 ≤ n := (le_max_left _ _).trans hn
  have hE := h.error_line_le h3 hz hR
  have hN' := hN n ((le_max_right _ _).trans hn)
  have hl := h.potential.optimal_isLloyd bot_lt_top hz
  have small (j : ℕ) (hj : j < n) : cellError p.meas (z j) (z (j + 1)) < κ / 12 := by
    have := Finset.single_le_sum (f := fun j => cellError p.meas (z j) (z (j + 1))) (fun j _ => cellError_nonneg _ _ _) (Finset.mem_range.2 hj)
    linarith
  have hA := le_abs_self A
  have dens (y : ℝ) (hy : |y - mode U| ≤ B + 1) : κ ≤ lineDensity U y := by
    refine le_trans ?_ (h.le_density y)
    rw [hκ]
    have : (y - mode U) ^ 2 ≤ (B + 1) ^ 2 := by rw [← sq_abs (y - mode U)]; gcongr
    gcongr
  constructor
  · by_contra hlt
    have hlt := not_le.1 hlt
    have k := small 0 (by omega)
    rw [hz.1.1, zero_add, ← hl.coe_toReal one_pos (by omega)] at k
    have := h.le_cellError (a := ⊥) (b := ((z 1).toReal : EReal)) (c := mode U - B - 1) (d := mode U - B) (κ := κ) (by linarith)
      (fun y hy => by rw [cell_bot_coe]; exact lt_of_lt_of_le hy.2 (by linarith)) hκ0.le
      (fun y hy => dens y (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩))
    rw [show mode U - B - (mode U - B - 1) = 1 by ring] at this
    linarith
  · by_contra hlt
    have hlt := not_le.1 hlt
    have k := small (n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega, hz.1.2.1, ← hl.coe_toReal (by omega : 0 < n - 1) (by omega)] at k
    have := h.le_cellError (a := ((z (n - 1)).toReal : EReal)) (b := ⊤) (c := mode U + B) (d := mode U + B + 1) (κ := κ) (by linarith)
      (fun y hy => by rw [cell_coe_top]; exact lt_of_le_of_lt (by linarith) hy.1) hκ0.le
      (fun y hy => dens y (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩))
    rw [show mode U + B + 1 - (mode U + B) = 1 by ring] at this
    linarith

end SGF
