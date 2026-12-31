module
public import SinkhornGradientFlow.Violation.TailEvent
public import SinkhornGradientFlow.Admissible.DenseRight
import SinkhornGradientFlow.Admissible.FactorIntervals

/-! # The mean excess over a level along the iterates

Manuscript, Appendix B, lines 12400–12421 and 12475–12507. The bounds for `q_j` in the text use the representation of `Z_j` by the positions of one label at the
times `i < j`. Here the same sum is estimated through `∫ (x-a)₊ dq_j`, which is subadditive in the levels and depends on the law alone. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- the mean excess `∫ (x-a)₊ dμ` -/
@[expose] def exc (μ : Measure ℝ) (a : ℝ) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (x - a) ∂μ

theorem exc_anti (μ : Measure ℝ) {a a' : ℝ} (h : a ≤ a') : exc μ a' ≤ exc μ a :=
  lintegral_mono fun x => ENNReal.ofReal_le_ofReal (by linarith)

/-- `(X - Σ c_i a_i)₊ ≤ Σ c_i (X_i - a_i)₊` for two terms -/
theorem ofReal_mix_le {s t x y a b : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ENNReal.ofReal (s * x + t * y - (s * a + t * b)) ≤ ENNReal.ofReal s * ENNReal.ofReal (x - a) + ENNReal.ofReal t * ENNReal.ofReal (y - b) := by
  rw [← ENNReal.ofReal_mul hs, ← ENNReal.ofReal_mul ht, show s * x + t * y - (s * a + t * b) = s * (x - a) + t * (y - b) by ring]
  exact ENNReal.ofReal_add_le

/-- the layer cake formula for the excess of a function with an exponential tail -/
theorem lintegral_excess_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {X : α → ℝ} (hX : Measurable X) {a c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    (h : ∀ s : ℝ, 0 < s → μ {x | a + s ≤ X x} ≤ ENNReal.ofReal (A * Real.exp (-(c * s)))) : ∫⁻ x, ENNReal.ofReal (X x - a) ∂μ ≤ ENNReal.ofReal (A / c) := by
  have e1 : ∫⁻ x, ENNReal.ofReal (X x - a) ∂μ = ∫⁻ x, ENNReal.ofReal (max (X x - a) 0) ∂μ := by simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_zero]
  rw [e1, lintegral_eq_lintegral_meas_le μ (f := fun x => max (X x - a) 0) (ae_of_all _ fun x => le_max_right _ _) (by fun_prop)]
  have i1 : IntegrableOn (fun s => A * Real.exp (-(c * s))) (Ioi 0) := by
    have := (integrableOn_exp_mul_Ioi (a := -c) (by linarith) 0).const_mul A
    simp only [neg_mul] at this
    exact this
  have e2 : ∫ s in Ioi (0 : ℝ), A * Real.exp (-(c * s)) = A / c := by
    have := integral_exp_mul_Ioi (a := -c) (by linarith) 0
    simp only [neg_mul] at this
    rw [integral_const_mul, this]
    simp [div_eq_mul_inv]
  rw [← e2, ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun s => by positivity)]
  refine setLIntegral_mono' measurableSet_Ioi fun s (hs : 0 < s) => (measure_mono fun x hx => ?_).trans (h s hs)
  have hx : s ≤ max (X x - a) 0 := hx
  have : s ≤ X x - a := (le_max_iff.1 hx).resolve_right (not_le.2 hs)
  exact (by linarith : a + s ≤ X x)

theorem ofReal_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {X : α → ℝ} (hX : Integrable X μ) : ENNReal.ofReal (∫ x, X x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (X x) ∂μ := by
  have e1 : ∫⁻ x, ENNReal.ofReal (X x) ∂μ = ∫⁻ x, ENNReal.ofReal (max (X x) 0) ∂μ := by simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_zero]
  have i : Integrable (fun x => max (X x) 0) μ := hX.sup (integrable_zero α ℝ μ)
  rw [e1, ← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun x => le_max_right _ _)]
  exact ENNReal.ofReal_le_ofReal (integral_mono hX i fun x => le_max_left _ _)

/-- Markov's inequality for the excess -/
theorem mul_meas_le_exc (μ : Measure ℝ) (a d : ℝ) : ENNReal.ofReal d * μ (Ici (a + d)) ≤ exc μ a := by
  refine le_trans (mul_le_mul_right (measure_mono fun x hx => ?_) _) (mul_meas_ge_le_lintegral (f := fun x => ENNReal.ofReal (x - a)) (by fun_prop) (ENNReal.ofReal d))
  have hx : a + d ≤ x := hx
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- the excess of a law with a Gaussian moment -/
theorem exc_gauss {a C r : ℝ} (ha : 0 < a) (hr : 0 < r) {q : Measure ℝ} [IsProbabilityMeasure q] (h : GaussianMomentLE a C q) :
    exc q r ≤ ENNReal.ofReal (max C 0 * Real.exp (-(a * r ^ 2)) / (2 * a * r)) := by
  refine lintegral_excess_le measurable_id (by positivity) (by positivity) fun s hs => ?_
  have h1 := tail_of_moment ha h (r := r + s) (by linarith)
  rw [measureReal_def] at h1
  refine (measure_mono fun x hx => ?_).trans ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 (h1.trans ?_))
  · exact (show r + s ≤ x from hx).trans (le_abs_self x)
  · rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (le_max_right _ _)
    nlinarith [mul_pos ha (sq_pos_of_pos hs)]

/-- the excess of the self displacement -/
theorem exists_exc_selfDisp : ∃ K : ℝ, 0 < K ∧ ∀ (q : PTwo ℝ) (r : ℝ), 0 < r → ∫⁻ x, ENNReal.ofReal (selfDisp q x - r) ∂q.meas ≤ ENNReal.ofReal (K * Real.exp (-r ^ 2) / r) := by
  obtain ⟨K, K0, h⟩ := exact_tail
  refine ⟨K, K0, fun q r hr => (lintegral_excess_le (c := 2 * r) (A := K * Real.exp (-r ^ 2)) (measurable_selfDisp q) (by linarith) (by positivity) fun s hs => ?_).trans ?_⟩
  · have h1 := h q (r + s) (by linarith)
    rw [measureReal_def] at h1
    refine (measure_mono fun x hx => ?_).trans ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 (h1.trans ?_))
    · exact (show r + s ≤ selfDisp q x from hx).trans (le_abs_self _)
    · rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) K0.le
      nlinarith [sq_nonneg s]
  · refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by positivity) hr (by linarith))

/-- Jensen's inequality in the rows: the excess of the cross mean is at most the excess of the target -/
theorem exc_condMean {ν : PTwo ℝ} (hν : HasGaussianMoment ν.meas) (q : PTwo ℝ) (c : ℝ) : ∫⁻ x, ENNReal.ofReal (condMean unitCoeff q ν x - c) ∂q.meas ≤ exc ν.meas c := by
  obtain ⟨f, g, h⟩ := exists_isDualPair unitCoeff q ν
  rw [exc, ← h.lintegral_lintegral_rowLaw (F := fun y => ENNReal.ofReal (y - c)) (by fun_prop)]
  obtain ⟨M, -, -, hi⟩ := h.exists_moments (Or.inl hν)
  refine lintegral_mono fun x => ?_
  have hp := h.isProbabilityMeasure_rowLaw (Or.inl hν) x
  have i1 : Integrable (fun y : ℝ => y) (rowLaw unitCoeff ν g x) := by simpa using (hi 1 x).1
  rw [h.condMean_eq]
  have e : ∫ y, y ∂rowLaw unitCoeff ν g x - c = ∫ y, (y - c) ∂rowLaw unitCoeff ν g x := by rw [integral_sub i1 (integrable_const c)]; simp
  rw [e]
  exact ofReal_integral_le (i1.sub (integrable_const c))

/-- one step -/
theorem exc_step {K : ℝ} (hK : ∀ (q : PTwo ℝ) (r : ℝ), 0 < r → ∫⁻ x, ENNReal.ofReal (selfDisp q x - r) ∂q.meas ≤ ENNReal.ofReal (K * Real.exp (-r ^ 2) / r))
    {ν : PTwo ℝ} (hν : HasGaussianMoment ν.meas) (q : PTwo ℝ) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) (a c : ℝ) {r : ℝ} (hr : 0 < r) :
    exc (step unitCoeff ν h q).meas ((1 - h) * a + h * (c + r)) ≤
      ENNReal.ofReal (1 - h) * exc q.meas a + ENNReal.ofReal h * (exc ν.meas c + ENNReal.ofReal (K * Real.exp (-r ^ 2) / r)) := by
  have mC := measurable_condMean unitCoeff q ν
  have mB := measurable_selfDisp q
  have mV := measurable_velocity unitCoeff q ν
  rw [exc, step_meas, lintegral_map (by fun_prop) (by fun_prop)]
  calc _ ≤ ∫⁻ x, (ENNReal.ofReal (1 - h) * ENNReal.ofReal (x - a) + ENNReal.ofReal h * (ENNReal.ofReal (condMean unitCoeff q ν x - c) + ENNReal.ofReal (selfDisp q x - r))) ∂q.meas := by
        refine lintegral_mono fun x => ?_
        rw [show x + h • velocity unitCoeff q ν x = (1 - h) * x + h * (condMean unitCoeff q ν x + selfDisp q x) by rw [smul_eq_mul, ← mapT_eq, mapT, mapH]; ring]
        refine (ofReal_mix_le (sub_nonneg.2 hh.2) hh.1).trans (add_le_add le_rfl (mul_le_mul_right ?_ _))
        rw [add_sub_add_comm]; exact ENNReal.ofReal_add_le
    _ = ENNReal.ofReal (1 - h) * exc q.meas a + ENNReal.ofReal h * (∫⁻ x, ENNReal.ofReal (condMean unitCoeff q ν x - c) ∂q.meas + ∫⁻ x, ENNReal.ofReal (selfDisp q x - r) ∂q.meas) := by
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop), exc]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_right (add_le_add (exc_condMean hν q c) (hK q r hr)) _)

/-- **l. 12401–12405 and 12495–12502**: the excess at time `j` over the mixture of the levels -/
theorem exc_orbit {K : ℝ} (hK : ∀ (q : PTwo ℝ) (r : ℝ), 0 < r → ∫⁻ x, ENNReal.ofReal (selfDisp q x - r) ∂q.meas ≤ ENNReal.ofReal (K * Real.exp (-r ^ 2) / r))
    {ν : PTwo ℝ} (hν : HasGaussianMoment ν.meas) (q₀ : PTwo ℝ) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) (a c : ℝ) {r : ℝ} (hr : 0 < r) (j : ℕ) :
    exc (orbit ν q₀ h j).meas ((1 - h) ^ j * a + (1 - (1 - h) ^ j) * (c + r)) ≤
      ENNReal.ofReal ((1 - h) ^ j) * exc q₀.meas a + ENNReal.ofReal (1 - (1 - h) ^ j) * (exc ν.meas c + ENNReal.ofReal (K * Real.exp (-r ^ 2) / r)) := by
  have h0 : 0 ≤ 1 - h := sub_nonneg.2 hh.2
  induction j with
  | zero => simp [orbit, iterate]
  | succ j ih =>
    set M := exc ν.meas c + ENNReal.ofReal (K * Real.exp (-r ^ 2) / r)
    have p0 : 0 ≤ (1 - h) ^ j := pow_nonneg h0 j
    have p1 : 0 ≤ 1 - (1 - h) ^ j := sub_nonneg.2 (pow_le_one₀ h0 (by linarith [hh.1]))
    have e1 : (1 - h) ^ (j + 1) * a + (1 - (1 - h) ^ (j + 1)) * (c + r) = (1 - h) * ((1 - h) ^ j * a + (1 - (1 - h) ^ j) * (c + r)) + h * (c + r) := by ring
    have e2 : orbit ν q₀ h (j + 1) = step unitCoeff ν h (orbit ν q₀ h j) := rfl
    rw [e1, e2]
    refine (exc_step hK hν _ hh _ c hr).trans ?_
    calc _ ≤ ENNReal.ofReal (1 - h) * (ENNReal.ofReal ((1 - h) ^ j) * exc q₀.meas a + ENNReal.ofReal (1 - (1 - h) ^ j) * M) + ENNReal.ofReal h * M := by gcongr
      _ = ENNReal.ofReal ((1 - h) ^ (j + 1)) * exc q₀.meas a + (ENNReal.ofReal ((1 - h) * (1 - (1 - h) ^ j)) + ENNReal.ofReal h) * M := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul h0, ← pow_succ', add_assoc, ← add_mul]
      _ = _ := by rw [← ENNReal.ofReal_add (mul_nonneg h0 p1) hh.1]; congr 3; ring

end RankData
end SGF
