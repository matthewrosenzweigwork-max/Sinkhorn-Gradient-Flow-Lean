module
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.Strict.MomentCompact
public import SinkhornGradientFlow.Flow.ExpMoment
import SinkhornGradientFlow.Strict.TargetBounds
import SinkhornGradientFlow.Flow.Empirical
import SinkhornGradientFlow.Flow.Laws
import SinkhornGradientFlow.Functional.Moments

/-! # A Gaussian moment independent of the step and the iterate

Manuscript, Section 7.2, lines 8893–8916: (ng:mom), for all matched targets with the same constants. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF

section General
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- the right side of the one-step estimate -/
@[expose] def sourceMoment (ε : Coeff) (p : PTwo V) (b : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (Real.exp (4 * b * ‖y‖ ^ 2)) ∂p.meas +
    ENNReal.ofReal ((1 - 2 * (4 * b) * ε.1) ^ (-(Module.finrank ℝ V : ℝ) / 2))

/-- l. 8898–8905: `E G(X + hV) ≤ (1-h) E G(X) + h M` with `M` from the target and `ε` alone -/
theorem lintegral_exp_sq_step_le (ε : Coeff) (p q : PTwo V) {b h : ℝ} (hb : 0 < b) (hb' : 4 * b < 1 / (2 * ε.1))
    (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (b * ‖x‖ ^ 2)) ∂(step ε p h q).meas ≤
      ENNReal.ofReal (1 - h) * ∫⁻ x, ENNReal.ofReal (Real.exp (b * ‖x‖ ^ 2)) ∂q.meas +
        ENNReal.ofReal h * sourceMoment ε p b := by
  have mV := measurable_velocity ε q p
  have hT : Measurable fun x => x + h • velocity ε q p x := by fun_prop
  rw [step_meas, lintegral_map (measurable_expSq b) hT]
  have e1 : ∫⁻ x, ENNReal.ofReal (Real.exp (b * ‖x + velocity ε q p x‖ ^ 2)) ∂q.meas ≤ sourceMoment ε p b := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (lintegral_exp_sq_add_drift_le ε p (idLp q) hb hb')
    filter_upwards [Lp.coeFn_add (idLp q) (drift ε p (idLp q)), coeFn_idLp q, coeFn_drift ε p (idLp q)] with x a1 a2 a3
    rw [a1, Pi.add_apply, a3, a2, lawOf_idLp]
  have hpt : ∀ x : V, ENNReal.ofReal (Real.exp (b * ‖x + h • velocity ε q p x‖ ^ 2)) ≤
      ENNReal.ofReal (1 - h) * ENNReal.ofReal (Real.exp (b * ‖x‖ ^ 2)) +
        ENNReal.ofReal h * ENNReal.ofReal (Real.exp (b * ‖x + velocity ε q p x‖ ^ 2)) := fun x => by
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_add
      (mul_nonneg (by linarith) (Real.exp_pos _).le) (mul_nonneg h0 (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := (convexOn_exp_sq (V := V) hb.le).2 (mem_univ x) (mem_univ (x + velocity ε q p x))
      (by linarith : (0 : ℝ) ≤ 1 - h) h0 (by ring)
    rw [show (1 - h) • x + h • (x + velocity ε q p x) = x + h • velocity ε q p x by module] at h2
    simpa only [smul_eq_mul] using h2
  calc _ ≤ _ := lintegral_mono hpt
    _ = ENNReal.ofReal (1 - h) * ∫⁻ x, ENNReal.ofReal (Real.exp (b * ‖x‖ ^ 2)) ∂q.meas +
        ENNReal.ofReal h * ∫⁻ x, ENNReal.ofReal (Real.exp (b * ‖x + velocity ε q p x‖ ^ 2)) ∂q.meas := by
      rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop)]
    _ ≤ _ := by gcongr

/-- the bound is kept by a step -/
theorem step_mem_gaussianSet (ε : Coeff) (p : PTwo V) {q : PTwo V} {b h : ℝ} (hb : 0 < b) (hb' : 4 * b < 1 / (2 * ε.1))
    (h0 : 0 ≤ h) (h1 : h ≤ 1) {M : ℝ≥0∞} (hM : sourceMoment ε p b ≤ M) (hq : q ∈ gaussianSet V b M) :
    step ε p h q ∈ gaussianSet V b M := by
  refine (lintegral_exp_sq_step_le ε p q hb hb' h0 h1).trans ?_
  have hq' : ∫⁻ x, ENNReal.ofReal (Real.exp (b * ‖x‖ ^ 2)) ∂q.meas ≤ M := hq
  calc _ ≤ ENNReal.ofReal (1 - h) * M + ENNReal.ofReal h * M := by gcongr
    _ = M := by rw [← add_mul, ← ENNReal.ofReal_add (by linarith) h0]; simp

theorem iterate_mem_gaussianSet (ε : Coeff) (p : PTwo V) {q : PTwo V} {b : ℝ} {h : ℕ → ℝ} (hb : 0 < b)
    (hb' : 4 * b < 1 / (2 * ε.1)) (hh : ∀ j, 0 ≤ h j ∧ h j ≤ 1) {M : ℝ≥0∞} (hM : sourceMoment ε p b ≤ M)
    (hq : q ∈ gaussianSet V b M) (j : ℕ) : iterate ε p h q j ∈ gaussianSet V b M := by
  induction j with
  | zero => exact hq
  | succ j ih => exact step_mem_gaussianSet ε p hb hb' (hh j).1 (hh j).2 hM ih

/-- stationary laws: the first line with `h = 1`; no moment of the law itself is used -/
theorem IsStationary.mem_gaussianSet {ε : Coeff} {s p : PTwo V} (hs : IsStationary ε s p) {b : ℝ} (hb : 0 < b)
    (hb' : 4 * b < 1 / (2 * ε.1)) {M : ℝ≥0∞} (hM : sourceMoment ε p b ≤ M) : s ∈ gaussianSet V b M := by
  have h1 := lintegral_exp_sq_step_le ε p s hb hb' zero_le_one le_rfl
  have hT : Measurable fun x => x + (1 : ℝ) • velocity ε s p x := by
    have := measurable_velocity ε s p
    fun_prop
  rw [step_meas, lintegral_map (measurable_expSq b) hT] at h1
  simp only [sub_self, ENNReal.ofReal_zero, zero_mul, zero_add, ENNReal.ofReal_one, one_mul, one_smul] at h1
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (h1.trans hM)
  filter_upwards [Measure.support_mem_ae (μ := s.meas)] with x hx
  rw [hs x hx, add_zero]

end General

variable {d : ℕ} {ε : Coeff} {p : PTwo (E d)} {U : E d → ℝ}

theorem IsMatchedTarget.contDiff (h : IsMatchedTarget ε p U) {n : ℕ∞ω} : ContDiff ℝ n U :=
  (contDiffOn_univ.1 (h.analytic.contDiffOn uniqueDiffOn_univ))

theorem IsMatchedTarget.isStronglyLogConcave (h : IsMatchedTarget ε p U) : IsStronglyLogConcave (1 / 2) p :=
  ⟨U, h.contDiff, h.lower, h.potential⟩

theorem IsMatchedTarget.lintegral_exp_sq_le (h : IsMatchedTarget ε p U) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (1 / 8 * ‖y‖ ^ 2)) ∂p.meas ≤
      ∫⁻ v, ENNReal.ofReal (Real.exp (1 / 4 * ‖v‖ ^ 2)) ∂(stdGaussian (E d)) := by
  have := lintegral_exp_sq_sub_mean_le (by norm_num) h.isStronglyLogConcave
  rw [h.centred] at this
  simpa only [sub_zero, show (1 / 2 : ℝ) / 4 = 1 / 8 by norm_num] using this

/-- **(ng:mom)**, l. 8907: the constants depend only on `d` and `ε` -/
theorem common_gaussian_moment (d : ℕ) (ε : Coeff) : ∃ (a : ℝ) (M : ℝ≥0), 0 < a ∧ ∀ (p : PTwo (E d)) (U : E d → ℝ),
    IsMatchedTarget ε p U → p ∈ gaussianSet (E d) a M ∧
      (∀ (γ : PTwo (E d)), γ.meas = stdGaussian (E d) → ∀ h : ℕ → ℝ, (∀ j, 0 ≤ h j ∧ h j ≤ 1) → ∀ j,
        iterate ε p h γ j ∈ gaussianSet (E d) a M) ∧
      ∀ s, IsStationary ε s p → s ∈ gaussianSet (E d) a M := by
  have hε := ε.2
  set b : ℝ := min (1 / 32) (1 / (16 * ε.1)) with hbdef
  have hb : 0 < b := lt_min (by norm_num) (by positivity)
  have hb1 : b ≤ 1 / 32 := min_le_left _ _
  have hb' : 4 * b < 1 / (2 * ε.1) := by
    have : b ≤ 1 / (16 * ε.1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    rw [lt_div_iff₀ (by positivity)]
    linarith
  set G := ∫⁻ v, ENNReal.ofReal (Real.exp (1 / 4 * ‖v‖ ^ 2)) ∂(stdGaussian (E d)) with hG
  have hGt : G < ⊤ := lintegral_exp_sq_stdGaussian_lt_top
  set M : ℝ≥0∞ := G + ENNReal.ofReal ((1 - 2 * (4 * b) * ε.1) ^ (-(Module.finrank ℝ (E d) : ℝ) / 2)) with hM
  have hMt : M ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hGt.ne, ENNReal.ofReal_ne_top⟩
  have mono (q : Measure (E d)) {s t : ℝ} (hst : s ≤ t) : ∫⁻ y, ENNReal.ofReal (Real.exp (s * ‖y‖ ^ 2)) ∂q ≤
      ∫⁻ y, ENNReal.ofReal (Real.exp (t * ‖y‖ ^ 2)) ∂q :=
    lintegral_mono fun y => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by gcongr))
  refine ⟨b, M.toNNReal, hb, fun p U hp => ?_⟩
  rw [ENNReal.coe_toNNReal hMt]
  have h1 := hp.lintegral_exp_sq_le
  have h2 : sourceMoment ε p b ≤ M := add_le_add_left ((mono p.meas (by linarith)).trans h1) _
  refine ⟨?_, fun γ hγ h hh j => iterate_mem_gaussianSet ε p hb hb' hh h2 ?_ j, fun s hs => hs.mem_gaussianSet hb hb' h2⟩
  · exact ((mono p.meas (by linarith)).trans h1).trans le_self_add
  · change ∫⁻ _, _ ∂γ.meas ≤ _
    rw [hγ]
    exact (mono _ (by linarith)).trans le_self_add

end SGF
