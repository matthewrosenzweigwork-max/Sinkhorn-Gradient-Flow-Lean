module
public import SinkhornGradientFlow.Linear.LpTools
public import SinkhornGradientFlow.Linear.PerturbedPlans
public import SinkhornGradientFlow.Linear.Diagonal
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-! # Fields evaluated at square-integrable variables

Fields in `L²(p)` evaluated at nearby variables, and the approximation of mean-zero functions by bounded Lipschitz ones. Support for the
proof of Theorem 2.5. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : PTwo V} {ε : Coeff}
  {m : ℝ} {F F' : V → V} {X G : Lp V 2 P}

open Classical in
/-- the field `F` at the variable `X` -/
def compL (F : V → V) (X : Lp V 2 P) : Lp V 2 P := if h : MemLp (fun w => F (X w)) 2 P then h.toLp _ else 0

theorem coeFn_compL (h : MemLp (fun w => F (X w)) 2 P) : compL F X =ᵐ[P] fun w => F (X w) := by
  rw [compL, dif_pos h]; exact h.coeFn_toLp

theorem memLp_comp_of_le {C : ℝ} (hX : (lawOf X).meas ≤ ENNReal.ofReal C • p.meas) (hF : MemLp F 2 p.meas) : MemLp (fun w => F (X w)) 2 P :=
  memLp_comp_lawOf X ((hF.smul_measure ENNReal.ofReal_ne_top).mono_measure hX)

theorem law_le_of_eq (hG : lawOf G = p) : (lawOf G).meas ≤ ENNReal.ofReal 1 • p.meas := by rw [hG, ENNReal.ofReal_one, one_smul]

/-- evaluation is bounded from `L²(p)` for variables whose law has a bounded density -/
theorem norm_compL_sub_le {C : ℝ} (hC : 0 ≤ C) (hX : (lawOf X).meas ≤ ENNReal.ofReal C • p.meas) (hF : MemLp F 2 p.meas) (hF' : MemLp F' 2 p.meas) :
    ‖compL F X - compL F' X‖ ≤ √C * √(∫ x, ‖F x - F' x‖ ^ 2 ∂p.meas) := by
  have hi : Integrable (fun x => ‖F x - F' x‖ ^ 2) p.meas := (hF.sub hF').integrable_norm_pow two_ne_zero
  have hi' : Integrable (fun x => ‖F x - F' x‖ ^ 2) (lawOf X).meas := (hi.smul_measure ENNReal.ofReal_ne_top).mono_measure hX
  rw [← Real.sqrt_mul hC]
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : ‖compL F X - compL F' X‖ ^ 2 = ∫ x, ‖F x - F' x‖ ^ 2 ∂(lawOf X).meas := by
    have hm := measurePreserving_lawOf X
    rw [norm_sq_eq_integral, ← hm.map_eq, integral_map hm.measurable.aemeasurable (by rw [hm.map_eq]; exact hi'.aestronglyMeasurable)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (compL F X) (compL F' X), coeFn_compL (memLp_comp_of_le hX hF), coeFn_compL (memLp_comp_of_le hX hF')] with w w1 w2 w3
    rw [w1, Pi.sub_apply, w2, w3]
  rw [h1]
  refine (integral_mono_measure hX (ae_of_all _ fun x => by positivity) (hi.smul_measure ENNReal.ofReal_ne_top)).trans_eq ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal hC, smul_eq_mul]

theorem norm_compL_sub_le_lipschitz {K : ℝ≥0} (hF : LipschitzWith K F) (hX : MemLp (fun w => F (X w)) 2 P) (hG : MemLp (fun w => F (G w)) 2 P) :
    ‖compL F X - compL F G‖ ≤ K * ‖X - G‖ := by
  have := norm_le_add_of_ae (F := compL F X - compL F G) (Y := X - G) (a := 0) le_rfl K.coe_nonneg ?_
  · simpa using this
  · filter_upwards [Lp.coeFn_sub (compL F X) (compL F G), coeFn_compL hX, coeFn_compL hG, Lp.coeFn_sub X G] with w w1 w2 w3 w4
    rw [w1, Pi.sub_apply, w2, w3, w4, Pi.sub_apply, zero_add, ← dist_eq_norm, ← dist_eq_norm]
    exact hF.dist_le_mul _ _

theorem sqrt_integral_le_of_eLpNorm_le {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    {f : V → W} (hf : MemLp f 2 p.meas) {η : ℝ} (hη : 0 ≤ η) (h : eLpNorm f 2 p.meas ≤ ENNReal.ofReal η) : √(∫ x, ‖f x‖ ^ 2 ∂p.meas) ≤ η := by
  have h1 : ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂p.meas := by
    rw [norm_sq_eq_integral]; exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx => by simp only [hx])
  rw [← h1, Real.sqrt_sq (norm_nonneg _), Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal hη h

/-- **evaluation of a field at two nearby variables** -/
theorem exists_compL_bound (hF : MemLp F 2 p.meas) {η : ℝ} (hη : 0 < η) : ∃ Λ : ℝ, 0 ≤ Λ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (X G : Lp V 2 P), (lawOf X).meas ≤ ENNReal.ofReal 2 • p.meas → lawOf G = p →
      ‖compL F X - compL F G‖ ≤ η + Λ * ‖X - G‖ := by
  obtain ⟨K, hK1, hK2, hK3⟩ := MemLp.exist_eLpNorm_sub_le (by norm_num) (by norm_num) hF (by positivity : 0 < η / 3)
  obtain ⟨Λ, hΛ⟩ := hK2.lipschitzWith_of_hasCompactSupport hK1 (by simp)
  have mK : MemLp K 2 p.meas := hK2.continuous.memLp_of_hasCompactSupport hK1
  have hN := sqrt_integral_le_of_eLpNorm_le (hF.sub mK) (by positivity) hK3
  simp only [Pi.sub_apply] at hN
  refine ⟨Λ, Λ.coe_nonneg, fun {Ω} _ {P} _ X G hX hG => ?_⟩
  have h1 := norm_compL_sub_le (by norm_num) hX hF mK
  have h2 := norm_compL_sub_le (by norm_num) (law_le_of_eq hG) hF mK
  have h3 := norm_compL_sub_le_lipschitz hΛ (memLp_comp_of_le hX mK) (memLp_comp_of_le (law_le_of_eq hG) mK)
  have h4 : √(2 : ℝ) ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h5 := mul_le_mul h4 hN (Real.sqrt_nonneg _) (by norm_num)
  rw [Real.sqrt_one, one_mul] at h2
  have e : compL F X - compL F G = (compL F X - compL K X) + (compL K X - compL K G) - (compL F G - compL K G) := by abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have := norm_add_le (compL F X - compL K X) (compL K X - compL K G)
  linarith

/-- bounded Lipschitz functions of mean zero are dense in the functions of mean zero -/
theorem exists_bump_near {w : V → ℝ} (hw : MemLp w 2 p.meas) (h0 : ∫ x, w x ∂p.meas = 0) {η : ℝ} (hη : 0 < η) :
    ∃ (w' : V → ℝ) (W : ℝ) (K : ℝ≥0), IsBump p W w' ∧ LipschitzWith K w' ∧ ∫ x, (w' x - w x) ^ 2 ∂p.meas ≤ η ^ 2 := by
  obtain ⟨g, hg1, hg2, hg3⟩ := MemLp.exist_eLpNorm_sub_le (by norm_num) (by norm_num) hw hη
  obtain ⟨K, hK⟩ := hg2.lipschitzWith_of_hasCompactSupport hg1 (by simp)
  obtain ⟨M, hM⟩ := hg1.exists_bound_of_continuous hg2.continuous
  have mg : MemLp g 2 p.meas := hg2.continuous.memLp_of_hasCompactSupport hg1
  have hN := sqrt_integral_le_of_eLpNorm_le (hw.sub mg) hη.le hg3
  have hd : MemLp (fun x => g x - w x) 2 p.meas := mg.sub hw
  have hN2 : ∫ x, (g x - w x) ^ 2 ∂p.meas ≤ η ^ 2 := by
    rw [Real.sqrt_le_left hη.le] at hN
    refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans_le hN
    simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs]; ring
  have ig : Integrable g p.meas := mg.integrable (by norm_num)
  have iw : Integrable w p.meas := hw.integrable (by norm_num)
  set c := ∫ x, g x ∂p.meas with hc
  refine ⟨fun x => g x - c, M + |c|, K, ⟨hg2.continuous.sub continuous_const, fun x => (abs_sub _ _).trans (add_le_add_left (hM x) _), ?_⟩, ?_, ?_⟩
  · rw [integral_sub ig (integrable_const _)]; simp [← hc]
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, sub_sub_sub_cancel_right, ← Real.dist_eq]; exact hK.dist_le_mul x y
  · have e : ∀ x, (g x - c - w x) ^ 2 = (g x - w x) ^ 2 - 2 * c * (g x - w x) + c ^ 2 := fun x => by ring
    simp only [e]
    have i1 : Integrable (fun x => (g x - w x) ^ 2) p.meas := hd.integrable_sq
    have i2 : Integrable (fun x => 2 * c * (g x - w x)) p.meas := (ig.sub iw).const_mul _
    have i3 : Integrable (fun x => (g x - w x) ^ 2 - 2 * c * (g x - w x)) p.meas := i1.sub i2
    rw [integral_add i3 (integrable_const _), integral_sub i1 i2, integral_const_mul, integral_sub ig iw, h0, ← hc]
    simp
    nlinarith [sq_nonneg c]

/-- the conditional mean of the self plan is Lipschitz -/
theorem lipschitzWith_condMean (hm : 0 < m) (hp : IsStronglyLogConcave m p) : LipschitzWith (2 / (m * ε.1)).toNNReal (condMean ε p p) := by
  have hε := ε.2
  have ha : 0 < m * ε.1 := mul_pos hm hε
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
  set D := condMean ε p p x - condMean ε p p y with hD
  have h1 := inner_condMean_le_selfPot ε p x (x + (m * ε.1 / 2) • D)
  have h2 := inner_condMean_le_selfPot ε p y x
  have h3 := selfPot_le_add (ε := ε) hm hp y (x + (m * ε.1 / 2) • D)
  rw [add_sub_cancel_left] at h1
  have e0 : x + (m * ε.1 / 2) • D - y = (x - y) + (m * ε.1 / 2) • D := by abel
  rw [e0] at h3
  have h4 : ‖(x - y) + (m * ε.1 / 2) • D‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * ((m * ε.1 / 2) ^ 2 * ‖D‖ ^ 2) := by
    have := norm_add_sq_real (x - y) ((m * ε.1 / 2) • D)
    have h5 := norm_sub_sq_real (x - y) ((m * ε.1 / 2) • D)
    have h6 : ‖(m * ε.1 / 2) • D‖ ^ 2 = (m * ε.1 / 2) ^ 2 * ‖D‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity)]
    nlinarith [sq_nonneg ‖(x - y) - (m * ε.1 / 2) • D‖]
  have h5 : m * ε.1 / 2 * ‖D‖ ^ 2 = ⟪(m * ε.1 / 2) • D, condMean ε p p x⟫ - ⟪(m * ε.1 / 2) • D, condMean ε p p y⟫ := by
    rw [← inner_sub_right, ← hD, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have h6 : ⟪condMean ε p p y, (x - y) + (m * ε.1 / 2) • D⟫ = ⟪x - y, condMean ε p p y⟫ + ⟪(m * ε.1 / 2) • D, condMean ε p p y⟫ := by
    rw [inner_add_right, real_inner_comm, real_inner_comm ((m * ε.1 / 2) • D)]
  have h7 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 1 / (2 * m * ε.1))
  have h8 : 1 / (2 * m * ε.1) * (2 * ‖x - y‖ ^ 2 + 2 * ((m * ε.1 / 2) ^ 2 * ‖D‖ ^ 2)) = ‖x - y‖ ^ 2 / (m * ε.1) + m * ε.1 / 4 * ‖D‖ ^ 2 := by
    field_simp; ring
  rw [h8] at h7
  have h9 : m * ε.1 / 4 * ‖D‖ ^ 2 ≤ ‖x - y‖ ^ 2 / (m * ε.1) := by linarith
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ ha] at h9
  nlinarith

end SGF.Lin
