module
public import SinkhornGradientFlow.Linear.HilbertSchmidt
public import SinkhornGradientFlow.Linear.ScoreParts

/-! # The kernels of `P`, `∇P`, `H ↦ P f_H` and `H ↦ ∇ P f_H`

They are square integrable (l. 5152–5216 of the manuscript), so the four operators are Hilbert–Schmidt. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {m L : ℝ} {U : V → ℝ}

/-- the kernel with a polynomial weight -/
def wkern (ε : Coeff) (p : PTwo V) (z : V × V) : ℝ := kern ε p z.1 z.2 * ((1 + ‖z.1‖) * (1 + ‖z.2‖)) ^ 2

theorem memLp_wkern (hd : ∃ b > 0, Integrable (fun x => kern ε p x x * Real.exp (b * ‖x‖ ^ 2)) p.meas) :
    MemLp (wkern ε p) 2 (p.meas.prod p.meas) := by
  obtain ⟨b, hb, h⟩ := hd
  have hkc : Continuous fun x => kern ε p x x := (continuous_kern ε p).comp (by fun_prop : Continuous fun x : V => (x, x))
  have hk2 := continuous_kern ε p
  have hpoly : ∀ x : V, (1 + ‖x‖) ^ 4 ≤ 4 * (1 + 2 / b) ^ 2 * Real.exp (b * ‖x‖ ^ 2) := fun x => by
    have h1 := Real.add_one_le_exp (b / 2 * ‖x‖ ^ 2)
    have h2 : 1 + ‖x‖ ^ 2 ≤ (1 + 2 / b) * Real.exp (b / 2 * ‖x‖ ^ 2) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
      have : (1 + 2 / b) * (b / 2 * ‖x‖ ^ 2 + 1) = 1 + ‖x‖ ^ 2 + (2 / b + b / 2 * ‖x‖ ^ 2) := by field_simp; ring
      rw [this]; have : 0 ≤ 2 / b + b / 2 * ‖x‖ ^ 2 := by positivity
      linarith
    have h3 : (1 + ‖x‖) ^ 2 ≤ 2 * (1 + ‖x‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖x‖)]
    calc (1 + ‖x‖) ^ 4 = ((1 + ‖x‖) ^ 2) ^ 2 := by ring
      _ ≤ (2 * ((1 + 2 / b) * Real.exp (b / 2 * ‖x‖ ^ 2))) ^ 2 := pow_le_pow_left₀ (by positivity) (h3.trans (by linarith)) 2
      _ = 4 * (1 + 2 / b) ^ 2 * Real.exp (b * ‖x‖ ^ 2) := by
          rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; push_cast
          rw [show 2 * (b / 2 * ‖x‖ ^ 2) = b * ‖x‖ ^ 2 by ring]; ring
  have hg : Integrable (fun x => kern ε p x x * (1 + ‖x‖) ^ 4) p.meas := by
    refine (h.const_mul (4 * (1 + 2 / b) ^ 2)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (kern_pos ε p x x).le (by positivity)), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hpoly x) (kern_pos ε p x x).le
  have hc : Continuous (wkern ε p) := by unfold wkern; fun_prop
  refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2 ?_
  refine (hg.mul_prod hg).mono' (by fun_prop) (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), wkern, mul_pow]
  refine (mul_le_mul_of_nonneg_right (kern_sq_le ε p z.1 z.2) (by positivity)).trans_eq (by ring)

theorem exists_mean_bound (hm : 0 < m) (hp : IsStronglyLogConcave m p) :
    ∃ a ≥ 1, ∀ x y : V, ‖y - condMean ε p p x‖ ≤ a * ((1 + ‖x‖) * (1 + ‖y‖)) := by
  have hε := ε.2
  refine ⟨1 + ‖condMean ε p p 0‖ + 2 / (m * ε.1), by have : 0 ≤ ‖condMean ε p p 0‖ + 2 / (m * ε.1) := by positivity
                                                     linarith, fun x y => ?_⟩
  have h := (lipschitzWith_condMean (ε := ε) hm hp).dist_le_mul x 0
  rw [Real.coe_toNNReal _ (by positivity), dist_zero_right, dist_eq_norm] at h
  have h1 := norm_sub_le y (condMean ε p p x)
  have h2 := norm_le_norm_sub_add (condMean ε p p x) (condMean ε p p 0)
  have h3 : 0 ≤ ‖condMean ε p p 0‖ := norm_nonneg _
  have h4 : 0 ≤ 2 / (m * ε.1) := by positivity
  have h5 : 0 ≤ ‖x‖ * ‖y‖ := by positivity
  nlinarith [norm_nonneg x, norm_nonneg y, mul_nonneg h3 (norm_nonneg x), mul_nonneg h3 (norm_nonneg y), mul_nonneg h3 h5, mul_nonneg h4 (norm_nonneg y),
    mul_nonneg h4 h5]

theorem one_le_weight (z : V × V) : 1 ≤ (1 + ‖z.1‖) * (1 + ‖z.2‖) :=
  one_le_mul_of_one_le_of_one_le (by linarith [norm_nonneg z.1]) (by linarith [norm_nonneg z.2])

/-- kernels dominated by the weighted kernel -/
theorem memLp_of_le_wkern {W : Type*} [NormedAddCommGroup W] (hd : ∃ b > 0, Integrable (fun x => kern ε p x x * Real.exp (b * ‖x‖ ^ 2)) p.meas)
    {k : V × V → W} (hk : AEStronglyMeasurable k (p.meas.prod p.meas)) {C : ℝ} (h : ∀ z, ‖k z‖ ≤ C * (kern ε p z.1 z.2 * ((1 + ‖z.1‖) * (1 + ‖z.2‖)) ^ 2)) :
    MemLp k 2 (p.meas.prod p.meas) := by
  refine (memLp_wkern hd).of_le_mul (c := C) hk (ae_of_all _ fun z => ?_)
  rw [wkern, Real.norm_of_nonneg (mul_nonneg (kern_pos ε p _ _).le (by positivity))]; exact h z

/-- the kernel of `∇P` -/
def gradKernel (ε : Coeff) (p : PTwo V) (z : V × V) : ℝ →L[ℝ] V :=
  ContinuousLinearMap.toSpanSingleton ℝ ((kern ε p z.1 z.2 / ε.1) • (z.2 - condMean ε p p z.1))

/-- the kernel of `H ↦ P f_H` -/
def divKernel (ε : Coeff) (p : PTwo V) (z : V × V) : V →L[ℝ] ℝ := innerSL ℝ ((kern ε p z.1 z.2 / ε.1) • (z.1 - condMean ε p p z.2))

/-- the kernel of `H ↦ ∇ P f_H` -/
def gradDivKernel (ε : Coeff) (p : PTwo V) (z : V × V) : V →L[ℝ] V :=
  (kern ε p z.1 z.2 / ε.1) • (ContinuousLinearMap.id ℝ V +
    (ε.1)⁻¹ • (innerSL ℝ (z.1 - condMean ε p p z.2)).smulRight (z.2 - condMean ε p p z.1))

variable (hd : ∃ b > 0, Integrable (fun x => kern ε p x x * Real.exp (b * ‖x‖ ^ 2)) p.meas)
include hd

theorem memLp_kern : MemLp (fun z : V × V => kern ε p z.1 z.2) 2 (p.meas.prod p.meas) := by
  refine memLp_of_le_wkern hd (continuous_kern ε p).aestronglyMeasurable (C := 1) fun z => ?_
  rw [Real.norm_of_nonneg (kern_pos ε p _ _).le, one_mul]
  exact le_mul_of_one_le_right (kern_pos ε p _ _).le (one_le_pow₀ (one_le_weight z))

theorem memLp_gradKernel (hm : 0 < m) (hp : IsStronglyLogConcave m p) : MemLp (gradKernel ε p) 2 (p.meas.prod p.meas) := by
  have hε := ε.2
  have ck := continuous_kern ε p
  have cB := continuous_selfMean ε p
  obtain ⟨a, ha, hab⟩ := exists_mean_bound (ε := ε) hm hp
  have hc : Continuous (gradKernel ε p) := by
    unfold gradKernel
    exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := V)).continuous.comp (by fun_prop)
  refine memLp_of_le_wkern hd hc.aestronglyMeasurable (C := a / ε.1) fun z => ?_
  have h0 := (kern_pos ε p z.1 z.2).le
  rw [gradKernel, ContinuousLinearMap.norm_toSpanSingleton, norm_smul, norm_div, Real.norm_of_nonneg h0, Real.norm_of_nonneg hε.le]
  have h1 := (hab z.1 z.2).trans (mul_le_mul_of_nonneg_left (le_self_pow₀ (one_le_weight z) two_ne_zero) (by linarith))
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)

theorem memLp_divKernel (hm : 0 < m) (hp : IsStronglyLogConcave m p) : MemLp (divKernel ε p) 2 (p.meas.prod p.meas) := by
  have hε := ε.2
  have ck := continuous_kern ε p
  have cB := continuous_selfMean ε p
  obtain ⟨a, ha, hab⟩ := exists_mean_bound (ε := ε) hm hp
  have hc : Continuous (divKernel ε p) := by
    unfold divKernel
    exact (innerSL ℝ (E := V)).continuous.comp (by fun_prop)
  refine memLp_of_le_wkern hd hc.aestronglyMeasurable (C := a / ε.1) fun z => ?_
  have h0 := (kern_pos ε p z.1 z.2).le
  rw [divKernel, innerSL_apply_norm, norm_smul, norm_div, Real.norm_of_nonneg h0, Real.norm_of_nonneg hε.le]
  have h1 := hab z.2 z.1
  rw [mul_comm (1 + ‖z.2‖)] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ (one_le_weight z) two_ne_zero) (by linarith))
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring)

theorem memLp_gradDivKernel (hm : 0 < m) (hp : IsStronglyLogConcave m p) : MemLp (gradDivKernel ε p) 2 (p.meas.prod p.meas) := by
  have hε := ε.2
  have ck := continuous_kern ε p
  have cB := continuous_selfMean ε p
  obtain ⟨a, ha, hab⟩ := exists_mean_bound (ε := ε) hm hp
  have c1 : Continuous fun z : V × V => (innerSL ℝ (z.1 - condMean ε p p z.2)).smulRight (z.2 - condMean ε p p z.1) := by
    have h1 : ∀ u v : V, (innerSL ℝ u).smulRight v = InnerProductSpace.rankOne ℝ v u := fun u v => by
      ext w; simp [InnerProductSpace.rankOne_apply]
    simp only [h1]
    have h2 : Continuous fun z : V × V => InnerProductSpace.rankOne ℝ (E := V) (F := V) (z.2 - condMean ε p p z.1) :=
      (InnerProductSpace.rankOne ℝ (E := V) (F := V)).continuous.comp (by fun_prop)
    exact h2.clm_apply (by fun_prop)
  have hc : Continuous (gradDivKernel ε p) := by
    unfold gradDivKernel; fun_prop
  refine memLp_of_le_wkern hd hc.aestronglyMeasurable (C := (1 + a ^ 2 / ε.1) / ε.1) fun z => ?_
  have h0 := (kern_pos ε p z.1 z.2).le
  set w := (1 + ‖z.1‖) * (1 + ‖z.2‖) with hw
  have hw1 : 1 ≤ w := one_le_weight z
  have h1 := hab z.1 z.2
  have h2 := hab z.2 z.1
  rw [mul_comm (1 + ‖z.2‖)] at h2
  have h3 : ‖ContinuousLinearMap.id ℝ V + (ε.1)⁻¹ • (innerSL ℝ (z.1 - condMean ε p p z.2)).smulRight (z.2 - condMean ε p p z.1)‖ ≤ (1 + a ^ 2 / ε.1) * w ^ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, Real.norm_of_nonneg (inv_pos.2 hε).le, add_mul]
    refine add_le_add (ContinuousLinearMap.norm_id_le.trans (by rw [one_mul]; exact one_le_pow₀ hw1)) ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul h2 h1 (norm_nonneg _) (by positivity)) (inv_pos.2 hε).le).trans_eq ?_
    field_simp
    rw [hw, mul_pow]
  rw [gradDivKernel, norm_smul, norm_div, Real.norm_of_nonneg h0, Real.norm_of_nonneg hε.le]
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
  ring

end SGF.Lin
