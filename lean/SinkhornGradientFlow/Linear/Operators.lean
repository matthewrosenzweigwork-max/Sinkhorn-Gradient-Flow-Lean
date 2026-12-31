module
public import SinkhornGradientFlow.Linear.OperatorKernels
public import SinkhornGradientFlow.Linear.MeanZero

/-! # The conditional expectation operator and the three Hilbert–Schmidt operators of Section 5.1

`P` is a self-adjoint nonnegative Hilbert–Schmidt contraction of `L²(p)`, with norm at most `(1 + m² ε²)^{-1/2}` on functions of mean
zero (l. 5113–5152). The operators `∇P`, `H ↦ P f_H` and `H ↦ ∇ P f_H` are Hilbert–Schmidt (l. 5216–5218). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {m L : ℝ} {U : V → ℝ}

/-- **the conditional expectation operator** (l. 5113–5152) -/
theorem exists_conditionalExpectation (hm : 0 < m) (hmL : m < L) (hp : p ∈ targetClass ⊤ m L) {f g : V → ℝ} (hfg : IsDualPair ε p p f g) :
    ∃ P : Lp ℝ 2 p.meas →L[ℝ] Lp ℝ 2 p.meas, (∀ u, P u =ᵐ[p.meas] rowAverage ε p g u) ∧ (∀ u v, ⟪P u, v⟫ = ⟪u, P v⟫) ∧ (∀ u, 0 ≤ ⟪u, P u⟫) ∧
      (∀ u, ‖P u‖ ≤ ‖u‖) ∧ (∀ u, ∫ x, P u x ∂p.meas = ∫ x, u x ∂p.meas) ∧
      (∀ u, ∫ x, u x ∂p.meas = 0 → ‖P u‖ ≤ (√(1 + m ^ 2 * ε.1 ^ 2))⁻¹ * ‖u‖) ∧ (√(1 + m ^ 2 * ε.1 ^ 2))⁻¹ < 1 ∧ IsHilbertSchmidt P := by
  have hε := ε.2
  obtain ⟨U, hU⟩ := exists_isPotential hm hp
  have hsl := hU.isStronglyLogConcave
  have hG := hsl.hasGaussianMoment hm
  have hd := exists_integrable_kern_diag (ε := ε) hm hmL hp
  obtain ⟨S, -, hS⟩ := exists_smoothing hm hsl hG hd
  have ha : ∀ u : Lp ℝ 2 p.meas, MemLp (avg ε p u) 2 p.meas := fun u => (integral_avg_sq_add_le (ε := ε) hm hsl hG (Lp.memLp u)).1
  -- the operator with the square integrable kernel
  obtain ⟨P, hP, hPk⟩ := exists_hilbertSchmidt_operator (W := ℝ) (W' := ℝ) (k := fun z : V × V => kern ε p z.1 z.2 • ContinuousLinearMap.id ℝ ℝ)
    (ν := p.meas) (μ := p.meas) (by
      refine (memLp_kern hd).of_le_mul (c := 1) ((continuous_kern ε p).smul continuous_const).aestronglyMeasurable (ae_of_all _ fun z => ?_)
      rw [norm_smul, ContinuousLinearMap.norm_id, one_mul, mul_one])
  have hPa : ∀ u, P u =ᵐ[p.meas] avg ε p u := fun u => by
    refine (hPk u).trans (ae_of_all _ fun x => ?_)
    simp [avg]
  have hin : ∀ u v, ⟪u, P v⟫ = ⟪S u, S v⟫ := fun u v => by
    rw [hS, inner_Lp_eq]
    exact integral_congr_ae ((hPa v).mono fun x hx => by simp only [hx])
  have hsym : ∀ u v, ⟪P u, v⟫ = ⟪u, P v⟫ := fun u v => by rw [real_inner_comm, hin, hin, real_inner_comm]
  have hn : ∀ u, ‖P u‖ ^ 2 = ∫ x, avg ε p u x ^ 2 ∂p.meas := fun u => by
    rw [norm_Lp_sq_eq]; exact integral_congr_ae ((hPa u).mono fun x hx => by simp only [hx])
  have hs : 0 < 1 + m ^ 2 * ε.1 ^ 2 := by positivity
  refine ⟨P, fun u => by rw [rowAverage_eq_avg hfg]; exact hPa u, hsym, fun u => by rw [hin]; exact real_inner_self_nonneg, fun u => ?_, fun u => ?_,
    fun u h0 => ?_, ?_, hP⟩
  · obtain ⟨-, -, h3⟩ := integral_avg_sq_add_le (ε := ε) hm hsl hG (Lp.memLp u)
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hn, norm_Lp_sq_eq]
    have : 0 ≤ m * ε.1 ^ 2 * ∫ x, ‖gradient (avg ε p u) x‖ ^ 2 ∂p.meas := by positivity
    linarith
  · rw [integral_congr_ae (hPa u)]
    exact (integral_avg ((Lp.memLp u).integrable (by norm_num))).2
  · have h := integral_avg_sq_le (ε := ε) hm hsl hG (Lp.memLp u) h0
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, inv_pow, Real.sq_sqrt hs.le, hn, norm_Lp_sq_eq, inv_mul_eq_div, le_div_iff₀ hs, mul_comm, ← mul_pow]
    exact h
  · refine inv_lt_one_of_one_lt₀ (Real.lt_sqrt_of_sq_lt ?_)
    have : 0 < m ^ 2 * ε.1 ^ 2 := by positivity
    linarith

/-- **the three Hilbert–Schmidt operators** (l. 5216–5218). The first is `∇P`. The other two are given for every square-integrable field by
the right-hand sides of (linpf), and on test fields they are `P f_H` and `∇ P f_H`. -/
theorem exists_hilbertSchmidt_derivatives (hm : 0 < m) (hmL : m < L) (hp : p ∈ targetClass ⊤ m L) (hU : IsPotential m L p U) {f g : V → ℝ}
    (hfg : IsDualPair ε p p f g) :
    ∃ (D : Lp ℝ 2 p.meas →L[ℝ] Lp V 2 p.meas) (Q : Lp V 2 p.meas →L[ℝ] Lp ℝ 2 p.meas) (R : Lp V 2 p.meas →L[ℝ] Lp V 2 p.meas),
      IsHilbertSchmidt D ∧ IsHilbertSchmidt Q ∧ IsHilbertSchmidt R ∧
      (∀ u, D u =ᵐ[p.meas] gradient (rowAverage ε p g u)) ∧
      (∀ h, Q h =ᵐ[p.meas] fun x => (ε.1)⁻¹ * ∫ y, ⟪h y, x - condMean ε p p y⟫ ∂(rowLaw ε p g x)) ∧
      (∀ h, R h =ᵐ[p.meas] fun x => (ε.1)⁻¹ • ∫ y, (h y + (ε.1)⁻¹ • ⟪h y, x - condMean ε p p y⟫ • (y - condMean ε p p x)) ∂(rowLaw ε p g x)) ∧
      ∀ (H : V → V) (h : Lp V 2 p.meas), ContDiff ℝ ∞ H → HasCompactSupport H → h =ᵐ[p.meas] H →
        Q h =ᵐ[p.meas] rowAverage ε p g (score U H) ∧ R h =ᵐ[p.meas] gradient (rowAverage ε p g (score U H)) := by
  have hε := ε.2
  have hsl := hU.isStronglyLogConcave
  have hG := hsl.hasGaussianMoment hm
  have hd := exists_integrable_kern_diag (ε := ε) hm hmL hp
  obtain ⟨D, hD, hD'⟩ := exists_hilbertSchmidt_operator (memLp_gradKernel hd hm hsl)
  obtain ⟨Q, hQ, hQ'⟩ := exists_hilbertSchmidt_operator (memLp_divKernel hd hm hsl)
  obtain ⟨R, hR, hR'⟩ := exists_hilbertSchmidt_operator (memLp_gradDivKernel hd hm hsl)
  have eQ : ∀ h : V → V, (fun x => ∫ y, divKernel ε p (x, y) (h y) ∂p.meas) = fun x => (ε.1)⁻¹ * ∫ y, ⟪h y, x - condMean ε p p y⟫ ∂(rowLaw ε p g x) :=
    fun h => funext fun x => by
      rw [hfg.rowLaw_eq (isDualPair_selfPot ε p) x, integral_rowLaw_selfPot, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [divKernel, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
      rw [real_inner_comm]; ring
  have eR : ∀ h : V → V, (fun x => ∫ y, gradDivKernel ε p (x, y) (h y) ∂p.meas) =
      fun x => (ε.1)⁻¹ • ∫ y, (h y + (ε.1)⁻¹ • ⟪h y, x - condMean ε p p y⟫ • (y - condMean ε p p x)) ∂(rowLaw ε p g x) :=
    fun h => funext fun x => by
      rw [hfg.rowLaw_eq (isDualPair_selfPot ε p) x, integral_rowLaw_selfPot, ← integral_smul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [gradDivKernel, smul_apply, add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      rw [real_inner_comm, div_eq_inv_mul, mul_smul]
  refine ⟨D, Q, R, hD, hQ, hR, fun u => ?_, fun h => by rw [← eQ]; exact hQ' h, fun h => by rw [← eR]; exact hR' h, fun H h hH hHc hh => ?_⟩
  · filter_upwards [hD' u, (MemLp.ae_memLp_prod_right (memLp_gradKernel (ε := ε) hd hm hsl))] with x hx hk
    rw [hx, rowAverage_eq_avg hfg]
    have hu := Lp.memLp u
    have e : ∀ y, gradKernel ε p (x, y) (u y) = u y • (kern ε p x y / ε.1) • (y - condMean ε p p x) := fun y => by
      simp [gradKernel]
    have hi : Integrable (fun y => gradKernel ε p (x, y) (u y)) p.meas := by
      refine (hk.norm.integrable_mul hu.norm).mono' ?_ (ae_of_all _ fun y => (gradKernel ε p (x, y)).le_opNorm _)
      simp only [e]
      have := continuous_kern_right ε p x
      exact hu.aestronglyMeasurable.smul (by fun_prop : Continuous fun y => (kern ε p x y / ε.1) • (y - condMean ε p p x)).aestronglyMeasurable
    refine ext_inner_right ℝ fun v => ?_
    obtain ⟨k1, -⟩ := fderiv_avg (ε := ε) hG hu x v
    have k2 := integrable_kern_mul (ε := ε) hG hu x
    rw [gradient_avg_inner hG hu, real_inner_comm, ← integral_inner hi, avg, ← integral_mul_const, ← integral_sub k1 (k2.mul_const _), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [e, real_inner_smul_right, inner_sub_right, real_inner_comm v]
    ring
  · constructor
    · refine (hQ' h).trans (ae_of_all _ fun x => ?_)
      have h2 : ∫ y, divKernel ε p (x, y) (h y) ∂p.meas = ∫ y, divKernel ε p (x, y) (H y) ∂p.meas :=
        integral_congr_ae (hh.mono fun y hy => by simp only [hy])
      beta_reduce
      rw [h2, (linpf hm hU hH hHc hfg x).1]
      exact congrFun (eQ H) x
    · refine (hR' h).trans (ae_of_all _ fun x => ?_)
      have h2 : ∫ y, gradDivKernel ε p (x, y) (h y) ∂p.meas = ∫ y, gradDivKernel ε p (x, y) (H y) ∂p.meas :=
        integral_congr_ae (hh.mono fun y hy => by simp only [hy])
      beta_reduce
      rw [h2]
      refine (congrFun (eR H) x).trans ?_
      rw [inv_smul_eq_iff₀ hε.ne', (linpf hm hU hH hHc hfg x).2]
      rw [hfg.rowLaw_eq (isDualPair_selfPot ε p) x]
      have ck := continuous_kern_right ε p x
      have cB := continuous_selfMean ε p
      have cH := hH.continuous
      have j1 : Integrable H (rowLaw ε p (selfPot ε p) x) :=
        (integrable_rowLaw_selfPot_iff ε p x).2 ((ck.smul cH).integrable_of_hasCompactSupport hHc.smul_left)
      have j2 : Integrable (fun y => ⟪H y, x - condMean ε p p y⟫ • (y - condMean ε p p x)) (rowLaw ε p (selfPot ε p) x) := by
        refine (integrable_rowLaw_selfPot_iff ε p x).2 (Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.smul_left ?_))
        refine HasCompactSupport.intro hHc fun y hy => ?_
        rw [image_eq_zero_of_notMem_tsupport hy, inner_zero_left, zero_smul]
      have j3 : Integrable (fun y => (ε.1)⁻¹ • ⟪H y, x - condMean ε p p y⟫ • (y - condMean ε p p x)) (rowLaw ε p (selfPot ε p) x) := j2.smul _
      rw [integral_add j1 j3, integral_smul]

end SGF.Lin
