module
public import SinkhornGradientFlow.Linear.SquareRoot
public import SinkhornGradientFlow.Linear.Construction

/-! # The smoothing operator on functions of mean zero

`S₀ = S (1 - mean)` is a strict contraction and `S₀* S₀ u = P(u - mean u)` (l. 5176–5196). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {m L : ℝ}

theorem inner_Lp_eq (u v : Lp ℝ 2 p.meas) : ⟪u, v⟫ = ∫ x, u x * v x ∂p.meas := by
  rw [L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

theorem norm_Lp_sq_eq (u : Lp ℝ 2 p.meas) : ‖u‖ ^ 2 = ∫ x, u x ^ 2 ∂p.meas := by
  rw [← real_inner_self_eq_norm_sq, inner_Lp_eq]
  simp only [sq]

/-- the constant one -/
def oneL (p : PTwo V) : Lp ℝ 2 p.meas := (memLp_const (1 : ℝ)).toLp

theorem inner_oneL (u : Lp ℝ 2 p.meas) : ⟪oneL p, u⟫ = ∫ x, u x ∂p.meas := by
  rw [inner_Lp_eq]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_const (1 : ℝ) : MemLp (fun _ : V => (1 : ℝ)) 2 p.meas).coeFn_toLp] with x hx
  rw [oneL, hx, one_mul]

theorem norm_oneL : ‖oneL p‖ = 1 := by
  have h : ‖oneL p‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_oneL]
    refine (integral_congr_ae ((memLp_const (1 : ℝ) : MemLp (fun _ : V => (1 : ℝ)) 2 p.meas).coeFn_toLp)).trans ?_
    simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- the projection onto functions of mean zero -/
def cen (p : PTwo V) : Lp ℝ 2 p.meas →L[ℝ] Lp ℝ 2 p.meas :=
  ContinuousLinearMap.id ℝ _ - (innerSL ℝ (oneL p)).smulRight (oneL p)

theorem cen_apply (u : Lp ℝ 2 p.meas) : cen p u = u - (∫ x, u x ∂p.meas) • oneL p := by
  rw [cen, sub_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_oneL]; rfl

theorem integral_cen (u : Lp ℝ 2 p.meas) : ∫ x, cen p u x ∂p.meas = 0 := by
  rw [← inner_oneL, cen_apply, inner_sub_right, inner_oneL, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_oneL]; ring

theorem cen_of_integral_eq_zero {u : Lp ℝ 2 p.meas} (h : ∫ x, u x ∂p.meas = 0) : cen p u = u := by
  rw [cen_apply, h, zero_smul, sub_zero]

theorem norm_cen_le (u : Lp ℝ 2 p.meas) : ‖cen p u‖ ≤ ‖u‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [cen_apply, norm_sub_sq_real, real_inner_smul_right, real_inner_comm, inner_oneL, norm_smul, norm_oneL, mul_one, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (∫ x, u x ∂p.meas)]

/-- **the centred smoothing operator** -/
theorem exists_centred_smoothing (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hG : HasGaussianMoment p.meas)
    (hd : ∃ b > 0, Integrable (fun x => kern ε p x x * Real.exp (b * ‖x‖ ^ 2)) p.meas) :
    ∃ S : Lp ℝ 2 p.meas →L[ℝ] Lp ℝ 2 (volume : Measure V), ‖S‖ < 1 ∧
      (∀ u, ∫ x, u x ∂p.meas = 0 → S u =ᵐ[volume] fun z => ∫ y, sm ε p z y * u y ∂p.meas) ∧
      (∀ u, ∫ x, (ContinuousLinearMap.adjoint S (S u)) x ∂p.meas = 0) ∧ ∀ u, ∫ x, u x ∂p.meas = 0 → ContinuousLinearMap.adjoint S (S u) =ᵐ[p.meas] avg ε p u := by
  have hε := ε.2
  obtain ⟨T, hT, hT'⟩ := exists_smoothing hm hp hG hd
  set S := T ∘L cen p with hS
  have hSu : ∀ u, S u = T (cen p u) := fun u => rfl
  -- the bound
  set c : ℝ := 1 + (m * ε.1) ^ 2 with hc
  have hc1 : 1 < c := by rw [hc]; nlinarith [mul_pos hm hε]
  have hbound : ∀ u, ‖S u‖ ^ 2 * √c ≤ ‖u‖ ^ 2 := fun u => by
    set w := cen p u with hw
    have hw0 : ∫ x, w x ∂p.meas = 0 := integral_cen u
    have hwL := Lp.memLp w
    have ha := (integral_avg_sq_add_le (ε := ε) hm hp hG hwL).1
    have h1 := integral_avg_sq_le (ε := ε) hm hp hG hwL hw0
    have h2 : ‖S u‖ ^ 2 = ⟪w, ha.toLp⟫ := by
      rw [← real_inner_self_eq_norm_sq, hSu, hT', inner_Lp_eq]
      refine integral_congr_ae ?_
      filter_upwards [ha.coeFn_toLp] with x hx
      rw [hx]
    have h3 : ‖ha.toLp‖ ^ 2 = ∫ x, avg ε p w x ^ 2 ∂p.meas := by
      rw [norm_Lp_sq_eq]
      refine integral_congr_ae ?_
      filter_upwards [ha.coeFn_toLp] with x hx
      rw [hx]
    rw [← h3, ← norm_Lp_sq_eq] at h1
    have h4 : √c * ‖ha.toLp‖ ≤ ‖w‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [mul_pow, Real.sq_sqrt (by linarith)]; exact h1
    have h5 := real_inner_le_norm w ha.toLp
    have h6 := norm_cen_le u
    rw [← hw] at h6
    rw [h2]
    have h7 := mul_le_mul_of_nonneg_right h5 (Real.sqrt_nonneg c)
    have h8 := mul_le_mul_of_nonneg_left h4 (norm_nonneg w)
    nlinarith [norm_nonneg w, norm_nonneg u]
  have hs1 : 1 < √c := Real.lt_sqrt_of_sq_lt (by linarith)
  have hnorm : ‖S‖ < 1 := by
    have h1 : ‖S‖ ≤ √((√c)⁻¹) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u => ?_
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      exact hbound u
    refine h1.trans_lt ?_
    rw [Real.sqrt_lt' one_pos, one_pow]
    exact inv_lt_one_of_one_lt₀ hs1
  have hcen1 : cen p (oneL p) = 0 := by
    rw [cen_apply, ← inner_oneL, real_inner_self_eq_norm_sq, norm_oneL]; simp
  refine ⟨S, hnorm, fun u hu => ?_, fun u => ?_, fun u hu => ?_⟩
  · rw [hSu, cen_of_integral_eq_zero hu]; exact hT u
  · rw [← inner_oneL, ContinuousLinearMap.adjoint_inner_right, hSu, hcen1, map_zero, inner_zero_left]
  · have hwL := Lp.memLp u
    have ha := (integral_avg_sq_add_le (ε := ε) hm hp hG hwL).1
    have h1 : ContinuousLinearMap.adjoint S (S u) = ha.toLp := by
      refine ext_inner_left ℝ fun v => ?_
      rw [ContinuousLinearMap.adjoint_inner_right, hSu, hSu, cen_of_integral_eq_zero hu, hT']
      have h2 : ∫ x, avg ε p u x ∂p.meas = 0 := by rw [(integral_avg (hwL.integrable (by norm_num))).2, hu]
      have h3 : ∫ x, cen p v x * avg ε p u x ∂p.meas = ⟪cen p v, ha.toLp⟫ := by
        rw [inner_Lp_eq]
        refine integral_congr_ae ?_
        filter_upwards [ha.coeFn_toLp] with x hx
        rw [hx]
      rw [h3, cen_apply, inner_sub_left, real_inner_smul_left, inner_oneL, integral_congr_ae ha.coeFn_toLp, h2, mul_zero, sub_zero]
    rw [h1]; exact ha.coeFn_toLp

end SGF.Lin
