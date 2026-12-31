module
public import SinkhornGradientFlow.Linear.Directional

/-! # Integration by parts for general test fields, and (linpf)

For a smooth compactly supported field `H` and `f_H = -p⁻¹ div(p H)`, the functions `P f_H` and `ε ∇ P f_H` as conditional expectations
(l. 5205–5214 of the manuscript). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {m L : ℝ} {U : V → ℝ} {H : V → V}

/-- `p f_H = -div (p H)` in an orthonormal basis -/
theorem exp_mul_score {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (hU : ContDiff ℝ ∞ U) (hH : ContDiff ℝ ∞ H) (x : V) :
    Real.exp (-U x) * score U H x = -∑ i, fderiv ℝ (fun y => Real.exp (-U y) * ⟪b i, H y⟫) x (b i) := by
  have dU := hU.differentiable (by simp) x
  have dg := hH.differentiable (by simp) x
  have h1 : ∀ i, fderiv ℝ (fun y => Real.exp (-U y) * ⟪b i, H y⟫) x (b i) =
      Real.exp (-U x) * (⟪b i, fderiv ℝ H x (b i)⟫ - fderiv ℝ U x (b i) * ⟪b i, H x⟫) := fun i => by
    have h2 : HasFDerivAt (fun y => ⟪b i, H y⟫) ((innerSL ℝ (b i)).comp (fderiv ℝ H x)) x :=
      (innerSL ℝ (b i)).hasFDerivAt.comp x dg.hasFDerivAt
    have h3 : HasFDerivAt (fun y => Real.exp (-U y)) (Real.exp (-U x) • -fderiv ℝ U x) x := dU.hasFDerivAt.neg.exp
    have h5 : fderiv ℝ (fun y => Real.exp (-U y) * ⟪b i, H y⟫) x = _ := (h3.mul h2).fderiv
    rw [h5]
    simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_apply, neg_apply, smul_eq_mul]
    ring
  have h4 : fderiv ℝ U x (H x) = ∑ i, fderiv ℝ U x (b i) * ⟪b i, H x⟫ := by
    conv_lhs => rw [← b.sum_repr (H x)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, b.repr_apply_apply, mul_comm]
  rw [score, divergence, LinearMap.trace_eq_sum_inner _ b, h4, ← Finset.sum_sub_distrib]
  simp only [h1, ← Finset.mul_sum]
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simp

/-- **integration by parts** against the target, for a general test field -/
theorem integral_mul_score (hU : IsPotential m L p U) (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) {v : V → ℝ} (hv : ContDiff ℝ 1 v) :
    ∫ x, v x * score U H x ∂p.meas = ∫ x, fderiv ℝ v x (H x) ∂p.meas := by
  let b := stdOrthonormalBasis ℝ V
  rw [hU.integral_eq, hU.integral_eq]
  have hvc := hv.continuous
  have hv' : ∀ i, Continuous fun x => fderiv ℝ v x (b i) := fun i => (hv.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h1 : ∀ i, ContDiff ℝ ∞ fun y => Real.exp (-U y) * ⟪b i, H y⟫ := fun i => hU.contDiff.neg.exp.mul (contDiff_const.inner ℝ hH)
  have h2 : ∀ i, HasCompactSupport fun y => Real.exp (-U y) * ⟪b i, H y⟫ := fun i =>
    (hHc.comp_left (g := fun z => ⟪b i, z⟫) (inner_zero_right _)).mul_left
  have h3 : ∀ i, Continuous fun x => fderiv ℝ (fun y => Real.exp (-U y) * ⟪b i, H y⟫) x (b i) := fun i => (contDiff_fderiv_apply (h1 i) _).continuous
  have h4 : ∀ i, HasCompactSupport fun x => fderiv ℝ (fun y => Real.exp (-U y) * ⟪b i, H y⟫) x (b i) := fun i =>
    ((h2 i).fderiv (𝕜 := ℝ)).comp_left (g := fun T : V →L[ℝ] ℝ => T (b i)) rfl
  have i1 : ∀ i, Integrable fun x => v x * fderiv ℝ (fun y => Real.exp (-U y) * ⟪b i, H y⟫) x (b i) := fun i =>
    (hvc.mul (h3 i)).integrable_of_hasCompactSupport (h4 i).mul_left
  have i2 : ∀ i, Integrable fun x => fderiv ℝ v x (b i) * (Real.exp (-U x) * ⟪b i, H x⟫) := fun i =>
    ((hv' i).mul (h1 i).continuous).integrable_of_hasCompactSupport (h2 i).mul_left
  have i3 : ∀ i, Integrable fun x => v x * (Real.exp (-U x) * ⟪b i, H x⟫) := fun i =>
    (hvc.mul (h1 i).continuous).integrable_of_hasCompactSupport (h2 i).mul_left
  have e1 : ∀ x, Real.exp (-U x) * (v x * score U H x) = -∑ i, v x * fderiv ℝ (fun y => Real.exp (-U y) * ⟪b i, H y⟫) x (b i) := fun x => by
    rw [mul_left_comm, exp_mul_score b hU.contDiff hH, ← Finset.mul_sum, mul_neg]
  have e2 : ∀ x, Real.exp (-U x) * fderiv ℝ v x (H x) = ∑ i, fderiv ℝ v x (b i) * (Real.exp (-U x) * ⟪b i, H x⟫) := fun x => by
    conv_lhs => rw [← b.sum_repr (H x)]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, b.repr_apply_apply]; ring
  simp only [smul_eq_mul]
  simp only [e1, e2]
  rw [integral_neg, integral_finsetSum _ fun i _ => i1 i, integral_finsetSum _ fun i _ => i2 i, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (i2 i) (i1 i) (i3 i) (fun x _ => hv.differentiable one_ne_zero x)
    (fun x _ => (h1 i).differentiable (by simp) x), neg_neg]

theorem continuous_score (hU : ContDiff ℝ ∞ U) (hH : ContDiff ℝ ∞ H) : Continuous (score U H) := (contDiff_score hU hH).continuous

theorem memLp_score (hU : IsPotential m L p U) (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) : MemLp (score U H) 2 p.meas :=
  (continuous_score hU.contDiff hH).memLp_of_hasCompactSupport (hasCompactSupport_score U hHc)

theorem integral_score (hU : IsPotential m L p U) (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) : ∫ x, score U H x ∂p.meas = 0 := by
  have h := integral_mul_score hU hH hHc (v := fun _ => 1) contDiff_const
  simpa using h

/-- (linpf), first line, with the kernel of `P` -/
theorem avg_score (hU : IsPotential m L p U) (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) (x : V) :
    avg ε p (score U H) x = (ε.1)⁻¹ * ∫ y, kern ε p x y * ⟪H y, x - condMean ε p p y⟫ ∂p.meas := by
  rw [avg, integral_mul_score hU hH hHc ((contDiff_kern_right ε p x).of_le (by exact WithTop.coe_le_coe.2 le_top)), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [(hasFDerivAt_kern_right ε p x y).fderiv, smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [real_inner_comm]; ring

/-- (linpf), second line, with the kernel of `P` -/
theorem gradient_avg_score (hG : HasGaussianMoment p.meas) (hU : IsPotential m L p U) (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) (x : V) :
    ε.1 • gradient (avg ε p (score U H)) x = ∫ y, kern ε p x y • H y ∂p.meas +
      (ε.1)⁻¹ • ∫ y, kern ε p x y • ⟪H y, x - condMean ε p p y⟫ • (y - condMean ε p p x) ∂p.meas := by
  have hε := ε.2
  have ck := continuous_kern_right ε p x
  have cB := continuous_selfMean ε p
  have cH := hH.continuous
  have hs := memLp_score hU hH hHc
  have cs := continuous_score hU.contDiff hH
  have j1 : Integrable (fun y => kern ε p x y • H y) p.meas := (ck.smul cH).integrable_of_hasCompactSupport hHc.smul_left
  have j2 : Integrable (fun y => kern ε p x y • ⟪H y, x - condMean ε p p y⟫ • (y - condMean ε p p x)) p.meas := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.smul_left ?_)
    refine HasCompactSupport.intro hHc fun y hy => ?_
    rw [image_eq_zero_of_notMem_tsupport hy, inner_zero_left, zero_smul]
  refine ext_inner_right ℝ fun v => ?_
  obtain ⟨k1, -⟩ := fderiv_avg (ε := ε) hG hs x v
  have k2 := integrable_kern_mul (ε := ε) hG hs x
  -- the test function
  have hv : ContDiff ℝ 1 fun y => kern ε p x y * ⟪y - condMean ε p p x, v⟫ :=
    ((contDiff_kern_right ε p x).of_le (by exact WithTop.coe_le_coe.2 le_top)).mul ((contDiff_id.sub contDiff_const).inner ℝ contDiff_const)
  have h1 := integral_mul_score hU hH hHc hv
  have e1 : ∀ y, fderiv ℝ (fun y => kern ε p x y * ⟪y - condMean ε p p x, v⟫) y (H y) =
      kern ε p x y * ⟪H y, v⟫ + (ε.1)⁻¹ * (kern ε p x y * (⟪H y, x - condMean ε p p y⟫ * ⟪y - condMean ε p p x, v⟫)) := fun y => by
    have d2 : HasFDerivAt (fun y => ⟪y - condMean ε p p x, v⟫) (innerSL ℝ v) y := by
      have : (fun y => ⟪y - condMean ε p p x, v⟫) = fun y => innerSL ℝ v y - ⟪condMean ε p p x, v⟫ := funext fun y => by
        rw [inner_sub_left, innerSL_apply_apply, real_inner_comm]
      rw [this]; exact (innerSL ℝ v).hasFDerivAt.sub_const _
    have h5 : fderiv ℝ (fun y => kern ε p x y * ⟪y - condMean ε p p x, v⟫) y = _ := ((hasFDerivAt_kern_right ε p x y).mul d2).fderiv
    rw [h5]
    simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [real_inner_comm v (H y), real_inner_comm (H y) (x - condMean ε p p y)]; field_simp
  rw [integral_congr_ae (ae_of_all _ e1)] at h1
  have e2 : ∀ y, kern ε p x y * ⟪y - condMean ε p p x, v⟫ * score U H y =
      kern ε p x y * (score U H y * ⟪y, v⟫) - kern ε p x y * score U H y * ⟪condMean ε p p x, v⟫ := fun y => by rw [inner_sub_left]; ring
  rw [integral_congr_ae (ae_of_all _ e2), integral_sub k1 (k2.mul_const _), integral_mul_const] at h1
  have j1' : Integrable (fun y => kern ε p x y * ⟪H y, v⟫) p.meas := by
    simpa only [real_inner_smul_left] using j1.inner_const (𝕜 := ℝ) v
  have j2' : Integrable (fun y => kern ε p x y * (⟪H y, x - condMean ε p p y⟫ * ⟪y - condMean ε p p x, v⟫)) p.meas := by
    simpa only [real_inner_smul_left] using j2.inner_const (𝕜 := ℝ) v
  rw [real_inner_smul_left, gradient_avg_inner hG hs, mul_inv_cancel_left₀ hε.ne', inner_add_left, real_inner_smul_left,
    real_inner_comm v (∫ y, kern ε p x y • H y ∂p.meas), real_inner_comm v (∫ y, kern ε p x y • ⟪H y, x - condMean ε p p y⟫ • (y - condMean ε p p x) ∂p.meas), ← integral_inner j1, ← integral_inner j2]
  rw [integral_add j1' (j2'.const_mul _), integral_const_mul] at h1
  simp only [real_inner_smul_right, real_inner_comm v] at h1 ⊢
  exact h1

/-- **(linpf)**: `P f_H` and `ε ∇ P f_H` as conditional expectations, for any normalized pair of potentials -/
theorem linpf (hm : 0 < m) (hU : IsPotential m L p U) (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) {f g : V → ℝ} (hfg : IsDualPair ε p p f g) (x : V) :
    rowAverage ε p g (score U H) x = (ε.1)⁻¹ * ∫ y, ⟪H y, x - condMean ε p p y⟫ ∂(rowLaw ε p g x) ∧
    ε.1 • gradient (rowAverage ε p g (score U H)) x = ∫ y, H y ∂(rowLaw ε p g x) +
      (ε.1)⁻¹ • ∫ y, ⟪H y, x - condMean ε p p y⟫ • (y - condMean ε p p x) ∂(rowLaw ε p g x) := by
  rw [rowAverage_eq_avg hfg, hfg.rowLaw_eq (isDualPair_selfPot ε p) x]
  simp only [integral_rowLaw_selfPot, smul_eq_mul]
  exact ⟨avg_score hU hH hHc x, gradient_avg_score (hU.isStronglyLogConcave.hasGaussianMoment hm) hU hH hHc x⟩

end SGF.Lin
