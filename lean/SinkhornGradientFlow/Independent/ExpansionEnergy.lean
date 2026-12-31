module
public import Mathlib
public import SinkhornGradientFlow.DefsB.Rest4
public import SinkhornGradientFlow.Plans.BasePoint
public import SinkhornGradientFlow.Plans.ConditionalMean
public import SinkhornGradientFlow.Plans.Tilt

/-!
# The energy `J` is smooth and the velocity is minus its gradient
-/

public section
open Set Metric Filter Topology MeasureTheory
open scoped ContDiff Nat RealInnerProductSpace
noncomputable section
namespace SGF

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

lemma logPartition_smooth_grad (ε : Coeff) (q ν : PTwo V)
    (hν : HasGaussianMoment ν.meas ∨ ν = q) :
    ContDiff ℝ ∞ (logPartition ε q ν) ∧
      ∀ x, HasGradientAt (logPartition ε q ν) ((ε.1)⁻¹ • condMean ε q ν x) x := by
  obtain ⟨f, g, h, hw⟩ := (existsUnique_logPartition ε q ν).choose_spec.1
  change ∀ x, logPartition ε q ν x = _ at hw
  obtain ⟨b, hb, x₀, hx, hG⟩ := h.exists_base hν
  set μ := rowLaw ε ν g x₀ with hμ
  have hP : IsProbabilityMeasure μ := by
    rw [hμ]; exact isProbabilityMeasure_tilted hx
  set L : V → ℝ := laplace (fun _ => 1) μ with hL
  have Lpos : ∀ s, 0 < L s := fun s => laplace_one_pos hb hG s
  have Lan : AnalyticOnNhd ℝ L univ :=
    analyticOnNhd_laplace (M := 1) hb hG aestronglyMeasurable_const fun _ => by simp
  set Z0 := ∫ y, Real.exp ((⟪x₀, y⟫ - g y) / ε.1) ∂ν.meas with hZ0
  have Z0pos : 0 < Z0 := integral_exp_pos hx
  have num : ∀ x, ∫ y, Real.exp ((⟪x, y⟫ - g y) / ε.1) ∂ν.meas
      = Z0 * L ((ε.1)⁻¹ • (x - x₀)) := by
    intro x
    have e : L ((ε.1)⁻¹ • (x - x₀))
        = (∫ y, Real.exp ((⟪x, y⟫ - g y) / ε.1) ∂ν.meas) / Z0 := by
      rw [hL, laplace_one, hμ, rowLaw]
      change ∫ y, Real.exp ⟪(ε.1)⁻¹ • (x - x₀), y⟫
        ∂(ν.meas.tilted fun y => (⟪x₀, y⟫ - g y) / ε.1) = _
      rw [integral_tilted, ← integral_div]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      change (Real.exp ((⟪x₀, y⟫ - g y) / ε.1) / Z0) • Real.exp ⟪(ε.1)⁻¹ • (x - x₀), y⟫
        = Real.exp ((⟪x, y⟫ - g y) / ε.1) / Z0
      rw [smul_eq_mul, div_mul_eq_mul_div, ← Real.exp_add]
      congr 2
      rw [real_inner_smul_left, inner_sub_left]
      ring
    rw [e, mul_div_cancel₀ _ Z0pos.ne']
  have w_eq : logPartition ε q ν = fun x =>
      Real.log (L ((ε.1)⁻¹ • (x - x₀))) - Real.log (L ((ε.1)⁻¹ • (0 - x₀))) := by
    funext x
    rw [hw, num, num, mul_div_mul_left _ _ Z0pos.ne',
      Real.log_div (Lpos _).ne' (Lpos _).ne']
  have sm : ContDiff ℝ ∞ fun x : V => (ε.1)⁻¹ • (x - x₀) :=
    (contDiff_id.sub contDiff_const).const_smul _
  have Lsm : ContDiff ℝ ∞ L :=
    contDiffOn_univ.1 (Lan.analyticOn.contDiffOn uniqueDiffOn_univ)
  have lsm : ContDiff ℝ ∞ fun s => Real.log (L s) := Lsm.log fun s => (Lpos s).ne'
  refine ⟨?_, fun x => ?_⟩
  · rw [w_eq]
    exact (lsm.comp sm).sub contDiff_const
  · set s := (ε.1)⁻¹ • (x - x₀) with hs
    have d1 : HasFDerivAt (fun s => Real.log (L s)) (fderiv ℝ (fun s => Real.log (L s)) s) s :=
      (lsm.differentiable (by simp) s).hasFDerivAt
    have d2 : HasFDerivAt (fun x : V => (ε.1)⁻¹ • (x - x₀))
        ((ε.1)⁻¹ • ContinuousLinearMap.id ℝ V) x :=
      ((hasFDerivAt_id x).sub_const x₀).const_smul _
    have d3 := (d1.comp x d2).sub_const (Real.log (L ((ε.1)⁻¹ • (0 - x₀))))
    have cm : condMean ε q ν x = tiltMean μ s := by
      rw [h.condMean_eq, tiltMean, rowLaw_eq_tilted hx x]
    have tm : tiltMean μ s = riesz (fderiv ℝ (fun s => Real.log (L s)) s) := by
      rw [tiltMean_eq hb hG]
    rw [w_eq, hasGradientAt_iff_hasFDerivAt]
    refine d3.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    rw [InnerProductSpace.toDual_apply_apply, cm, tm, real_inner_smul_left]
    change fderiv ℝ (fun s => Real.log (L s)) s ((ε.1)⁻¹ • v)
      = (ε.1)⁻¹ * ⟪(InnerProductSpace.toDual ℝ V).symm (fderiv ℝ (fun s => Real.log (L s)) s), v⟫
    rw [InnerProductSpace.toDual_symm_apply, map_smul, smul_eq_mul]

lemma energyJ_smooth_velocity (ε : Coeff) (q p : PTwo V) (hp : HasGaussianMoment p.meas) :
    ContDiff ℝ ∞ (energyJ ε q p) ∧ ∀ x, velocity ε q p x = -gradient (energyJ ε q p) x := by
  have a := logPartition_smooth_grad ε q q (Or.inr rfl)
  have b := logPartition_smooth_grad ε q p (Or.inl hp)
  refine ⟨contDiff_const.mul (a.1.sub b.1), fun x => ?_⟩
  have d : HasFDerivAt (energyJ ε q p) (ε.1 • ((InnerProductSpace.toDual ℝ V)
      ((ε.1)⁻¹ • condMean ε q q x) - (InnerProductSpace.toDual ℝ V)
      ((ε.1)⁻¹ • condMean ε q p x))) x :=
    ((a.2 x).hasFDerivAt.sub (b.2 x).hasFDerivAt).const_mul ε.1
  have g : HasGradientAt (energyJ ε q p) (condMean ε q q x - condMean ε q p x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine d.congr_fderiv ?_
    rw [← map_sub, ← smul_sub]
    have e := (InnerProductSpace.toDual ℝ V).map_smul ε.1
      ((ε.1)⁻¹ • (condMean ε q q x - condMean ε q p x))
    rw [smul_inv_smul₀ ε.2.ne'] at e
    exact e.symm
  rw [g.gradient, velocity, neg_sub]

end SGF
