module
public import SinkhornGradientFlow.Linear.MarginalEquations

/-! # Differentiation of the conditional means, in the form of the text

(conditional-derivative), l. 5345–5412. The limit is `P J + E[(Y - B(X)) 𝖯 D | X]`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {m L : ℝ} {U : V → ℝ} {H J : V → V} {w₁ w₂ : V → ℝ}

theorem contDiff_top_differentiable {F : V → V} (hF : ContDiff ℝ ∞ F) : Differentiable ℝ F := hF.differentiable (by simp)

/-- first-order expansion of a smooth field along a test field, uniformly in space -/
theorem exists_field_expansion {B : V → V} (hB : ContDiff ℝ ∞ B) (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) {η : ℝ} (hη : 0 < η) :
    ∃ δ₁ > 0, ∀ δ : ℝ, |δ| ≤ δ₁ → ∀ x, ‖B (x + δ • H x) - B x - δ • fderiv ℝ B x (H x)‖ ≤ η * |δ| := by
  have cD : Continuous (fderiv ℝ B) := hB.continuous_fderiv (by simp)
  have cH := hH.continuous
  let Ψ : ℝ × V → V := fun z => (fderiv ℝ B (z.2 + z.1 • H z.2) - fderiv ℝ B z.2) (H z.2)
  have cΨ : Continuous Ψ := by
    refine Continuous.clm_apply ?_ (by fun_prop)
    exact (cD.comp (by fun_prop)).sub (cD.comp continuous_snd)
  have hK : IsCompact (Icc (-1 : ℝ) 1 ×ˢ tsupport H) := isCompact_Icc.prod hHc
  obtain ⟨r, hr, h⟩ := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous cΨ.continuousOn) η hη
  have h1 : ∀ s : ℝ, |s| ≤ min 1 (r / 2) → ∀ x, ‖Ψ (s, x)‖ ≤ η := fun s hs x => by
    by_cases hx : x ∈ tsupport H
    · have hs1 : s ∈ Icc (-1 : ℝ) 1 := abs_le.1 (hs.trans (min_le_left _ _))
      have h2 := h (s, x) ⟨hs1, hx⟩ (0, x) ⟨by norm_num, hx⟩ (by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_eq_left (abs_nonneg _)]
        linarith [hs.trans (min_le_right _ _)])
      have h3 : Ψ (0, x) = 0 := by simp [Ψ]
      rw [h3, dist_zero_right] at h2
      exact h2.le
    · simp only [Ψ, image_eq_zero_of_notMem_tsupport hx, map_zero, norm_zero]; exact hη.le
  refine ⟨min 1 (r / 2), by positivity, fun δ hδ x => ?_⟩
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => B (x + s • H x) - s • fderiv ℝ B x (H x)) (Ψ (s, x)) s := fun s => by
    have d1 : HasDerivAt (fun s : ℝ => x + s • H x) (H x) s := by
      simpa using ((hasDerivAt_id s).smul_const (H x)).const_add x
    have d2 := ((contDiff_top_differentiable hB (x + s • H x)).hasFDerivAt).comp_hasDerivAt s d1
    have d3 : HasDerivAt (fun s : ℝ => s • fderiv ℝ B x (H x)) (fderiv ℝ B x (H x)) s := by
      simpa using (hasDerivAt_id s).smul_const (fderiv ℝ B x (H x))
    have d4 := d2.sub d3
    simp only [Ψ, sub_apply]
    exact d4
  have h2 := (convex_Icc (-|δ|) |δ|).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s : ℝ => B (x + s • H x) - s • fderiv ℝ B x (H x))
    (C := η) (fun s _ => (hd s).hasDerivWithinAt) (fun s hs => h1 s ((abs_le.2 hs).trans hδ) x) (x := 0) (y := δ)
    ⟨by linarith [abs_nonneg δ], abs_nonneg δ⟩ ⟨neg_abs_le δ, le_abs_self δ⟩
  rw [zero_smul, add_zero, zero_smul, sub_zero, sub_zero, Real.norm_eq_abs] at h2
  rwa [sub_right_comm] at h2

/-- the derivative of the self mean is the conditional covariance divided by `ε` -/
theorem inner_fderiv_condMean (hG : HasGaussianMoment p.meas) (x h v : V) :
    Integrable (fun y => kern ε p x y * (⟪h, y⟫ * ⟪y, v⟫)) p.meas ∧
    ⟪fderiv ℝ (condMean ε p p) x h, v⟫ = (ε.1)⁻¹ * (∫ y, kern ε p x y * (⟪h, y⟫ * ⟪y, v⟫) ∂p.meas - ⟪h, condMean ε p p x⟫ * ⟪condMean ε p p x, v⟫) := by
  obtain ⟨i1, h1⟩ := fderiv_avg (ε := ε) hG (memLp_inner_id (p := p) v) x h
  have e : avg ε p (fun y => ⟪v, y⟫) = fun x => ⟪v, condMean ε p p x⟫ := funext fun x => integral_kern_inner x v
  have h2 : fderiv ℝ (fun x => ⟪v, condMean ε p p x⟫) x h = ⟪v, fderiv ℝ (condMean ε p p) x h⟫ := by
    have := ((innerSL ℝ v).hasFDerivAt.comp x (contDiff_top_differentiable (contDiff_selfMean ε p) x).hasFDerivAt).fderiv
    exact congrArg (fun T : V →L[ℝ] ℝ => T h) this
  have e2 : ∀ y, kern ε p x y * (⟪v, y⟫ * ⟪y, h⟫) = kern ε p x y * (⟪h, y⟫ * ⟪y, v⟫) := fun y => by
    rw [real_inner_comm y v, real_inner_comm h y]; ring
  rw [e, h2, integral_congr_ae (ae_of_all _ e2)] at h1
  refine ⟨i1.congr (ae_of_all _ e2), ?_⟩
  rw [real_inner_comm, h1, real_inner_comm (condMean ε p p x) h, real_inner_comm v]
  ring

/-- **the two forms of the limit** -/
theorem limit_eq (hG : HasGaussianMoment p.meas) (hU : IsPotential m L p U) (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J)
    (hw₂ : MemLp w₂ 2 p.meas) (x : V) :
    ∫ y, kern ε p x y • J y ∂p.meas + ∫ y, kern ε p x y • centredPart ε p U H J w₁ w₂ (x, y) • (y - condMean ε p p x) ∂p.meas =
      fderiv ℝ (condMean ε p p) x (H x) + ε.1 • gradient (avg ε p w₂) x := by
  have hε := ε.2
  have ck := continuous_kern_right ε p x
  have cB := continuous_selfMean ε p
  have cJ := hJ.continuous
  have hsJ := memLp_score hU hJ hJc
  have j1 : Integrable (fun y => kern ε p x y • J y) p.meas := (ck.smul cJ).integrable_of_hasCompactSupport hJc.smul_left
  -- the conditional covariances of the terms with the label
  have G : ∀ {u : V → ℝ}, MemLp u 2 p.meas → ∀ v, Integrable (fun y => kern ε p x y * u y * ⟪y - condMean ε p p x, v⟫) p.meas ∧
      ∫ y, kern ε p x y * u y * ⟪y - condMean ε p p x, v⟫ ∂p.meas = ε.1 * ⟪gradient (avg ε p u) x, v⟫ := fun {u} hu v => by
    obtain ⟨k1, -⟩ := fderiv_avg (ε := ε) hG hu x v
    have k2 := (integrable_kern_mul (ε := ε) hG hu x).mul_const ⟪condMean ε p p x, v⟫
    have e : ∀ y, kern ε p x y * u y * ⟪y - condMean ε p p x, v⟫ = kern ε p x y * (u y * ⟪y, v⟫) - kern ε p x y * u y * ⟪condMean ε p p x, v⟫ := fun y => by
      rw [inner_sub_left]; ring
    refine ⟨(k1.sub k2).congr (ae_of_all _ fun y => (e y).symm), ?_⟩
    rw [integral_congr_ae (ae_of_all _ e), integral_sub k1 k2, integral_mul_const, gradient_avg_inner hG hu, mul_inv_cancel_left₀ hε.ne', avg]
  have hb := memLp_sideTerm (ε := ε) hU hJ hJc hw₂
  have hiB := memLp_inner_mean (ε := ε) (p := p) hJ hJc
  have hxJ : MemLp (fun y => ⟪x, J y⟫) 2 p.meas := (cJ.memLp_of_hasCompactSupport hJc).const_inner x
  have hone : MemLp (fun _ : V => (1 : ℝ)) 2 p.meas := memLp_const 1
  have e0 : ∀ y v, kern ε p x y * centredPart ε p U H J w₁ w₂ (x, y) * ⟪y - condMean ε p p x, v⟫ =
      ((ε.1)⁻¹ * (kern ε p x y * ⟪H x, y⟫ * ⟪y - condMean ε p p x, v⟫) + (ε.1)⁻¹ * (kern ε p x y * ⟪x, J y⟫ * ⟪y - condMean ε p p x, v⟫)) -
        (sideTerm ε p U H w₁ x * (kern ε p x y * 1 * ⟪y - condMean ε p p x, v⟫) + kern ε p x y * sideTerm ε p U J w₂ y * ⟪y - condMean ε p p x, v⟫) :=
    fun y v => by rw [centredPart]; ring
  have i1 := fun v => (G (memLp_inner_id (p := p) (H x)) v).1.const_mul (ε.1)⁻¹
  have i2 := fun v => (G hxJ v).1.const_mul (ε.1)⁻¹
  have i3 := fun v => (G hone v).1.const_mul (sideTerm ε p U H w₁ x)
  have i4 := fun v => (G hb v).1
  have i12 : ∀ v, Integrable (fun y => (ε.1)⁻¹ * (kern ε p x y * ⟪H x, y⟫ * ⟪y - condMean ε p p x, v⟫) +
    (ε.1)⁻¹ * (kern ε p x y * ⟪x, J y⟫ * ⟪y - condMean ε p p x, v⟫)) p.meas := fun v => (i1 v).add (i2 v)
  have i34 : ∀ v, Integrable (fun y => sideTerm ε p U H w₁ x * (kern ε p x y * 1 * ⟪y - condMean ε p p x, v⟫) +
    kern ε p x y * sideTerm ε p U J w₂ y * ⟪y - condMean ε p p x, v⟫) p.meas := fun v => (i3 v).add (i4 v)
  have j2' : ∀ v, Integrable (fun y => ⟪kern ε p x y • centredPart ε p U H J w₁ w₂ (x, y) • (y - condMean ε p p x), v⟫) p.meas := fun v => by
    refine ((i12 v).sub (i34 v)).congr (ae_of_all _ fun y => ?_)
    simp only [Pi.sub_apply]
    rw [← e0, real_inner_smul_left, real_inner_smul_left, mul_assoc]
  have j2 : Integrable (fun y => kern ε p x y • centredPart ε p U H J w₁ w₂ (x, y) • (y - condMean ε p p x)) p.meas := by
    let b := stdOrthonormalBasis ℝ V
    have : (fun y => kern ε p x y • centredPart ε p U H J w₁ w₂ (x, y) • (y - condMean ε p p x)) =
        fun y => ∑ i, ⟪kern ε p x y • centredPart ε p U H J w₁ w₂ (x, y) • (y - condMean ε p p x), b i⟫ • b i := funext fun y => by
      conv_lhs => rw [← b.sum_repr (kern ε p x y • centredPart ε p U H J w₁ w₂ (x, y) • (y - condMean ε p p x))]
      exact Finset.sum_congr rfl fun i _ => by rw [b.repr_apply_apply, real_inner_comm]
    rw [this]
    exact integrable_finsetSum _ fun i _ => (j2' (b i)).smul_const _
  refine ext_inner_right ℝ fun v => ?_
  -- the average of the field `J`
  have hJ1 := congrArg (fun w => ⟪w, v⟫) (gradient_avg_score (ε := ε) hG hU hJ hJc x)
  have j3 : Integrable (fun y => kern ε p x y • ⟪J y, x - condMean ε p p y⟫ • (y - condMean ε p p x)) p.meas := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.smul_left ?_)
    refine HasCompactSupport.intro hJc fun y hy => ?_
    rw [image_eq_zero_of_notMem_tsupport hy, inner_zero_left, zero_smul]
  have hJ2 : ⟪∫ y, kern ε p x y • ⟪J y, x - condMean ε p p y⟫ • (y - condMean ε p p x) ∂p.meas, v⟫ =
      ∫ y, kern ε p x y * ⟪x, J y⟫ * ⟪y - condMean ε p p x, v⟫ ∂p.meas - ∫ y, kern ε p x y * ⟪condMean ε p p y, J y⟫ * ⟪y - condMean ε p p x, v⟫ ∂p.meas := by
    rw [real_inner_comm, ← integral_inner j3, ← integral_sub (G hxJ v).1 (G hiB v).1]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [real_inner_smul_right]
    rw [inner_sub_right, real_inner_comm x (J y), real_inner_comm (condMean ε p p y) (J y), real_inner_comm v]; ring
  simp only [real_inner_smul_left, inner_add_left] at hJ1
  -- the average of `b`
  have hb2 : ∫ y, kern ε p x y * sideTerm ε p U J w₂ y * ⟪y - condMean ε p p x, v⟫ ∂p.meas =
      ∫ y, kern ε p x y * score U J y * ⟪y - condMean ε p p x, v⟫ ∂p.meas +
        (ε.1)⁻¹ * ∫ y, kern ε p x y * ⟪condMean ε p p y, J y⟫ * ⟪y - condMean ε p p x, v⟫ ∂p.meas -
          ∫ y, kern ε p x y * w₂ y * ⟪y - condMean ε p p x, v⟫ ∂p.meas := by
    have k12 : Integrable (fun y => kern ε p x y * score U J y * ⟪y - condMean ε p p x, v⟫ +
      (ε.1)⁻¹ * (kern ε p x y * ⟪condMean ε p p y, J y⟫ * ⟪y - condMean ε p p x, v⟫)) p.meas := (G hsJ v).1.add ((G hiB v).1.const_mul _)
    rw [← integral_const_mul, ← integral_add (G hsJ v).1 ((G hiB v).1.const_mul _), ← integral_sub k12 (G hw₂ v).1]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [sideTerm]; ring
  have h1 : ∫ y, kern ε p x y * 1 * ⟪y - condMean ε p p x, v⟫ ∂p.meas = 0 := by
    have e : avg ε p (fun _ => (1 : ℝ)) = fun _ => 1 := funext fun x => by simp only [avg, mul_one]; exact integral_kern ε p x
    rw [(G hone v).2, e]; simp [gradient]
  have hH : ∫ y, kern ε p x y * ⟪H x, y⟫ * ⟪y - condMean ε p p x, v⟫ ∂p.meas = ε.1 * ⟪fderiv ℝ (condMean ε p p) x (H x), v⟫ := by
    obtain ⟨k1, k2⟩ := inner_fderiv_condMean (ε := ε) hG x (H x) v
    have k3 := (integrable_kern_mul (ε := ε) hG (memLp_inner_id (p := p) (H x)) x).mul_const ⟪condMean ε p p x, v⟫
    rw [k2, mul_inv_cancel_left₀ hε.ne', ← integral_kern_inner, ← integral_mul_const, ← integral_sub k1 k3]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [inner_sub_left]; ring
  have hZ : ⟪∫ y, kern ε p x y • centredPart ε p U H J w₁ w₂ (x, y) • (y - condMean ε p p x) ∂p.meas, v⟫ =
      ((ε.1)⁻¹ * ∫ y, kern ε p x y * ⟪H x, y⟫ * ⟪y - condMean ε p p x, v⟫ ∂p.meas + (ε.1)⁻¹ * ∫ y, kern ε p x y * ⟪x, J y⟫ * ⟪y - condMean ε p p x, v⟫ ∂p.meas) -
        (sideTerm ε p U H w₁ x * ∫ y, kern ε p x y * 1 * ⟪y - condMean ε p p x, v⟫ ∂p.meas + ∫ y, kern ε p x y * sideTerm ε p U J w₂ y * ⟪y - condMean ε p p x, v⟫ ∂p.meas) := by
    rw [real_inner_comm, ← integral_inner j2, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add (i1 v) (i2 v),
      ← integral_add (i3 v) (i4 v), ← integral_sub (i12 v) (i34 v)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only
    rw [← e0, real_inner_comm, real_inner_smul_left, real_inner_smul_left, mul_assoc]
  rw [inner_add_left, inner_add_left, hZ, h1, hb2, hH, real_inner_smul_left, (G hsJ v).2, (G hw₂ v).2, hJ1, hJ2, inv_mul_cancel_left₀ hε.ne']
  ring

end SGF.Lin
