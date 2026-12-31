module
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Shared
import SinkhornGradientFlow.Independent.Dilation

/-! # Tests and laws after a dilation

Manuscript, l. 8782–8798 and 8815–8822: the normalisation of the cutoff, the initial law and the covariance after a dilation, and the test of
Corollary 7.2; l. 8680–8685, the linear equation with a restoring force; l. 8870, the largest gap is nonnegative. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.StartText
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {d : ℕ}

theorem integral_scaled {l : ℝ} {q q' : PTwo V} (hq : q'.meas = q.meas.map fun x => l • x) {f : V → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂q'.meas = ∫ x, f (l • x) ∂q.meas := by
  rw [hq, integral_map (by fun_prop) hf.aestronglyMeasurable]

/-- **l. 8782–8785 and 8793–8798**: the test in the units of Theorem 2.11 -/
theorem dilated_test {φ : V → ℝ} (h0 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) {r σ : ℝ≥0} (hr : 0 < r) (hσ : 0 < σ)
    (hL : LipschitzWith r⁻¹ φ) :
    IsTest (fun x => φ ((σ : ℝ) • x) / (1 + σ / r)) ∧
      (∀ q p q' p' : PTwo V, (q'.meas = q.meas.map fun x => (σ : ℝ)⁻¹ • x) → (p'.meas = p.meas.map fun x => (σ : ℝ)⁻¹ • x) →
        gap (fun x => φ ((σ : ℝ) • x) / (1 + σ / r)) q' p' = gap φ q p / (1 + σ / r)) ∧
      (σ ≤ r / 10 → (4 : ℝ) / 5 < 0.96 / (1 + σ / r)) := by
  have hr0 : (0 : ℝ) < r := NNReal.coe_pos.2 hr
  have hσ0 : (0 : ℝ) < σ := NNReal.coe_pos.2 hσ
  have hc : (0 : ℝ) < 1 + σ / r := by positivity
  refine ⟨⟨(1 + σ / r)⁻¹, (1 + σ / r)⁻¹ * (σ / r), ?_, fun x => ?_, ?_⟩, fun q p q' p' hq hp => ?_, fun h => ?_⟩
  · rw [← NNReal.coe_le_coe]
    push_cast
    exact le_of_eq (by field_simp)
  · push_cast
    rw [abs_div, abs_of_nonneg (h0 _).1, abs_of_pos hc, div_eq_mul_inv, ← one_div]
    exact mul_le_of_le_one_left (by positivity) (h0 _).2
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h1 := hL.dist_le_mul ((σ : ℝ) • x) ((σ : ℝ) • y)
    rw [dist_smul₀, Real.norm_of_nonneg hσ0.le, Real.dist_eq] at h1
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hc, div_le_iff₀ hc]
    push_cast at h1 ⊢
    refine h1.trans (le_of_eq (by field_simp))
  · have hφ := hL.continuous
    have h1 : ∀ x : V, (σ : ℝ) • (σ : ℝ)⁻¹ • x = x := fun x => smul_inv_smul₀ hσ0.ne' x
    rw [gap, gap, integral_scaled hq (by fun_prop), integral_scaled hp (by fun_prop)]
    simp only [h1, integral_div]
    rw [sub_div]
  · have h1 : (σ : ℝ) ≤ r / 10 := by have := NNReal.coe_le_coe.2 h; push_cast at this; exact this
    have h2 : (σ : ℝ) / r ≤ 1 / 10 := by rw [div_le_iff₀ hr0]; linarith
    rw [lt_div_iff₀ hc]; linarith

/-- **l. 8784–8790**: the initial law, the mean and the covariance after the dilation by `1/σ` -/
theorem dilated_laws {σ : ℝ} (hσ : 0 < σ) :
    (scaledGaussian d σ).map (fun x => σ⁻¹ • x) = stdGaussian (E d) ∧
      ∀ p p' : PTwo (E d), (p'.meas = p.meas.map fun x => σ⁻¹ • x) →
        (∫ x, x ∂p'.meas = σ⁻¹ • ∫ x, x ∂p.meas) ∧
        ∀ u v, covarianceBilin p'.meas u v = (σ ^ 2)⁻¹ * covarianceBilin p.meas u v := by
  refine ⟨?_, fun p p' hp => ⟨?_, fun u v => ?_⟩⟩
  · rw [scaledGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    have : ((fun x : E d => σ⁻¹ • x) ∘ fun x => σ • x) = id := funext fun x => inv_smul_smul₀ hσ.ne' x
    rw [this, Measure.map_id]
  · rw [hp, integral_map (by fun_prop) (by fun_prop), integral_smul]
  · have h1 := covarianceBilin_map p.memLp_id (σ⁻¹ • ContinuousLinearMap.id ℝ (E d)) u v
    have h2 : (σ⁻¹ • ContinuousLinearMap.id ℝ (E d)).adjoint = σ⁻¹ • ContinuousLinearMap.id ℝ (E d) := by
      refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
      simp [inner_smul_left, inner_smul_right]
    rw [h2] at h1
    have h3 : ⇑(σ⁻¹ • ContinuousLinearMap.id ℝ (E d)) = fun x => σ⁻¹ • x := by ext x; simp
    rw [h3, ← hp] at h1
    rw [h1]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring

/-- **l. 8815–8822**: the test `min(1,a) φ(·/a)` and its gap -/
theorem aniso_test {φ : V → ℝ} (hφ : IsTest φ) {a : ℝ} (ha : 0 < a) :
    IsTest (fun x => min 1 a * φ (a⁻¹ • x)) ∧
      ∀ q p q' p' : PTwo V, (q'.meas = q.meas.map fun x => a • x) → (p'.meas = p.meas.map fun x => a • x) →
        gap (fun x => min 1 a * φ (a⁻¹ • x)) q' p' = min 1 a * gap φ q p := by
  obtain ⟨α, β, hab, hα, hβ⟩ := hφ
  have hm : 0 < min 1 a := lt_min one_pos ha
  refine ⟨⟨α, β, hab, fun x => ?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩, fun q p q' p' hq hp => ?_⟩
  · rw [abs_mul, abs_of_pos hm]
    exact (mul_le_of_le_one_left (abs_nonneg _) (min_le_left _ _)).trans (hα _)
  · have h1 := hβ.dist_le_mul (a⁻¹ • x) (a⁻¹ • y)
    rw [dist_smul₀, Real.norm_of_nonneg (inv_pos.2 ha).le, Real.dist_eq] at h1
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hm]
    calc min 1 a * |φ (a⁻¹ • x) - φ (a⁻¹ • y)| ≤ a * (β * (a⁻¹ * dist x y)) :=
          mul_le_mul (min_le_right _ _) h1 (abs_nonneg _) ha.le
      _ = _ := by field_simp
  · have hφ := hβ.continuous
    have h1 : ∀ x : V, a⁻¹ • a • x = x := fun x => inv_smul_smul₀ ha.ne' x
    rw [gap, gap, integral_scaled hq (by fun_prop), integral_scaled hp (by fun_prop)]
    simp only [h1, integral_const_mul]
    rw [mul_sub]

/-- **l. 8680–8685**: the linear equation with a restoring force `κ = θ₀ t³¹` and `|f| ≤ F = C t⁴⁸`; then `F/κ = (C/θ₀) t¹⁷` -/
theorem linear_decay {κ F : ℝ} (hκ : 0 < κ) {v f : ℝ → V} (hv : ∀ u ≥ 0, HasDerivWithinAt v (-κ • v u + f u) (Ici u) u)
    (hc : ContinuousOn v (Ici 0)) (hf : ∀ u ≥ 0, ‖f u‖ ≤ F) {u : ℝ} (hu : 0 ≤ u) :
    ‖v u‖ ≤ Real.exp (-κ * u) * ‖v 0‖ + F * ∫ w in (0 : ℝ)..u, Real.exp (-κ * (u - w)) ∧
      ‖v u‖ ≤ Real.exp (-κ * u) * ‖v 0‖ + F / κ := by
  have hF : 0 ≤ F := (norm_nonneg _).trans (hf 0 le_rfl)
  have hI : ∫ w in (0 : ℝ)..u, Real.exp (-κ * (u - w)) = (1 - Real.exp (-κ * u)) / κ := by
    have hd : ∀ w ∈ uIcc 0 u, HasDerivAt (fun w => Real.exp (-κ * (u - w)) / κ) (Real.exp (-κ * (u - w))) w := fun w _ => by
      have h1 : HasDerivAt (fun w => -κ * (u - w)) κ w := by simpa using ((hasDerivAt_id w).const_sub u).const_mul (-κ)
      have h2 := h1.exp.div_const κ
      rwa [mul_div_cancel_right₀ _ hκ.ne'] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
    simp [sub_div]
  have key : ‖Real.exp (κ * u) • v u‖ ≤ ‖v 0‖ + F * (Real.exp (κ * u) - 1) / κ := by
    have hexp : ∀ x, HasDerivAt (fun x => Real.exp (κ * x)) (Real.exp (κ * x) * κ) x := fun x => by
      simpa using ((hasDerivAt_id x).const_mul κ).exp
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := u) (f := fun x => Real.exp (κ * x) • v x)
      (f' := fun x => Real.exp (κ * x) • f x) (B := fun x => ‖v 0‖ + F * (Real.exp (κ * x) - 1) / κ) (B' := fun x => F * Real.exp (κ * x))
      ?_ (fun x hx => ?_) (by simp) (fun x => ?_) (fun x hx => ?_) ⟨hu, le_rfl⟩
    · exact ((by fun_prop : Continuous fun x => Real.exp (κ * x)).continuousOn).smul (hc.mono Icc_subset_Ici_self)
    · have h1 := (hexp x).hasDerivWithinAt (s := Ici x) |>.smul (hv x hx.1)
      refine h1.congr_deriv ?_
      rw [smul_add, smul_smul, add_right_comm, ← add_smul]
      simp
    · have h1 := ((((hexp x).sub_const 1).const_mul F).div_const κ).const_add ‖v 0‖
      refine h1.congr_deriv ?_
      field_simp
    · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
      exact mul_le_mul_of_nonneg_right (hf x hx.1) (Real.exp_pos _).le
  have h1 : ‖v u‖ ≤ Real.exp (-κ * u) * ‖v 0‖ + F * ((1 - Real.exp (-κ * u)) / κ) := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at key
    have h2 : Real.exp (-κ * u) * Real.exp (κ * u) = 1 := by rw [← Real.exp_add]; simp
    have h3 := mul_le_mul_of_nonneg_left key (Real.exp_pos (-κ * u)).le
    rw [← mul_assoc, h2, one_mul] at h3
    refine h3.trans_eq ?_
    calc _ = Real.exp (-κ * u) * ‖v 0‖ + F * (Real.exp (-κ * u) * Real.exp (κ * u) - Real.exp (-κ * u)) / κ := by ring
      _ = _ := by rw [h2]; ring
  refine ⟨by rw [hI]; exact h1, h1.trans ?_⟩
  rw [div_eq_mul_inv F, div_eq_mul_inv]
  gcongr
  exact mul_le_of_le_one_left (inv_pos.2 hκ).le (by linarith [Real.exp_pos (-κ * u)])

/-- **l. 8870**: `p ∈ 𝒲_ε(p)`, so `m_φ(p) ≥ 0` -/
theorem max_gap_nonneg (ε : Coeff) (p : PTwo V) :
    p ∈ stationaryAbove ε p ∧ ∀ (φ : V → ℝ) (μ : ℝ), IsGreatest ((fun s => gap φ s p) '' stationaryAbove ε p) μ → 0 ≤ μ := by
  have h := (⟨fun _ _ => sub_self _, le_rfl⟩ : p ∈ stationaryAbove ε p)
  refine ⟨h, fun φ μ hμ => ?_⟩
  have := hμ.2 ⟨p, h, rfl⟩
  simpa [gap] using this

end SGF.StartText
