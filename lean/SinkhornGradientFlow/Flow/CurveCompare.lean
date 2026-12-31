module
public import SinkhornGradientFlow.Flow.Characteristic
import SinkhornGradientFlow.Flow.PointOneSided
import SinkhornGradientFlow.Flow.Wellposed
import SinkhornGradientFlow.Flow.CrossRow

/-! # A characteristic curve and an approximate solution, in `L²` and at each label, l. 18400–18430

The time is scaled: `X (ε s)` is compared with `R (s - A)` for `0 ≤ s ≤ T`, and the residual is at most `ρ e^{l s}`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m l ρ A T : ℝ} {ε : Coeff} {p : PTwo V} {X : ℝ → Lp V 2 P}

theorem hasDerivWithinAt_comp_mul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {f' : E} {c s : ℝ} {S : Set ℝ} (hc : 0 ≤ c)
    (h : HasDerivWithinAt f f' S (c * s)) {S' : Set ℝ} (hS : ∀ u ∈ S', c * u ∈ S) : HasDerivWithinAt (fun u => f (c * u)) (c • f') S' s := by
  have h1 : HasDerivWithinAt (fun u : ℝ => c * u) c S' s := by simpa using ((hasDerivAt_id s).const_mul c).hasDerivWithinAt
  exact h.scomp s h1 hS

/-- the comparison in `L²` -/
theorem IsCharacteristicCurve.norm_sub_approx_le (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hX : IsCharacteristicCurve (fun _ => ε) p X)
    {R R' : ℝ → Lp V 2 P} (hR : ∀ s, HasDerivAt R (R' s) s) (hl : m⁻¹ ≤ l) (hρ : 0 ≤ ρ) (h0 : X 0 = R (-A))
    (hres : ∀ s ∈ Icc 0 T, ‖ε.1 • drift ε p (R (s - A)) - R' (s - A)‖ ≤ ρ * Real.exp (l * s)) :
    ∀ s ∈ Icc 0 T, ‖X (ε.1 * s) - R (s - A)‖ ≤ Real.exp (l * s) * (ρ * s) := by
  have hε := ε.2
  have dX : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s => X (ε.1 * s)) (ε.1 • drift ε p (X (ε.1 * s))) (Ici 0) s := fun s hs =>
    hasDerivWithinAt_comp_mul_left hε.le (hX.hasDerivWithinAt continuous_const (mul_nonneg hε.le hs)) fun u hu => mul_nonneg hε.le hu
  have dR : ∀ s, HasDerivAt (fun s => R (s - A)) (R' (s - A)) s := fun s => (hR (s - A)).comp_sub_const s A
  have key := norm_le_of_exp_residual (X := fun s => X (ε.1 * s) - R (s - A)) (X' := fun s => ε.1 • drift ε p (X (ε.1 * s)) - R' (s - A)) (l := l) (T := T) hρ
    (fun s hs => (((dX s hs.1).continuousWithinAt).mono Icc_subset_Ici_self).sub (dR s).continuousAt.continuousWithinAt)
    (fun s hs => ((dX s hs.1).mono (Ici_subset_Ici.2 hs.1)).sub (dR s).hasDerivWithinAt) fun s hs => ?_
  · intro s hs
    have := key s hs
    simp only [mul_zero, zero_sub, h0, sub_self, norm_zero, zero_add] at this
    exact this
  · have h1 := inner_sub_drift_sub_le ε hm hp (X (ε.1 * s)) (R (s - A))
    have h2 := hres s ⟨hs.1, hs.2.le⟩
    have e : ε.1 • drift ε p (X (ε.1 * s)) - R' (s - A) = ε.1 • (drift ε p (X (ε.1 * s)) - drift ε p (R (s - A))) + (ε.1 • drift ε p (R (s - A)) - R' (s - A)) := by
      rw [smul_sub]; abel
    rw [e, inner_add_right, inner_smul_right]
    have h3 := (real_inner_le_norm (X (ε.1 * s) - R (s - A)) (ε.1 • drift ε p (R (s - A)) - R' (s - A))).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    have h4 : ε.1 * ((m * ε.1)⁻¹ * ‖X (ε.1 * s) - R (s - A)‖ ^ 2) = m⁻¹ * ‖X (ε.1 * s) - R (s - A)‖ ^ 2 := by field_simp
    have h5 := mul_le_mul_of_nonneg_left h1 hε.le
    have h6 := mul_le_mul_of_nonneg_right hl (sq_nonneg ‖X (ε.1 * s) - R (s - A)‖)
    linarith

/-- the comparison at each label: only the velocity at the position of the approximate solution enters the residual -/
theorem IsCharacteristicCurve.ae_norm_sub_approx_le (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hX : IsCharacteristicCurve (fun _ => ε) p X)
    {r r' : Ω → ℝ → V} (hr : ∀ w s, HasDerivAt (r w) (r' w s) s) (hl : m⁻¹ ≤ l) (hρ : 0 ≤ ρ) (hT : 0 ≤ T) (h0 : X 0 =ᵐ[P] fun w => r w (-A))
    (hres : ∀ s ∈ Icc 0 T, ∀ w, ‖ε.1 • velocity ε (lawOf (X (ε.1 * s))) p (r w (s - A)) - r' w (s - A)‖ ≤ ρ * Real.exp (l * s)) :
    ∀ s ∈ Icc 0 T, ∀ᵐ w ∂P, ‖X (ε.1 * s) w - r w (s - A)‖ ≤ Real.exp (l * s) * (ρ * s) := by
  have hε := ε.2
  have hg : HasGaussianMoment p.meas := hp.hasGaussianMoment hm
  obtain ⟨Y, y1, y2, y3⟩ := hX.exists_isPath_version continuous_const hg (ε.1 * T)
  intro s hs
  have hεs : ∀ s ∈ Icc 0 T, ε.1 * s ∈ Icc 0 (ε.1 * T) := fun s hs => ⟨mul_nonneg hε.le hs.1, mul_le_mul_of_nonneg_left hs.2 hε.le⟩
  filter_upwards [y1 _ (hεs s hs), y3, h0] with w w1 w2 w3
  rw [w1]
  have dY : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun s => Y w (ε.1 * s)) (ε.1 • velocity ε (lawOf (X (ε.1 * s))) p (Y w (ε.1 * s))) (Icc 0 T) s := fun s hs => by
    have := w2.hasDerivWithinAt (hX.continuous_curveField continuous_const hg) (hεs s hs)
    rw [curveField_of_nonneg _ _ _ (hεs s hs).1] at this
    exact hasDerivWithinAt_comp_mul_left hε.le this hεs
  have dr : ∀ s, HasDerivAt (fun s => r w (s - A)) (r' w (s - A)) s := fun s => (hr w (s - A)).comp_sub_const s A
  have key := norm_le_of_exp_residual (X := fun s => Y w (ε.1 * s) - r w (s - A))
    (X' := fun s => ε.1 • velocity ε (lawOf (X (ε.1 * s))) p (Y w (ε.1 * s)) - r' w (s - A)) (l := l) (T := T) hρ
    (fun s hs => (dY s hs).continuousWithinAt.sub (dr s).continuousAt.continuousWithinAt)
    (fun s hs => ((dY s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)).sub (dr s).hasDerivWithinAt) (fun s hs => ?_) s hs
  · simp only [mul_zero, zero_sub, y2, w3, sub_self, norm_zero, zero_add] at key
    exact key
  · set v := velocity ε (lawOf (X (ε.1 * s))) p with hv
    have h1 : ⟪Y w (ε.1 * s) - r w (s - A), v (Y w (ε.1 * s)) - v (r w (s - A))⟫ ≤ _ := inner_velocity_sub_le ε hm hp (Y w (ε.1 * s)) (r w (s - A))
    have h2 : ‖ε.1 • v (r w (s - A)) - r' w (s - A)‖ ≤ _ := hres s ⟨hs.1, hs.2.le⟩ w
    have e : ε.1 • v (Y w (ε.1 * s)) - r' w (s - A) = ε.1 • (v (Y w (ε.1 * s)) - v (r w (s - A))) + (ε.1 • v (r w (s - A)) - r' w (s - A)) := by
      rw [smul_sub]; abel
    rw [e, inner_add_right, inner_smul_right]
    have h3 := (real_inner_le_norm (Y w (ε.1 * s) - r w (s - A)) (ε.1 • v (r w (s - A)) - r' w (s - A))).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    have h4 : ε.1 * ((m * ε.1)⁻¹ * ‖Y w (ε.1 * s) - r w (s - A)‖ ^ 2) = m⁻¹ * ‖Y w (ε.1 * s) - r w (s - A)‖ ^ 2 := by field_simp
    have h5 := mul_le_mul_of_nonneg_left h1 hε.le
    have h6 := mul_le_mul_of_nonneg_right hl (sq_nonneg ‖Y w (ε.1 * s) - r w (s - A)‖)
    linarith

end SGF
