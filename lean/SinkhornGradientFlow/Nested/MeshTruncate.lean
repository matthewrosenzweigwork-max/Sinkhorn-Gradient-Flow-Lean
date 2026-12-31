module
public import SinkhornGradientFlow.Nested.MeshAlong

/-! # N218: the transforms, the distances and the elementary inequalities

Manuscript, l. 10117-10138 and 10177-10185. The two transforms are identities for all parameters. The distances use that the ball of
radius `τ - 2 r_a` about `α² z` lies in the box `[-R,R]^d`. -/

public section
open MeasureTheory Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.MeshText
variable {d N : ℕ}

/-- the shift of the Gaussian density -/
theorem g_sub (y z : E d) : g (y - z) = Real.exp (-‖y‖ ^ 2 / 2) * (g z * Real.exp ⟪y, z⟫) := by
  have h : g (y - z) = (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖y - z‖ ^ 2 / 2) := rfl
  have h' : g z = (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2) := rfl
  have e : -‖y - z‖ ^ 2 / 2 = -‖y‖ ^ 2 / 2 + (-‖z‖ ^ 2 / 2 + ⟪y, z⟫) := by rw [norm_sub_sq_real]; ring
  rw [h, h', e, Real.exp_add, Real.exp_add]; ring

/-- the two transforms, for all parameters -/
theorem transforms_eq (D : Par d N) (ϑ : E d → ℝ) (e a α : ℝ) (v : E d → ℝ) (X : Fin N × D.𝓛 → E d) (f : E d → ℝ) (z : E d) :
    Real.exp (-‖α • z‖ ^ 2 / 2) * D.GD e a α v X z = D.ρR e a α v X (α • z) ∧ Real.exp (-‖α • z‖ ^ 2 / 2) * D.FD ϑ e a α v X f z =
      ∫ w, g (w - α • z) * D.cX ϑ e a α v X f w * (D.ρ e a α v X (α • w) / D.ρR e a α v X (α • w)) := by
  constructor
  · rw [Par.GD, Par.ρR, Par.SR, Par.SR, ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [g_sub]; ring
  · rw [Par.FD, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    have h : g (w - α • z) = g (α • z - w) := by
      have h1 : ∀ x : E d, g x = (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) := fun x => rfl
      rw [h1, h1, norm_sub_rev]
    simp only [h, g_sub, Par.βd]; ring

/-- **l. 10117–10124** -/
theorem transforms {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) {v : E d → ℝ} (hv : IsBandLimitedFactor v) :
    Along (D.KK k) lam fun e a α => ∀ X, D.IsMotion e a X → ∀ f, D.IsInverse χ e a α v X f → ∀ z,
      Real.exp (-‖α • z‖ ^ 2 / 2) * D.GD e a α v X z = D.ρR e a α v X (α • z) ∧ Real.exp (-‖α • z‖ ^ 2 / 2) * D.FD ϑ e a α v X f z =
        ∫ w, g (w - α • z) * D.cX ϑ e a α v X f w * (D.ρ e a α v X (α • w) / D.ρR e a α v X (α • w)) :=
  ⟨1, one_pos, fun e α _ _ _ _ _ X _ f _ z => transforms_eq D ϑ e _ α v X f z⟩

theorem abs_apply_le_norm (x : E d) (i : Fin d) : |x i| ≤ ‖x‖ := by simpa using EuclideanSpace.norm_eq x ▸ PiLp.norm_apply_le x i

/-- **l. 10127–10138**: the distances, with `τ = (1-α²)R` and `h = w - αz` -/
theorem truncation_geometry {D : Par d N} (hD : D.OK) {lam e a α : ℝ} (he : 0 < e) (ha : 0 < a) (hα : 0 < α) (hα1 : α < 1) (h : 1 - α ^ 2 = e * lam * α)
    (hr : 2 * D.r a ≤ (1 - α ^ 2) * D.R e a) {z : E d} (hz : z ∈ D.box e a) : (1 - α ^ 2) * D.R e a = lam * α * D.B₀ / a ∧ (∀ i, (1 - α ^ 2) * D.R e a - 2 * D.r a ≤ D.R e a - |α ^ 2 * z i|) ∧
      ∀ w : E d, Metric.infDist (α • w) (D.Q e a) ≤ max (α * ‖w - α • z‖ - (1 - α ^ 2) * D.R e a + 2 * D.r a) 0 ∧
        ∀ i, (1 - α ^ 2) * D.R e a - 2 * D.r a - α * ‖w - α • z‖ ≤ D.R e a - |α * w i| := by
  have hr0 := Par.r_pos (D := D) a
  have hα2 : α ^ 2 ≤ 1 := pow_le_one₀ hα.le hα1.le
  have h1 : ∀ i, |α ^ 2 * z i| ≤ α ^ 2 * D.R e a + 2 * D.r a := fun i => by
    rw [abs_mul, abs_of_nonneg (sq_nonneg α)]
    calc _ ≤ α ^ 2 * (D.R e a + 2 * D.r a) := by gcongr; exact hz i
      _ ≤ _ := by nlinarith
  refine ⟨by rw [h, Par.R]; field_simp, fun i => by linarith [h1 i], fun w => ?_⟩
  set τ := (1 - α ^ 2) * D.R e a with hτ
  have hball : ∀ x : E d, ‖x - α ^ 2 • z‖ ≤ τ - 2 * D.r a → x ∈ D.Q e a := fun x hx i => by
    have h2 := (abs_apply_le_norm (x - α ^ 2 • z) i).trans hx
    have h3 : x i = (x - α ^ 2 • z) i + α ^ 2 * z i := by simp
    rw [h3]
    refine (abs_add_le _ _).trans ?_
    linarith [h1 i]
  have e1 : α • w - α ^ 2 • z = α • (w - α • z) := by rw [smul_sub, smul_smul, sq]
  have e2 : ‖α • w - α ^ 2 • z‖ = α * ‖w - α • z‖ := by rw [e1, norm_smul, Real.norm_of_nonneg hα.le]
  constructor
  · rcases le_or_gt (α * ‖w - α • z‖) (τ - 2 * D.r a) with h2 | h2
    · rw [Metric.infDist_zero_of_mem (hball _ (e2.trans_le h2))]; exact le_max_right _ _
    · have h3 : 0 ≤ τ - 2 * D.r a := by linarith
      have h4 : 0 < α * ‖w - α • z‖ := h3.trans_lt h2
      set θ := (τ - 2 * D.r a) / (α * ‖w - α • z‖) with hθ
      have hθ0 : 0 ≤ θ := by positivity
      have hθ1 : θ ≤ 1 := (div_le_one h4).2 h2.le
      have h5 : α ^ 2 • z + θ • (α • w - α ^ 2 • z) ∈ D.Q e a := hball _ (by
        rw [add_sub_cancel_left, norm_smul, e2, Real.norm_of_nonneg hθ0, hθ, div_mul_cancel₀ _ h4.ne'])
      refine (Metric.infDist_le_dist_of_mem h5).trans (le_max_of_le_left ?_)
      have e3 : α • w - (α ^ 2 • z + θ • (α • w - α ^ 2 • z)) = (1 - θ) • (α • w - α ^ 2 • z) := by rw [sub_smul, one_smul]; abel
      rw [dist_eq_norm, e3, norm_smul, e2, Real.norm_of_nonneg (by linarith), sub_mul, one_mul, hθ, div_mul_cancel₀ _ h4.ne']
      linarith
  · intro i
    have h2 := (abs_apply_le_norm (α • w - α ^ 2 • z) i).trans_eq e2
    have h3 : α * w i = (α • w - α ^ 2 • z) i + α ^ 2 * z i := by simp
    rw [h3]
    have h4 := abs_add_le ((α • w - α ^ 2 • z) i) (α ^ 2 * z i)
    linarith [h1 i]

/-- **l. 10177–10185**: the elementary inequalities for `|h| ≥ τ/2`; `x` is the distance to the box -/
theorem exterior_inequalities {τ h x s r : ℝ} (hτ : 0 < τ) (hh : τ / 2 ≤ h) (hs : 0 ≤ s) (hr : 0 ≤ r) (h1 : 2 * r + s ≤ τ / 4) (hx0 : 0 ≤ x)
    (hx : x ≤ max (h - τ + 2 * r) 0) : x + s ≤ h - τ / 4 ∧ -h ^ 2 + (x + s) ^ 2 ≤ -(τ * h / 2) + τ ^ 2 / 16 ∧
      -(τ * h / 2) + τ ^ 2 / 16 ≤ -(3 / 8 * τ * h) ∧ (1 ≤ τ → τ ^ 2 / 4 + h / 2 ≤ τ * h) := by
  have h2 : x + s ≤ h - τ / 4 := by
    rcases le_max_iff.1 hx with h3 | h3 <;> linarith
  have h3 : (x + s) ^ 2 ≤ (h - τ / 4) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
  exact ⟨h2, by nlinarith, by nlinarith, fun h4 => by nlinarith⟩
end SGF.MeshText
