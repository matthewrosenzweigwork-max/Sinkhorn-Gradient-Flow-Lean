module
public import SinkhornGradientFlow.Defs.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import SinkhornGradientFlow.Background.InwardZero
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Critical points of the logarithm of the quotient near the sites

Shared by the arrays of Section 5.4 (manuscript, "Critical points", l. 6600-6640) and of Section 8.2: a uniform bound on the Hessian of `h = F/G - 1` and a
small gradient at the site give an inward field on the sphere, and Brouwer's theorem places all moved sites at critical points together. -/

public section
open Filter Topology Set SGF
open scoped InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.Cut
variable {d : ℕ}

/-- the first two derivatives of `log (1 + h)` where `1 + h > 0`, in the direction `v` -/
theorem fderiv_two_eq {h : E d → ℝ} {z : E d} (hh : ContDiffAt ℝ 2 h z) (hz : 0 < 1 + h z) (v : E d) :
    HasFDerivAt (fun z => Real.log (1 + h z)) ((1 + h z)⁻¹ • fderiv ℝ h z) z ∧ ContDiffAt ℝ 2 (fun z => Real.log (1 + h z)) z ∧
      iteratedFDeriv ℝ 2 (fun z => Real.log (1 + h z)) z ![v, v] = (1 + h z)⁻¹ * iteratedFDeriv ℝ 2 h z ![v, v] - ((1 + h z)⁻¹ * fderiv ℝ h z v) ^ 2 := by
  have hd {w : E d} (h1 : ContDiffAt ℝ 2 h w) (h2 : 0 < 1 + h w) : HasFDerivAt (fun z => Real.log (1 + h z)) ((1 + h w)⁻¹ • fderiv ℝ h w) w :=
    ((h1.differentiableAt (by norm_num)).hasFDerivAt.const_add 1).log h2.ne'
  have hL : ContDiffAt ℝ 2 (fun z => Real.log (1 + h z)) z := (contDiffAt_const.add hh).log hz.ne'
  refine ⟨hd hh hz, hL, ?_⟩
  have hdd {f : E d → ℝ} (hf : ContDiffAt ℝ 2 f z) : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have e {f : E d → ℝ} (hf : ContDiffAt ℝ 2 f z) : iteratedFDeriv ℝ 2 f z ![v, v] = fderiv ℝ (fun w => fderiv ℝ f w v) z v := by
    rw [iteratedFDeriv_two_apply, fderiv_clm_apply (hdd hf) (differentiableAt_const v)]; simp
  have ev : (fun w => fderiv ℝ (fun z => Real.log (1 + h z)) w v) =ᶠ[𝓝 z] fun w => (1 + h w)⁻¹ * fderiv ℝ h w v := by
    filter_upwards [hh.eventually (by simp), (continuousAt_const.add hh.continuousAt).eventually (lt_mem_nhds hz)] with w h1 h2
    rw [(hd h1 h2).fderiv]; simp
  have h1 : HasFDerivAt (fun w => (1 + h w)⁻¹) (-((1 + h z) ^ 2)⁻¹ • fderiv ℝ h z) z :=
    (hasDerivAt_inv hz.ne').comp_hasFDerivAt z ((hh.differentiableAt (by norm_num)).hasFDerivAt.const_add 1)
  have h2 : DifferentiableAt ℝ (fun w => fderiv ℝ h w v) z := (hdd hh).clm_apply (differentiableAt_const v)
  rw [e hL, e hh, ev.fderiv_eq, (h1.fun_mul h2.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [mul_pow, inv_pow]; ring

/-- the radial derivative on the sphere, from the bound on the Hessian along the radius -/
theorem radial_deriv_le {L : E d → ℝ} {z₀ z : E d} {ϱ B : ℝ} (hϱ : 0 < ϱ) (hL : ∀ w ∈ Metric.closedBall z₀ ϱ, ContDiffAt ℝ 2 L w)
    (hH : ∀ w ∈ Metric.closedBall z₀ ϱ, ∀ v, iteratedFDeriv ℝ 2 L w ![v, v] ≤ -B * ‖v‖ ^ 2) (hz : ‖z - z₀‖ = ϱ) :
    fderiv ℝ L z (z - z₀) ≤ fderiv ℝ L z₀ (z - z₀) - B * ϱ ^ 2 := by
  obtain ⟨v, hv⟩ : ∃ v, v = z - z₀ := ⟨_, rfl⟩
  rw [← hv] at hz ⊢
  have mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : z₀ + t • v ∈ Metric.closedBall z₀ ϱ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hz, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left hϱ.le ht.2
  have hD {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt (fun t : ℝ => fderiv ℝ L (z₀ + t • v) v) (iteratedFDeriv ℝ 2 L (z₀ + t • v) ![v, v]) t := by
    have h1 : HasFDerivAt (fderiv ℝ L) (fderiv ℝ (fderiv ℝ L) (z₀ + t • v)) (z₀ + t • v) :=
      (((hL _ (mem ht)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => z₀ + t • v) v t := (((hasDerivAt_id' t).smul_const v).const_add z₀).congr_deriv (one_smul ℝ v)
    have h3 : HasDerivAt (fun t : ℝ => fderiv ℝ L (z₀ + t • v)) (fderiv ℝ (fderiv ℝ L) (z₀ + t • v) v) t := HasFDerivAt.comp_hasDerivAt t h1 h2
    exact (h3.clm_apply (hasDerivAt_const t v)).congr_deriv (by rw [iteratedFDeriv_two_apply]; simp)
  have h1 := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc (0 : ℝ) 1) (f := fun t : ℝ => fderiv ℝ L (z₀ + t • v) v) (C := -B * ‖v‖ ^ 2)
    (fun t ht => (hD ht).continuousAt.continuousWithinAt) (fun t ht => (hD (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hD (interior_subset ht)).deriv]; exact hH _ (mem (interior_subset ht)) v) 0 (by simp) 1 (by simp) zero_le_one
  simp only [one_smul, zero_smul, add_zero, sub_zero, mul_one, hz] at h1
  rw [hv, add_sub_cancel, ← hv] at h1
  linarith

/-- from the Hessian of `h` to the logarithm: with Hessian at most `-c l`, `|h| ≤ 1/2` and a small gradient at `z₀` -/
theorem log_concave_near {h : E d → ℝ} {z₀ : E d} {ϱ c l η : ℝ} (hh : ContDiff ℝ 2 h) (hϱ : 0 < ϱ) (hl : 0 < l) (hc : 0 < c) (hsmall : ∀ z ∈ Metric.closedBall z₀ ϱ, |h z| ≤ 1 / 2)
    (hgrad : ‖gradient h z₀‖ ≤ η * (l * ϱ ^ 2)) (hη0 : 0 ≤ η) (hη : 8 * η * ϱ < c)
    (hhess : ∀ z ∈ Metric.closedBall z₀ ϱ, ∀ v, iteratedFDeriv ℝ 2 h z ![v, v] ≤ -(c * l) * ‖v‖ ^ 2) :
    ‖gradient (fun z => Real.log (1 + h z)) z₀‖ ≤ 2 * η * (l * ϱ ^ 2) ∧
      (∀ z ∈ Metric.closedBall z₀ ϱ, ∀ v, iteratedFDeriv ℝ 2 (fun z => Real.log (1 + h z)) z ![v, v] ≤ -(c / 2 * l) * ‖v‖ ^ 2) ∧
      ∀ z, ‖z - z₀‖ = ϱ → ⟪gradient (fun z => Real.log (1 + h z)) z, z - z₀⟫ < 0 := by
  have hpos {z : E d} (hz : z ∈ Metric.closedBall z₀ ϱ) : 1 / 2 ≤ 1 + h z ∧ 1 + h z ≤ 2 := by
    have := abs_le.1 (hsmall z hz); constructor <;> linarith [this.1, this.2]
  have key {z : E d} (hz : z ∈ Metric.closedBall z₀ ϱ) (v : E d) := fderiv_two_eq hh.contDiffAt (by linarith [(hpos hz).1] : 0 < 1 + h z) v
  have inner_grad (f : E d → ℝ) (z v : E d) : ⟪gradient f z, v⟫ = fderiv ℝ f z v := InnerProductSpace.toDual_symm_apply
  have h0 : z₀ ∈ Metric.closedBall z₀ ϱ := Metric.mem_closedBall_self hϱ.le
  have H1 : ‖gradient (fun z => Real.log (1 + h z)) z₀‖ ≤ 2 * η * (l * ϱ ^ 2) := by
    have e : gradient (fun z => Real.log (1 + h z)) z₀ = (1 + h z₀)⁻¹ • gradient h z₀ := by
      rw [gradient, (key h0 0).1.fderiv, map_smul]; rfl
    have h1 : (1 + h z₀)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith [(hpos h0).1]) two_pos]; linarith [(hpos h0).1]
    rw [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (by linarith [(hpos h0).1])), mul_assoc]
    exact mul_le_mul h1 hgrad (norm_nonneg _) two_pos.le
  have H2 : ∀ z ∈ Metric.closedBall z₀ ϱ, ∀ v, iteratedFDeriv ℝ 2 (fun z => Real.log (1 + h z)) z ![v, v] ≤ -(c / 2 * l) * ‖v‖ ^ 2 := by
    intro z hz v
    have hp : 0 < 1 + h z := by linarith [(hpos hz).1]
    rw [(key hz v).2.2]
    have h1 := mul_le_mul_of_nonneg_left (hhess z hz v) (inv_nonneg.2 hp.le)
    have h2 : 1 / 2 ≤ (1 + h z)⁻¹ := by rw [one_div]; exact inv_anti₀ hp (hpos hz).2
    have h3 : 1 / 2 * (c * l * ‖v‖ ^ 2) ≤ (1 + h z)⁻¹ * (c * l * ‖v‖ ^ 2) := by gcongr
    linarith [sq_nonneg ((1 + h z)⁻¹ * fderiv ℝ h z v)]
  have _ := hη0 -- not needed: it follows from `hgrad`
  refine ⟨H1, H2, fun z hz => ?_⟩
  have h1 := radial_deriv_le hϱ (fun w hw => (key hw 0).2.1) H2 hz
  have h2 : fderiv ℝ (fun z => Real.log (1 + h z)) z₀ (z - z₀) ≤ 2 * η * (l * ϱ ^ 2) * ϱ := by
    rw [← inner_grad]
    refine (real_inner_le_norm _ _).trans ?_
    rw [hz]
    exact mul_le_mul_of_nonneg_right H1 hϱ.le
  rw [inner_grad]
  have h4 : 0 < l * ϱ ^ 2 := by positivity
  have h5 : 0 < l * ϱ ^ 2 * (c - 8 * η * ϱ) := mul_pos h4 (by linarith)
  have h6 : 0 < l * ϱ ^ 2 * c := mul_pos h4 hc
  linarith

/-- a continuous field on a product of balls that points inward has a common zero (form with a finite set of moved sites) -/
theorem exists_common_zero {ι : Type} (F : Finset ι) {r : ℝ} (hr : 0 < r) {v : (ι → E d) → ι → E d}
    (hv : ContinuousOn v {X | (∀ j, ‖X j‖ ≤ r) ∧ ∀ j ∉ F, X j = 0}) (h : ∀ X, (∀ j, ‖X j‖ ≤ r) → (∀ j ∉ F, X j = 0) → ∀ j ∈ F, ‖X j‖ = r → ⟪v X j, X j⟫ < 0) :
    ∃ X, (∀ j, ‖X j‖ ≤ r) ∧ (∀ j ∉ F, X j = 0) ∧ ∀ j ∈ F, v X j = 0 := by
  classical
  let ext (X : F → E d) (j : ι) : E d := if hj : j ∈ F then X ⟨j, hj⟩ else 0
  have e1 (X : F → E d) (j : F) : ext X j = X j := by simp [ext]
  have e2 (X : F → E d) : ∀ j ∉ F, ext X j = 0 := fun j hj => by simp [ext, hj]
  have e3 {X : F → E d} (hX : ∀ j, ‖X j‖ ≤ r) (j : ι) : ‖ext X j‖ ≤ r := by
    by_cases hj : j ∈ F
    · exact (congrArg norm (e1 X ⟨j, hj⟩)).trans_le (hX _)
    · rw [e2 X j hj, norm_zero]; exact hr.le
  have ce : Continuous ext := by
    refine continuous_pi fun j => ?_
    by_cases hj : j ∈ F
    · simp only [ext, dite_eq_left hj]; exact continuous_apply _
    · simp only [ext, dite_eq_right hj]; exact continuous_const
  obtain ⟨X, hX, h0⟩ := exists_zero_of_inward (S := F) (v := fun X j => v (ext X) j) hr
    (continuousOn_pi.2 fun j => (continuous_apply (j : ι)).comp_continuousOn (hv.comp ce.continuousOn fun X hX => ⟨e3 hX, e2 X⟩))
    fun X hX j hj => by
      have := h (ext X) (e3 hX) (e2 X) j j.2 (by rw [e1]; exact hj)
      rwa [e1] at this
  exact ⟨ext X, e3 hX, e2 X, fun j hj => congrFun h0 ⟨j, hj⟩⟩

end SGF.Cut
