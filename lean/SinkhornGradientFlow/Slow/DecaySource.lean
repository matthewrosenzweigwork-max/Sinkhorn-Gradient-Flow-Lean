module

public import SinkhornGradientFlow.Slow.SiteSystem
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import SinkhornGradientFlow.Slow.RhoCurve
import SinkhornGradientFlow.Slow.Force
import SinkhornGradientFlow.Slow.ZeroMean
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Proposition C.11: decay of the linearized field with a source (l. 18262–18284, 18300–18311) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText.Data

/-- a function given by the integral of a continuous function on `[0,T]` is differentiable there -/
theorem hasDerivWithinAt_of_integral_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {h g : ℝ → V} {T : ℝ} (hT : 0 ≤ T)
    (hg : ContinuousOn g (Icc 0 T)) (he : ∀ u ∈ Icc 0 T, h u = h 0 + ∫ v in (0 : ℝ)..u, g v) {u : ℝ} (hu : u ∈ Icc 0 T) : HasDerivWithinAt h (g u) (Icc 0 T) u := by
  set b : ℝ → V := fun v => g (projIcc 0 T hT v) with hb
  have cb : Continuous b := hg.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun v => (projIcc 0 T hT v).2
  have eb : ∀ v ∈ Icc 0 T, b v = g v := fun v hv => by simp only [hb, projIcc_of_mem hT hv]
  have d : HasDerivAt (fun u => h 0 + ∫ v in (0 : ℝ)..u, b v) (b u) u := (cb.integral_hasStrictDerivAt 0 u).hasDerivAt.const_add _
  rw [eb u hu] at d
  refine d.hasDerivWithinAt.congr_of_mem (fun v hv => ?_) hu
  rw [he v hv]
  refine congrArg _ (intervalIntegral.integral_congr fun r hr => ?_)
  rw [uIcc_of_le hv.1] at hr
  exact (eb r ⟨hr.1, hr.2.trans hv.2⟩).symm

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'} {s : D.Selection} {cs : ℝ} (hcs : IsGramBound s cs)

include hcs in
/-- decay for the means over the site pairs and for one label, with a source of size `ε` -/
theorem decay_source : ∃ C : ℝ, 0 ≤ C ∧ ∀ (T B ε : ℝ) (h q : ℝ → (Fin D.S.n × Fin D.S'.n) → ℝ) (j : Fin D.S.n × Fin D.S'.n) (x p : ℝ → ℝ), 0 ≤ T → 0 ≤ ε →
    (∀ u ∈ Icc 0 T, HasDerivWithinAt h (-D.kappa • h u - siteA s (h u) + q u) (Icc 0 T) u) → (∀ u ∈ Icc 0 T, ‖q u‖ ≤ ε) → ‖h 0‖ ≤ B →
    (∀ u ∈ Icc 0 T, HasDerivWithinAt x (-D.kappa * x u - siteA s (h u) j + p u) (Icc 0 T) u) → (∀ u ∈ Icc 0 T, |p u| ≤ ε) → |x 0| ≤ B →
      |x T| ≤ C * (1 + T) * Real.exp (-D.kappa * T) * B + C * (1 + T) ^ 2 * ε := by
  obtain ⟨C, C0, hC⟩ := site_decay hcs
  have k0 := D.kappa_pos
  refine ⟨C + 2, by positivity, fun T B ε h q j x p hT hε dh hq h0 dx hp x0 => ?_⟩
  have B0 : 0 ≤ B := (abs_nonneg _).trans x0
  set E := Real.exp (D.kappa * T) with hE
  have E0 : 0 < E := Real.exp_pos _
  have de : ∀ u S, HasDerivWithinAt (fun u => Real.exp (D.kappa * u)) (D.kappa * Real.exp (D.kappa * u)) S u := fun u S => by
    have := ((hasDerivAt_id u).const_mul D.kappa).exp
    exact (this.congr_deriv (by simp only [id, mul_one]; ring)).hasDerivWithinAt
  have le : ∀ u ∈ Icc 0 T, Real.exp (D.kappa * u) ≤ E := fun u hu => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hu.2 k0.le)
  have inv : Real.exp (-D.kappa * T) * E = 1 := by rw [hE, ← Real.exp_add]; simp
  -- the means
  have h1 := hC T B (E * ε) (fun u => Real.exp (D.kappa * u) • h u) (fun u => Real.exp (D.kappa * u) • q u) hT (by positivity) (fun u hu => by
    refine ((de u _).fun_smul (dh u hu)).congr_deriv ?_
    rw [map_smul]
    module) (fun u hu => by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul (le u hu) (hq u hu) (norm_nonneg _) E0.le) (by simpa using h0)
  rw [norm_smul, Real.norm_of_nonneg E0.le] at h1
  have h2 : ‖h T‖ ≤ C * (1 + T) * Real.exp (-D.kappa * T) * B + C * (1 + T) ^ 2 * ε := by
    calc ‖h T‖ = Real.exp (-D.kappa * T) * (E * ‖h T‖) := by rw [← mul_assoc, inv, one_mul]
      _ ≤ Real.exp (-D.kappa * T) * (C * (1 + T) * B + C * (1 + T) ^ 2 * (E * ε)) := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
      _ = C * (1 + T) * Real.exp (-D.kappa * T) * B + C * (1 + T) ^ 2 * ε * (Real.exp (-D.kappa * T) * E) := by ring
      _ = _ := by rw [inv, mul_one]
  -- the rest at the label
  have dj : ∀ u ∈ Icc 0 T, HasDerivWithinAt (fun u => h u j) (-D.kappa * h u j - siteA s (h u) j + q u j) (Icc 0 T) u := fun u hu => hasDerivWithinAt_pi.1 (dh u hu) j
  have dz : ∀ u ∈ Icc 0 T, HasDerivWithinAt (fun u => Real.exp (D.kappa * u) * (x u - h u j)) (Real.exp (D.kappa * u) * (p u - q u j)) (Icc 0 T) u := fun u hu =>
    ((de u _).fun_mul ((dx u hu).fun_sub (dj u hu))).congr_deriv (by ring)
  have h3 := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := E * (2 * ε)) dz (fun u hu => by
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine mul_le_mul (le u hu) ?_ (norm_nonneg _) E0.le
    have := (abs_sub (p u) (q u j)).trans (add_le_add (hp u hu) ((norm_le_pi_norm (q u) j).trans (hq u hu)))
    rw [Real.norm_eq_abs]; linarith) ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩
  rw [mul_zero, Real.exp_zero, one_mul, sub_zero, Real.norm_of_nonneg hT, Real.norm_eq_abs] at h3
  have h4 : |x 0 - h 0 j| ≤ 2 * B := (abs_sub _ _).trans (by linarith [(norm_le_pi_norm (h 0) j).trans h0, Real.norm_eq_abs (h 0 j)])
  have h5 : E * |x T - h T j| ≤ 2 * B + E * (2 * ε) * T := by
    rw [← abs_of_pos E0, ← abs_mul, abs_of_pos E0]
    calc |E * (x T - h T j)| = |(E * (x T - h T j) - (x 0 - h 0 j)) + (x 0 - h 0 j)| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  have h6 : |x T - h T j| ≤ 2 * Real.exp (-D.kappa * T) * B + 2 * T * ε := by
    calc |x T - h T j| = Real.exp (-D.kappa * T) * (E * |x T - h T j|) := by rw [← mul_assoc, inv, one_mul]
      _ ≤ Real.exp (-D.kappa * T) * (2 * B + E * (2 * ε) * T) := mul_le_mul_of_nonneg_left h5 (Real.exp_nonneg _)
      _ = 2 * Real.exp (-D.kappa * T) * B + 2 * T * ε * (Real.exp (-D.kappa * T) * E) := by ring
      _ = _ := by rw [inv, mul_one]
  have q0 : 0 ≤ Real.exp (-D.kappa * T) * B := mul_nonneg (Real.exp_nonneg _) B0
  calc |x T| = |(x T - h T j) + h T j| := by rw [sub_add_cancel]
    _ ≤ (2 * Real.exp (-D.kappa * T) * B + 2 * T * ε) + (C * (1 + T) * Real.exp (-D.kappa * T) * B + C * (1 + T) ^ 2 * ε) :=
        (abs_add_le _ _).trans (add_le_add h6 ((norm_le_pi_norm (h T) j).trans h2))
    _ ≤ _ := by nlinarith [mul_nonneg hT q0, mul_nonneg hT hε, mul_nonneg (mul_nonneg hT hT) hε]

/-! ### Means of bounded functions -/

theorem Space.measure_site (Λ : D.Space) (j : Fin D.S.n × Fin D.S'.n) : Λ.P.real {w | (Λ.lab w).1 = j} = D.wt j := by
  classical
  have h := Λ.integral_site_mul (fun i => if i = j then 1 else 0) (x := fun _ => 1) (integrable_const 1)
  have h2 := Λ.integral_site fun i => if i = j then 1 else 0
  simp only [mul_one] at h
  rw [h2] at h
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  rw [h, setIntegral_const, smul_eq_mul, mul_one]

theorem Space.mean_abs_le (Λ : D.Space) {x : Λ.Ω → ℝ} {B : ℝ} (hx : ∀ᵐ w ∂Λ.P, |x w| ≤ B) (j) : |Λ.mean x j| ≤ B := by
  have w0 := D.wt_pos j
  have h := norm_setIntegral_le_of_norm_le_const_ae (μ := Λ.P) (s := {w | (Λ.lab w).1 = j}) (f := x) (C := B) (measure_lt_top _ _) (ae_restrict_of_ae hx)
  rw [Λ.measure_site, Real.norm_eq_abs] at h
  unfold Space.mean; rw [abs_mul, abs_inv, abs_of_pos w0, inv_mul_le_iff₀ w0]
  linarith

theorem Space.mean_norm_le (Λ : D.Space) {x : Λ.Ω → ℝ} {B : ℝ} (hx : ∀ᵐ w ∂Λ.P, |x w| ≤ B) : ‖Λ.mean x‖ ≤ B := by
  obtain ⟨w, hw⟩ := hx.exists
  exact (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans hw)).2 (Λ.mean_abs_le hx)

end SGF.SlowText.Data
