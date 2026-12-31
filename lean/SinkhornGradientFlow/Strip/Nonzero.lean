module
public import SinkhornGradientFlow.Strip.Cutoff
public import SinkhornGradientFlow.Strip.Avg
import SinkhornGradientFlow.Dense.Perturb
import SinkhornGradientFlow.Generic.LogRatio
import SinkhornGradientFlow.Scaling.Assembly
import SinkhornGradientFlow.Functional.Gaussian
import SinkhornGradientFlow.Functional.Moments
import SinkhornGradientFlow.Strict.TargetBounds
import SinkhornGradientFlow.Background.FactorJets

/-! # No zeros in the strip

Manuscript, l. 7739–7762 for the scaling factor and l. 7844–7853 for a background: the average of the factor has no zeros for `|θ| < ε√m`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.Scaling SGF.Dense
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF.Strip

section general
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m : ℝ} {U U' : V → ℝ} {p : PTwo V}

/-- two continuous potentials of a law differ by a constant -/
theorem potential_unique (hp : HasPotential p U) (hp' : HasPotential p U') (hU : Continuous U) (hU' : Continuous U') : ∃ c, ∀ x, U x = U' x - c := by
  have h := eq_dens hp' hU' (continuous_dens hU) (fun x => (dens_pos hp x).le) (meas_eq_dens hp)
  refine ⟨Real.log (∫ y, Real.exp (-U y)) - Real.log (∫ y, Real.exp (-U' y)), fun x => ?_⟩
  have h1 := congrArg Real.log (congrFun h x)
  rw [dens, dens, Real.log_mul (inv_pos.2 hp.density.1).ne' (Real.exp_pos _).ne', Real.log_mul (inv_pos.2 hp'.density.1).ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp, Real.log_inv, Real.log_inv] at h1
  linarith

/-- the curvature bound of a law holds for each of its continuous potentials -/
theorem hessianGE_of_isStronglyLogConcave (h : IsStronglyLogConcave m p) (hp : HasPotential p U) (hU : Continuous U) : ContDiff ℝ 2 U ∧ HessianGE m U := by
  obtain ⟨U', h1, h2, h3⟩ := h
  obtain ⟨c, hc⟩ := potential_unique hp h3 hU h1.continuous
  have e : U = fun x => U' x - c := funext hc
  refine ⟨by rw [e]; exact h1.sub contDiff_const, fun x v => ?_⟩
  rw [e, hessian_sub h1 contDiff_const, iteratedFDeriv_const_of_ne two_ne_zero]
  simpa using h2 x v

end general

variable {d : ℕ} {m lam α ϱ : ℝ} {ε : Coeff}

/-- `λ = (1-α²)/(εα)` -/
theorem lam_eq (h : ε.1 * lam = (1 - α ^ 2) / α) : (1 - α ^ 2) / (ε.1 * α) = lam := by
  have := ε.2.ne'
  rw [mul_comm, ← div_div, ← h]; field_simp

theorem lam_pos (hα : 0 < α) (hα1 : α < 1) (h : ε.1 * lam = (1 - α ^ 2) / α) : 0 < lam := by
  rw [← lam_eq h]
  exact div_pos (by nlinarith) (mul_pos ε.2 hα)

/-- the potential of a change of the Gaussian law -/
theorem hasPotential_of_gaussian_tilted (hlam : 0 < lam) {f : E d → ℝ} {p : PTwo (E d)} (hp : p.meas = (multivariateGaussian 0 (lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))).tilted f) :
    HasPotential p fun x => lam * ‖x‖ ^ 2 / 2 - f x := by
  have hi : Integrable (fun x : E d => Real.exp (-(‖x - 0‖ ^ 2 / (2 * lam⁻¹)))) := by
    refine (integrable_exp_neg_mul_sq_norm (V := E d) (half_pos hlam)).congr (ae_of_all _ fun x => ?_)
    beta_reduce; rw [sub_zero]; congr 1; field_simp
  rw [HasPotential, hp, multivariateGaussian_smul_one_eq_gibbsMeasure 0 (inv_pos.2 hlam), Port.gibbsMeasure_def, tilted_tilted hi]
  congr 1
  funext x
  rw [Pi.add_apply, sub_zero]; field_simp; ring

/-- **no zeros of `P_α U`**, l. 7739–7762: for a law with density proportional to `e^{-λ|x|²/2} U P_α U` and curvature at least `m`, in the whole strip `|θ| < ε√m` -/
theorem avgZ_ne_zero_of_potential (hα : 0 < α) (h : ε.1 * lam = (1 - α ^ 2) / α) (hm : 0 < m) {U : E d → ℝ} (hU : Continuous U) {c C : ℝ} (hc : 0 < c)
    (hcU : ∀ x, c ≤ U x) (hUC : ∀ x, U x ≤ C) {p : PTwo (E d)} (hp : HasPotential p fun x => lam * ‖x‖ ^ 2 / 2 - (Real.log (U x) + Real.log (avg α (ε.1 * α) U x)))
    (hpm : IsStronglyLogConcave m p) {z : CE d} (hz : ‖imC z‖ < ε.1 * √m) : avgZ α (ε.1 * α) U z ≠ 0 := by
  have hs : 0 < ε.1 * α := mul_pos ε.2 hα
  have hUM : ∀ x, |U x| ≤ C := fun x => by rw [abs_of_pos (hc.trans_le (hcU x))]; exact hUC x
  have hPp : ∀ x, 0 < avg α (ε.1 * α) U x := fun x => by
    have := integral_mono (integrable_const c) (integrable_comp_of_bdd hU hUM (α • x) √(ε.1 * α)) fun z => hcU _
    rw [integral_const, probReal_univ, one_smul] at this
    exact hc.trans_le this
  have cA : Continuous fun x => avg α (ε.1 * α) U x := by
    have h1 := Complex.continuous_re.comp ((differentiable_avgZ (α := α) (s := ε.1 * α) hU hUM).continuous.comp continuous_toC)
    refine h1.congr fun x => ?_
    simp only [Function.comp, avgZ_toC hs, Complex.ofReal_re]
  obtain ⟨h1, h2⟩ := hessianGE_of_isStronglyLogConcave hpm hp
    ((by fun_prop : Continuous fun x : E d => lam * ‖x‖ ^ 2 / 2).sub ((hU.log fun x => (hc.trans_le (hcU x)).ne').add (cA.log fun x => (hPp x).ne')))
  refine avgZ_ne_zero (m := m) hα hs hU hc hcU hUC hm ?_ ?_
  · have h3 := HessianGE.strongConvexOn h1 h2
    rw [lam_eq h]
    refine (congrArg (StrongConvexOn univ m) (funext fun x => ?_)).mp h3
    ring
  · calc α * ‖imC z‖ < α * (ε.1 * √m) := by gcongr
      _ = ε.1 * α * √m := by ring

/-- a factor has a bounded entire extension -/
theorem exists_entire_of_isFactor {u : E d → ℝ} (hu : IsFactor u) :
    Continuous u ∧ (∃ c > 0, ∀ x, c ≤ u x) ∧ (∃ C, ∀ x, |u x| ≤ C) ∧ ∃ 𝒰 : CE d → ℂ, Differentiable ℂ 𝒰 ∧ ∀ x, 𝒰 (toC x) = (u x : ℝ) := by
  obtain ⟨hc, ν, θ, K, h2, h3, h4, h5, h6⟩ := hu
  refine ⟨(analyticOnNhd_factor h5 h3 h4 h6).1.continuous, hc, ⟨ν.real univ, fun x => ?_⟩, rcwave ν (fun x => x) θ, ?_, fun x => ?_⟩
  · have h7 : ‖(u x : ℂ)‖ ≤ ν.real univ := by
      rw [h6]
      refine (norm_integral_le_of_norm_le (integrable_const (1 : ℝ)) (ae_of_all _ fun y => ?_)).trans_eq (by simp)
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]; exact h4 y
    rwa [Complex.norm_real] at h7
  · refine differentiable_rcwave (S := fun x : E d => x) aestronglyMeasurable_id h3.aestronglyMeasurable fun R => ?_
    refine Integrable.of_bound (by fun_prop) (Real.exp (|R| * |K|)) ?_
    filter_upwards [mem_ae_iff.2 h5] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_right (Real.exp_pos _).le (h4 x)).trans (Real.exp_le_exp.2 ?_)
    have h8 : ‖x‖ ≤ |K| := (mem_closedBall_zero_iff.1 hx).trans (le_abs_self K)
    exact mul_le_mul (le_abs_self R) h8 (norm_nonneg _) (abs_nonneg _)
  · rw [rcwave_toC, ← factor_eq_rwave h6]

/-- **no zeros of the denominator of a background**, l. 7844–7853 -/
theorem heatC_factor_ne_zero (hα : 0 < α) (hα1 : α < 1) (h : ε.1 * lam = (1 - α ^ 2) / α) (hm : 0 < m) {u : E d → ℝ} (hu : IsFactor u) {b : PTwo (E d)}
    (hb : IsBackground ε (fun _ => lam) (fun _ => α) u b) (hbm : IsStronglyLogConcave m b) {z : CE d} (hz : ‖imC z‖ < ε.1 * √m) :
    heatC u (((α / √(ε.1 * α) : ℝ) : ℂ) • z) ≠ 0 := by
  have hs : 0 < ε.1 * α := mul_pos ε.2 hα
  have hr : 0 < √(ε.1 * α) := Real.sqrt_pos.2 hs
  obtain ⟨cu, ⟨c, hc, hcu⟩, ⟨C, hC⟩, -⟩ := exists_entire_of_isFactor hu
  set U : E d → ℝ := fun x => u ((√(ε.1 * α))⁻¹ • x) with hUd
  have hUu : (fun w => U (√(ε.1 * α) • w)) = u := funext fun w => by simp only [hUd, inv_smul_smul₀ hr.ne']
  have cU : Continuous U := by fun_prop
  have hUM : ∀ x, |U x| ≤ C := fun x => hC _
  have hPp : ∀ x, 0 < avg α (ε.1 * α) U x := fun x => by
    have := integral_mono (integrable_const c) (integrable_comp_of_bdd cU hUM (α • x) √(ε.1 * α)) fun z => hcu _
    rw [integral_const, probReal_univ, one_smul] at this
    exact hc.trans_le this
  have hbU : HasPotential b fun x => lam * ‖x‖ ^ 2 / 2 - (Real.log (U x) + Real.log (avg α (ε.1 * α) U x)) := by
    refine hasPotential_of_gaussian_tilted (lam_pos hα hα1 h) ?_
    rw [show b.meas = _ from hb, inv_diagonal_const]
    congr 1
    funext y
    have := background_exponent (a := ε.1) (α := α) hs (U := U) (fun x => hc.trans_le (hcu _)) hPp y
    simp only [fun w => congrFun hUu w] at this
    exact this
  have h1 := avgZ_ne_zero_of_potential hα h hm cU hc (fun x => hcu _) (fun x => (le_abs_self _).trans (hUM x)) hbU hbm hz
  rwa [avgZ, hUu] at h1

end SGF.Strip
