module
public import SinkhornGradientFlow.Dense.Class
public import SinkhornGradientFlow.Scaling.LogCutoff
public import SinkhornGradientFlow.Scaling.Average
import SinkhornGradientFlow.Dense.Perturb
import SinkhornGradientFlow.Dense.Approx
import SinkhornGradientFlow.Generic.LogRatio
import SinkhornGradientFlow.Scaling.Assembly
import SinkhornGradientFlow.Functional.Gaussian
import SinkhornGradientFlow.Functional.Moments
import SinkhornGradientFlow.Strict.TargetBounds

/-! # The spatial cutoff with margins, and the background of a factor

Manuscript, l. 7715–7737. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.Scaling SGF.Dense
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF.Strip

section general
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m L lam μ : ℝ} {U : V → ℝ} {p : PTwo V}

/-- the normalised density of a potential -/
def dens (U : V → ℝ) (x : V) : ℝ := (∫ y, Real.exp (-U y))⁻¹ * Real.exp (-U x)

theorem continuous_dens (hU : Continuous U) : Continuous (dens U) := by unfold dens; fun_prop

theorem dens_pos (hp : HasPotential p U) (x : V) : 0 < dens U x := mul_pos (inv_pos.2 hp.density.1) (Real.exp_pos _)

theorem meas_eq_dens (hp : HasPotential p U) : p.meas = volume.withDensity fun x => ENNReal.ofReal (dens U x) := hp.density.2

/-- a continuous nonnegative density of `p` is the normalised one -/
theorem eq_dens (hp : HasPotential p U) (hU : Continuous U) {g : V → ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x)
    (h : p.meas = volume.withDensity fun x => ENNReal.ofReal (g x)) : g = dens U := by
  have hd := continuous_dens hU
  have h1 : (fun x => ENNReal.ofReal (g x)) =ᵐ[volume] fun x => ENNReal.ofReal (dens U x) := by
    refine (withDensity_eq_iff (by fun_prop) (by fun_prop) ?_).1 (h.symm.trans (meas_eq_dens hp))
    have h2 : p.meas univ = 1 := measure_univ
    rw [h, withDensity_apply _ .univ, setLIntegral_univ] at h2
    rw [h2]; exact ENNReal.one_ne_top
  have h3 : g =ᵐ[volume] dens U := h1.mono fun x hx => (ENNReal.ofReal_eq_ofReal_iff (hg0 x) (dens_pos hp x).le).1 hx
  exact (Continuous.ae_eq_iff_eq volume hg hd).1 h3

/-- **the cutoff keeps the margins**, l. 7716–7726 -/
theorem cutoff_margins (h1 : m + μ ≤ lam) (h2 : lam ≤ L - μ) (hU : IsClass (m + μ) (L - μ) U) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ R in atTop, IsClass (m + μ - κ) (L - μ + κ) fun x => lam * ‖x‖ ^ 2 / 2 - logCutoff R x * (lam * ‖x‖ ^ 2 / 2 - U x) := by
  have cU := hU.1
  have cU2 : ContDiff ℝ 2 U := hU.contDiff_two
  have cQ : ContDiff ℝ ∞ fun x : V => lam * ‖x‖ ^ 2 / 2 := contDiff_quadratic
  have cQ2 : ContDiff ℝ 2 fun x : V => lam * ‖x‖ ^ 2 / 2 := cQ.of_le (by simp)
  set g : V → ℝ := fun x => lam * ‖x‖ ^ 2 / 2 - U x with hgd
  have cg : ContDiff ℝ ∞ g := cQ.sub cU
  have hg2 : ∀ x v, iteratedFDeriv ℝ 2 g x ![v, v] = lam * ‖v‖ ^ 2 - iteratedFDeriv ℝ 2 U x ![v, v] := fun x v => by
    rw [hgd, hessian_sub cQ2 cU2, hessian_quadratic]
  have hgK : ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ (L - μ) - (m + μ) := fun x => norm_iteratedFDeriv_two_le (cQ2.sub cU2) (by linarith) fun v => by
    rw [hg2, abs_le]
    have a1 := hU.2.1 x v
    have a2 := hU.2.2 x v
    constructor <;> nlinarith [sq_nonneg ‖v‖]
  obtain ⟨C, hC, hcut⟩ := cutoff_error_le cg (by linarith) hgK
  have t1 : Tendsto (fun ρ => C / Real.log ρ) atTop (𝓝 0) := tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (Real.exp 1), t1.eventually (ge_mem_nhds hκ)] with R hRe hRC
  have hR1 : 1 < R := (Real.one_lt_exp_iff.2 one_pos).trans_le hRe
  have cp : ContDiff ℝ ∞ fun x => logCutoff R x * g x := (contDiff_logCutoff hR1).mul cg
  have cp2 : ContDiff ℝ 2 fun x => logCutoff R x * g x := cp.of_le (by simp)
  have hH : ∀ x v, |iteratedFDeriv ℝ 2 (fun x => lam * ‖x‖ ^ 2 / 2 - logCutoff R x * g x) x ![v, v] -
      ((1 - logCutoff R x) * (lam * ‖v‖ ^ 2) + logCutoff R x * iteratedFDeriv ℝ 2 U x ![v, v])| ≤ κ * ‖v‖ ^ 2 := fun x v => by
    rw [hessian_sub cQ2 cp2, hessian_quadratic]
    have h3 := hcut R hRe x v
    rw [hg2] at h3
    rw [show ∀ P H : ℝ, lam * ‖v‖ ^ 2 - P - ((1 - logCutoff R x) * (lam * ‖v‖ ^ 2) + logCutoff R x * H) = -(P - logCutoff R x * (lam * ‖v‖ ^ 2 - H)) from fun _ _ => by ring, abs_neg]
    exact h3.trans (by gcongr)
  refine ⟨cQ.sub cp, fun x v => ?_, fun x v => ?_⟩
  · obtain ⟨t0, t1⟩ := logCutoff_mem R x
    have h4 := (abs_le.1 (hH x v)).1
    have h6 := mul_le_mul_of_nonneg_left (hU.2.1 x v) t0
    have h7 : 0 ≤ (1 - logCutoff R x) * ((lam - (m + μ)) * ‖v‖ ^ 2) := mul_nonneg (by linarith) (mul_nonneg (by linarith) (sq_nonneg _))
    nlinarith
  · obtain ⟨t0, t1⟩ := logCutoff_mem R x
    have h4 := (abs_le.1 (hH x v)).2
    have h6 := mul_le_mul_of_nonneg_left (hU.2.2 x v) t0
    have h7 : 0 ≤ (1 - logCutoff R x) * ((L - μ - lam) * ‖v‖ ^ 2) := mul_nonneg (by linarith) (mul_nonneg (by linarith) (sq_nonneg _))
    nlinarith

/-- **the cut laws converge**, with their normalising constants, l. 7720–7726 -/
theorem exists_cutoff_law (hm : 0 < m) (h1 : m + μ ≤ lam) (h2 : lam ≤ L - μ) (hU : IsClass (m + μ) (L - μ) U) (hp : HasPotential p U) {κ : ℝ} (hκ : 0 < κ) (hκμ : κ ≤ μ)
    {δ : ℝ} (hδ : 0 < δ) (R₀ : ℝ) : ∃ (R : ℝ) (pR : PTwo V), R₀ ≤ R ∧ 1 < R ∧ IsClass (m + μ - κ) (L - μ + κ) (fun x => lam * ‖x‖ ^ 2 / 2 - logCutoff R x * (lam * ‖x‖ ^ 2 / 2 - U x)) ∧
      HasPotential pR (fun x => lam * ‖x‖ ^ 2 / 2 - logCutoff R x * (lam * ‖x‖ ^ 2 / 2 - U x)) ∧ dist pR p ≤ δ ∧
      |(∫ x, Real.exp (-U x)) * (∫ x, Real.exp (-(lam * ‖x‖ ^ 2 / 2 - logCutoff R x * (lam * ‖x‖ ^ 2 / 2 - U x))))⁻¹ - 1| ≤ δ := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually (cutoff_margins h1 h2 hU hκ))
  let UR : ℕ → V → ℝ := fun n x => lam * ‖x‖ ^ 2 / 2 - logCutoff ((n + n₀ : ℕ) : ℝ) x * (lam * ‖x‖ ^ 2 / 2 - U x)
  have hUR : ∀ n, IsClass (m + μ - κ) (L - μ + κ) (UR n) := fun n => hn₀ (n + n₀) (Nat.le_add_left _ _)
  choose pR hpR using fun n => (hUR n).exists_law (by linarith)
  have hloc : TendstoLocallyUniformly UR U atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
    rw [Metric.tendstoUniformlyOn_iff]
    intro e he
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max B 2))] with n hn x hx
    have h3 : max B 2 ≤ ((n + n₀ : ℕ) : ℝ) := hn.trans (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n₀])
    have h4 : (1 : ℝ) < ((n + n₀ : ℕ) : ℝ) := by linarith [le_max_right B 2]
    simp only [UR]
    rw [logCutoff_eq_one h4 ((hB x hx).trans ((le_max_left _ _).trans h3)), one_mul, sub_sub_cancel, dist_self]
    exact he
  obtain ⟨h3, h4⟩ := tendsto_of_local (by linarith) hUR (hU.mono (by linarith) (by linarith)) hloc hpR hp
  have hZ := hp.density.1
  have h5 := ((h3.inv₀ hZ.ne').const_mul (∫ x, Real.exp (-U x))).sub_const 1
  rw [mul_inv_cancel₀ hZ.ne', sub_self] at h5
  obtain ⟨n, a1, a2, a3⟩ := ((h4.eventually (Metric.closedBall_mem_nhds p hδ)).and ((h5.eventually (Metric.closedBall_mem_nhds 0 hδ)).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max R₀ 2))))).exists
  have h6 : max R₀ 2 ≤ ((n + n₀ : ℕ) : ℝ) := a3.trans (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n₀])
  refine ⟨((n + n₀ : ℕ) : ℝ), pR n, (le_max_left _ _).trans h6, by linarith [le_max_right R₀ 2], hUR n, hpR n, a1, ?_⟩
  simpa [UR] using a2

/-- a small log ratio gives a small distance -/
theorem exists_logRatio_dist_lt (hp : HasGaussianMoment p.meas) {δ : ℝ} (hδ : 0 < δ) :
    ∃ e > 0, ∀ (b : PTwo V) (w : V → ℝ), HasLogRatio b p w → (∀ x, |w x| ≤ e) → dist b p < δ := by
  by_contra! h
  choose b w h1 h2 h3 using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  have h4 : Tendsto b atTop (𝓝 p) := tendsto_of_logRatio hp (.of_forall h1) fun e he => by
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds he)] with n hn x using (h2 n x).trans hn
  obtain ⟨n, hn⟩ := (h4.eventually (Metric.ball_mem_nhds p hδ)).exists
  exact absurd (Metric.mem_ball.1 hn) (not_lt.2 (h3 n))

end general

variable {d : ℕ} {lam α : ℝ}

theorem inv_diagonal_const (d : ℕ) (lam : ℝ) : (Matrix.diagonal fun _ : Fin d => lam)⁻¹ = lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rcases eq_or_ne lam 0 with h0 | h0
  · subst h0; simp
  · refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_smul, mul_one]
    ext i k
    by_cases hik : i = k
    · subst hik; simp [h0]
    · simp [Matrix.diagonal_apply_ne _ hik, Matrix.one_apply_ne hik]

/-- the Gaussian law with a compactly supported change of the potential -/
theorem meas_eq_gaussian_tilted (hlam : 0 < lam) {f : E d → ℝ} {p : PTwo (E d)} (hp : HasPotential p fun x => lam * ‖x‖ ^ 2 / 2 - f x) :
    p.meas = (multivariateGaussian 0 (lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))).tilted f := by
  have hi : Integrable (fun x : E d => Real.exp (-(‖x - 0‖ ^ 2 / (2 * lam⁻¹)))) := by
    refine (integrable_exp_neg_mul_sq_norm (V := E d) (half_pos hlam)).congr (ae_of_all _ fun x => ?_)
    beta_reduce; rw [sub_zero]; congr 1; field_simp
  rw [hp, multivariateGaussian_smul_one_eq_gibbsMeasure 0 (inv_pos.2 hlam), Port.gibbsMeasure_def, tilted_tilted hi]
  congr 1
  funext x
  rw [Pi.add_apply, sub_zero]; field_simp; ring

/-- **the background of a factor**, l. 7575–7580 -/
theorem exists_background_of_factor (ε : Coeff) (hα : 0 < α) {f : E d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) {p₀ : PTwo (E d)} (hp₀ : p₀.meas = (multivariateGaussian 0 (lam⁻¹ • 1)).tilted f) {U : E d → ℝ} (hUp : ∀ x, 0 < U x)
    (hPp : ∀ x, 0 < avg α (ε.1 * α) U x) (hG : ContDiff ℝ ∞ fun x => Real.log (U x) + Real.log (avg α (ε.1 * α) U x) - f x)
    {e : ℝ} (hGe : ∀ x, |Real.log (U x) + Real.log (avg α (ε.1 * α) U x) - f x| ≤ e) :
    ∃ (b : PTwo (E d)) (z : ℝ), |z| ≤ e ∧ IsBackground ε (fun _ => lam) (fun _ => α) (fun w => U (√(ε.1 * α) • w)) b ∧
      HasLogRatio b p₀ fun x => Real.log (U x) + Real.log (avg α (ε.1 * α) U x) - f x - z := by
  have hs : 0 < ε.1 * α := mul_pos ε.2 hα
  obtain ⟨b, z, hz, hb, hr⟩ := exists_tilted_ratio p₀ hG hGe
  refine ⟨b, z, hz, ?_, hr⟩
  have hif : Integrable (fun x => Real.exp (f x)) (multivariateGaussian (0 : E d) (lam⁻¹ • 1)) := by
    obtain ⟨M, hM⟩ := hfc.exists_bound_of_continuous hf.continuous
    have := hf.continuous
    exact Integrable.of_bound (by fun_prop) (Real.exp M) (ae_of_all _ fun x => exp_bdd hM x)
  rw [IsBackground, hb, hp₀, tilted_tilted hif, inv_diagonal_const]
  congr 1
  funext y
  rw [background_exponent hs hUp hPp y]
  simp

end SGF.Strip
