module
public import SinkhornGradientFlow.Scaling.BandLimitedApprox
import SinkhornGradientFlow.Flow.Laws
import SinkhornGradientFlow.Flow.Empirical
import Mathlib.MeasureTheory.Measure.Tilted

/-! # The background density near a target

l. 7575–7580: with `u(w) = u₀(Dw)` and `D = √s I` the density (eq:background) is proportional to `γ_λ u₀ P_α u₀`. The logarithm of the
normalising integral is bounded by the uniform error in the logarithm of the unnormalised density. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Scaling

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- a law with a bounded continuous log-ratio, normalised -/
theorem exists_tilted_ratio (p₀ : PTwo V) {G : V → ℝ} (hG : ContDiff ℝ ∞ G) {e : ℝ} (hGe : ∀ x, |G x| ≤ e) :
    ∃ b : PTwo V, ∃ z : ℝ, |z| ≤ e ∧ b.meas = p₀.meas.tilted G ∧ HasLogRatio b p₀ fun x => G x - z := by
  have cG := hG.continuous
  have hi : Integrable (fun x => Real.exp (G x)) p₀.meas := Integrable.of_bound (by fun_prop) (Real.exp e) (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.2 (abs_le.1 (hGe x)).2)
  have hZ : 0 < ∫ x, Real.exp (G x) ∂p₀.meas := integral_exp_pos hi
  set Z := ∫ x, Real.exp (G x) ∂p₀.meas with hZd
  have h1 : Real.exp (-e) ≤ Z := by
    have := integral_mono (μ := p₀.meas) (integrable_const (Real.exp (-e))) hi fun x => Real.exp_le_exp.2 (abs_le.1 (hGe x)).1
    simpa using this
  have h2 : Z ≤ Real.exp e := by
    refine (integral_mono (μ := p₀.meas) hi (integrable_const (Real.exp e)) fun x => Real.exp_le_exp.2 (abs_le.1 (hGe x)).2).trans_eq ?_
    simp
  have hz : |Real.log Z| ≤ e := abs_le.2 ⟨(Real.le_log_iff_exp_le hZ).2 h1, (Real.log_le_iff_le_exp hZ).2 h2⟩
  have hd : p₀.meas.tilted G = p₀.meas.withDensity fun x => ENNReal.ofReal (Real.exp (G x - Real.log Z)) := by
    rw [Measure.tilted]
    refine withDensity_congr_ae (ae_of_all _ fun x => ?_)
    beta_reduce
    rw [Real.exp_sub, Real.exp_log hZ]
  have hP : IsProbabilityMeasure (p₀.meas.tilted G) := isProbabilityMeasure_tilted hi
  have hM : HasFiniteMoment 2 (p₀.meas.tilted G) := by
    refine hasFiniteMoment_iff_memLp_id.2 ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 ?_)
    have h3 : Integrable (fun x : V => ‖x‖ ^ 2) p₀.meas := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 p₀.memLp_id
    rw [integrable_tilted_iff hi]
    refine (h3.const_mul (Real.exp e)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    simp only [id, norm_pow, norm_norm]
    gcongr
    exact (abs_le.1 (hGe x)).2
  exact ⟨WassersteinSpace.mk ⟨_, hP⟩ hM, Real.log Z, hz, PTwo.meas_mk _ _, hG.sub contDiff_const, (PTwo.meas_mk _ _).trans hd⟩
end

/-- the log-density of (eq:background) for `A = αI` in the original variables -/
theorem background_exponent {d : ℕ} {a α : ℝ} (hs : 0 < a * α) {U : E d → ℝ} (hU : ∀ x, 0 < U x) (hP : ∀ x, 0 < avg α (a * α) U x) (y : E d) :
    (let w : E d := WithLp.toLp 2 fun i => y i / √(a * α)
     Real.log (U (√(a * α) • w) * heat 1 (fun w => U (√(a * α) • w)) (WithLp.toLp 2 fun i => α * w i))) =
      Real.log (U y) + Real.log (avg α (a * α) U y) := by
  have hr : 0 < √(a * α) := Real.sqrt_pos.2 hs
  have e1 : (WithLp.toLp 2 fun i => y i / √(a * α) : E d) = (√(a * α))⁻¹ • y := by
    ext i; simp [div_eq_inv_mul]
  have e2 : (WithLp.toLp 2 fun i => α * (y i / √(a * α)) : E d) = α • (√(a * α))⁻¹ • y := by ext i; simp [div_eq_inv_mul]
  simp only [e1, e2]
  have e3 : heat 1 (fun w => U (√(a * α) • w)) (α • (√(a * α))⁻¹ • y) = avg α (a * α) U y := by
    rw [avg, heat, heat]
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    simp only [Real.sqrt_one, one_smul, smul_add]
    rw [smul_comm (√(a * α)) α, smul_inv_smul₀ hr.ne']
  rw [e3, smul_inv_smul₀ hr.ne', Real.log_mul (hU y).ne' (hP y).ne']

theorem exists_background_near {d : ℕ} (ε : Coeff) {lam α : ℝ} (hα : 0 < α) (hα1 : α < 1) {f : E d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) {p₀ : PTwo (E d)} (hp₀ : p₀.meas = (multivariateGaussian 0 (lam⁻¹ • 1)).tilted f) (j : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ (u v : E d → ℝ) (b : PTwo (E d)), IsFactor u ∧ IsBackground ε (fun _ => lam) (fun _ => α) u b ∧ HasLogRatio b p₀ v ∧
      ∀ k ≤ j, ∀ x, ‖iteratedFDeriv ℝ k v x‖ ≤ e := by
  have hs : 0 < ε.1 * α := mul_pos ε.2 hα
  obtain ⟨U, hU, ⟨c, hc, hlo⟩, ⟨C, hhi⟩, hfac, hGs, hG⟩ := exists_factor_near (V := E d) hα hα1 hs hf hfc j (e := e / 2) (by positivity)
  set G : E d → ℝ := fun x => Real.log (U x) + Real.log (avg α (ε.1 * α) U x) - f x with hGd
  obtain ⟨b, z, hz, hb, hr⟩ := exists_tilted_ratio p₀ hGs fun x => ((hG x).of_le (Nat.zero_le j)).abs_le
  have hUp : ∀ x, 0 < U x := fun x => hc.trans_le (hlo x)
  have hPp : ∀ x, 0 < avg α (ε.1 * α) U x := fun x => by
    have cU := hU.continuous
    have hi := integrable_comp_of_bdd cU (M := C) (fun x => by rw [abs_of_pos (hUp x)]; exact hhi x) (α • x) √(ε.1 * α)
    have := integral_mono (integrable_const c) hi fun z => hlo _
    rw [integral_const, probReal_univ, one_smul] at this
    exact hc.trans_le this
  refine ⟨fun w => U (√(ε.1 * α) • w), fun x => G x - z, b, hfac _ (Real.sqrt_pos.2 hs), ?_, hr, fun k hk x => ?_⟩
  · have hcov : (Matrix.diagonal fun _ : Fin d => lam)⁻¹ = lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rcases eq_or_ne lam 0 with h0 | h0
      · subst h0; simp
      · refine Matrix.inv_eq_right_inv ?_
        rw [Matrix.mul_smul, mul_one]
        ext i k
        by_cases hik : i = k
        · subst hik; simp [h0]
        · simp [Matrix.diagonal_apply_ne _ hik, Matrix.one_apply_ne hik]
    have hif : Integrable (fun x => Real.exp (f x)) (multivariateGaussian (0 : E d) (lam⁻¹ • 1)) := by
      obtain ⟨M, hM⟩ := hfc.exists_bound_of_continuous hf.continuous
      have := hf.continuous
      exact Integrable.of_bound (by fun_prop) (Real.exp M) (ae_of_all _ fun x => exp_bdd hM x)
    rw [IsBackground, hb, hp₀, tilted_tilted hif, hcov]
    congr 1
    funext y
    rw [background_exponent hs hUp hPp y]
    simp [hGd]
  · have h1 := hG x k hk
    rcases k with _ | k
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1 ⊢
      exact (abs_sub _ _).trans (by linarith)
    · have e1 : ‖iteratedFDeriv ℝ (k + 1) (fun x => G x - z) x‖ = ‖iteratedFDeriv ℝ (k + 1) G x‖ := by
        rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv]
        congr 2; funext x; rw [fderiv_sub_const]
      rw [e1]; linarith

end SGF.Scaling
