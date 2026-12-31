module
public import SinkhornGradientFlow.Defs.Shared
import SinkhornGradientFlow.Nested.TargetMinimiser
import SinkhornGradientFlow.Plans.LaplaceConvergence
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-! # The targets of the class near one target

Manuscript, l. 8726–8733: in a unit ball of `W₂` the densities have a common Gaussian bound, and the exponential moment is continuous at
the centre, because weak convergence tests functions whose square has a bounded moment. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.StartText
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {d : ℕ}

theorem near_target_density {m₀ M₀ : ℝ} (hm : 0 < m₀) (hmM : m₀ ≤ M₀) (ps : PTwo V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ targetClass ⊤ m₀ M₀, dist p ps ≤ 1 → ∃ ρ : V → ℝ, Continuous ρ ∧ (∀ y, 0 < ρ y) ∧
        p.meas = volume.withDensity (fun y => ENNReal.ofReal (ρ y)) ∧ ∀ y, ρ y ≤ C * Real.exp (-(m₀ * ‖y‖ ^ 2) / 4) := by
  have hM : 0 < M₀ := hm.trans_le hmM
  set R := ‖∫ y, y ∂ps.meas‖ + 1 + √(Module.finrank ℝ V / m₀)
  have hR : 0 ≤ R := by positivity
  set A := (M₀ / (2 * Real.pi)) ^ ((Module.finrank ℝ V : ℝ) / 2)
  have hA : 0 ≤ A := by have := Real.pi_pos; positivity
  refine ⟨A * Real.exp (m₀ * R ^ 2 / 2), by positivity, fun p hp hd => ?_⟩
  obtain ⟨U, hU, h1, h2, hpU⟩ := hp
  have hU2 : ContDiff ℝ 2 U := hU.of_le (show ((2 : ℕ∞) : ℕ∞ω) ≤ (⊤ : ℕ∞) from WithTop.coe_le_coe.2 le_top)
  obtain ⟨x₀, hx, -⟩ := existsUnique_isMinOn_target hm hU2 h1
  have h3 := norm_minimiser_le hm hM hU2 h1 h2 hpU hx hd
  have hZ : 0 < ∫ z, Real.exp (-U z) := integral_exp_pos (target_moments hm hU2 h1).1
  refine ⟨fun y => Real.exp (-U y) / ∫ z, Real.exp (-U z), by have := hU.continuous; fun_prop, fun y => by positivity, hpU, fun y => ?_⟩
  refine ((target_density_le hm hM hU2 h1 h2 hx).2 y).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA
  have h4 : ‖y‖ ≤ ‖y - x₀‖ + R := by
    calc ‖y‖ = ‖(y - x₀) + x₀‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl h3)
  have h5 : ‖y‖ ^ 2 ≤ 2 * ‖y - x₀‖ ^ 2 + 2 * R ^ 2 := by
    nlinarith [sq_nonneg (‖y - x₀‖ - R), norm_nonneg y, norm_nonneg (y - x₀)]
  nlinarith

theorem near_target_moment {m₀ M₀ : ℝ} (hm : 0 < m₀) (hmM : m₀ ≤ M₀) (ps : PTwo V) {a₀ : ℝ} (ha : a₀ < m₀ / 8) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p ∈ targetClass ⊤ m₀ M₀, dist p ps ≤ 1 →
      ∫⁻ y, ENNReal.ofReal (Real.exp (2 * a₀ * ‖y‖ ^ 2)) ∂p.meas ≤ ENNReal.ofReal K := by
  obtain ⟨C, hC, H⟩ := near_target_density hm hmM ps
  have hb : 0 < m₀ / 4 - 2 * a₀ := by linarith
  have hi : Integrable fun y : V => C * Real.exp (-(m₀ / 4 - 2 * a₀) * ‖y‖ ^ 2) := (integrable_exp_neg_mul_sq_norm hb).const_mul C
  refine ⟨∫ y : V, C * Real.exp (-(m₀ / 4 - 2 * a₀) * ‖y‖ ^ 2), integral_nonneg fun y => by positivity, fun p hp hd => ?_⟩
  obtain ⟨ρ, cρ, -, hρ, hb⟩ := H p hp hd
  rw [hρ, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop), ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => by positivity)]
  refine lintegral_mono fun y => ?_
  rw [Pi.mul_apply, mul_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (hb y) (Real.exp_pos _).le).trans_eq ?_)
  rw [mul_left_comm, ← Real.exp_add]
  congr 2; ring

/-- **l. 8726–8733**: in the unit `W₂` ball about `p_*` the targets of the class have densities at most `C e^{-m₀|y|²/4}` and uniformly
bounded moments `∫ e^{2a₀|y|²}` for `a₀ < m₀/8`; the moment `∫ e^{a₀|y|²}` is continuous at `p_*` on the class -/
theorem near_target {m₀ M₀ : ℝ} (hm : 0 < m₀) (hmM : m₀ ≤ M₀) {ps : PTwo V} (hps : ps ∈ targetClass ⊤ m₀ M₀) :
    (∃ C : ℝ, ∀ p ∈ targetClass ⊤ m₀ M₀, dist p ps ≤ 1 → ∃ ρ : V → ℝ, Continuous ρ ∧ (∀ y, 0 < ρ y) ∧
        p.meas = volume.withDensity (fun y => ENNReal.ofReal (ρ y)) ∧ ∀ y, ρ y ≤ C * Real.exp (-(m₀ * ‖y‖ ^ 2) / 4)) ∧
      ∀ a₀ : ℝ, 0 < a₀ → a₀ < m₀ / 8 →
        (∃ K : ℝ, ∀ p ∈ targetClass ⊤ m₀ M₀, dist p ps ≤ 1 →
          ∫⁻ y, ENNReal.ofReal (Real.exp (2 * a₀ * ‖y‖ ^ 2)) ∂p.meas ≤ ENNReal.ofReal K) ∧
        ∀ η > 0, ∃ ρ > 0, ∀ p ∈ targetClass ⊤ m₀ M₀, dist p ps < ρ →
          |∫ y, Real.exp (a₀ * ‖y‖ ^ 2) ∂p.meas - ∫ y, Real.exp (a₀ * ‖y‖ ^ 2) ∂ps.meas| < η := by
  have _ := hps
  obtain ⟨C, -, HC⟩ := near_target_density hm hmM ps
  refine ⟨⟨C, HC⟩, fun a₀ _ ha => ?_⟩
  obtain ⟨K, hK, HK⟩ := near_target_moment hm hmM ps ha
  refine ⟨⟨K, HK⟩, fun η hη => ?_⟩
  by_contra hcon
  push Not at hcon
  choose p hp hd hge using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  have hd1 : ∀ n, dist (p n) ps ≤ 1 := fun n => (hd n).le.trans ((div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)]))
  have hlim : Tendsto p atTop (𝓝 ps) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (hd n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hw : Tendsto (fun n => (p n : ProbabilityMeasure V)) atTop (𝓝 (ps : ProbabilityMeasure V)) :=
    ((WassersteinSpace.continuous_toProbabilityMeasure (p := 2) (X := V)).tendsto ps).comp hlim
  have hi : ∀ n, Integrable (fun y => Real.exp (2 * a₀ * ‖y‖ ^ 2)) (p n).meas := fun n =>
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun _ => (Real.exp_pos _).le)).1
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (HK _ (hp n) (hd1 n)))
  have hC : ∀ n, ∫ y, Real.exp (2 * a₀ * ‖y‖ ^ 2) ∂(p n).meas ≤ K := fun n => by
    have h1 := HK _ (hp n) (hd1 n)
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ fun _ => (Real.exp_pos _).le)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hK).1 h1
  have h2 := tendsto_integral_of_sq_le hw hi hC (φ := fun y => Real.exp (a₀ * ‖y‖ ^ 2)) (by fun_prop) zero_le_one fun y => by
    rw [one_mul, ← Real.exp_natCast_mul]; exact le_of_eq (by congr 1; push_cast; ring)
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.1 h2 η hη)
  exact absurd (hn n le_rfl) (not_lt.2 (hge n))

end SGF.StartText
