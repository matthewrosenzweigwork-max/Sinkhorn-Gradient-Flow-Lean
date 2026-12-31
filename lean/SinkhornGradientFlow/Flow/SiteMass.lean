module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Strict.MomentCompact
import SinkhornGradientFlow.Strict.TargetBounds
import SinkhornGradientFlow.Nested.TargetMinimiser

/-! # The mass of a target near separated points, l. 10268–10277, and a Gaussian moment bounded uniformly near a law for `C²` potentials -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF

/-- a Gaussian moment bounded uniformly near a given law, for all `m`-strongly log-concave laws with `C²` potentials -/
theorem exists_uniform_gaussianMoment_slc {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {m : ℝ} (hm : 0 < m) (ps : PTwo V) :
    ∃ b > 0, ∃ K : ℝ≥0, ∀ p ∈ Metric.ball ps 1, IsStronglyLogConcave m p → p ∈ gaussianSet V b K := by
  have hfin := (lintegral_exp_sq_stdGaussian_lt_top (V := V)).ne
  set R := ‖∫ x, x ∂ps.meas‖ + 1 with hR
  refine ⟨m / 8, by positivity,
    (ENNReal.ofReal (Real.exp (m / 4 * R ^ 2)) * ∫⁻ v, ENNReal.ofReal (Real.exp (1 / 4 * ‖v‖ ^ 2)) ∂(stdGaussian V)).toNNReal, ?_⟩
  intro p hp1 hp2
  rw [gaussianSet, mem_ofPred_eq, ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)]
  refine le_trans ?_ (mul_le_mul_right (lintegral_exp_sq_sub_mean_le hm hp2) _)
  rw [← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono fun y => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h1 : ‖∫ x, x ∂p.meas‖ ≤ R := by
    have h2 := (norm_integral_sub_le_dist p ps).trans (Metric.mem_ball.1 hp1).le
    linarith [norm_le_norm_add_norm_sub' (∫ x, x ∂p.meas) (∫ x, x ∂ps.meas)]
  have h3 : ‖y‖ ≤ ‖y - ∫ x, x ∂p.meas‖ + R := (norm_le_norm_sub_add y _).trans (by linarith)
  have h4 : ‖y‖ ^ 2 ≤ 2 * R ^ 2 + 2 * ‖y - ∫ x, x ∂p.meas‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans (by nlinarith [sq_nonneg (‖y - ∫ x, x ∂p.meas‖ - R)])
  nlinarith

variable {d : ℕ}

/-- the density of a target is at most a Gaussian with center the mode -/
theorem exists_density_majorant {m L : ℝ} (hm : 0 < m) (hL : 0 < L) {p : PTwo (E d)} (hp : p ∈ targetClass 2 m L) : ∃ x₀ : E d, ∀ S : Set (E d),
    p.meas S ≤ ENNReal.ofReal ((L / (2 * Real.pi)) ^ (d / 2 : ℝ)) * ∫⁻ y in S, ENNReal.ofReal (Real.exp (-(m * ‖y - x₀‖ ^ 2) / 2)) := by
  obtain ⟨U, hU, h1, h2, hp⟩ := hp
  have hU : ContDiff ℝ 2 U := hU
  obtain ⟨x₀, hx, -⟩ := existsUnique_isMinOn_target hm hU h1
  refine ⟨x₀, fun S => ?_⟩
  have h3 := (target_density_le hm hL hU h1 h2 hx).2
  rw [finrank_euclideanSpace_fin] at h3
  rw [hp, Measure.tilted, withDensity_apply', ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono fun y => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (h3 y)

theorem le_of_mem_targetClass [NeZero d] {k : ℕ∞} {m L : ℝ} {p : PTwo (E d)} (hp : p ∈ targetClass k m L) : m ≤ L := by
  obtain ⟨U, _, h1, h2, _⟩ := hp
  have he : ‖EuclideanSpace.basisFun (Fin d) ℝ 0‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 0
  have := (h1 0 (EuclideanSpace.basisFun (Fin d) ℝ 0)).trans (h2 0 (EuclideanSpace.basisFun (Fin d) ℝ 0))
  simpa [he] using this

/-- a small ball compared with a larger ball around the same point: the exponent is halved to absorb the oscillation of the Gaussian -/
theorem lintegral_closedBall_gaussian_le (x x₀ : E d) {r ρ : ℝ} (hr : 0 ≤ r) (hρ : 0 < ρ) (h : r + ρ ≤ 2) :
    ∫⁻ y in Metric.closedBall x r, ENNReal.ofReal (Real.exp (-(1 * ‖y - x₀‖ ^ 2) / 2)) ≤
      ENNReal.ofReal ((r / ρ) ^ d * Real.exp 2) * ∫⁻ y in Metric.ball x ρ, ENNReal.ofReal (Real.exp (-‖y - x₀‖ ^ 2 / 4)) := by
  have hv0 : volume (Metric.ball x ρ) ≠ 0 := (Metric.measure_ball_pos _ _ hρ).ne'
  have hvt : volume (Metric.ball x ρ) ≠ ⊤ := measure_ball_lt_top.ne
  set J := ∫⁻ y in Metric.ball x ρ, ENNReal.ofReal (Real.exp (-‖y - x₀‖ ^ 2 / 4)) with hJ
  -- pointwise: the value at `y` is at most `e²` times the mean over the larger ball
  have h1 : ∀ y ∈ Metric.closedBall x r, volume (Metric.ball x ρ) * ENNReal.ofReal (Real.exp (-(1 * ‖y - x₀‖ ^ 2) / 2)) ≤ ENNReal.ofReal (Real.exp 2) * J := fun y hy => by
    rw [mul_comm, ← setLIntegral_const, hJ, ← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_mono (by fun_prop) fun z hz => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h2 : ‖z - x₀‖ ≤ ‖y - x₀‖ + 2 := by
      have e1 := dist_triangle4 z x y x₀
      rw [dist_eq_norm z x₀, dist_eq_norm y x₀] at e1
      have e2 := Metric.mem_ball.1 hz
      have e3 := Metric.mem_closedBall'.1 hy
      linarith
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [sq_nonneg (‖y - x₀‖ - 2)]
  have h4 : volume (Metric.ball x ρ) * ∫⁻ y in Metric.closedBall x r, ENNReal.ofReal (Real.exp (-(1 * ‖y - x₀‖ ^ 2) / 2)) ≤
      ENNReal.ofReal (Real.exp 2) * J * volume (Metric.closedBall x r) := by
    rw [← lintegral_const_mul _ (by fun_prop), ← setLIntegral_const]
    exact setLIntegral_mono measurable_const h1
  have h5 : volume (Metric.closedBall x r) = ENNReal.ofReal ((r / ρ) ^ d) * volume (Metric.ball x ρ) := by
    rw [Measure.addHaar_closedBall _ _ hr, Measure.addHaar_ball_of_pos _ _ hρ, finrank_euclideanSpace_fin, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_pow,
      div_mul_cancel₀ _ (by positivity)]
  rw [h5] at h4
  refine (ENNReal.mul_le_mul_iff_right hv0 hvt).1 (h4.trans (le_of_eq ?_))
  rw [ENNReal.ofReal_mul (by positivity)]; ring

/-- **l. 10268–10277**: the mass of the `4r`-neighbourhoods of the sites, `r = ιℓ` -/
theorem mass_near_sites (d : ℕ) [NeZero d] (L : ℝ) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ ∀ p ∈ targetClass (V := E d) 2 1 L,
    ∀ (n : ℕ) (x : Fin n → E d) (l ι : ℝ), 0 < l → l ≤ 1 → 0 < ι → ι < c / 16 → 4 * (ι * l) < 1 → (∀ i j, i ≠ j → c * l ≤ dist (x i) (x j)) →
      p.meas.real (⋃ i, Metric.closedBall (x i) (4 * (ι * l))) ≤ C * ι ^ d := by
  rcases le_or_gt L 0 with hL | hL
  · exact ⟨1, one_pos, fun p hp => absurd (le_of_mem_targetClass hp) (by linarith)⟩
  set c' := min c 1 / 3 with hc'
  have hc0 : 0 < c' := by positivity
  have hc1 : c' ≤ 1 / 3 := by have := min_le_right c 1; linarith
  have hc2 : c' ≤ c / 3 := by have := min_le_left c 1; linarith
  have iG (x₀ : E d) : Integrable fun y : E d => Real.exp (-‖y - x₀‖ ^ 2 / 4) :=
    ((integrable_exp_neg_mul_sq_norm (V := E d) (b := 1 / 4) (by norm_num)).comp_sub_right x₀).congr (ae_of_all _ fun y => by simp only; congr 1; ring)
  set I := ∫ y : E d, Real.exp (-‖y‖ ^ 2 / 4) with hI
  have hI0 : 0 < I := integral_exp_pos (by simpa using iG 0)
  set M := (L / (2 * Real.pi)) ^ (d / 2 : ℝ) with hM
  have hM0 : 0 < M := by positivity
  refine ⟨M * ((4 / c') ^ d * Real.exp 2) * I, by positivity, fun p hp n x l ι hl hl1 hι hιc hr hx => ?_⟩
  obtain ⟨x₀, h0⟩ := exists_density_majorant one_pos hL hp
  have hρ : 0 < c' * l := by positivity
  have hρ1 : c' * l ≤ 1 / 3 := by nlinarith
  have hdis : Pairwise (Function.onFun Disjoint fun i => Metric.ball (x i) (c' * l)) := fun i j hij =>
    Metric.ball_disjoint_ball (by have := hx i j hij; nlinarith)
  have h1 : ∫⁻ y in ⋃ i, Metric.closedBall (x i) (4 * (ι * l)), ENNReal.ofReal (Real.exp (-(1 * ‖y - x₀‖ ^ 2) / 2)) ≤
      ENNReal.ofReal ((4 / c') ^ d * Real.exp 2 * ι ^ d) * ENNReal.ofReal I := by
    refine (lintegral_iUnion_le _ _).trans ?_
    have h2 (i : Fin n) := lintegral_closedBall_gaussian_le (x i) x₀ (r := 4 * (ι * l)) (ρ := c' * l) (by positivity) hρ (by linarith)
    refine (tsum_le_tsum h2).trans ?_
    rw [ENNReal.tsum_mul_left, ← lintegral_iUnion (fun _ => measurableSet_ball) hdis]
    have e1 : (4 * (ι * l) / (c' * l)) ^ d * Real.exp 2 = (4 / c') ^ d * Real.exp 2 * ι ^ d := by
      rw [show 4 * (ι * l) / (c' * l) = 4 / c' * ι by field_simp, mul_pow]; ring
    rw [e1]
    refine mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)) _
    rw [← ofReal_integral_eq_lintegral_ofReal (iG x₀) (ae_of_all _ fun _ => (Real.exp_pos _).le), hI]
    congr 1
    exact integral_sub_right_eq_self (fun y : E d => Real.exp (-‖y‖ ^ 2 / 4)) x₀
  have h3 := (h0 _).trans (mul_le_mul_right h1 _)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at h3
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h3).trans (le_of_eq ?_)
  ring

end SGF
