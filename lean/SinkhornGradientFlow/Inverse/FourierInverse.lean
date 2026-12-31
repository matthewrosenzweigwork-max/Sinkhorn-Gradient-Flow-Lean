module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Inverse.SmoothedDensity
public import SinkhornGradientFlow.Inverse.SmoothedLaw
public import SinkhornGradientFlow.Inverse.CommonPart

/-! # Lemma 4.3 (`inverse-gauss`, line 4483)

The squared Wasserstein distance is at most `C R⁻² + C e^{C R²} S_ε(q,p)^{1/2}` for laws with a common bound on an
exponential square moment. Both laws are smoothed at scale `1/R`; the densities of the smoothed laws differ
by at most a multiple of `S_ε(q,p)^{1/2}`, and the two laws are coupled through their common part. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF Smoothing
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

theorem sinkhornDiv_comm {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (ε : Coeff) (q ν : PTwo V) : sinkhornDiv ε q ν = sinkhornDiv ε ν q := by
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q ν
  rw [sinkhornDiv_eq_payoff, sinkhornDiv_eq_payoff, (payoff_spec ε q ν).1 f g h,
    (payoff_spec ε ν q).1 g f h.swap]
  ring

variable {d : ℕ}

/-- the second moment of the positive part of the difference of two densities -/
theorem lintegral_sq_sub_le {ρ σ : E d → ℝ≥0∞} (hρ : Measurable ρ) (hσ : Measurable σ) {Δ : ℝ≥0∞}
    (h : ∀ x, ρ x ≤ σ x + Δ) (T : ℝ) :
    ∫⁻ x, ‖x‖ₑ ^ 2 ∂(volume.withDensity fun x => ρ x - σ x) ≤
      ENNReal.ofReal (T ^ 2) * Δ * volume (Metric.closedBall (0 : E d) T) +
        ∫⁻ x in {x : E d | T < ‖x‖}, ‖x‖ₑ ^ 2 ∂(volume.withDensity ρ) := by
  have h1 : Measurable fun x : E d => ‖x‖ₑ ^ 2 := by fun_prop
  have hS : MeasurableSet {x : E d | T < ‖x‖} := measurableSet_lt measurable_const measurable_norm
  have hc : {x : E d | T < ‖x‖}ᶜ = Metric.closedBall (0 : E d) T := by
    ext x; simp
  have hd : Measurable fun x => ρ x - σ x := hρ.sub hσ
  rw [lintegral_withDensity_eq_lintegral_mul _ hd h1, ← lintegral_add_compl _ hS, hc, add_comm,
    restrict_withDensity hS, lintegral_withDensity_eq_lintegral_mul _ hρ h1]
  gcongr ?_ + ?_
  · rw [← setLIntegral_const]
    refine setLIntegral_mono measurable_const fun x hx => ?_
    rw [Pi.mul_apply, mul_comm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    have hx' : ‖x‖ ≤ T := by simpa using hx
    gcongr
    exact tsub_le_iff_left.2 (h x)
  · refine lintegral_mono fun x => ?_
    simp only [Pi.mul_apply]
    gcongr
    exact tsub_le_self

/-- transport cost of two laws with densities that are close everywhere -/
theorem dist_sq_le_of_density {μ ν : PTwo (E d)} {ρ σ : E d → ℝ≥0∞} (hρ : Measurable ρ) (hσ : Measurable σ)
    (hμ : μ.meas = volume.withDensity ρ) (hν : ν.meas = volume.withDensity σ) {Δ : ℝ≥0∞}
    (h1 : ∀ x, ρ x ≤ σ x + Δ) (h2 : ∀ x, σ x ≤ ρ x + Δ) (T : ℝ) :
    ENNReal.ofReal (dist μ ν ^ 2) ≤ 2 * ((ENNReal.ofReal (T ^ 2) * Δ * volume (Metric.closedBall (0 : E d) T) +
        ∫⁻ x in {x : E d | T < ‖x‖}, ‖x‖ₑ ^ 2 ∂μ.meas) +
      (ENNReal.ofReal (T ^ 2) * Δ * volume (Metric.closedBall (0 : E d) T) +
        ∫⁻ x in {x : E d | T < ‖x‖}, ‖x‖ₑ ^ 2 ∂ν.meas)) := by
  have e : ∀ {ρ σ : E d → ℝ≥0∞}, Measurable ρ → Measurable σ → volume.withDensity ρ =
      volume.withDensity (fun x => min (ρ x) (σ x)) + volume.withDensity fun x => ρ x - σ x := by
    intro ρ σ hρ hσ
    rw [← withDensity_add_left (hρ.min hσ)]
    congr 1
    funext x
    rw [Pi.add_apply, add_comm, tsub_add_min]
  have hμ' := hμ.trans (e hρ hσ)
  have hν' := hν.trans (e hσ hρ)
  simp_rw [min_comm (σ _)] at hν'
  refine (dist_sq_le_of_common hμ' hν').trans ?_
  rw [hμ, hν]
  gcongr
  · exact lintegral_sq_sub_le hρ hσ h1 T
  · exact lintegral_sq_sub_le hσ hρ h2 T

theorem fourier_inverse (d : ℕ) (ε : Coeff) (b B : ℝ) (hb : 0 < b) : ∃ C : ℝ, ∀ q p : PTwo (E d),
    ∫⁻ x, ENNReal.ofReal (Real.exp (b * ‖x‖ ^ 2)) ∂(q.meas + p.meas) ≤ ENNReal.ofReal B → ∀ R ≥ 1,
    dist q p ^ 2 ≤ C / R ^ 2 + C * Real.exp (C * R ^ 2) * √(sinkhornDiv ε q p) := by
  have hε := ε.2
  have hm := mass_pos
  have hm2 := m2_nonneg
  set B' := max B 0 with hB'
  have hB0 : 0 ≤ B' := le_max_right _ _
  set κ : ℝ := (volume (Metric.ball (0 : E d) 1)).toReal with hκ
  have hκ0 : 0 ≤ κ := ENNReal.toReal_nonneg
  set C₁ : ℝ := 54 * (d * m2) + 384 * B' / b ^ 2 with hC₁
  set C₂ : ℝ := 48 * κ * mass⁻¹ ^ d * √(2 / ε.1) with hC₂
  set C₃ : ℝ := (2 + 2 * d) + d * ε.1 / 2 with hC₃
  have h1 : 0 ≤ C₁ := by positivity
  have h2 : 0 ≤ C₂ := by positivity
  have h3 : 0 ≤ C₃ := by positivity
  refine ⟨C₁ + C₂ + C₃, fun q p hqp R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have ha : 0 < R⁻¹ := inv_pos.2 hR0
  obtain ⟨μ, hμ, hqμ⟩ := exists_smoothed ha q
  obtain ⟨ν, hν, hpν⟩ := exists_smoothed ha p
  set S := sinkhornDiv ε q p with hS
  set N2 : ℝ := d * (R⁻¹ ^ 2 * m2) with hN2
  have hN0 : 0 ≤ N2 := by positivity
  set δ : ℝ := 4 * (R⁻¹⁻¹ * (Real.exp (ε.1 / R⁻¹ ^ 2 / 2) / mass)) ^ d * √(2 * S / ε.1) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  -- the distance of the smoothed laws
  have hdens : ∀ r : PTwo (E d), Measurable fun x => ∫⁻ y, ENNReal.ofReal (kd R⁻¹ 0 (x - y)) ∂r.meas := fun r =>
    Measurable.lintegral_prod_right' (f := fun z : E d × E d => ENNReal.ofReal (kd R⁻¹ 0 (z.1 - z.2)))
      (by have := (continuous_kd (d := d) R⁻¹ 0).measurable; fun_prop)
  have hd := dist_sq_le_of_density (hdens q) (hdens p) (hμ.trans (conv_kdLaw q)) (hν.trans (conv_kdLaw p))
    (Δ := ENNReal.ofReal δ) (lintegral_kd_le ε ha q p)
    (fun x => by have := lintegral_kd_le ε ha p q x; rwa [sinkhornDiv_comm ε p q] at this) R
  clear_value δ
  have hvol : volume (Metric.closedBall (0 : E d) R) = ENNReal.ofReal (R ^ d * κ) := by
    rw [Measure.addHaar_closedBall _ _ hR0.le, finrank_euclideanSpace_fin, ENNReal.ofReal_mul (by positivity), hκ,
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have hBB : ENNReal.ofReal B ≤ ENNReal.ofReal B' := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hmom : ∀ {r t : PTwo (E d)}, t.meas = r.meas ∗ kdLaw d R⁻¹ → r.meas ≤ q.meas + p.meas →
      ∫⁻ x in {x : E d | R < ‖x‖}, ‖x‖ₑ ^ 2 ∂t.meas ≤ ENNReal.ofReal (32 / (b ^ 2 * R ^ 2) * B' + 4 * N2) := by
    intro r t ht hr
    rw [ht, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (p := 4) (by norm_num), ENNReal.ofReal_ofNat]
    refine (lintegral_tail_smoothed_le hb hR0 ha r).trans ?_
    gcongr
    exact ((lintegral_mono' hr le_rfl).trans hqp).trans hBB
  have hd1 : dist μ ν ^ 2 ≤ 2 * ((R ^ 2 * δ * (R ^ d * κ) + (32 / (b ^ 2 * R ^ 2) * B' + 4 * N2)) +
      (R ^ 2 * δ * (R ^ d * κ) + (32 / (b ^ 2 * R ^ 2) * B' + 4 * N2))) := by
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hd.trans ?_)
    rw [hvol, ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (p := R ^ 2 * δ * (R ^ d * κ)) (by positivity) (by positivity),
      ENNReal.ofReal_mul (p := R ^ 2 * δ) (by positivity), ENNReal.ofReal_mul (p := R ^ 2) (by positivity)]
    gcongr
    · exact hmom hμ (Measure.le_add_right le_rfl)
    · exact hmom hν (Measure.le_add_left le_rfl)
  have htri : dist q p ^ 2 ≤ 3 * (N2 + dist μ ν ^ 2 + N2) := by
    have h4 : dist q p ≤ dist q μ + dist μ ν + dist p ν := by
      have := dist_triangle4 q μ ν p
      rwa [dist_comm ν p] at this
    have h5 : dist q p ^ 2 ≤ (dist q μ + dist μ ν + dist p ν) ^ 2 := by gcongr
    nlinarith [sq_nonneg (dist q μ - dist μ ν), sq_nonneg (dist q μ - dist p ν), sq_nonneg (dist μ ν - dist p ν)]
  -- the constants
  have e1 : 54 * N2 + 384 * B' / (b ^ 2 * R ^ 2) = C₁ / R ^ 2 := by
    rw [hN2, hC₁]; field_simp
  have e2 : 12 * (R ^ 2 * δ * (R ^ d * κ)) = C₂ * (R ^ (2 + 2 * d) * Real.exp (d * ε.1 / 2 * R ^ 2)) * √S := by
    have e3 : Real.exp (d * ε.1 / 2 * R ^ 2) = Real.exp (ε.1 / R⁻¹ ^ 2 / 2) ^ d := by
      rw [← Real.exp_natCast_mul]; congr 1; field_simp
    have e4 : √(2 * S / ε.1) = √(2 / ε.1) * √S := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    rw [hδ, hC₂, e3, e4, inv_inv, mul_pow, div_pow, inv_pow, pow_add, pow_mul']
    ring
  have e5 : R ^ (2 + 2 * d) * Real.exp (d * ε.1 / 2 * R ^ 2) ≤ Real.exp (C₃ * R ^ 2) := by
    have h6 : R ≤ Real.exp (R ^ 2) := by
      have := Real.add_one_le_exp (R ^ 2)
      nlinarith
    calc _ ≤ Real.exp (R ^ 2) ^ (2 + 2 * d) * Real.exp (d * ε.1 / 2 * R ^ 2) := by gcongr
      _ = _ := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add, hC₃]; congr 1; push_cast; ring
  have h7 : dist q p ^ 2 ≤ C₁ / R ^ 2 + C₂ * (R ^ (2 + 2 * d) * Real.exp (d * ε.1 / 2 * R ^ 2)) * √S := by
    rw [← e1, ← e2]
    have h8 : 32 / (b ^ 2 * R ^ 2) * B' = 32 * (B' / (b ^ 2 * R ^ 2)) := by ring
    have h9 : 384 * B' / (b ^ 2 * R ^ 2) = 384 * (B' / (b ^ 2 * R ^ 2)) := by ring
    rw [h8] at hd1
    rw [h9]
    linarith [htri, hd1]
  refine h7.trans ?_
  gcongr ?_ / _ + ?_ * _
  · linarith
  · calc C₂ * (R ^ (2 + 2 * d) * Real.exp (d * ε.1 / 2 * R ^ 2)) ≤ C₂ * Real.exp (C₃ * R ^ 2) := by gcongr
      _ ≤ _ := by gcongr <;> linarith

end SGF
