module
public import SinkhornGradientFlow.Strict.RowPotential
public import SinkhornGradientFlow.Flow.CrossRow
public import SinkhornGradientFlow.Flow.Wellposed
public import SinkhornGradientFlow.Flow.StationaryDensity

/-! # Velocities near infinity (Corollary 5.3, l. 6047–6060)

The self mean of a law with bounded support is bounded, and the component of the cross mean along `x` tends to infinity as `|x| → ∞` for a
target with a positive density. So the velocity of a finite law points outwards on large spheres. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {m : ℝ} {p q ν s : PTwo V} {ε : Coeff}

/-- conditional means lie in every ball carrying the second marginal -/
theorem norm_condMean_le_of_ae (hν : HasGaussianMoment ν.meas ∨ ν = q) {R : ℝ} (h : ∀ᵐ y ∂ν.meas, ‖y‖ ≤ R) (x : V) :
    ‖condMean ε q ν x‖ ≤ R := by
  obtain ⟨f, g, hd⟩ := exists_isDualPair ε q ν
  have hP := hd.isProbabilityMeasure_rowLaw hν x
  rw [hd.condMean_eq]
  refine (norm_integral_le_of_norm_le_const (C := R) ?_).trans (by simp)
  exact (tilted_absolutelyContinuous ν.meas _).ae_le h

/-- the velocity of a law of bounded support points outwards on every large sphere -/
theorem exists_forall_inner_velocity_pos (hm : 0 < m) (hp : IsStronglyLogConcave m p) (ε : Coeff) {Rs : ℝ}
    (hs : ∀ᵐ y ∂s.meas, ‖y‖ ≤ Rs) : ∃ R₀ : ℝ, ∀ x : V, R₀ ≤ ‖x‖ → 0 < ⟪x, velocity ε s p x⟫ := by
  have hε := ε.2
  have hp' := hp.hasGaussianMoment hm
  have hRs : 0 ≤ Rs := by
    obtain ⟨y, hy⟩ := hs.exists
    exact (norm_nonneg y).trans hy
  obtain ⟨f, g, hd⟩ := exists_isDualPair ε s p
  have hI := fun x => (hd.rowFinite (.inl hp') x).1
  set Z : V → ℝ := fun x => ∫ y, Real.exp ((⟪x, y⟫ - g y) / ε.1) ∂p.meas with hZ
  by_contra! hcon
  choose x hx1 hx2 using fun j : ℕ => hcon (j + 1)
  have hx0 : ∀ j, 0 < ‖x j‖ := fun j => lt_of_lt_of_le (by positivity) (hx1 j)
  -- the partition function grows at most like `e^{R_s |x|/ε}` along the sequence
  have h1 : ∀ j, Z (x j) ≤ Z 0 * Real.exp (‖x j‖ * Rs / ε.1) := fun j => by
    have h2 := hd.inner_condMean_le (.inl hp') (x j) 0
    rw [zero_sub, inner_neg_left] at h2
    have h3 : ⟪x j, condMean ε s s (x j)⟫ ≤ ‖x j‖ * Rs := (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_condMean_le_of_ae (.inr rfl) hs _) (norm_nonneg _))
    have h4 := hx2 j
    rw [velocity, inner_sub_right] at h4
    have h5 : rowPotential ε p g (x j) ≤ rowPotential ε p g 0 + ‖x j‖ * Rs := by linarith
    have h6 := Real.exp_le_exp.2 (div_le_div_of_nonneg_right h5 hε.le)
    rwa [add_div, Real.exp_add, exp_rowPotential (hI _), exp_rowPotential (hI _)] at h6
  -- a limit direction
  obtain ⟨θ, hθ, σ, hσ, hlim⟩ := (isCompact_sphere (0 : V) 1).tendsto_subseq (x := fun j => ‖x j‖⁻¹ • x j) fun j => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hx0 j).ne']
  rw [mem_sphere_zero_iff_norm] at hθ
  set B := Metric.ball ((Rs + 2) • θ) 1 with hB
  have hBpos : 0 < p.meas B := by
    rw [pos_iff_ne_zero]
    exact fun h0 => (Metric.measure_ball_pos volume ((Rs + 2) • θ) one_pos).ne' (hp.volume_absolutelyContinuous hm h0)
  have hB1 : ∀ y ∈ B, Rs + 1 ≤ ⟪θ, y⟫ ∧ ‖y‖ ≤ Rs + 3 := fun y hy => by
    have h2 : ‖y - (Rs + 2) • θ‖ ≤ 1 := (mem_ball_iff_norm.1 hy).le
    have h3 : ⟪θ, y⟫ = ⟪θ, y - (Rs + 2) • θ⟫ + (Rs + 2) := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hθ]; ring
    have h4 := (abs_le.1 (abs_real_inner_le_norm θ (y - (Rs + 2) • θ))).1
    rw [hθ, one_mul] at h4
    have h5 : ‖(Rs + 2) • θ‖ = Rs + 2 := by rw [norm_smul, hθ, mul_one, Real.norm_of_nonneg (by linarith)]
    exact ⟨by linarith, by linarith [norm_le_norm_sub_add y ((Rs + 2) • θ)]⟩
  set β := ∫ y in B, Real.exp ((⟪(0 : V), y⟫ - g y) / ε.1) ∂p.meas with hβ
  have hβ0 : 0 < β := by
    have : NeZero (p.meas.restrict B) := ⟨fun h0 => hBpos.ne' (Measure.restrict_eq_zero.1 h0)⟩
    exact integral_exp_pos (hI 0).integrableOn
  -- the lower bound
  have h7 : ∀ᶠ j in atTop, ‖‖x (σ j)‖⁻¹ • x (σ j) - θ‖ * (Rs + 3) < 1 / 2 := by
    have h8 := (tendsto_iff_norm_sub_tendsto_zero.1 hlim).mul_const (Rs + 3)
    rw [zero_mul] at h8
    exact h8.eventually (gt_mem_nhds (by norm_num))
  have h9 : ∀ᶠ j in atTop, β * Real.exp (‖x (σ j)‖ * (1 / (2 * ε.1))) ≤ Z 0 := by
    filter_upwards [h7] with j hj
    set X := x (σ j) with hX
    have hX0 : 0 < ‖X‖ := hx0 _
    have h10 : ∀ y ∈ B, ‖X‖ * (Rs + 1 / 2) ≤ ⟪X, y⟫ := fun y hy => by
      obtain ⟨b1, b2⟩ := hB1 y hy
      have e : ⟪X, y⟫ = ‖X‖ * (⟪θ, y⟫ + ⟪‖X‖⁻¹ • X - θ, y⟫) := by
        rw [← inner_add_left, add_sub_cancel, real_inner_smul_left, mul_inv_cancel_left₀ hX0.ne']
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ hX0.le
      have h11 := (abs_le.1 (abs_real_inner_le_norm (‖X‖⁻¹ • X - θ) y)).1
      have h12 : ‖‖X‖⁻¹ • X - θ‖ * ‖y‖ ≤ ‖‖X‖⁻¹ • X - θ‖ * (Rs + 3) := mul_le_mul_of_nonneg_left b2 (norm_nonneg _)
      linarith
    have h13 : β * Real.exp (‖X‖ * (Rs + 1 / 2) / ε.1) ≤ Z X := by
      calc _ = ∫ y in B, Real.exp ((⟪(0 : V), y⟫ - g y) / ε.1) * Real.exp (‖X‖ * (Rs + 1 / 2) / ε.1) ∂p.meas := by
            rw [integral_mul_const]
        _ ≤ ∫ y in B, Real.exp ((⟪X, y⟫ - g y) / ε.1) ∂p.meas := by
            refine setIntegral_mono_on ((hI 0).integrableOn.mul_const _) (hI X).integrableOn Metric.isOpen_ball.measurableSet fun y hy => ?_
            rw [← Real.exp_add, ← add_div, inner_zero_left]
            exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith [h10 y hy]) hε.le)
        _ ≤ _ := setIntegral_le_integral (hI X) (ae_of_all _ fun _ => (Real.exp_pos _).le)
    have h14 := h13.trans (h1 (σ j))
    have e2 : Real.exp (‖X‖ * (Rs + 1 / 2) / ε.1) = Real.exp (‖X‖ * (1 / (2 * ε.1))) * Real.exp (‖X‖ * Rs / ε.1) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    rw [e2, ← mul_assoc] at h14
    exact le_of_mul_le_mul_right h14 (Real.exp_pos _)
  have h15 : Tendsto (fun j => β * Real.exp (‖x (σ j)‖ * (1 / (2 * ε.1)))) atTop atTop := by
    refine Tendsto.const_mul_atTop hβ0 (Real.tendsto_exp_atTop.comp (Tendsto.atTop_mul_const (by positivity) ?_))
    refine tendsto_atTop_mono (fun j => (?_ : (j : ℝ) ≤ ‖x (σ j)‖)) tendsto_natCast_atTop_atTop
    have h16 : (j : ℝ) ≤ σ j := Nat.cast_le.2 (hσ.id_le j)
    linarith [hx1 (σ j)]
  obtain ⟨j, hj1, hj2⟩ := (h9.and (h15.eventually_gt_atTop (Z 0))).exists
  exact absurd hj1 (not_le.2 hj2)

end SGF
