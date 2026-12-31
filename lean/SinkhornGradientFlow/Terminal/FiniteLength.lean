module
public import SinkhornGradientFlow.Terminal.Orbits
import SinkhornGradientFlow.Functional.Lojasiewicz.Convergence
import TauCeti.Analysis.Calculus.Morse.Lojasiewicz

/-! # The gradient inequality along the trajectories and their finite length

Manuscript, Section 6.2, (sc:loj) and lines 8268–8301. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace Gradient
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

/-- concavity of `s ↦ s^θ` -/
theorem mul_rpow_mul_sub_le {θ s s' : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (hs : 0 < s) (hs' : 0 ≤ s') :
    θ * s ^ (θ - 1) * (s - s') ≤ s ^ θ - s' ^ θ := by
  have h3 := _root_.rpow_one_add_le_one_add_mul_self (s := s' / s - 1)
    (by linarith [div_nonneg hs' hs.le]) hθ.1.le hθ.2.le
  rw [add_sub_cancel, Real.div_rpow hs' hs.le, div_le_iff₀ (Real.rpow_pos_of_pos hs _)] at h3
  have h4 : s ^ θ = s ^ (θ - 1) * s := by rw [← Real.rpow_add_one hs.ne', sub_add_cancel]
  have : (1 + θ * (s' / s - 1)) * s ^ θ = s ^ θ - θ * s ^ (θ - 1) * (s - s') := by
    rw [h4]; field_simp; ring
  linarith

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {N : ℕ} [NeZero N] (ε : Coeff) {ν : PTwo V}

theorem norm_gradient_scaled (hν : ν.meas.support.Finite) (X : Fin N → V) :
    ‖∇ (scaledEnergy ε ν) (scaled X)‖ = avgNorm (posVelocity ε ν X) := by
  rw [gradient_scaledEnergy ε hν, norm_neg, unscaled_scaled, norm_scaled]

/-- **(sc:loj) and finite length**, discrete time. With `E_*` the limiting energy and `e = E - E_*`: for all large `k`,
`‖∇E(X^k)‖₂ ≥ c e(X^k)^{1-θ}` and `∑_{j≥k} ‖X^{j+1} - X^j‖₂ ≤ 2 e(X^k)^θ / (cθ)` -/
theorem finite_length_step (hν : ν.meas.support.Finite) {h : ℝ} (hh : 0 < h) (hh' : h < (descentConst N)⁻¹)
    {X : ℕ → Fin N → V} (hX : ∀ k, X (k + 1) = particleStep ε ν h (X k)) :
    ∃ e₀ c θ : ℝ, 0 < c ∧ θ ∈ Ioo (0 : ℝ) 1 ∧
      Tendsto (fun k => sinkhornDiv ε (empirical (X k)) ν) atTop (𝓝 e₀) ∧
      (∀ k, e₀ ≤ sinkhornDiv ε (empirical (X k)) ν) ∧
      Summable (fun j => avgNorm (X (j + 1) - X j)) ∧
      ∀ᶠ k in atTop, c * (sinkhornDiv ε (empirical (X k)) ν - e₀) ^ (1 - θ) ≤ avgNorm (posVelocity ε ν (X k)) ∧
        ∑' j, avgNorm (X (k + j + 1) - X (k + j)) ≤ 2 * (sinkhornDiv ε (empirical (X k)) ν - e₀) ^ θ / (c * θ) := by
  set f : ℕ → ℝ := fun k => sinkhornDiv ε (empirical (X k)) ν with hf
  obtain ⟨Y, hY⟩ := exists_tendsto_of_step ε hν hh hh' hX
  obtain ⟨R, hR⟩ := exists_norm_scaled_le_of_step ε ν hh hh' hX
  have hlim : Tendsto f atTop (𝓝 (sinkhornDiv ε (empirical Y) ν)) :=
    ((analyticOnNhd_sinkhornDiv_empirical (N := N) ε hν Y (mem_univ _)).continuousAt.tendsto).comp hY
  set e₀ := sinkhornDiv ε (empirical Y) ν
  have hd : ∀ k, 1 / 2 * avgNorm (posVelocity ε ν (X k)) * avgNorm (X (k + 1) - X k) ≤ f k - f (k + 1) := fun k => by
    obtain ⟨h1, h2⟩ := energy_descent_step ε ν hh hh' (X k)
    simp only [hf, hX k]
    rw [← h2]; exact h1
  have hanti : Antitone f := antitone_nat_of_succ_le fun k => by
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (avgNorm_nonneg (posVelocity ε ν (X k))))
      (avgNorm_nonneg (X (k + 1) - X k))
    linarith [hd k]
  have hge : ∀ k, e₀ ≤ f k := hanti.le_of_tendsto hlim
  obtain ⟨θ, hθ, c, hc, hL⟩ := eventually_mul_rpow_le_norm_gradient (X := fun k => scaled (X k))
    (analyticAt_scaledEnergy ε hν) (.of_forall hR) (by simpa only [scaledEnergy_scaled] using hlim)
  obtain ⟨K, hK⟩ := eventually_atTop.1 hL
  have hK' : ∀ k ≥ K, c * (f k - e₀) ^ (1 - θ) ≤ avgNorm (posVelocity ε ν (X k)) := fun k hk => by
    have h1 := hK k hk
    rw [norm_gradient_scaled ε hν, scaledEnergy_scaled, abs_of_nonneg (sub_nonneg.2 (hge k))] at h1
    exact h1
  have hcθ : 0 < c * θ := mul_pos hc hθ.1
  -- one step is bounded by the decrease of a power of the excess energy
  have hstep : ∀ k ≥ K, c * θ / 2 * avgNorm (X (k + 1) - X k) ≤ (f k - e₀) ^ θ - (f (k + 1) - e₀) ^ θ := fun k hk => by
    have h0 : 0 ≤ f (k + 1) - e₀ := sub_nonneg.2 (hge _)
    rcases (sub_nonneg.2 (hge k)).eq_or_lt with h1 | h1
    · have h2 : f (k + 1) = f k := le_antisymm (hanti (Nat.le_succ k)) (by linarith [hge (k + 1)])
      obtain ⟨h3, h4⟩ := energy_descent_step ε ν hh hh' (X k)
      rw [← hX k, show sinkhornDiv ε (empirical (X (k + 1))) ν = sinkhornDiv ε (empirical (X k)) ν from h2, sub_self] at h3
      have h5 : avgNorm (posVelocity ε ν (X k)) ^ 2 = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right h3 (by positivity)) (sq_nonneg _)
      have h6 : X (k + 1) - X k = (0 : ℝ) • (0 : Fin N → V) := by
        rw [hX, particleStep_eq, avgNorm_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 h5), smul_zero, add_zero, sub_self, smul_zero]
      rw [h6, avgNorm_smul, h2, sub_self, abs_zero, zero_mul, mul_zero]
    · refine le_trans ?_ (mul_rpow_mul_sub_le hθ h1 h0)
      have h6 : (f k - e₀) ^ (θ - 1) * (f k - e₀) ^ (1 - θ) = 1 := by rw [← Real.rpow_add h1]; simp
      have h7 : 1 / 2 * (c * (f k - e₀) ^ (1 - θ)) * avgNorm (X (k + 1) - X k) ≤ f k - e₀ - (f (k + 1) - e₀) := by
        refine le_trans ?_ ((hd k).trans_eq (by ring))
        have := avgNorm_nonneg (X (k + 1) - X k)
        gcongr
        exact hK' k hk
      calc c * θ / 2 * avgNorm (X (k + 1) - X k)
          = θ * (f k - e₀) ^ (θ - 1) * (1 / 2 * (c * (f k - e₀) ^ (1 - θ)) * avgNorm (X (k + 1) - X k)) := by
            linear_combination (-(c * θ / 2 * avgNorm (X (k + 1) - X k))) * h6
        _ ≤ _ := mul_le_mul_of_nonneg_left h7 (mul_nonneg hθ.1.le (Real.rpow_nonneg h1.le _))
  have hsum : ∀ k ≥ K, ∀ n, ∑ j ∈ Finset.range n, avgNorm (X (k + j + 1) - X (k + j)) ≤ 2 * (f k - e₀) ^ θ / (c * θ) :=
    fun k hk n => by
      rw [le_div_iff₀ hcθ, Finset.sum_mul]
      have h1 : ∑ j ∈ Finset.range n, avgNorm (X (k + j + 1) - X (k + j)) * (c * θ) ≤
          ∑ j ∈ Finset.range n, 2 * ((f (k + j) - e₀) ^ θ - (f (k + (j + 1)) - e₀) ^ θ) :=
        Finset.sum_le_sum fun j _ => by
          have := hstep (k + j) (hk.trans (Nat.le_add_right _ _))
          rw [← add_assoc]; linarith
      refine h1.trans ?_
      rw [← Finset.mul_sum, Finset.sum_range_sub' fun j => (f (k + j) - e₀) ^ θ, add_zero]
      have := Real.rpow_nonneg (sub_nonneg.2 (hge (k + n))) θ
      linarith
  have hsm : ∀ k ≥ K, Summable fun j => avgNorm (X (k + j + 1) - X (k + j)) := fun k hk =>
    summable_of_sum_range_le (fun _ => avgNorm_nonneg _) (hsum k hk)
  refine ⟨e₀, c, θ, hc, hθ, hlim, hge, ?_, eventually_atTop.2 ⟨K, fun k hk => ⟨hK' k hk, ?_⟩⟩⟩
  · refine (summable_nat_add_iff K).1 ((hsm K le_rfl).congr fun j => ?_)
    rw [add_comm K j]
  · exact Real.tsum_le_of_sum_range_le (fun _ => avgNorm_nonneg _) (hsum k hk)

/-- **(sc:loj) and finite length**, continuous time: for all large `T`, `‖∇E(X(T))‖₂ ≥ c e(X(T))^{1-θ}` and
`∫_T^∞ ‖X'(t)‖₂ dt ≤ e(X(T))^θ / (cθ)`; here `X' = V_{q_X,ν}(X)` -/
theorem finite_length_flow (hν : ν.meas.support.Finite) {x : ℝ → Fin N → V}
    (hx : ∀ t ≥ 0, HasDerivWithinAt x (posVelocity ε ν (x t)) (Ici 0) t) :
    ∃ e₀ c θ : ℝ, 0 < c ∧ θ ∈ Ioo (0 : ℝ) 1 ∧
      Tendsto (fun t => sinkhornDiv ε (empirical (x t)) ν) atTop (𝓝 e₀) ∧
      (∀ t ≥ 0, e₀ ≤ sinkhornDiv ε (empirical (x t)) ν) ∧
      ∀ᶠ T in atTop, c * (sinkhornDiv ε (empirical (x T)) ν - e₀) ^ (1 - θ) ≤ avgNorm (posVelocity ε ν (x T)) ∧
        IntegrableOn (fun t => avgNorm (posVelocity ε ν (x t))) (Ioi T) ∧
        ∫ t in Ioi T, avgNorm (posVelocity ε ν (x t)) ≤ (sinkhornDiv ε (empirical (x T)) ν - e₀) ^ θ / (c * θ) := by
  obtain ⟨Y, hY⟩ := exists_tendsto_of_flow ε hν hx
  have hlim : Tendsto (fun t => sinkhornDiv ε (empirical (x t)) ν) atTop (𝓝 (sinkhornDiv ε (empirical Y) ν)) :=
    ((analyticOnNhd_sinkhornDiv_empirical (N := N) ε hν Y (mem_univ _)).continuousAt.tendsto).comp hY
  set e₀ := sinkhornDiv ε (empirical Y) ν
  have h1 := isIntegralCurveOn_scaled ε hν hx
  have hdiff : ∀ Z, DifferentiableAt ℝ (scaledEnergy (N := N) ε ν) Z := fun Z => (analyticAt_scaledEnergy ε hν Z).differentiableAt
  have hanti := h1.antitoneOn_comp_neg_gradient (convex_Ici 0) fun t _ => hdiff _
  replace hanti : AntitoneOn (fun t => sinkhornDiv ε (empirical (x t)) ν) (Ici 0) := fun s hs t ht hst => by
    simpa only [Function.comp_def, scaledEnergy_scaled] using hanti hs ht hst
  have hge : ∀ t ≥ 0, e₀ ≤ sinkhornDiv ε (empirical (x t)) ν := fun t ht =>
    le_of_tendsto hlim (eventually_atTop.2 ⟨t, fun u hu => hanti ht (ht.trans hu) hu⟩)
  obtain ⟨R, hR⟩ := (isBounded_sublevel (N := N) ε ν (sinkhornDiv ε (empirical (x 0)) ν)).exists_norm_le
  obtain ⟨θ, hθ, c, hc, hL⟩ := eventually_mul_rpow_le_norm_gradient (X := fun t => scaled (x t)) (l := atTop) (R := R)
    (analyticAt_scaledEnergy ε hν)
    ((eventually_ge_atTop 0).mono fun t ht => hR _ (by simpa using hanti self_mem_Ici ht ht))
    (by simpa only [scaledEnergy_scaled] using hlim)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hL.and (eventually_ge_atTop 0))
  refine ⟨e₀, c, θ, hc, hθ, hlim, hge, eventually_atTop.2 ⟨T₀, fun T hT => ?_⟩⟩
  have h0 : 0 ≤ T := (hT₀ T hT).2
  have h2 := h1.mono (Ici_subset_Ici.2 h0)
  have h3 : ∀ t ∈ Ici T, e₀ ≤ scaledEnergy ε ν (scaled (x t)) := fun t ht => by
    rw [scaledEnergy_scaled]; exact hge t (h0.trans ht)
  have h4 : ∀ t ∈ Ici T, c * (scaledEnergy ε ν (scaled (x t)) - e₀) ^ (1 - θ) ≤ ‖∇ (scaledEnergy ε ν) (scaled (x t))‖ :=
    fun t ht => by
      have := (hT₀ t (hT.trans ht)).1
      rwa [abs_of_nonneg (sub_nonneg.2 (h3 t ht))] at this
  have h5 : (1 : ℝ) - θ < 1 := by linarith [hθ.1]
  have i1 := h2.integrableOn_norm_gradient_Ioi_of_lojasiewicz (fun t _ => hdiff _) hc h5 h3 h4
  have i2 := h2.integral_Ioi_norm_gradient_le_of_lojasiewicz (fun t _ => hdiff _) hc h5 h3 h4
  have h6 := h4 T self_mem_Ici
  simp only [norm_gradient_scaled ε hν, scaledEnergy_scaled, sub_sub_cancel] at i1 i2 h6
  exact ⟨h6, i1, i2⟩

end SGF
