module
public import SinkhornGradientFlow.Flow.TimeIntegralMain
public import SinkhornGradientFlow.Flow.Limits
public import SinkhornGradientFlow.Flow.Orbit
public import SinkhornGradientFlow.Flow.TrackingCompact
public import SinkhornGradientFlow.Inverse.FourierInverse

/-! # The logarithmic rate in the Wasserstein distance

The third part of Theorem 2.3 (manuscript lines 4560–4600): on a sublevel set of the relative entropy,
`W₂(q_t,γ) ≤ C / √(1 + log t)` for `t ≥ 2`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

/-- the choice of the frequency cutoff `R² = 1 + log t / (4C)` -/
theorem exists_log_rate (C D : ℝ) (hC : 0 < C) (hD : 0 ≤ D) : ∃ C' > 0, ∀ t ≥ 1, ∀ w : ℝ,
    (∀ R ≥ 1, w ≤ C / R ^ 2 + C * Real.exp (C * R ^ 2) * √(D / t)) → w ≤ C' / (1 + Real.log t) := by
  set k := min 1 (1 / (4 * C)) with hk
  have hk0 : 0 < k := lt_min one_pos (by positivity)
  refine ⟨C / k + 4 * C * Real.exp C * √D, by positivity, fun t ht w hw => ?_⟩
  have ht0 : 0 < t := by linarith
  have hl := Real.log_nonneg ht
  have hL : 0 < 1 + Real.log t := by linarith
  have h1 : 0 ≤ Real.log t / (4 * C) := by positivity
  have h2 := hw (√(1 + Real.log t / (4 * C))) (Real.one_le_sqrt.2 (by linarith))
  rw [Real.sq_sqrt (by linarith)] at h2
  -- the first term
  have h3 : C / (1 + Real.log t / (4 * C)) ≤ C / k / (1 + Real.log t) := by
    rw [div_div]
    refine div_le_div_of_nonneg_left hC.le (by positivity) ?_
    have h4 : k * Real.log t ≤ Real.log t / (4 * C) := by
      rw [div_eq_mul_one_div, mul_comm]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) hl
    linarith [min_le_left 1 (1 / (4 * C))]
  -- the second term
  set s := t ^ (1 / 4 : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos ht0 _
  have hse : s = Real.exp (Real.log t / 4) := by rw [hs, Real.rpow_def_of_pos ht0]; congr 1; ring
  have hs4 : 1 + Real.log t ≤ 4 * s := by
    have := Real.add_one_le_exp (Real.log t / 4); rw [← hse] at this; linarith
  have hst : √t = s * s := by
    rw [Real.sqrt_eq_iff_mul_self_eq ht0.le (by positivity), hse, ← Real.exp_add, ← Real.exp_add]
    refine (Real.exp_log ht0).symm.trans ?_
    congr 1; ring
  have h5 : C * Real.exp (C * (1 + Real.log t / (4 * C))) * √(D / t) ≤ 4 * C * Real.exp C * √D / (1 + Real.log t) := by
    have h6 : Real.exp (C * (1 + Real.log t / (4 * C))) = Real.exp C * s := by
      rw [hse, ← Real.exp_add]; congr 1; field_simp
    rw [h6, Real.sqrt_div hD, hst, le_div_iff₀ hL]
    calc _ = C * Real.exp C * √D * ((1 + Real.log t) / s) := by field_simp
      _ ≤ C * Real.exp C * √D * 4 := by
        gcongr; rw [div_le_iff₀ hs0]; exact hs4
      _ = _ := by ring
  calc w ≤ _ := h2
    _ ≤ C / k / (1 + Real.log t) + 4 * C * Real.exp C * √D / (1 + Real.log t) := add_le_add h3 h5
    _ = _ := by ring

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V}

/-- the second moment is controlled by a Gaussian moment -/
theorem integral_norm_sq_le_of_lintegral_exp {b B : ℝ} (hb : 0 < b) (hB : 0 ≤ B) {r : PTwo V}
    (h : ∫⁻ x, ENNReal.ofReal (Real.exp (b * ‖x‖ ^ 2)) ∂r.meas ≤ ENNReal.ofReal B) : ∫ x, ‖x‖ ^ 2 ∂r.meas ≤ B / b := by
  have hi : Integrable (fun x => Real.exp (b * ‖x‖ ^ 2)) r.meas := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (Real.exp_pos _).le)]
    exact h.trans_lt ENNReal.ofReal_lt_top
  have h1 : ∫ x, Real.exp (b * ‖x‖ ^ 2) ∂r.meas ≤ B := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (Real.exp_pos _).le)] at h
    exact (ENNReal.ofReal_le_ofReal_iff hB).1 h
  have h2 : b * ∫ x, ‖x‖ ^ 2 ∂r.meas ≤ ∫ x, Real.exp (b * ‖x‖ ^ 2) ∂r.meas := by
    rw [← integral_const_mul]
    exact integral_mono (r.integrable_sq.const_mul b) hi fun x => by linarith [Real.add_one_le_exp (b * ‖x‖ ^ 2)]
  rw [le_div_iff₀ hb]; linarith

/-- **the law of the integral in (duhamel)** has a uniform Gaussian moment and is exponentially close to the flow -/
theorem exists_uniform_remainder (ε : Coeff) (hp : HasGaussianMoment p.meas) :
    ∃ b > 0, ∃ B ≥ 0, ∀ q, IsFlow (fun _ => ε) p q → ∀ t ≥ 0, ∃ r : PTwo V,
      ∫⁻ x, ENNReal.ofReal (Real.exp (b * ‖x‖ ^ 2)) ∂(r.meas + p.meas) ≤ ENNReal.ofReal B ∧
      dist (q t) r ≤ Real.exp (-t) * √(∫ x, ‖x‖ ^ 2 ∂(q 0).meas) := by
  obtain ⟨b, hb, hb', hsb⟩ := exists_sourceBound_ne_top ε hp
  obtain ⟨a, ha, hi⟩ := hp
  set c := min a b with hc
  have hc0 : 0 < c := lt_min ha hb
  have hmono {s : ℝ} (hs : c ≤ s) (μ : Measure V) : ∫⁻ x, ENNReal.ofReal (Real.exp (c * ‖x‖ ^ 2)) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (s * ‖x‖ ^ 2)) ∂μ := lintegral_mono fun x => by gcongr
  set G := ∫⁻ x, ENNReal.ofReal (Real.exp (a * ‖x‖ ^ 2)) ∂p.meas with hG
  have hGt : G ≠ ⊤ := by
    have := hi.2
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (Real.exp_pos _).le)] at this
    exact this.ne
  refine ⟨c, hc0, (sourceBound ε p b + G).toReal, ENNReal.toReal_nonneg, fun q hq t ht => ?_⟩
  obtain ⟨Ω, _, P, _, X, hqX, hX⟩ := hq.exists_decomposition hb hb'
  refine ⟨lawOf (X t - Real.exp (-t) • X 0), ?_, ?_⟩
  · rw [ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨hsb, hGt⟩), lintegral_add_measure]
    refine add_le_add ((hmono (min_le_right _ _) _).trans ?_) (hmono (min_le_left _ _) _)
    rw [lawOf_meas, lintegral_map (by fun_prop) (Lp.stronglyMeasurable _).measurable]
    exact mem_expBall.1 (hX t ht)
  · rw [hqX t ht, hqX 0 le_rfl, ← norm_sq_eq_integral_lawOf, Real.sqrt_sq (norm_nonneg _)]
    refine (dist_lawOf_le _ _).trans_eq ?_
    rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]

variable {d : ℕ} [NeZero d] {γ : PTwo (E d)}

/-- **the third part of Theorem 2.3** -/
theorem gaussian_rate_upper {b : E d} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (hγ : γ.meas = multivariateGaussian b S) (ε : Coeff) (M : ℝ) :
    ∃ C : ℝ, ∀ q, IsFlow (fun _ => ε) γ q → InformationTheory.klDiv (q 0).meas γ.meas ≤ ENNReal.ofReal M →
      ∀ t ≥ 2, dist (q t) γ ≤ C / √(1 + Real.log t) := by
  obtain ⟨m, hm, hmγ⟩ := exists_isStronglyLogConcave_gaussian hS hγ
  have hp := hmγ.hasGaussianMoment hm
  obtain ⟨β, hβ0, hβ⟩ := exists_isGreatest_spectrum hS
  obtain ⟨ρ, hρ, -⟩ := existsUnique_isCorrelation ε hβ0
  obtain ⟨c, hc, B, hB, hr⟩ := exists_uniform_remainder ε hp
  obtain ⟨C₀, hC₀⟩ := fourier_inverse d ε c B hc
  have hε := ε.2
  have hρ0 := hρ.pos
  set M' := max M 0 with hM'
  have hM0 : 0 ≤ M' := le_max_right _ _
  set K := β / ε.1 * (ε.1 + ρ * β) * M' with hK
  have hK0 : 0 ≤ K := by positivity
  set g := √(∫ x, ‖x‖ ^ 2 ∂γ.meas) with hg
  set a := g + √(2 / m * M') with ha
  have ha0 : 0 ≤ a := by positivity
  set A := 2 * √(B / c) + a + g with hA
  have hA0 : 0 ≤ A := by positivity
  set C := max C₀ 1 with hC
  have hC1 : 0 < C := lt_max_of_lt_right one_pos
  obtain ⟨C', hC', hlog⟩ := exists_log_rate C (K + A * a) hC1 (by positivity)
  refine ⟨√C' + a, fun q hq hKL t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have hKL' : InformationTheory.klDiv (q 0).meas γ.meas ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKL
  have hKLr : (InformationTheory.klDiv (q 0).meas γ.meas).toReal ≤ M' :=
    ENNReal.toReal_le_of_le_ofReal hM0 (hKL.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  -- the second moment of the initial law
  have h0 : √(∫ x, ‖x‖ ^ 2 ∂(q 0).meas) ≤ a := by
    refine (sqrt_integral_sq_le_add_dist (q 0) γ).trans (add_le_add_right ?_ _)
    exact Real.le_sqrt_of_sq_le ((hmγ.dist_sq_le hm hKL').trans (by gcongr))
  obtain ⟨r, hr1, hr2⟩ := hr q hq t ht0.le
  have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have he2 : Real.exp (-t) ≤ 1 / t := by
    rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le ht0 (by linarith [Real.add_one_le_exp t])
  have hr3 : dist (q t) r ≤ Real.exp (-t) * a := hr2.trans (by gcongr)
  have hr4 : √(∫ x, ‖x‖ ^ 2 ∂r.meas) ≤ √(B / c) := by
    refine Real.sqrt_le_sqrt (integral_norm_sq_le_of_lintegral_exp hc hB ?_)
    refine le_trans ?_ hr1
    rw [lintegral_add_measure]; exact le_self_add
  have hr5 : √(∫ x, ‖x‖ ^ 2 ∂(q t).meas) ≤ √(B / c) + a := by
    refine (sqrt_integral_sq_le_add_dist (q t) r).trans (add_le_add hr4 (hr3.trans ?_))
    exact mul_le_of_le_one_left ha0 he1
  -- the divergence of the remainder
  have hS1 : sinkhornDiv ε (q t) γ ≤ K / t := by
    rw [le_div_iff₀ ht0, mul_comm]
    exact ((gaussian_time_integral hS hγ hβ hρ hq hKL').2.2.1 t ht0).trans
      (mul_le_mul_of_nonneg_left hKLr (by positivity))
  have hS2 : sinkhornDiv ε r γ ≤ (K + A * a) / t := by
    have h1 := (abs_le.1 (abs_sinkhornDiv_sub_le ε r (q t) γ)).2
    have h2 : (√(∫ y, ‖y‖ ^ 2 ∂r.meas) + √(∫ y, ‖y‖ ^ 2 ∂(q t).meas) + √(∫ y, ‖y‖ ^ 2 ∂γ.meas)) * dist r (q t) ≤
        A * (1 / t * a) := by
      rw [dist_comm]
      refine mul_le_mul (by linarith) (hr3.trans (by gcongr)) dist_nonneg hA0
    have h3 : (K + A * a) / t = K / t + A * (1 / t * a) := by ring
    linarith
  have hS0 := sinkhornDiv_nonneg ε r γ
  -- the Fourier estimate
  have h1 : dist r γ ^ 2 ≤ C' / (1 + Real.log t) := by
    refine hlog t (by linarith) _ fun R hR => ?_
    have hR0 : 0 < R := by linarith
    calc dist r γ ^ 2 ≤ C₀ / R ^ 2 + C₀ * Real.exp (C₀ * R ^ 2) * √(sinkhornDiv ε r γ) := hC₀ r γ hr1 R hR
      _ ≤ C / R ^ 2 + C * Real.exp (C * R ^ 2) * √((K + A * a) / t) := by
        have h2 : C₀ ≤ C := le_max_left _ _
        gcongr
  have hl : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have h2 : dist r γ ≤ √C' / √(1 + Real.log t) := by
    rw [← Real.sqrt_div hC'.le]; exact Real.le_sqrt_of_sq_le h1
  have h3 : Real.exp (-t) * a ≤ a / √(1 + Real.log t) := by
    have h4 : √(1 + Real.log t) ≤ t := by
      have h5 : √(1 + Real.log t) ≤ 1 + Real.log t := by
        rw [Real.sqrt_le_left (by linarith)]; nlinarith
      linarith [Real.log_le_sub_one_of_pos ht0]
    calc _ ≤ 1 / t * a := by gcongr
      _ ≤ 1 / √(1 + Real.log t) * a := by gcongr
      _ = _ := by ring
  calc dist (q t) γ ≤ dist (q t) r + dist r γ := dist_triangle _ _ _
    _ ≤ a / √(1 + Real.log t) + √C' / √(1 + Real.log t) := add_le_add (hr3.trans h3) h2
    _ = _ := by ring

end SGF
