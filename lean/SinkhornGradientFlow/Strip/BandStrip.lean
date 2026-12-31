module
public import SinkhornGradientFlow.Strip.BandLimit
import SinkhornGradientFlow.Strip.ShiftLimit
import SinkhornGradientFlow.Background.FactorMeasures

/-! # Band-limited approximation of a compactly supported function with a holomorphic extension

Manuscript, l. 7776–7817. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.Scaling
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace SGF.Strip
variable {d : ℕ} {Q Q' : Set (E d)} {ϱ : ℝ}

/-- **l. 7776–7817**: a function of `C_c^∞` that extends holomorphically past a strip is approximated by functions with compact Fourier support, with all
derivatives uniformly on the real space, and uniformly on a smaller strip by their entire extensions -/
theorem exists_band_limited_strip {g : E d → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) {W : Set (CE d)} {F : CE d → ℂ} (hW : IsOpen W)
    (hF : DifferentiableOn ℂ F W) (hQ : IsCompact Q) (hQ' : IsCompact Q') (hQQ : ∀ x ∈ Q, ∀ y : E d, ‖y‖ ≤ 1 → x + y ∈ Q') (hl : strip Q' ϱ ⊆ W) (hϱ : ϱ ≤ 1 / 8) (hgF : ∀ y ∈ Q', F (toC y) = g y) :
    ∃ (G : ℕ → E d → ℝ) (GC : ℕ → CE d → ℂ), (∀ N, ContDiff ℝ ∞ (G N) ∧ IsBandLimited (G N) ∧ Differentiable ℂ (GC N) ∧ ∀ x, GC N (toC x) = G N x) ∧
      SmallJets atTop (fun N x => G N x - g x) ∧ ∀ e > 0, ∀ᶠ N in atTop, ∀ z ∈ strip Q ϱ, ‖GC N z - F z‖ ≤ e := by
  classical
  obtain ⟨M, hM⟩ := hgc.exists_bound_of_continuous hg.continuous
  have hgC : ContDiff ℝ ∞ fun x => (g x : ℂ) := Complex.ofRealCLM.contDiff.comp hg
  have hgc' : HasCompactSupport fun x => (g x : ℂ) := hgc.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero
  set S : 𝓢(E d, ℂ) := hgc'.toSchwartzMap hgC
  set H : 𝓢(E d, ℂ) := 𝓕⁻ S with hHd
  have hH : ∀ x, 𝓕 (H : E d → ℂ) x = g x := fun x => by
    rw [← SchwartzMap.fourier_coe, FourierInvPair.fourier_fourierInv_eq]; rfl
  have hHc : ∀ ξ, (starRingEnd ℂ) (H ξ) = H (-ξ) := fun ξ => by
    have e : (H : E d → ℂ) = 𝓕⁻ fun x => (g x : ℂ) := by rw [hHd, SchwartzMap.fourierInv_coe]; rfl
    rw [e]; exact conj_fourierInv g ξ
  let b : ℕ → Set (E d) := fun N => Metric.closedBall (0 : E d) N
  have hb : ∀ N, MeasurableSet (b N) := fun N => Metric.isClosed_closedBall.measurableSet
  let ind : ℕ → E d → ℂ := fun N => (b N).indicator fun _ => 1
  have ind_m : ∀ N, Measurable (ind N) := fun N => measurable_const.indicator (hb N)
  have ind_1 : ∀ N ξ, ‖ind N ξ‖ ≤ 1 := fun N ξ => (norm_indicator_le_norm_self _ _).trans (by simp)
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr : ∀ n, 0 < r n := fun n => by positivity
  have hr0 : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall hr⟩
  have hHm := H.continuous.aestronglyMeasurable (μ := volume)
  -- the smoothed function, at complex points
  let A : ℕ → CE d → ℂ := fun n => fourierC fun ξ => 1 * gw (r n) ξ * H ξ
  have hAi : ∀ n (R : ℝ), Integrable fun ξ => Real.exp (R * ‖ξ‖) * ‖1 * gw (r n) ξ * H ξ‖ := fun n R =>
    integrable_exp_mul_multiplier H measurable_const (by simp) (hr n) R
  have hBi : ∀ n N (R : ℝ), Integrable fun ξ => Real.exp (R * ‖ξ‖) * ‖ind N ξ * gw (r n) ξ * H ξ‖ := fun n N R =>
    integrable_exp_mul_multiplier H (ind_m N) (ind_1 N) (hr n) R
  have cw : ∀ n, Continuous (gw (r n) : E d → ℂ) := fun n => continuous_gw _
  have hAm : ∀ n, AEStronglyMeasurable (fun ξ => 1 * gw (r n) ξ * H ξ) volume := fun n => ((continuous_const.mul (cw n)).mul H.continuous).aestronglyMeasurable
  have hBm : ∀ n N, AEStronglyMeasurable (fun ξ => ind N ξ * gw (r n) ξ * H ξ) volume := fun n N =>
    ((ind_m N).aestronglyMeasurable.mul (cw n).aestronglyMeasurable).mul hHm
  have hAh : ∀ n, A n = fun z => heatC (fun v => g (r n • v)) (((r n : ℝ) : ℂ)⁻¹ • z) := fun n => by
    refine eq_of_eq_toC (differentiable_fourierC (hAm n) (hAi n)) ?_ fun x => ?_
    · exact (differentiable_heatC (f := fun v => g (r n • v)) (by have := hg.continuous; fun_prop) fun x => hM _).comp (by fun_prop)
    · have e : ((r n : ℝ) : ℂ)⁻¹ • toC x = toC ((r n)⁻¹ • x) := by ext i; simp
      rw [e, heatC_toC, heat_scaled_eq_fourier H hH (hr n)]
      refine (fourierC_toC _ x).trans ?_
      simp only [one_mul]
  -- the choice of the frequency cutoff
  have hchoice : ∀ n : ℕ, ∃ N ≥ n, ∀ z ∈ strip Q ϱ, ‖fourierC (fun ξ => ind N ξ * gw (r n) ξ * H ξ) z - A n z‖ ≤ 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨R, hR⟩ := (isCompact_strip hQ ϱ).isBounded.exists_norm_le
    set K := Real.exp ((R * (2 * Real.pi)) ^ 2 / (2 * r n ^ 2)) with hK
    have h1 := (tendsto_tail_moment H 0).const_mul K
    rw [mul_zero] at h1
    obtain ⟨N, hN, hNn⟩ := ((h1.eventually (Iic_mem_nhds (hr n))).and (eventually_ge_atTop n)).exists
    refine ⟨N, hNn, fun z hz => (norm_fourierC_sub_le (hBm n N) (hAm n) (hBi n N) (hAi n) (hR z hz)).trans (le_trans ?_ hN)⟩
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun ξ => by positivity) ((integrable_pow_mul_indicator H (hb N).compl 0).const_mul K) (ae_of_all _ fun ξ => ?_)
    beta_reduce
    by_cases hξ : ξ ∈ b N
    · simp only [ind, indicator_of_mem hξ, sub_self, norm_zero, mul_zero]; positivity
    · rw [indicator_of_mem (mem_compl hξ), pow_zero, one_mul]
      simp only [ind, indicator_of_notMem hξ, zero_mul, zero_sub, norm_neg, one_mul]
      rw [norm_mul, ← mul_assoc]
      gcongr
      exact exp_mul_gw_le (hr n) _ ξ
  choose N hNn hN using hchoice
  let m : ℕ → E d → ℂ := fun n ξ => ind (N n) ξ * gw (r n) ξ
  have hmm : ∀ n, Measurable (m n) := fun n => (ind_m _).mul (cw n).measurable
  have hm1 : ∀ n ξ, ‖m n ξ‖ ≤ 1 := fun n ξ => by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (ind_1 _ _)).trans (norm_gw_le _ _)
  have hmi : ∀ n, Integrable fun ξ => m n ξ * H ξ := fun n =>
    H.integrable.norm.mono' ((hmm n).aestronglyMeasurable.mul hHm) (ae_of_all _ fun ξ => by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hm1 n ξ))
  have hreal : ∀ n x, 𝓕 (fun ξ => m n ξ * H ξ) x = (((𝓕 (fun ξ => m n ξ * H ξ) x).re : ℝ) : ℂ) := fun n x => by
    refine (Complex.conj_eq_iff_re.1 ?_).symm
    rw [fourier_eq_integral, ← integral_conj, ← integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    have e1 : (starRingEnd ℂ) (m n (-ξ)) = m n ξ := by
      have h1 : ind (N n) (-ξ) = ind (N n) ξ := by simp only [ind, indicator, b, Metric.mem_closedBall, dist_zero_right, norm_neg]
      have h2 : (starRingEnd ℂ) (ind (N n) ξ) = ind (N n) ξ := by simp only [ind, indicator]; split_ifs <;> simp
      simp only [m, map_mul, h1, h2, gw, norm_neg, Complex.conj_ofReal]
    simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I, inner_neg_left, hHc, neg_neg, e1]
    congr 2; push_cast; ring
  refine ⟨fun n x => (𝓕 (fun ξ => m n ξ * H ξ) x).re, fun n => fourierC fun ξ => m n ξ * H ξ, fun n => ⟨?_, ?_, ?_, fun x => ?_⟩, .of_forall fun j δ hδ => ?_, fun e he => ?_⟩
  · exact Complex.reCLM.contDiff.comp (norm_iteratedFDeriv_fourier_mul_le H (hmm n) (hm1 n) 0 0).1
  · obtain ⟨B, hB, hB'⟩ := H.decay 0 0
    refine isBandLimited_re ((hmm n).mul H.continuous.measurable) (hmi n) hB (N := N n) (fun ξ => ?_) fun ξ hξ => ?_
    · have h1 : ‖H ξ‖ ≤ B := by simpa using hB' ξ
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hm1 n ξ)).trans h1
    · simp only [m, ind, indicator_of_notMem (show ξ ∉ b (N n) from hξ), zero_mul]
  · exact differentiable_fourierC ((hmm n).aestronglyMeasurable.mul hHm) (hBi n (N n))
  · exact (fourierC_toC _ x).trans (hreal n x)
  · -- all derivatives on the real space
    have h0 : Tendsto (fun n => ∫ ξ, ‖ξ‖ ^ j * ‖(m n ξ - 1) * H ξ‖) atTop (𝓝 (∫ _ : E d, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun ξ => 2 * (‖ξ‖ ^ j * ‖H ξ‖)) (fun n => ?_) ((H.integrable_pow_mul volume j).const_mul 2) (fun n => ae_of_all _ fun ξ => ?_)
        (ae_of_all _ fun ξ => ?_)
      · exact (by fun_prop : Continuous fun ξ : E d => ‖ξ‖ ^ j).aestronglyMeasurable.mul (((hmm n).sub_const 1).aestronglyMeasurable.mul hHm).norm
      · rw [Real.norm_of_nonneg (by positivity), norm_mul]
        have : ‖m n ξ - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hm1 n ξ])
        calc _ ≤ ‖ξ‖ ^ j * (2 * ‖H ξ‖) := by gcongr
          _ = _ := by ring
      · have h2 : Tendsto (fun n => m n ξ) atTop (𝓝 1) := by
          have h3 : Tendsto (fun n => gw (r n) ξ) atTop (𝓝 (gw 0 ξ)) := by
            have h4 : Continuous fun t : ℝ => gw t ξ := by unfold gw; fun_prop
            exact (h4.tendsto 0).comp (hr0.mono_right nhdsWithin_le_nhds)
          have h5 : gw 0 ξ = 1 := by simp [gw]
          rw [h5] at h3
          refine h3.congr' ?_
          filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖ξ‖)] with n hn
          have h6 : ξ ∈ b (N n) := mem_closedBall_zero_iff.2 (hn.trans (by exact_mod_cast hNn n))
          simp only [m, ind, indicator_of_mem h6, one_mul]
        have h7 := (((h2.sub_const 1).mul_const (H ξ)).norm).const_mul (‖ξ‖ ^ j)
        simpa using h7
    rw [integral_zero] at h0
    have h1 := h0.const_mul ((2 * Real.pi * ‖innerSL ℝ (E := E d)‖) ^ j)
    rw [mul_zero] at h1
    filter_upwards [h1.eventually (Iic_mem_nhds hδ)] with n hn x
    let m' : E d → ℂ := fun ξ => (m n ξ - 1) / 2
    have hm' : Measurable m' := ((hmm n).sub_const 1).div_const 2
    have hm1' : ∀ ξ, ‖m' ξ‖ ≤ 1 := fun ξ => by
      rw [norm_div, Complex.norm_ofNat, div_le_one two_pos]
      exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hm1 n ξ])
    have h2 := norm_iteratedFDeriv_fourier_mul_le H hm' hm1' j x
    have e2 : ∀ x, 𝓕 (fun ξ => m n ξ * H ξ) x - g x = 2 * 𝓕 (fun ξ => m' ξ * H ξ) x := fun x => by
      rw [← hH, fourier_eq_integral, fourier_eq_integral, fourier_eq_integral, ← integral_sub (integrable_exp_mul (hmi n) x) (integrable_exp_mul H.integrable x), ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      simp only [m']; ring
    have e3 : (fun x => (𝓕 (fun ξ => m n ξ * H ξ) x).re - g x) = ((2 : ℝ) • Complex.reCLM) ∘ 𝓕 fun ξ => m' ξ * H ξ := funext fun x => by
      have := congrArg Complex.re (e2 x)
      simpa using this
    rw [e3]
    refine (((2 : ℝ) • Complex.reCLM).norm_iteratedFDeriv_comp_left (h2.1.of_le (by exact_mod_cast le_top)).contDiffAt le_rfl).trans ?_
    rw [norm_smul, Complex.reCLM_norm, mul_one, Real.norm_of_nonneg two_pos.le]
    refine (mul_le_mul_of_nonneg_left h2.2 two_pos.le).trans (le_trans (le_of_eq ?_) hn)
    rw [mul_left_comm, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [m', norm_mul, norm_div, Complex.norm_ofNat]; ring
  · -- the strip
    have h1 := hr0.eventually (tendsto_heatC_scaled hW hF hQ' hQQ hl hϱ hg.continuous (M := M) (fun x => hM x) hgF (e / 2) (half_pos he))
    have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [h1, h2.eventually (Iic_mem_nhds (half_pos he))] with n h3 h4 z hz
    have h5 := h3 z hz
    have h6 := (hN n z hz).trans h4
    rw [hAh n] at h6
    calc _ = ‖(fourierC (fun ξ => m n ξ * H ξ) z - heatC (fun v => g (r n • v)) (((r n : ℝ) : ℂ)⁻¹ • z)) + (heatC (fun v => g (r n • v)) (((r n : ℝ) : ℂ)⁻¹ • z) - F z)‖ := by
          congr 1; ring
      _ ≤ e / 2 + e / 2 := (norm_add_le _ _).trans (add_le_add h6 h5)
      _ = e := add_halves e

end SGF.Strip
